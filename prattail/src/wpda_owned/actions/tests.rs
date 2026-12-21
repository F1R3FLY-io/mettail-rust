use super::*;
use crate::runtime_backend::{compile_parser_image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI};
use crate::wpda_runtime::{ActionArg, ActionSignature, SemanticBuilder};
use mettail_grammar_core as core;
use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc, Mutex,
};

const SPAN: SourceSpan = SourceSpan { start: 0, end: 3 };

#[test]
fn native_variable_action_reuses_original_identity_and_argument_projection() {
    let name = "owned-native-variable";
    let expected = core::native_variable::get_or_create_var(name);
    let args = vec![ActionArg::Token {
        kind: crate::automata::TokenKind::Ident,
        text: name.into(),
        pos: 0,
        occurrence: None,
    }];
    let term = native_variable(7, CategoryId(3), args, SPAN);
    assert_eq!(term.category, 7);
    assert_eq!(term.production, None);
    assert_eq!(term.span, SPAN);
    assert_eq!(term.syntax, term.value);
    assert_eq!(
        term.value,
        DynamicValue::NativeVariable {
            category: CategoryId(3),
            variable: expected
        }
    );
    let fallback = native_variable(7, CategoryId(3), vec![], SPAN);
    assert_eq!(
        fallback.value,
        DynamicValue::NativeVariable {
            category: CategoryId(3),
            variable: core::native_variable::get_or_create_var(""),
        }
    );
}

#[test]
fn grouping_boundary_clears_only_production_top() {
    let original = OwnedTerm {
        source: None,
        category: 7,
        production: Some(core::ProductionId(12)),
        syntax: DynamicValue::Text("recognized syntax".into()),
        value: DynamicValue::Integer(42),
        span: SPAN,
    };
    let mut builder = SemanticBuilder::new();
    grouping_boundary(
        &mut builder,
        vec![ActionArg::Term {
            value: Arc::new(original.clone()),
            type_name: std::any::type_name::<OwnedTerm>(),
        }],
    )
    .expect("one grouping operand is valid");
    let grouped = builder
        .take_result::<OwnedTerm>()
        .expect("grouping publishes one owned term");
    let mut expected = original.clone();
    expected.production = None;
    assert_eq!(grouped, expected);
    assert_eq!(original.production, Some(core::ProductionId(12)), "shared inner remains ranked");
    assert!(matches!(
        grouping_boundary(&mut builder, Vec::new()),
        Err(ActionInvocationError::Arity { expected: 1, actual: 0 })
    ));
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Call {
    Decode(String),
    Evaluate(Vec<DynamicValue>, SourceSpan),
}

#[derive(Default)]
pub(super) struct RecordingHost {
    pub(super) calls: Mutex<Vec<Call>>,
    pub(super) fail_native: bool,
    pub(super) revoke_native: bool,
    pub(super) changed: AtomicBool,
}

impl core::RuntimeHost for RecordingHost {
    fn capability_manifest(
        &self,
        key: &core::RuntimeCapabilityKey,
    ) -> Option<core::RuntimeCapabilityManifest> {
        Some(core::RuntimeCapabilityManifest {
            key: key.clone(),
            code_commitment: if self.changed.load(Ordering::SeqCst) {
                [2; 32]
            } else {
                [1; 32]
            },
            abi: "owned-action-test/1".into(),
            effects: [core::RuntimeEffect::Reduce].into_iter().collect(),
            cost: core::RuntimeLogicalCost {
                base: 1,
                per_input_byte: 1,
                per_value: 1,
                maximum: 1_024,
            },
        })
    }

    fn decode_token(&self, _: &str, text: &str) -> Result<DynamicValue, String> {
        self.calls.lock().unwrap().push(Call::Decode(text.into()));
        text.parse::<i128>()
            .map(DynamicValue::Integer)
            .map_err(|error| error.to_string())
    }

    fn evaluate(
        &self,
        _: &core::NativeEvaluation,
        inputs: &[DynamicValue],
        span: SourceSpan,
    ) -> Result<DynamicValue, String> {
        self.calls
            .lock()
            .unwrap()
            .push(Call::Evaluate(inputs.to_vec(), span));
        if self.revoke_native {
            self.changed.store(true, Ordering::SeqCst);
        }
        if self.fail_native {
            Err("native refused".into())
        } else {
            Ok(DynamicValue::Integer(987))
        }
    }
}

fn grammar() -> core::GrammarCoreV1 {
    let mut grammar = core::GrammarCoreV1::new("OwnedActions");
    grammar.categories.push(core::Category {
        id: CategoryId(0),
        name: "Expr".into(),
        carrier: core::Carrier::Dynamic,
        primary: true,
        admits_variables: true,
        scalar: None,
    });
    grammar.tokens.push(core::TokenDefinition {
        id: TokenId(0),
        name: "integer".into(),
        pattern: core::TokenPattern::Builtin(core::BuiltinToken::Integer),
        category: None,
        evaluation: None,
        priority: 1,
        mode: core::ModeId(0),
        channel: "main".into(),
        transition: core::ModeTransition::default(),
        decoder: core::TokenDecoder::Capability("owned/token".into()),
        reservation: core::Reservation::None,
    });
    grammar.modes[0].token_ids = vec![TokenId(0)];
    grammar.reductions.push(ReductionPlan {
        output_category: CategoryId(0),
        constructor: core::ConstructorId(0),
        input_arity: 1,
        fields: vec![core::FieldSource::Input(0)],
        evaluation: Some(core::NativeEvaluation::Handler("owned/native".into())),
        evaluation_mode: None,
        tier: None,
    });
    grammar.productions.push(core::Production {
        authored: None,
        id: core::ProductionId(0),
        constructor: core::ConstructorId(0),
        label: "Int".into(),
        result: CategoryId(0),
        syntax: vec![core::SyntaxItem::CaptureToken { token: TokenId(0), slot: "value".into() }],
        precedence: core::Precedence::default(),
        classification: core::ProductionClass::default(),
        reduction: 0,
        provenance: None,
    });
    grammar
        .capabilities
        .insert(core::Capability::TokenDecoder("owned/token".into()));
    grammar
        .capabilities
        .insert(core::Capability::NativeEvaluator("owned/native".into()));
    grammar
}

pub(super) fn with_session<T>(
    host: &dyn core::RuntimeHost,
    run: impl FnOnce(&RuntimeLexicalSession<'_, '_, '_>, &ReductionPlan) -> T,
) -> T {
    let grammar = grammar();
    let image = compile_parser_image(&grammar).expect("compile fixture");
    let parser =
        core::RuntimeParser::new(&grammar, &image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI, host)
            .expect("admit fixture");
    let session = parser.lexical_session("123").expect("lex once");
    run(&session, &grammar.reductions[0])
}

fn action_arg(term: OwnedTerm) -> ActionArg {
    ActionArg::Term {
        value: Arc::new(term),
        type_name: "RealizedTerm",
    }
}

#[test]
fn token_decodes_once_and_category_comes_from_payload_not_debug_tag() {
    let host = RecordingHost::default();
    with_session(&host, |session, _| {
        let term = decode_token(session, 0, TokenId(0), "123", SPAN).expect("decode");
        assert_eq!(term.syntax, DynamicValue::Integer(123));
        assert_eq!(term.value, DynamicValue::Integer(123));
        assert_eq!(term.span, SPAN);
        let mut builder = SemanticBuilder::new();
        builder.push_term_arc(Arc::new(term));
        let (payload, tag) = builder.top_term().expect("term");
        assert_eq!(tag, "RealizedTerm");
        assert_eq!(term_category(payload), Some(0));
        assert_eq!(term_category(&DynamicValue::Integer(123)), None);
        assert_eq!(*host.calls.lock().unwrap(), vec![Call::Decode("123".into())]);
        assert_eq!(
            decode_token(session, 0, TokenId(u32::MAX), "123", SPAN),
            Err(ActionInvocationError::RuntimeSemantic(RuntimeError::InvalidToken(TokenId(
                u32::MAX
            )))),
        );
        assert_eq!(host.calls.lock().unwrap().len(), 1);
    });
}

#[test]
fn reduction_keeps_order_captures_span_and_distinct_syntax_after_native_evaluation() {
    let host = RecordingHost::default();
    with_session(&host, |session, original| {
        let mut plan = original.clone();
        plan.input_arity = 2;
        plan.fields = vec![
            core::FieldSource::Input(1),
            core::FieldSource::Input(0),
            core::FieldSource::Text(0),
        ];
        let inputs = [
            OwnedTerm {
                source: None,
                category: 0,
                production: None,
                syntax: DynamicValue::Text("left".into()),
                value: DynamicValue::Integer(7),
                span: SPAN,
            },
            OwnedTerm {
                source: None,
                category: 0,
                production: None,
                syntax: DynamicValue::Text("right".into()),
                value: DynamicValue::Integer(11),
                span: SPAN,
            },
        ];
        let result = reduce(session, 0, &plan, &inputs, &["capture".into()], SPAN).expect("reduce");
        assert_eq!(result.value, DynamicValue::Integer(987));
        let DynamicValue::Term(ref syntax) = result.syntax else {
            panic!("retained constructor")
        };
        assert_eq!(
            syntax.fields,
            vec![
                DynamicValue::Text("right".into()),
                DynamicValue::Text("left".into()),
                DynamicValue::Text("capture".into())
            ]
        );
        assert_eq!(syntax.span, SPAN);
        assert_eq!(result.span, SPAN);
        assert_eq!(
            *host.calls.lock().unwrap(),
            vec![Call::Evaluate(vec![DynamicValue::Integer(7), DynamicValue::Integer(11)], SPAN)],
        );
    });
}

#[test]
fn structural_hole_is_preserved_without_decoding_in_non_native_reduction() {
    let host = RecordingHost::default();
    with_session(&host, |session, original| {
        let hole = structural_hole(0, 17, CategoryId(0), SPAN);
        assert_eq!(hole.syntax, DynamicValue::TemplateHole { id: 17, category: CategoryId(0) });
        assert_eq!(hole.value, hole.syntax);
        let mut plan = original.clone();
        plan.evaluation = None;
        let result = reduce(session, 0, &plan, &[hole], &[], SPAN).expect("reduce");
        assert_eq!(result.syntax, result.value);
        let DynamicValue::Term(ref syntax) = result.syntax else {
            panic!("constructor")
        };
        assert_eq!(
            syntax.fields,
            vec![DynamicValue::TemplateHole { id: 17, category: CategoryId(0) }]
        );
        assert!(host.calls.lock().unwrap().is_empty());
    });
}

#[test]
fn reduction_apply_failure_skips_native_and_is_not_an_empty_action() {
    let host = RecordingHost::default();
    with_session(&host, |session, original| {
        let mut plan = original.clone();
        plan.fields = vec![core::FieldSource::Text(0)];
        let input = structural_hole(0, 0, CategoryId(0), SPAN);
        let result = SemanticBuilder::invoke_action_with(
            ActionSignature {
                arity: 1,
                expected_input_cats: &[0],
                output_cat: 0,
            },
            vec![action_arg(input)],
            vec![],
            |builder, args| {
                let inputs = args
                    .into_iter()
                    .map(|arg| arg.try_into_term::<OwnedTerm>().expect("carrier"))
                    .collect::<Vec<_>>();
                builder.push_term(reduce(session, 0, &plan, &inputs, &[], SPAN)?);
                Ok(())
            },
        );
        assert!(matches!(result,
            Err(ActionInvocationError::RuntimeSemantic(RuntimeError::Reduction(message)))
            if message == "MissingText(0)"
        ));
        assert!(host.calls.lock().unwrap().is_empty());
    });
}

#[test]
fn native_failure_and_revalidation_failure_survive_existing_invocation_boundary() {
    for revoke in [false, true] {
        let host = RecordingHost {
            fail_native: !revoke,
            revoke_native: revoke,
            ..Default::default()
        };
        with_session(&host, |session, plan| {
            let input = structural_hole(0, 0, CategoryId(0), SPAN);
            let result = SemanticBuilder::invoke_action_with(
                ActionSignature {
                    arity: 1,
                    expected_input_cats: &[0],
                    output_cat: 0,
                },
                vec![action_arg(input)],
                vec![],
                |builder, args| {
                    let inputs = args
                        .into_iter()
                        .map(|arg| arg.try_into_term::<OwnedTerm>().expect("carrier"))
                        .collect::<Vec<_>>();
                    builder.push_term(reduce(session, 0, plan, &inputs, &[], SPAN)?);
                    Ok(())
                },
            );
            if revoke {
                assert!(matches!(
                    result,
                    Err(ActionInvocationError::RuntimeSemantic(RuntimeError::Capability(
                        core::RuntimeCapabilityError::Changed(_)
                    )))
                ));
            } else {
                assert!(
                    matches!(result, Err(ActionInvocationError::RuntimeSemantic(RuntimeError::Reduction(message))) if message == "native refused")
                );
            }
            assert_eq!(
                *host.calls.lock().unwrap(),
                vec![Call::Evaluate(
                    vec![DynamicValue::TemplateHole { id: 0, category: CategoryId(0) }],
                    SPAN
                )]
            );
        });
    }
}

/// End-to-end instances of OwnedActionAdapter's explicit native failure and
/// RealizationFailureBoundary's failure publication: neither host failure nor
/// post-call authority revocation may become accepted roots or empty success.
#[test]
fn owned_walker_publishes_native_failure_and_capability_revocation_as_errors() {
    use crate::automata::TokenKind;
    use crate::wpda_owned::engine::{AbsorptionRows, OwnedWpdaEngine};
    use crate::wpda_owned::source::{OwnedTokenSource, SourceAdapterLimits};
    use crate::wpda_rule_analysis::authored_descriptors::{
        derive_authored_descriptors, DescriptorOptions,
    };
    use crate::wpda_rule_analysis::authored_synthesis::derive_authored_rules;
    use crate::wpda_runtime::{RealizationError, WpdaResolveResult};
    use crate::wpda_walker::WpdaWalker;
    use std::convert::Infallible;

    // Retain the existing host/plan fixture, making its source production the
    // nullary keyword `Int . |- "123" : Expr`. Keyword forwarding ignores the
    // captured terminal; only the declared native evaluator is invoked.
    let mut grammar = grammar();
    grammar.tokens[0].pattern = core::TokenPattern::Literal("123".into());
    grammar.productions[0].syntax = vec![core::SyntaxItem::Token(TokenId(0))];
    grammar.reductions[0].input_arity = 0;
    grammar.reductions[0].fields.clear();
    let mut store = core::AuthoredRuleStore::new();
    let category = core::AuthoredNameId(
        store
            .try_push(core::AuthoredNode::Name(core::AuthoredName {
                spelling: "Expr".into(),
                equality_class: 0,
            }))
            .expect("fixture category"),
    );
    let label = core::AuthoredNameId(
        store
            .try_push(core::AuthoredNode::Name(core::AuthoredName {
                spelling: "Int".into(),
                equality_class: 1,
            }))
            .expect("fixture label"),
    );
    grammar.productions[0].authored = Some(core::AuthoredRuleId(
        store
            .try_push(core::AuthoredNode::Rule(core::AuthoredRule {
                source_body_present: core::SourceObservation::Known(false),
                explicit_fold: core::SourceObservation::Known(false),
                label,
                category,
                term_context: None,
                syntax_pattern: None,
                items: vec![core::AuthoredLegacyItem::Terminal("123".into())],
            }))
            .expect("fixture authored rule"),
    ));
    grammar.authored = Some(
        store
            .with_declarations(core::AuthoredDeclarations {
                categories: vec![core::AuthoredCategoryDeclaration {
                    name: category,
                    data_observation: core::SourceObservation::Known(false),
                    native: None,
                    collection: None,
                    byte_observation: core::SourceObservation::Known(false),
                    literal_observation: core::SourceObservation::Known(None),
                    element_observation: core::SourceObservation::Known(None),
                }],
                tokens: vec![],
                global_tokens: vec![],
                modes: vec![],
            })
            .expect("fixture source declarations"),
    );
    grammar.authored_bindings = Some(core::AuthoredDeclarationBindings {
        categories: vec![CategoryId(0)],
        tokens: vec![],
        modes: vec![],
    });
    grammar.validate().expect("retained fixture source");
    let synthesis = derive_authored_rules(&grammar, &[0], |_| Ok::<_, Infallible>(()))
        .expect("original rule synthesis");
    let descriptors = derive_authored_descriptors(
        &grammar,
        &[0],
        synthesis,
        DescriptorOptions {
            crosscat_lex_compat_gate: true,
            prefix_factoring: false,
            mixfix_factoring: false,
            accept_continue: false,
            recovery_base: 0xFE00,
            max_mixfix_slice: usize::MAX,
        },
        |_, _, _, _| Ok::<_, Infallible>(()),
        |_, _| Ok::<_, Infallible>(false),
    )
    .expect("original descriptor workers");
    let image = compile_parser_image(&grammar).expect("fixture image");
    let absorption = AbsorptionRows::new();

    for revoke in [false, true] {
        let host = RecordingHost {
            fail_native: !revoke,
            revoke_native: revoke,
            ..Default::default()
        };
        let parser = core::RuntimeParser::new(
            &grammar,
            &image,
            RUNTIME_COMPILER_ABI,
            RUNTIME_UNICODE_ABI,
            &host,
        )
        .expect("initial authority admitted");
        let session = parser.lexical_session("123").expect("lex once");
        let source = OwnedTokenSource::new(
            &session,
            SourceAdapterLimits { nodes: 16, edges: 16, text_bytes: 128 },
            |token, text| {
                assert_eq!(token, TokenId(0));
                assert_eq!(text, "123");
                Ok::<_, Infallible>(TokenKind::Fixed("123".into()))
            },
        )
        .expect("existing lexical lattice projection");
        let actions = OwnedActionProvider::new(&source, &descriptors, |_| Ok(()))
            .expect("actual owned action provider");
        let engine = OwnedWpdaEngine::new(
            &descriptors,
            &actions,
            0,
            &[],
            &absorption,
            |_| Ok(()),
            |_| Ok(()),
        )
        .expect("actual owned engine");
        let mut walker = WpdaWalker::new_for_category(engine, 0, 0);
        walker
            .run_to_end_of_input(1_024, &source)
            .expect("bounded original walker run");
        let result = walker.resolve_at_end_of_input(&source);
        let WpdaResolveResult::RealizationFailed {
            error:
                RealizationError::Action {
                    cause: ActionInvocationError::RuntimeSemantic(error),
                    ..
                },
            ..
        } = result
        else {
            panic!("host failure must publish an error, not roots or no-match: {result:?}");
        };
        if revoke {
            assert!(matches!(
                error,
                RuntimeError::Capability(core::RuntimeCapabilityError::Changed(_))
            ));
        } else {
            assert!(
                matches!(error, RuntimeError::Reduction(message) if message == "native refused")
            );
        }
        assert_eq!(
            *host.calls.lock().expect("host callback trace lock"),
            vec![Call::Evaluate(vec![], SPAN)]
        );
    }
}

pub(super) type TestDescriptors =
    crate::wpda_rule_analysis::authored_descriptors::OwnedWpdaDescriptors<
        for<'event> fn(
            crate::wpda_rule_analysis::authored_synthesis::AuthoredSynthesisEvent<'event>,
        ) -> Result<(), std::convert::Infallible>,
    >;

pub(super) fn with_authored_action_source(
    grammar: &core::GrammarCoreV1,
    occurrences: &[usize],
    input: &str,
    test: impl FnOnce(
        &crate::wpda_owned::source::OwnedTokenSource<'_, '_, '_, '_>,
        &mut TestDescriptors,
    ),
) {
    use crate::wpda_owned::source::{OwnedTokenSource, SourceAdapterLimits};
    use crate::wpda_rule_analysis::authored_descriptors::{
        derive_authored_descriptors, DescriptorOptions,
    };
    use crate::wpda_rule_analysis::authored_synthesis::{
        derive_authored_rules, AuthoredSynthesisEvent,
    };
    use std::convert::Infallible;
    let policy: for<'event> fn(AuthoredSynthesisEvent<'event>) -> Result<(), Infallible> =
        |_| Ok(());
    let synthesis = derive_authored_rules(grammar, occurrences, policy).unwrap();
    let mut descriptors = derive_authored_descriptors(
        grammar,
        occurrences,
        synthesis,
        DescriptorOptions {
            crosscat_lex_compat_gate: true,
            prefix_factoring: false,
            mixfix_factoring: false,
            accept_continue: false,
            recovery_base: 0xFE00,
            max_mixfix_slice: usize::MAX,
        },
        |_, _, _, _| Ok::<_, Infallible>(()),
        |_, _| Ok::<_, Infallible>(false),
    )
    .unwrap();
    let image = compile_parser_image(grammar).unwrap();
    let host = RecordingHost::default();
    let parser =
        core::RuntimeParser::new(grammar, &image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI, &host)
            .unwrap();
    let session = parser.lexical_session(input).unwrap();
    let source = OwnedTokenSource::from_admitted_session(
        &session,
        SourceAdapterLimits {
            nodes: 1024,
            edges: 4096,
            text_bytes: 65536,
        },
    )
    .unwrap();
    test(&source, &mut descriptors);
}

pub(super) fn synthesized_provider_grammar() -> core::GrammarCoreV1 {
    use core::{
        AuthoredNameId, AuthoredNode as N, AuthoredParam, AuthoredRule, AuthoredSyntax,
        AuthoredType, SourceObservation as O,
    };
    let mut grammar = core::GrammarCoreV1::new("SynthesizedProvider");
    for (index, name) in ["Expr", "Arg"].into_iter().enumerate() {
        grammar.categories.push(core::Category {
            id: CategoryId(index as u32),
            name: name.into(),
            carrier: core::Carrier::Dynamic,
            primary: index == 0,
            admits_variables: true,
            scalar: None,
        });
    }
    for (index, (name, pattern)) in [
        ("Ident", core::TokenPattern::Builtin(core::BuiltinToken::Identifier)),
        ("Bind", core::TokenPattern::Literal("bind".into())),
        ("Colon", core::TokenPattern::Literal(":".into())),
        ("Atom", core::TokenPattern::Literal("A".into())),
    ]
    .into_iter()
    .enumerate()
    {
        grammar.tokens.push(core::TokenDefinition {
            id: TokenId(index as u32),
            name: name.into(),
            pattern,
            category: None,
            evaluation: None,
            priority: if index == 0 { 1 } else { 2 },
            mode: core::ModeId(0),
            channel: "main".into(),
            transition: core::ModeTransition::default(),
            decoder: core::TokenDecoder::Text,
            reservation: core::Reservation::None,
        });
        grammar.modes[0].token_ids.push(TokenId(index as u32));
    }
    grammar.wpda_token_observations = Some(vec![
        Some(core::WpdaTokenObservation::Ident),
        Some(core::WpdaTokenObservation::Fixed("bind".into())),
        Some(core::WpdaTokenObservation::Fixed(":".into())),
        Some(core::WpdaTokenObservation::Fixed("A".into())),
    ]);
    let mut store = core::AuthoredRuleStore::new();
    let mut add_name = |text: &str| {
        AuthoredNameId(
            store
                .try_push(N::Name(core::AuthoredName {
                    spelling: text.into(),
                    equality_class: store.len() as u32,
                }))
                .unwrap(),
        )
    };
    let expr = add_name("Expr");
    let arg = add_name("Arg");
    let binder = add_name("x");
    let body = add_name("body");
    let bind = add_name("Bind");
    let atom = add_name("Atom");
    let expr_ty = core::AuthoredTypeId(store.try_push(N::Type(AuthoredType::Base(expr))).unwrap());
    let arrow = core::AuthoredTypeId(
        store
            .try_push(N::Type(AuthoredType::Arrow { domain: expr_ty, codomain: expr_ty }))
            .unwrap(),
    );
    let scope = core::AuthoredParamId(
        store
            .try_push(N::Param(AuthoredParam::Abstraction { binder, body, ty: arrow }))
            .unwrap(),
    );
    let params = core::AuthoredParamsId(store.try_push(N::Params(vec![scope])).unwrap());
    let syntax = core::AuthoredSyntaxId(
        store
            .try_push(N::Syntax(vec![
                AuthoredSyntax::Literal("bind".into()),
                AuthoredSyntax::Param(binder),
                AuthoredSyntax::Literal(":".into()),
                AuthoredSyntax::Param(body),
            ]))
            .unwrap(),
    );
    let bind_rule = core::AuthoredRuleId(
        store
            .try_push(N::Rule(AuthoredRule {
                label: bind,
                category: expr,
                source_body_present: O::Known(false),
                explicit_fold: O::Known(false),
                term_context: Some(params),
                syntax_pattern: Some(syntax),
                items: vec![],
            }))
            .unwrap(),
    );
    let atom_rule = core::AuthoredRuleId(
        store
            .try_push(N::Rule(AuthoredRule {
                label: atom,
                category: expr,
                source_body_present: O::Known(false),
                explicit_fold: O::Known(false),
                term_context: None,
                syntax_pattern: None,
                items: vec![core::AuthoredLegacyItem::Terminal("A".into())],
            }))
            .unwrap(),
    );
    for (index, label, rule, syntax, arity) in [
        (
            0,
            "Bind",
            bind_rule,
            vec![
                core::SyntaxItem::Token(TokenId(1)),
                core::SyntaxItem::Binder {
                    slot: "x".into(),
                    category: CategoryId(0),
                    multiple: false,
                },
                core::SyntaxItem::Token(TokenId(2)),
                core::SyntaxItem::Category {
                    category: CategoryId(0),
                    slot: "body".into(),
                },
            ],
            2,
        ),
        (1, "Atom", atom_rule, vec![core::SyntaxItem::Token(TokenId(3))], 0),
    ] {
        grammar.productions.push(core::Production {
            authored: Some(rule),
            id: core::ProductionId(index),
            constructor: core::ConstructorId(index),
            label: label.into(),
            result: CategoryId(0),
            syntax,
            precedence: core::Precedence::default(),
            classification: core::ProductionClass::default(),
            reduction: index,
            provenance: None,
        });
        grammar.reductions.push(ReductionPlan {
            output_category: CategoryId(0),
            constructor: core::ConstructorId(index),
            input_arity: arity,
            fields: (0..arity).map(core::FieldSource::Input).collect(),
            evaluation: None,
            evaluation_mode: None,
            tier: None,
        });
    }
    grammar.authored = Some(
        store
            .with_declarations(core::AuthoredDeclarations {
                categories: [expr, arg]
                    .into_iter()
                    .map(|name| core::AuthoredCategoryDeclaration {
                        name,
                        native: None,
                        collection: None,
                        data_observation: O::Known(false),
                        byte_observation: O::Known(false),
                        literal_observation: O::Known(None),
                        element_observation: O::Known(None),
                    })
                    .collect(),
                tokens: vec![],
                global_tokens: vec![],
                modes: vec![],
            })
            .unwrap(),
    );
    grammar.authored_bindings = Some(core::AuthoredDeclarationBindings {
        categories: vec![CategoryId(0), CategoryId(1)],
        tokens: vec![],
        modes: vec![],
    });
    grammar
}

fn synthesized_context(
    source: &crate::wpda_owned::source::OwnedTokenSource<'_, '_, '_, '_>,
    category: u16,
) -> crate::wpda_runtime::ActionContext {
    use crate::wpda_runtime::WpdaTokenSource;
    crate::wpda_runtime::ActionContext {
        source_positions: Some((0, source.next_pos(0, 0).unwrap() as u32)),
        result_category: Some(category),
    }
}

fn synthesized_invoke(
    provider: &OwnedActionProvider<'_, '_, '_, '_, '_>,
    category: u16,
    rule: u16,
    args: Vec<ActionArg>,
    collections: Vec<Vec<ActionArg>>,
    context: crate::wpda_runtime::ActionContext,
) -> Result<Option<OwnedTerm>, ActionInvocationError> {
    use crate::wpda_owned::engine::OwnedEngineActions;
    let result = SemanticBuilder::invoke_action_with(
        provider.action_signature(category, rule).unwrap(),
        args,
        collections,
        |builder, args| {
            provider.execute_action_with_context(category, rule, builder, args, context)
        },
    )?;
    Ok(result.and_then(|arg| arg.into_term::<OwnedTerm>()))
}

fn synthesized_term(term: &OwnedTerm) -> ActionArg {
    ActionArg::Term {
        value: Arc::new(term.clone()),
        type_name: std::any::type_name::<OwnedTerm>(),
    }
}

fn synthesized_variable(
    provider: &OwnedActionProvider<'_, '_, '_, '_, '_>,
    descriptors: &TestDescriptors,
    source: &crate::wpda_owned::source::OwnedTokenSource<'_, '_, '_, '_>,
    category: u16,
    name: &str,
) -> OwnedTerm {
    use crate::wpda_rule_analysis::synthetic::SyntheticRole;
    let rule = descriptors.synthesis.per_category[usize::from(category)]
        .iter()
        .position(|row| row.synthetic_role == Some(SyntheticRole::Variable))
        .unwrap() as u16;
    synthesized_invoke(
        provider,
        category,
        rule,
        vec![ActionArg::Token {
            kind: crate::automata::TokenKind::Ident,
            text: name.into(),
            pos: 0,
            occurrence: None,
        }],
        vec![],
        synthesized_context(source, category),
    )
    .unwrap()
    .unwrap()
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(64))]

    #[test]
    fn generated_owned_synthesized_role_authority(seed in 0u32..1024, count in 0usize..6, reverse in proptest::bool::ANY) {
        use crate::wpda_rule_analysis::synthetic::SyntheticRole;
        let grammar = synthesized_provider_grammar();
        with_authored_action_source(&grammar, &[0, 1], "x", |source, descriptors| {
            let provider = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
            for home in 0..2u16 {
                let name = format!("v{seed}");
                let function = synthesized_variable(&provider, descriptors, source, home, &name);
                for domain in 0..2u16 {
                    let argument = synthesized_variable(&provider, descriptors, source, domain, &format!("a{seed}"));
                    let domain_name = &descriptors.synthesis.categories[usize::from(domain)];
                    let home_name = &descriptors.synthesis.categories[usize::from(home)];
                    let apply_rule = descriptors.label_index[&(home_name.clone(), format!("Apply{domain_name}"))].1;
                    let applied = synthesized_invoke(&provider, home, apply_rule,
                        vec![synthesized_term(&function), synthesized_term(&argument)], vec![], synthesized_context(source, home)).unwrap().unwrap();
                    assert_eq!(applied.production, None);
                    let source_node = applied.source.as_ref().unwrap().node();
                    assert_eq!(source_node.origin.production, None);
                    assert_eq!(source_node.origin.authored, None);
                    assert_eq!(source_node.origin.engine_rule, Some(apply_rule));
                    let core::RuntimeSourceKind::Action { head, arguments, fields, .. } = &source_node.kind else { panic!() };
                    assert_eq!(*head, core::RuntimeSourceHead::Apply { domain: argument.source.as_ref().unwrap().node().origin.category });
                    assert_eq!(fields.len(), 2);
                    for (actual, expected) in arguments.iter().zip([&function, &argument]) {
                        let core::RuntimeSourcePayload::Term(child) = &actual.payload else { panic!() };
                        assert!(std::ptr::eq(child.node(), expected.source.as_ref().unwrap().node()));
                    }
                    let native_argument = OwnedTerm {
                        source: None, value: DynamicValue::Integer(i128::from(seed)),
                        ..argument.clone()
                    };
                    let native_parent = synthesized_invoke(&provider, home, apply_rule,
                        vec![synthesized_term(&function), synthesized_term(&native_argument)], vec![], synthesized_context(source, home)).unwrap().unwrap();
                    let native_values = native_parent.value.view().filter(|event| matches!(event,
                        Ok(core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::Scalar(DynamicValue::Integer(value)))) if *value == i128::from(seed))).count();
                    let syntax_values = native_parent.syntax.view().filter(|event| matches!(event,
                        Ok(core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::Scalar(DynamicValue::Integer(_)))))).count();
                    assert_eq!(native_values, 1);
                    assert_eq!(syntax_values, 0);
                    let mut ordered: Vec<_> = (0..count).map(|index| if index % 2 == 0 { argument.clone() } else {
                        synthesized_variable(&provider, descriptors, source, domain, &format!("b{seed}"))
                    }).collect();
                    if reverse { ordered.reverse(); }
                    let mapply_rule = descriptors.label_index[&(home_name.clone(), format!("MApply{domain_name}"))].1;
                    let applied = synthesized_invoke(&provider, home, mapply_rule,
                        vec![synthesized_term(&function), ActionArg::CollectionId(0)],
                        vec![ordered.iter().map(synthesized_term).collect()], synthesized_context(source, home)).unwrap().unwrap();
                    assert_eq!(applied.production, None);
                    let core::RuntimeSourceKind::Action { arguments, .. } = &applied.source.as_ref().unwrap().node().kind else { panic!() };
                    let core::RuntimeSourcePayload::Term(collection) = &arguments[1].payload else { panic!() };
                    let core::RuntimeSourceKind::Collection { kind, items, syntax_order, value_order } = &collection.node().kind else { panic!() };
                    assert_eq!(*kind, core::CollectionKind::List);
                    assert_eq!(items.len(), ordered.len());
                    assert_eq!(*syntax_order, (0..count).collect::<Vec<_>>());
                    assert_eq!(syntax_order, value_order);
                    for (actual, expected) in items.iter().zip(&ordered) { assert!(std::ptr::eq(actual.node(), expected.source.as_ref().unwrap().node())); }
                }
                let lam_rule = descriptors.synthesis.per_category[usize::from(home)].iter()
                    .position(|row| row.synthetic_role == Some(SyntheticRole::Lam)).unwrap() as u16;
                let lambda = synthesized_invoke(&provider, home, lam_rule,
                    vec![ActionArg::BinderScope(crate::wpda_runtime::BinderHandle::single(name.clone(), 3)), synthesized_term(&function)],
                    vec![], synthesized_context(source, home)).unwrap().unwrap();
                assert_eq!(lambda.production, None);
                let core::RuntimeSourceKind::Action { arguments, fields, .. } = &lambda.source.as_ref().unwrap().node().kind else { panic!() };
                let core::RuntimeSourcePayload::Binder { names, variables, depth, .. } = &arguments[0].payload else { panic!() };
                assert_eq!(names, &[name.clone()]);
                assert_eq!(variables, &[core::native_variable::get_or_create_var(&name)]);
                assert_eq!(*depth, 3);
                assert_eq!(fields, &[core::RuntimeSourceField::Scope { binder: vec![0], body: vec![1], multiple: false, optional: false }]);
                let mut bound = 0;
                for event in lambda.syntax.view() {
                    if let core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::BoundVariable { variable, .. }) = event.unwrap() {
                        assert_eq!(variable.scope, moniker::ScopeOffset(0));
                        assert_eq!(variable.binder, moniker::BinderIndex(0));
                        bound += 1;
                    }
                }
                assert_eq!(bound, 1);
            }
        });
    }

    #[test]
    fn generated_owned_synthesized_first_refusal(seed in 0u32..1024, count in 0usize..6) {
        use crate::wpda_owned::backend_admission::PreparationBudget;
        use crate::wpda_rule_analysis::synthetic::SyntheticRole;
        let grammar = synthesized_provider_grammar();
        with_authored_action_source(&grammar, &[0, 1], "x", |source, descriptors| {
            let provider = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
            let function = synthesized_variable(&provider, descriptors, source, 0, &format!("v{seed}"));
            let wrong = synthesized_variable(&provider, descriptors, source, 1, &format!("v{seed}"));
            let home = descriptors.synthesis.categories[0].clone();
            let apply = descriptors.label_index[&(home.clone(), format!("Apply{home}"))].1;
            let mapply = descriptors.label_index[&(home.clone(), format!("MApply{home}"))].1;
            let lam = descriptors.synthesis.per_category[0].iter().position(|row| row.synthetic_role == Some(SyntheticRole::Lam)).unwrap() as u16;
            for args in [vec![synthesized_term(&wrong), synthesized_term(&function)], vec![synthesized_term(&function), synthesized_term(&wrong)]] {
                assert!(synthesized_invoke(&provider, 0, apply, args, vec![], synthesized_context(source, 0)).unwrap().is_none());
            }
            for names in [vec![], vec!["x".into(), "y".into()]] {
                assert!(synthesized_invoke(&provider, 0, lam,
                    vec![ActionArg::BinderScope(crate::wpda_runtime::BinderHandle::new(names, 0)), synthesized_term(&function)],
                    vec![], synthesized_context(source, 0)).unwrap().is_none());
            }
            assert!(synthesized_invoke(&provider, 0, lam,
                vec![ActionArg::BinderScope(crate::wpda_runtime::BinderHandle::single("x".into(), 0)), synthesized_term(&wrong)],
                vec![], synthesized_context(source, 0)).unwrap().is_none());
            let mut elements: Vec<_> = (0..count).map(|_| synthesized_term(&function)).collect();
            elements.push(synthesized_term(&wrong));
            assert!(synthesized_invoke(&provider, 0, mapply,
                vec![synthesized_term(&function), ActionArg::CollectionId(0)], vec![elements], synthesized_context(source, 0)).unwrap().is_none());
            drop(provider);
            let original = descriptors.synthesis.per_category[0][usize::from(lam)];
            descriptors.synthesis.per_category[0][usize::from(lam)].synthetic_role = Some(SyntheticRole::Apply);
            assert!(OwnedActionProvider::new(source, descriptors, |_| Ok(())).is_err());
            descriptors.synthesis.per_category[0][usize::from(lam)] = original;
            let other = descriptors.synthesis.per_category[1].iter().find(|row| row.synthetic_role == Some(SyntheticRole::Lam)).copied().unwrap();
            descriptors.synthesis.per_category[0][usize::from(lam)].rule = other.rule;
            assert!(OwnedActionProvider::new(source, descriptors, |_| Ok(())).is_err());
            descriptors.synthesis.per_category[0][usize::from(lam)] = original;
            let mut budget = PreparationBudget::new(core::ParserImageAdmissionLimits { max_runtime_symbols: 0, ..Default::default() });
            assert!(OwnedActionProvider::new(source, descriptors, |rows| budget.actions_and_routing(rows)
                .map_err(|error| provider::OwnedActionBuildError::Source(format!("{error:?}")))).is_err());
            assert!(OwnedActionProvider::new(source, descriptors, |_| Ok(())).is_ok());
        });
    }
}
