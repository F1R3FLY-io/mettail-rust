use super::*;
use crate::wpda_rule_analysis::action_occurrence::{ActionOccurrence, ActionSource};
use crate::wpda_rule_analysis::atomic::{
    try_classify_atomic_retaining, LegacyAtomicItem, LegacyAtomicKind,
};
use crate::wpda_rule_analysis::authored_descriptors::{
    derive_authored_descriptors, DescriptorOptions,
};
use crate::wpda_rule_analysis::authored_synthesis::{derive_authored_rules, AuthoredRuleOrigin};
use crate::wpda_rule_analysis::binder::rule::BinderRuleReader;
use crate::wpda_rule_analysis::binder::term_param::TermParamReader;
use crate::wpda_rule_analysis::{
    classify_rule, classify_rule_retaining, InfixParamShape, InfixRuleShape, InfixSyntaxShape,
    InfixTypeShape,
};
use mettail_grammar_core::*;
use proptest::prelude::*;
use std::cell::Cell;

fn rule_shape() -> InfixRuleShape {
    InfixRuleShape {
        label: "Constructor".into(),
        category: "Expr".into(),
        associativity: crate::binding_power::Associativity::Left,
        shares_level_with_previous: false,
        term_context: Some(Vec::new()),
        syntax_pattern: Some(Vec::new()),
    }
}

fn simple(name: &str) -> InfixParamShape {
    InfixParamShape::Simple {
        name: name.into(),
        ty: InfixTypeShape::Base("Expr".into()),
    }
}

fn push(store: &mut AuthoredRuleStore, node: AuthoredNode) -> u32 {
    store.try_push(node).unwrap()
}

fn name(store: &mut AuthoredRuleStore, text: &str) -> AuthoredNameId {
    let equality_class = u32::try_from(store.len()).unwrap();
    AuthoredNameId(push(
        store,
        AuthoredNode::Name(AuthoredName { spelling: text.into(), equality_class }),
    ))
}

fn fixture(
    choices: &[bool],
    depth: usize,
    capture: bool,
) -> (GrammarCoreV1, Vec<AuthoredParamId>, AuthoredTypeId) {
    let mut core = GrammarCoreV1::new("action-occurrences");
    core.categories.push(Category {
        id: CategoryId(0),
        name: "Expr".into(),
        carrier: Carrier::Dynamic,
        primary: true,
        admits_variables: false,
        scalar: None,
    });
    let mut store = AuthoredRuleStore::new();
    let category = name(&mut store, "Expr");
    let label = name(&mut store, "Constructor");
    let a = name(&mut store, "a");
    let b = name(&mut store, "b");
    let word = name(&mut store, "Word");
    let ty = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Base(category))));
    let params = [a, b].map(|name| {
        AuthoredParamId(push(&mut store, AuthoredNode::Param(AuthoredParam::Simple { name, ty })))
    });
    let mut roots = params.to_vec();
    let mut body = vec![AuthoredSyntax::Literal("tag".into())];
    body.extend(
        choices
            .iter()
            .map(|&choice| AuthoredSyntax::Param(if choice { b } else { a })),
    );
    if capture {
        body.push(AuthoredSyntax::TokenKind { name: word, bind: None });
    }
    let mut syntax = AuthoredSyntaxId(push(&mut store, AuthoredNode::Syntax(body)));
    for _ in 0..depth {
        let inner = AuthoredParamsId(push(&mut store, AuthoredNode::Params(roots)));
        roots = vec![AuthoredParamId(push(
            &mut store,
            AuthoredNode::Param(AuthoredParam::Optional { params: inner }),
        ))];
        let op = AuthoredOperationId(push(
            &mut store,
            AuthoredNode::Operation(AuthoredOperation::Opt { inner: syntax }),
        ));
        syntax = AuthoredSyntaxId(push(
            &mut store,
            AuthoredNode::Syntax(vec![
                AuthoredSyntax::Literal("open".into()),
                AuthoredSyntax::Op(op),
            ]),
        ));
    }
    let context = AuthoredParamsId(push(&mut store, AuthoredNode::Params(roots)));
    let rule = AuthoredRuleId(push(
        &mut store,
        AuthoredNode::Rule(AuthoredRule {
            label,
            category,
            source_body_present: SourceObservation::Known(false),
            explicit_fold: SourceObservation::Known(false),
            term_context: Some(context),
            syntax_pattern: Some(syntax),
            items: vec![],
        }),
    ));
    core.reductions.push(ReductionPlan {
        output_category: CategoryId(0),
        constructor: ConstructorId(0),
        input_arity: 0,
        fields: vec![],
        evaluation: None,
        evaluation_mode: None,
        tier: None,
    });
    core.productions.push(Production {
        authored: Some(rule),
        id: ProductionId(0),
        constructor: ConstructorId(0),
        label: "Constructor".into(),
        result: CategoryId(0),
        syntax: vec![],
        precedence: Precedence::default(),
        classification: ProductionClass::default(),
        reduction: 0,
        provenance: None,
    });
    core.authored = Some(
        store
            .with_declarations(AuthoredDeclarations {
                categories: vec![AuthoredCategoryDeclaration {
                    name: category,
                    data_observation: SourceObservation::Known(true),
                    native: None,
                    collection: None,
                    byte_observation: SourceObservation::Known(false),
                    literal_observation: SourceObservation::Known(None),
                    element_observation: SourceObservation::Known(None),
                }],
                tokens: vec![],
                global_tokens: vec![],
                modes: vec![],
            })
            .unwrap(),
    );
    core.authored_bindings = Some(AuthoredDeclarationBindings {
        categories: vec![CategoryId(0)],
        tokens: vec![],
        modes: vec![],
    });
    core.validate().unwrap();
    (core, params.to_vec(), ty)
}

type FixturePolicy = for<'event> fn(
    crate::wpda_rule_analysis::authored_synthesis::AuthoredSynthesisEvent<'event>,
) -> Result<(), Infallible>;

fn fixture_policy(
    _: crate::wpda_rule_analysis::authored_synthesis::AuthoredSynthesisEvent<'_>,
) -> Result<(), Infallible> {
    Ok(())
}

fn descriptors(core: &GrammarCoreV1, roster: &[usize]) -> OwnedWpdaDescriptors<FixturePolicy> {
    let synthesis = derive_authored_rules(core, roster, fixture_policy as FixturePolicy).unwrap();
    derive_authored_descriptors(
        core,
        roster,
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
    .unwrap()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn action_occurrences_preserve_repeated_reordered_binder_paths(
        choices in proptest::collection::vec(any::<bool>(), 2..9), depth in 0usize..4, capture in any::<bool>(),
    ) {
        let (core, params, ty) = fixture(&choices, depth, capture);
        let descriptors = descriptors(&core, &[0]);
        let original = core.productions[0].authored.unwrap();
        let shapes = derive_authored_action_shapes(&core, &descriptors).unwrap();
        let observed = try_observe_authored_actions(&core, &descriptors, |_, _| Ok::<_, Infallible>(()), |context, observation| {
            if let AuthoredRuleOrigin::User { production_index, roster_index } = context.selected_rule.origin {
                assert_eq!((production_index, roster_index), (0, 0));
                assert_eq!(context.original_rule, Some(original));
                for param in &params {
                    assert!(matches!(context.reader.param(*param), crate::wpda_rule_analysis::binder::term_param::TermParamObservation::Simple { ty: actual, .. } if actual == ty));
                }
                let AuthoredActionObservation::Binder(shape) = &observation else { panic!("selected binder observation") };
                assert_eq!(shape.parameter_actions.len(), choices.len());
                for (index, (source, &choice)) in shape.parameter_actions.iter().zip(&choices).enumerate() {
                    let mut path = vec![0; depth];
                    path.push(index);
                    assert_eq!(source.name, if choice { "b" } else { "a" });
                    assert_eq!(source.path, path);
                }
                if capture {
                    let mut args = shape.action_args.as_slice();
                    for _ in 0..depth {
                        let ActionArgKind::Optional(inner) = &args[0] else { panic!("retained Optional ancestry") };
                        args = inner;
                    }
                    assert!(matches!(&args[choices.len()], ActionArgKind::TokenText { param_name } if param_name == "__tok_Word"));
                }
            }
            Ok(observation.into_shape())
        }).unwrap();
        prop_assert_eq!(observed, shapes);
    }

    #[test]
    fn action_occurrences_preserve_infix_capture_cursor_and_candidate_failure(
        captures in proptest::collection::vec(any::<bool>(), 1..9),
    ) {
        let mut rule = rule_shape();
        let mut params = vec![simple("lhs")];
        let mut syntax = vec![InfixSyntaxShape::Param("lhs".into()), InfixSyntaxShape::Literal("op".into())];
        let mut expected = vec![ActionOccurrence::parameter(0, 0, 0)];
        for (input, capture) in captures.iter().enumerate() {
            syntax.push(InfixSyntaxShape::Literal("(".into()));
            let syntax_index = syntax.len();
            if *capture {
                syntax.push(InfixSyntaxShape::TokenKind { name: "Word".into(), bind: None });
                expected.push(ActionOccurrence::capture(input + 1, syntax_index));
            } else {
                let name = format!("p{}", params.len());
                expected.push(ActionOccurrence::parameter(input + 1, params.len(), syntax_index));
                params.push(simple(&name));
                syntax.push(InfixSyntaxShape::Param(name));
            }
            syntax.push(InfixSyntaxShape::Literal(")".into()));
        }
        rule.term_context = Some(params);
        rule.syntax_pattern = Some(syntax);
        let old = classify_rule(&rule).unwrap();
        let (observed, occurrences) = classify_rule_retaining(&rule, true).unwrap();
        prop_assert_eq!(format!("{old:?}"), format!("{observed:?}"));
        prop_assert_eq!(occurrences, expected);
        let (_, absent) = classify_rule_retaining(&rule, false).unwrap();
        prop_assert_eq!(absent.capacity(), 0);
        let mut missing = rule.clone();
        missing.term_context.as_mut().unwrap().remove(0);
        prop_assert!(classify_rule_retaining(&missing, true).is_none());
        prop_assert!(classify_rule(&missing).is_none());
        rule.syntax_pattern.as_mut().unwrap().push(InfixSyntaxShape::Other);
        prop_assert!(classify_rule_retaining(&rule, true).is_none());
        prop_assert!(classify_rule(&rule).is_none());
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

#[test]
fn action_occurrences_preserve_fixed_and_classic_infix_coordinates(width in 1usize..9) {
        let mut rule = rule_shape();
        let mut syntax = Vec::new();
        let mut params = Vec::new();
        for index in 0..width {
            if index != 0 {
                syntax.push(InfixSyntaxShape::Literal("op".into()));
            }
            let name = format!("p{index}");
            params.push(simple(&name));
            syntax.push(InfixSyntaxShape::Param(name));
        }
        if width == 1 {
            syntax.push(InfixSyntaxShape::Literal("!".into()));
        }
        rule.term_context = Some(params);
        rule.syntax_pattern = Some(syntax);
        let (shape, sources) = classify_rule_retaining(&rule, true).unwrap();
        assert_eq!(format!("{shape:?}"), format!("{:?}", classify_rule(&rule).unwrap()));
        assert_eq!(
            sources,
            (0..width)
                .map(|index| ActionOccurrence::parameter(index, index, 2 * index))
                .collect::<Vec<_>>()
        );
}

#[test]
fn action_occurrences_keep_atomic_and_collection_source_kinds(
    prefix in any::<bool>(), kind_index in 0usize..5, width in 1usize..6,
    parentheses in any::<bool>(),
) {
    let mut rule = rule_shape();
    rule.term_context = Some(vec![simple("p")]);
    rule.category = "Other".into();
    {
        let mut syntax = Vec::new();
        if prefix {
            syntax.push(InfixSyntaxShape::Literal("tag".into()));
        }
        syntax.push(InfixSyntaxShape::Param("p".into()));
        rule.syntax_pattern = Some(syntax);
        let (_, inputs) = try_classify_atomic_retaining::<(), Infallible>(
            &rule,
            &[],
            || Ok(None),
            |_| Ok(None),
            true,
        )
        .unwrap();
        assert_eq!(inputs, vec![ActionOccurrence::parameter(0, 0, usize::from(prefix))]);
    }
    rule.term_context = None;
    rule.syntax_pattern = None;
    let kind = [
        LegacyAtomicKind::Integer,
        LegacyAtomicKind::Boolean,
        LegacyAtomicKind::StringLiteral,
        LegacyAtomicKind::FloatLiteral,
        LegacyAtomicKind::Var,
    ][kind_index];
    {
        let (_, inputs) = try_classify_atomic_retaining::<(), Infallible>(
            &rule,
            &[LegacyAtomicItem::NonTerminal { kind, ident: "Other".into() }],
            || Ok(None),
            |_| Ok(None),
            true,
        )
        .unwrap();
        assert_eq!(inputs, vec![ActionOccurrence::legacy(0, 0)]);
    }
    rule.term_context = Some(vec![]);
    {
        rule.syntax_pattern = Some(vec![InfixSyntaxShape::Literal("keyword".into()); width]);
        let (_, inputs) = try_classify_atomic_retaining::<(), Infallible>(
            &rule,
            &[],
            || Ok(None),
            |_| Ok(None),
            true,
        )
        .unwrap();
        assert!(inputs.is_empty());
    }
    use crate::wpda_rule_analysis::collection::{
        classify_collection_retaining, CollectionParamShape, CollectionRuleShape,
    };
    {
        let mut syntax = vec![InfixSyntaxShape::Literal("list".into())];
        if parentheses {
            syntax.push(InfixSyntaxShape::Literal("(".into()));
        }
        let sep = syntax.len();
        syntax.push(InfixSyntaxShape::Sep {
            collection: "items".into(),
            separator: ",".into(),
        });
        syntax.push(InfixSyntaxShape::Literal(")".into()));
        let kind = mettail_ast::types::CollectionType::Vec;
        let source = CollectionRuleShape {
            label: "List".into(),
            term_context: Some(vec![CollectionParamShape::SimpleCollection {
                name: "items".into(),
                kind: &kind,
                element_base: Some("Expr".into()),
            }]),
            syntax_pattern: Some(syntax),
        };
        let (_, rows) = classify_collection_retaining(&source, || None, true).unwrap();
        assert_eq!(rows, vec![ActionOccurrence::parameter(0, 0, sep)]);
        assert!(matches!(rows[0].source, ActionSource::Parameter { declaration_index: 0, .. }));
    }
}

#[test]
fn action_occurrences_refuse_before_reads_and_stop_at_first_callback_failure(
    rows in 1usize..9, failure_seed in 0usize..16,
    choices in proptest::collection::vec(any::<bool>(), 2..9),
) {
    let (mut core, _, _) = fixture(&choices, 0, false);
    let descriptors = descriptors(&core, &vec![0; rows]);
    let failure_at = failure_seed % rows + 1;
    let calls = Cell::new(0);
    let result = try_observe_authored_actions(
        &core,
        &descriptors,
        |_, _| Ok::<_, &'static str>(()),
        |context, observation| {
            calls.set(calls.get() + 1);
            if calls.get() == failure_at {
                return Err("cancelled");
            }
            assert_eq!(
                context.selected_rule.origin,
                AuthoredRuleOrigin::User { production_index: 0, roster_index: calls.get() - 1 }
            );
            Ok(observation.into_shape())
        },
    );
    assert!(matches!(result, Err(AuthoredActionObservationError::Observation("cancelled"))));
    assert_eq!(calls.get(), failure_at);
    core.authored = None;
    let result = try_observe_authored_actions(
        &core,
        &descriptors,
        |_, _| Err("budget"),
        |_, _| -> Result<(), &str> { panic!("admission must precede all source access") },
    );
    assert!(matches!(result, Err(AuthoredActionObservationError::Admission("budget"))));
}

#[test]
fn action_occurrences_keep_original_and_normalized_rule_handles_separate(
    keyword in "[a-z]{1,12}", depth in 0usize..4, normalize in any::<bool>(),
    choices in proptest::collection::vec(any::<bool>(), 2..9),
) {
    let (mut core, _, _) = fixture(&choices, depth, false);
    let store = core.authored.as_mut().unwrap();
    let Some(AuthoredNode::Rule(source)) = store.get(core.productions[0].authored.unwrap().0) else { panic!("original source rule") };
    let mut source = source.clone();
    source.term_context = None;
    source.syntax_pattern = None;
    source.items = vec![AuthoredLegacyItem::Terminal(keyword.clone())];
    if normalize {
        source.items.push(AuthoredLegacyItem::NonTerminal {
            ident: source.category,
            kind: NonTerminalKind::Category,
        });
    }
    let original = AuthoredRuleId(store.try_push(AuthoredNode::Rule(source)).unwrap());
    core.productions[0].authored = Some(original);
    let mut descriptors = descriptors(&core, &[0]);
    let selected = descriptors.synthesis.source_order[0].rule;
    assert_eq!(selected != original, normalize);
    let result = try_observe_authored_actions(&core, &descriptors, |_, _| Ok::<_, Infallible>(()), |context, observation| {
        assert_eq!(context.original_rule, Some(original));
        assert_eq!(context.selected_rule.rule, selected);
        assert!(context.reader.term_context(original).is_none());
        assert_eq!(context.reader.term_context(selected).is_some(), normalize);
        if !normalize {
            assert!(matches!(&observation, AuthoredActionObservation::Atomic { shape: AtomicDescriptor::TerminalKeyword { terminal_text, .. }, inputs } if inputs.is_empty() && terminal_text == &keyword));
        }
        Ok(observation.into_shape())
    }).unwrap();
    let expected = if normalize {
        AuthoredActionShape::Inputs(vec![AuthoredActionInput::Term("Expr".into())])
    } else {
        AuthoredActionShape::Keyword
    };
    assert_eq!(result, vec![vec![expected]]);
    descriptors.synthesis.source_order[0].origin = AuthoredRuleOrigin::Synthetic;
    let result = try_observe_authored_actions(&core, &descriptors, |_, _| Ok::<_, Infallible>(()), |_, _| -> Result<(), Infallible> { panic!("changed origin must refuse before observer") });
    assert!(matches!(result, Err(AuthoredActionObservationError::Source(AuthoredPrefixError::SourceRosterMismatch(0)))));
}
}
