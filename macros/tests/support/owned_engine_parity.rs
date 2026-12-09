//! Whole-walker parity on a complete original object-category routing domain.
//! The grammar is captured by the real macro, not reconstructed by the adapter.

use mettail_grammar_core as core;
use mettail_prattail::runtime_backend::{
    compile_parser_image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI,
};
use mettail_prattail::wpda_owned::absorption::derive_absorption_rows;
use mettail_prattail::wpda_owned::actions::{OwnedActionProvider, OwnedTerm};
use mettail_prattail::wpda_owned::engine::{AbsorptionRows, OwnedWpdaEngine};
use mettail_prattail::wpda_owned::source::{OwnedTokenSource, SourceAdapterLimits};
use mettail_prattail::wpda_rule_analysis::authored_descriptors::{
    derive_authored_descriptors, DescriptorOptions,
};
use mettail_prattail::wpda_rule_analysis::authored_synthesis::derive_authored_rules;
use mettail_prattail::wpda_runtime::{WpdaResolveResult, WpdaTokenSource};
use mettail_prattail::wpda_walker::{RealizeRequestMode, WpdaWalker};
use mettail_runtime::Language;
use std::convert::Infallible;

#[path = "fixture_host.rs"]
mod fixture_host;
use fixture_host::FixtureHost;

#[path = "owned_mlam_source.rs"]
mod owned_mlam_source;

#[path = "owned_closed_semantic_keys.rs"]
mod owned_closed_semantic_keys;

#[path = "owned_guest_predicate_source.rs"]
mod owned_guest_predicate_source;

mod retained_source_fixture {
    mettail_macros::language! {
        name: OwnedRetainedSource,
        options { emit_tests: false, emit_simulator: false, emit_blockly: false },
        types { Expr },
        tokens { Word = "[a-z]+"; },
        terms {
            A . |- "A" : Expr;
            B . |- "B" : Expr;
            Marked . ^x.body:[Expr -> Expr]
                |- "marked" "(" first@Word "," x ":" body "," last@Word ")" : Expr;
            Many . ^[xs].body:[Expr* -> Expr]
                |- "many" "(" xs.*sep(",") ":" body ")" : Expr;
            Nested . *opt(*opt(^x.body:[Expr -> Expr]))
                |- "nested" *opt("{" mark@Word *opt("(" x ":" body ")") "}") : Expr;
            Siblings . ^x.left:[Expr -> Expr], item:Expr, ^[ys].right:[Expr* -> Expr]
                |- "siblings" "(" tag@Word "," ys.*sep(",") ":" right "," item "," x ":" left "," item ")" : Expr;
            Collected . values:Vec(Expr), ^x.body:[Expr -> Expr]
                |- "collected" "(" values.*sep(",") ";" x ":" body ")" : Expr;
        },
        equations {},
        rewrites {},
    }
}

fn retained_source_grammar() -> core::GrammarCoreV1 {
    let metadata = retained_source_fixture::OwnedRetainedSourceLanguage.metadata();
    postcard::from_bytes(
        metadata
            .generated_semantic_artifacts_v1()
            .unwrap()
            .grammar_core_postcard,
    )
    .unwrap()
}

fn with_retained_source_action<T>(
    label: &str,
    test: impl FnOnce(
        &core::GrammarCoreV1,
        &OwnedActionProvider<'_, '_, '_, '_, '_>,
        u16,
        u16,
        mettail_prattail::wpda_runtime::ActionContext,
    ) -> T,
) -> T {
    let grammar = retained_source_grammar();
    let occurrences: Vec<_> = grammar
        .wpda_original_occurrences
        .as_ref()
        .unwrap()
        .iter()
        .map(|id| id.0 as usize)
        .collect();
    let synthesis =
        derive_authored_rules(&grammar, &occurrences, |_| Ok::<_, Infallible>(())).unwrap();
    let descriptors = derive_authored_descriptors(
        &grammar,
        &occurrences,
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
    let image = compile_parser_image(&grammar).unwrap();
    let host = FixtureHost(grammar.fingerprint().unwrap());
    let parser = core::RuntimeParser::new(
        &grammar,
        &image,
        RUNTIME_COMPILER_ABI,
        RUNTIME_UNICODE_ABI,
        &host,
    )
    .unwrap();
    let session = parser.lexical_session("a").unwrap();
    let source = OwnedTokenSource::from_admitted_session(
        &session,
        SourceAdapterLimits {
            nodes: 1024,
            edges: 4096,
            text_bytes: 65536,
        },
    )
    .unwrap();
    let actions = OwnedActionProvider::new(&source, &descriptors, |_| Ok(())).unwrap();
    let &(category, rule) = descriptors
        .label_index
        .get(&("Expr".into(), label.into()))
        .unwrap();
    let end = source.next_pos(0, 0).unwrap();
    test(
        &grammar,
        &actions,
        category,
        rule,
        mettail_prattail::wpda_runtime::ActionContext {
            source_positions: Some((0, end as u32)),
            result_category: Some(category),
        },
    )
}

fn retained_body(
    grammar: &core::GrammarCoreV1,
    category: u16,
) -> mettail_prattail::wpda_runtime::ActionArg {
    retained_body_named(grammar, category, "A")
}

fn retained_body_named(
    grammar: &core::GrammarCoreV1,
    category: u16,
    label: &str,
) -> mettail_prattail::wpda_runtime::ActionArg {
    let production = grammar
        .productions
        .iter()
        .find(|production| production.label == label)
        .unwrap();
    let value = core::DynamicValue::Term(Box::new(core::DynamicTerm {
        category: production.result,
        constructor: production.constructor,
        fields: vec![],
        span: core::SourceSpan { start: 0, end: 1 },
    }));
    mettail_prattail::wpda_runtime::ActionArg::Term {
        value: std::sync::Arc::new(OwnedTerm {
            source: None,
            category,
            production: Some(production.id),
            syntax: value.clone(),
            value,
            span: core::SourceSpan { start: 0, end: 1 },
        }),
        type_name: std::any::type_name::<OwnedTerm>(),
    }
}

fn retained_capture(text: &str) -> mettail_prattail::wpda_runtime::ActionArg {
    mettail_prattail::wpda_runtime::ActionArg::Token {
        kind: mettail_prattail::automata::TokenKind::Ident,
        text: text.into(),
        pos: 0,
        occurrence: Some(0),
    }
}

fn retained_expected_value(
    grammar: &core::GrammarCoreV1,
    label: &str,
    fields: Vec<core::DynamicValue>,
) -> core::DynamicValue {
    let production = grammar
        .productions
        .iter()
        .find(|production| production.label == label)
        .unwrap();
    let plan = &grammar.reductions[production.reduction as usize];
    core::DynamicValue::Term(Box::new(core::DynamicTerm {
        category: plan.output_category,
        constructor: plan.constructor,
        fields,
        span: core::SourceSpan { start: 0, end: 1 },
    }))
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(64))]

    #[test]
    fn generated_owned_source_paths_and_payloads(
        first in "[a-z]{1,8}", last in "[a-z]{1,8}", name in "[a-z]{1,8}", depth in 0u16..32,
    ) {
        use mettail_prattail::wpda_owned::engine::OwnedEngineActions;
        use mettail_prattail::wpda_runtime::{ActionArg, BinderHandle, SemanticBuilder};
        with_retained_source_action("Marked", |grammar, actions, category, rule, context| {
            let body = retained_body(grammar, category);
            let mut builder = SemanticBuilder::new();
            actions.execute_action_with_context(category, rule, &mut builder, vec![
                retained_capture(&first),
                ActionArg::BinderScope(BinderHandle::new(vec![name.clone()], depth)),
                body,
                retained_capture(&last),
            ], context).unwrap();
            let term = builder.take_result::<OwnedTerm>().unwrap();
            let source = term.source.as_ref().unwrap();
            assert_eq!(source.node().origin.grammar_fingerprint, grammar.fingerprint().unwrap());
            assert_eq!(source.node().origin.engine_rule, Some(rule));
            assert_eq!(source.node().origin.production, term.production);
            let core::RuntimeSourceKind::Action { arguments, fields, .. } = &source.node().kind else { panic!() };
            assert_eq!(arguments.iter().map(|arg| arg.path.clone()).collect::<Vec<_>>(),
                vec![vec![0], vec![1], vec![2], vec![3]]);
            assert!(fields.iter().any(|field| matches!(field,
                core::RuntimeSourceField::Scope { binder, body, multiple: false, optional: false }
                if binder == &[1] && body == &[2])));
            let Some(Some(core::RuntimeSourcePayload::Binder { names, variables, depth: actual_depth, .. })) =
                source.argument(&[1]) else { panic!() };
            assert_eq!(names, &[name.clone()]);
            assert_eq!(*actual_depth, depth);
            assert_eq!(variables, &[core::native_variable::get_or_create_var(&name)]);
            for (path, text) in [([0], &first), ([3], &last)] {
                let Some(Some(core::RuntimeSourcePayload::Text { text: actual, .. })) = source.argument(&path) else { panic!() };
                assert_eq!(actual, text);
            }
            assert_eq!(term.syntax, retained_expected_value(grammar, "Marked", vec![
                core::DynamicValue::Text(first.clone()),
                core::DynamicValue::NativeVariable {
                    category: grammar.productions[0].result,
                    variable: core::native_variable::get_or_create_var(&name),
                },
                retained_expected_value(grammar, "A", vec![]),
                core::DynamicValue::Text(last.clone()),
            ]));
            let Some(Some(core::RuntimeSourcePayload::Term(body))) = source.argument(&[2]) else { panic!() };
            assert_eq!(body.node().origin.production, Some(grammar.productions[0].id));
            assert_eq!(term.value, term.syntax);
        });
    }

    #[test]
    fn generated_owned_source_constructor_projection(names in proptest::collection::vec("[a-z]{1,4}", 0..6)) {
        use mettail_prattail::wpda_owned::engine::OwnedEngineActions;
        use mettail_prattail::wpda_runtime::{ActionArg, BinderHandle, SemanticBuilder};
        with_retained_source_action("Many", |grammar, actions, category, rule, context| {
            let mut builder = SemanticBuilder::new();
            actions.execute_action_with_context(category, rule, &mut builder, vec![
                ActionArg::BinderScope(BinderHandle::new(names.clone(), 3)),
                retained_body(grammar, category),
            ], context).unwrap();
            let term = builder.take_result::<OwnedTerm>().unwrap();
            let source = term.source.as_ref().unwrap();
            let Some(Some(core::RuntimeSourcePayload::Binder { names: actual, variables, .. })) = source.argument(&[0]) else { panic!() };
            assert_eq!(actual, &names);
            let expected: Vec<_> = names.iter().map(core::native_variable::get_or_create_var).collect();
            assert_eq!(variables, &expected);
            assert_eq!(term.syntax, retained_expected_value(grammar, "Many", vec![
                core::DynamicValue::Collection {
                    kind: core::CollectionKind::List,
                    entries: names.iter().cloned().map(core::DynamicValue::Text).collect(),
                },
                retained_expected_value(grammar, "A", vec![]),
            ]));
            let core::RuntimeSourceKind::Action { fields, .. } = &source.node().kind else { panic!() };
            assert_eq!(fields, &[core::RuntimeSourceField::Scope {
                binder: vec![0], body: vec![1], multiple: true, optional: false,
            }]);
        });
    }

    #[test]
    fn generated_owned_source_scope_pairing(mark in "[a-z]{1,8}", name in "[a-z]{1,8}", presence in 0usize..3) {
        use mettail_prattail::wpda_owned::engine::OwnedEngineActions;
        use mettail_prattail::wpda_runtime::{ActionArg, BinderHandle, SemanticBuilder};
        with_retained_source_action("Nested", |grammar, actions, category, rule, context| {
            let inner = (presence == 2).then(|| vec![
                ActionArg::BinderScope(BinderHandle::single(name.clone(), 1)),
                retained_body(grammar, category),
            ]);
            let outer = (presence > 0).then(|| vec![retained_capture(&mark), ActionArg::Optional(inner)]);
            let mut builder = SemanticBuilder::new();
            actions.execute_action_with_context(category, rule, &mut builder,
                vec![ActionArg::Optional(outer)], context).unwrap();
            let term = builder.take_result::<OwnedTerm>().unwrap();
            let source = term.source.as_ref().unwrap();
            assert!(matches!(source.argument(&[0]), Some(Some(core::RuntimeSourcePayload::Optional { present })) if *present == (presence > 0)));
            let capture = core::DynamicValue::Sequence(
                (presence > 0).then(|| core::DynamicValue::Text(mark.clone())).into_iter().collect(),
            );
            let wrap = |value| if presence == 0 {
                core::DynamicValue::Sequence(vec![])
            } else {
                core::DynamicValue::Sequence(vec![core::DynamicValue::Sequence(
                    (presence == 2).then_some(value).into_iter().collect(),
                )])
            };
            assert_eq!(term.syntax, retained_expected_value(grammar, "Nested", vec![
                capture,
                wrap(core::DynamicValue::NativeVariable {
                    category: grammar.productions[0].result,
                    variable: core::native_variable::get_or_create_var(&name),
                }),
                wrap(retained_expected_value(grammar, "A", vec![])),
            ]));
            if presence < 2 {
                assert!(matches!(source.argument(&[0, 1, 0]), Some(None)));
                assert!(matches!(source.argument(&[0, 1, 1]), Some(None)));
            } else {
                let Some(Some(core::RuntimeSourcePayload::Binder { variables, .. })) = source.argument(&[0, 1, 0]) else { panic!() };
                assert_eq!(variables, &[core::native_variable::get_or_create_var(&name)]);
                assert!(matches!(source.argument(&[0, 1, 1]), Some(Some(core::RuntimeSourcePayload::Term(_)))));
            }
        });
    }

    #[test]
    fn generated_owned_source_first_refusal(names in proptest::collection::vec("[a-z]{1,4}", 0..5), bad_category in 1u16..100) {
        use mettail_prattail::wpda_owned::engine::OwnedEngineActions;
        use mettail_prattail::wpda_runtime::{ActionArg, BinderHandle, SemanticBuilder};
        with_retained_source_action("Marked", |grammar, actions, category, rule, context| {
            for wrong_body in [false, true] {
                let mut builder = SemanticBuilder::new();
                let binder_names = if wrong_body { vec!["valid".into()] } else { names.clone() };
                let valid = !wrong_body && binder_names.len() == 1;
                actions.execute_action_with_context(category, rule, &mut builder, vec![
                    retained_capture("first"),
                    ActionArg::BinderScope(BinderHandle::new(binder_names, 0)),
                    retained_body(grammar, if wrong_body { bad_category } else { category }),
                    retained_capture("last"),
                ], context).unwrap();
                assert_eq!(builder.take_result::<OwnedTerm>().is_some(), valid);
            }
        });
        with_retained_source_action("Nested", |grammar, actions, category, rule, context| {
            for malformed in 0..4 {
                let binder = ActionArg::BinderScope(BinderHandle::single("binder".into(), 1));
                let body = retained_body(grammar, category);
                let inner = match malformed {
                    0 => vec![binder],
                    1 => vec![body],
                    2 => vec![ActionArg::Optional(None), body],
                    _ => vec![binder, ActionArg::Optional(None)],
                };
                let mut builder = SemanticBuilder::new();
                actions.execute_action_with_context(category, rule, &mut builder, vec![
                    ActionArg::Optional(Some(vec![
                        retained_capture("mark"), ActionArg::Optional(Some(inner)),
                    ])),
                ], context).unwrap();
                assert!(builder.take_result::<OwnedTerm>().is_none());
            }
        });
    }

    #[test]
    fn generated_owned_source_reordered_sibling_fields(
        name in "[a-z]{1,5}",
        names in proptest::collection::vec("[a-z]{1,5}", 0..6),
        capture in "[a-z]{1,8}",
        reverse in proptest::bool::ANY,
    ) {
        use mettail_prattail::wpda_owned::engine::OwnedEngineActions;
        use mettail_prattail::wpda_runtime::{ActionArg, BinderHandle, SemanticBuilder};
        with_retained_source_action("Siblings", |grammar, actions, category, rule, context| {
            let (left, right) = if reverse { ("B", "A") } else { ("A", "B") };
            let mut builder = SemanticBuilder::new();
            actions.execute_action_with_context(category, rule, &mut builder, vec![
                retained_capture(&capture),
                ActionArg::BinderScope(BinderHandle::new(names.clone(), 2)),
                retained_body_named(grammar, category, right),
                retained_body_named(grammar, category, left),
                ActionArg::BinderScope(BinderHandle::single(name.clone(), 3)),
                retained_body_named(grammar, category, left),
                retained_body_named(grammar, category, right),
            ], context).unwrap();
            let term = builder.take_result::<OwnedTerm>().unwrap();
            let source = term.source.as_ref().unwrap();
            let core::RuntimeSourceKind::Action { arguments, fields, .. } = &source.node().kind else { panic!() };
            assert_eq!(arguments.iter().map(|arg| arg.path.clone()).collect::<Vec<_>>(),
                (0..7).map(|index| vec![index]).collect::<Vec<_>>());
            let scopes: Vec<_> = fields.iter().filter(|field|
                matches!(field, core::RuntimeSourceField::Scope { .. })).collect();
            assert_eq!(scopes.len(), 2);
            assert!(scopes.contains(&&core::RuntimeSourceField::Scope {
                binder: vec![1], body: vec![2], multiple: true, optional: false,
            }));
            assert!(scopes.contains(&&core::RuntimeSourceField::Scope {
                binder: vec![4], body: vec![5], multiple: false, optional: false,
            }));
            for path in [vec![3], vec![6]] {
                assert!(fields.contains(&core::RuntimeSourceField::Value { path }));
            }
            assert_eq!(term.syntax, retained_expected_value(grammar, "Siblings", vec![
                core::DynamicValue::Text(capture.clone()),
                core::DynamicValue::Collection {
                    kind: core::CollectionKind::List,
                    entries: names.iter().cloned().map(core::DynamicValue::Text).collect(),
                },
                retained_expected_value(grammar, right, vec![]),
                retained_expected_value(grammar, left, vec![]),
                core::DynamicValue::NativeVariable {
                    category: grammar.productions[0].result,
                    variable: core::native_variable::get_or_create_var(&name),
                },
                retained_expected_value(grammar, left, vec![]),
                retained_expected_value(grammar, right, vec![]),
            ]));
            for (slot, label) in [(2, right), (3, left), (5, left), (6, right)] {
                let expected = grammar.productions.iter().find(|production| production.label == label).unwrap();
                let Some(Some(core::RuntimeSourcePayload::Term(child))) = source.argument(&[slot]) else { panic!() };
                assert_eq!(child.node().origin.production, Some(expected.id));
            }
            let Some(Some(core::RuntimeSourcePayload::Binder { names: actual_names, variables, .. })) =
                source.argument(&[1]) else { panic!() };
            assert_eq!(actual_names, &names);
            assert_eq!(variables, &names.iter().map(core::native_variable::get_or_create_var).collect::<Vec<_>>());
            let Some(Some(core::RuntimeSourcePayload::Binder { variables, .. })) = source.argument(&[4]) else { panic!() };
            assert_eq!(variables, &[core::native_variable::get_or_create_var(&name)]);
            assert_eq!(term.syntax, term.value);
        });
    }

}

#[test]
fn owned_parser_returns_nested_binder_capture_source() {
    use mettail_prattail::wpda_owned::backend::SharedWpdaRuntimeFactory;
    let grammar = retained_source_grammar();
    let owner = grammar.fingerprint().unwrap();
    let image = compile_parser_image(&grammar).unwrap();
    let host = FixtureHost(owner);
    let table = core::InstalledLanguageTable::with_runtime_factory(std::sync::Arc::new(
        SharedWpdaRuntimeFactory,
    ));
    let grant = table
        .install_runtime_with_host(
            grammar,
            image,
            core::LanguageRights::from_rights([
                core::LanguageRight::Parse,
                core::LanguageRight::Reduce,
            ]),
            RUNTIME_COMPILER_ABI,
            RUNTIME_UNICODE_ABI,
            "owned-source-test/1",
            [0; 32],
            &host,
        )
        .unwrap();
    let parses = table
        .parse(
            &grant.handle,
            "marked(first,x:marked(inner,y:x,last),outer)",
            None,
            &host,
            core::RuntimePolicy::default(),
        )
        .unwrap();
    assert!(!parses.is_empty());
    for parse in parses {
        let source = parse.source.as_ref().unwrap();
        assert_eq!(source.node().origin.grammar_fingerprint, owner);
        let Some(Some(core::RuntimeSourcePayload::Text { text, .. })) = source.argument(&[0])
        else {
            panic!()
        };
        assert_eq!(text, "first");
        let Some(Some(core::RuntimeSourcePayload::Binder { variables, .. })) =
            source.argument(&[1])
        else {
            panic!()
        };
        let outer_variable = variables[0].clone();
        let Some(Some(core::RuntimeSourcePayload::Term(inner))) = source.argument(&[2]) else {
            panic!()
        };
        let Some(Some(core::RuntimeSourcePayload::Text { text, .. })) = inner.argument(&[0]) else {
            panic!()
        };
        assert_eq!(text, "inner");
        let Some(Some(core::RuntimeSourcePayload::Term(body))) = inner.argument(&[2]) else {
            panic!()
        };
        let core::RuntimeSourceKind::Leaf { syntax, .. } = &body.node().kind else {
            panic!()
        };
        assert!(
            matches!(syntax, core::DynamicValue::NativeVariable { variable, .. } if *variable == outer_variable)
        );
        assert_eq!(parse.value, parse.syntax);
    }
}

mod fixture {
    mettail_macros::language! {
        name: OwnedEngineParity,
        options { emit_tests: false, emit_simulator: false, emit_blockly: false },
        types { Expr },
        terms {
            A . |- "A" : Expr;
            B . |- "B" : Expr;
            Wrap . a:Expr |- "w" "(" a ")" : Expr;
            Pair . a:Expr, b:Expr |- "pair" "(" a "," b ")" : Expr;
            Add . a:Expr, b:Expr |- a "+" b : Expr;
            Star . a:Expr |- a "*" : Expr;
            Choose . c:Expr, t:Expr, e:Expr |- c "?" t ":" e : Expr;
            Group . a:Expr |- "(" a ")" : Expr;
        },
        equations {},
        rewrites {},
    }
}

mod native_scalar_fixture {
    mettail_macros::language! {
        name: GeneratedNativeScalar,
        options { emit_tests: false, emit_simulator: false, emit_blockly: false },
        types { Pattern ![String] as Scalar },
        literals {
            Scalar {
                pattern: r"[A-Za-z0-9\u{80}-\u{10FFFF}]";
                eval: ![ { Ok::<String, ()>(text.to_owned()) } ]
            }
        },
        terms {
            PLiteral . scalar:Scalar |- scalar : Pattern;
            PAlt . p:Pattern, q:Pattern |- p "|" q : Pattern;
            PConcat . p:Pattern, q:Pattern |- p q : Pattern;
            PStar . p:Pattern |- p "*" : Pattern;
        },
        equations {},
        rewrites {},
    }
}

/// Original generated consumer witness for Regex's variable-admitting native
/// Scalar and its transparent Pattern projection. The two variable derivations
/// have the same exact semantic key, while the scalar literal remains distinct.
/// The original generated lexer strips StringLit quotes even for this custom
/// unquoted pattern; use the existing lexical-session token-source boundary,
/// not a rewritten lexer or an assertion of generated-lexer compatibility.
#[test]
fn generated_native_scalar_preserves_original_semantic_equivalence() {
    use mettail_prattail::automata::lex_weight::BP_TIER_CROSSCAT_PROJECTION;
    use mettail_prattail::automata::semiring::Semiring;
    use mettail_prattail::wpda_owned::engine::OwnedEngineActions;
    use mettail_prattail::wpda_runtime::{lex_one, lex_w};
    use mettail_prattail::wpda_walker::WpdaEngine;
    use native_scalar_fixture::{Pattern, Scalar};
    use std::sync::Arc;

    let variable = |text: &str| {
        Pattern::PVar(mettail_runtime::OrdVar(mettail_runtime::Var::Free(
            core::native_variable::get_or_create_var(text),
        )))
    };
    let literal = |text: &str| Pattern::PLiteral(Arc::new(Scalar::StringLit(text.into())));
    let alt = |left, right| Pattern::PAlt(Arc::new(left), Arc::new(right));
    let concat = |left, right| Pattern::PConcat(Arc::new(left), Arc::new(right));
    let expected_family = |input: &str| {
        let rows = match input {
            "a|aa" | "a|ab" => {
                let whole = &input[2..4];
                let last = &input[3..4];
                vec![
                    (alt(variable("a"), variable(whole)), 0),
                    (alt(literal("a"), variable(whole)), 1),
                    (alt(variable("a"), concat(literal("a"), variable(last))), 1),
                    (alt(variable("a"), concat(literal("a"), literal(last))), 2),
                    (alt(literal("a"), concat(literal("a"), variable(last))), 2),
                    (alt(literal("a"), concat(literal("a"), literal(last))), 3),
                    (concat(alt(variable("a"), literal("a")), variable(last)), 1),
                    (concat(alt(variable("a"), literal("a")), literal(last)), 2),
                    (concat(alt(literal("a"), literal("a")), variable(last)), 2),
                    (concat(alt(literal("a"), literal("a")), literal(last)), 3),
                ]
            },
            "aa|a" => vec![
                (alt(variable("aa"), variable("a")), 0),
                (alt(variable("aa"), literal("a")), 1),
                (concat(literal("a"), alt(variable("a"), variable("a"))), 1),
                (concat(literal("a"), alt(variable("a"), literal("a"))), 2),
                (concat(literal("a"), alt(literal("a"), variable("a"))), 2),
                (concat(literal("a"), alt(literal("a"), literal("a"))), 3),
            ],
            _ => return None,
        };
        let projection = lex_w(BP_TIER_CROSSCAT_PROJECTION, 0, 0);
        let mut cache = mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(0);
        let mut family: Vec<_> = rows
            .into_iter()
            .map(|(term, count)| {
                let term: Arc<dyn std::any::Any + Send + Sync> = Arc::new(term);
                let key = native_scalar_fixture::GeneratedNativeScalarWpdaEngine
                    .semantic_content_key(&term, &mut cache)
                    .expect("source-derived term key")
                    .expect("Pattern category key");
                let weight = (0..count)
                    .fold(lex_one().with_open_len(2), |weight, _| weight.times(&projection));
                (key.as_bytes().to_vec(), weight)
            })
            .collect();
        family.sort();
        assert_eq!(family.len(), if input == "aa|a" { 6 } else { 10 });
        assert!(family.windows(2).all(|pair| pair[0].0 != pair[1].0));
        Some(family)
    };

    for cache_capacity in [0, 1, 64] {
        let variable = mettail_runtime::OrdVar(mettail_runtime::Var::Free(
            core::native_variable::get_or_create_var("a"),
        ));
        let engine = native_scalar_fixture::GeneratedNativeScalarWpdaEngine;
        let mut cache =
            mettail_runtime::exact_semantic_key::ContentKeyCache::with_limits(cache_capacity, 4096);
        let candidates: [std::sync::Arc<dyn std::any::Any + Send + Sync>; 4] = [
            std::sync::Arc::new(Pattern::PVar(variable.clone())),
            std::sync::Arc::new(Pattern::PLiteral(std::sync::Arc::new(Scalar::SVar(
                variable.clone(),
            )))),
            std::sync::Arc::new(Pattern::PLiteral(std::sync::Arc::new(Scalar::StringLit(
                "a".into(),
            )))),
            std::sync::Arc::new(Scalar::SVar(variable.clone())),
        ];
        let keys: Vec<_> = candidates
            .iter()
            .map(|term| {
                engine
                    .semantic_content_key(term, &mut cache)
                    .expect("bounded original key construction")
                    .expect("original generated category key")
            })
            .collect();
        assert_eq!(keys[0], keys[1], "transparent variable projection is observationally equal");
        assert_ne!(keys[0], keys[2], "a literal is not a variable with the same spelling");
        assert_ne!(keys[0], keys[3], "root-category tags separate equal descendant streams");
        for (term, key) in candidates.iter().zip(&keys) {
            assert_eq!(
                key.as_bytes(),
                engine
                    .semantic_fingerprint(term)
                    .expect("original framed byte stream"),
                "cached persistent keys reproduce the complete original write stream"
            );
        }
        assert_eq!(
            engine.semantic_fingerprint(&candidates[0]),
            engine.semantic_fingerprint(&candidates[1]),
            "persistent keys agree with the original byte-stream observation"
        );
        assert_ne!(
            engine.semantic_fingerprint(&candidates[0]),
            engine.semantic_fingerprint(&candidates[2])
        );

        let metadata = native_scalar_fixture::GeneratedNativeScalarLanguage.metadata();
        let artifacts = metadata
            .generated_semantic_artifacts_v1()
            .expect("captured native fixture");
        let grammar: core::GrammarCoreV1 = postcard::from_bytes(artifacts.grammar_core_postcard)
            .expect("exact captured native grammar");
        assert!(
            grammar
                .categories
                .iter()
                .find(|category| category.name == "Scalar")
                .expect("captured String-native Scalar declaration")
                .admits_variables
        );
        assert_eq!(grammar.categories[0].name, "Pattern");
        assert_eq!(grammar.categories[0].id, core::CategoryId(0));
        assert_eq!(
            grammar
                .productions
                .iter()
                .filter(|row| row.result == core::CategoryId(0))
                .position(|row| row.label == "PLiteral"),
            Some(0),
            "source-derived projection weight coordinates"
        );
        let image = compile_parser_image(&grammar).expect("existing runtime lexical image");
        let observations = grammar
            .wpda_token_observations
            .as_ref()
            .expect("captured original token observations");
        let scalar_token = grammar
            .tokens
            .iter()
            .find(|token| {
                matches!(
                    observations.get(token.id.0 as usize),
                    Some(Some(core::WpdaTokenObservation::StringLit))
                )
            })
            .expect("original String literal token family");
        assert_eq!(
            scalar_token.category, None,
            "original builtin tokens carry no Core category tag; source rules supply admission"
        );
        let host = FixtureHost(grammar.fingerprint().expect("native fixture fingerprint"));
        let parser = core::RuntimeParser::new(
            &grammar,
            &image,
            RUNTIME_COMPILER_ABI,
            RUNTIME_UNICODE_ABI,
            &host,
        )
        .expect("existing host admission; native actions remain generated Rust");
        let receipt = grammar
            .wpda_original_occurrences
            .as_ref()
            .expect("real macro producer retains its original occurrence receipt");
        assert_eq!(
            receipt,
            &[
                core::ProductionId(0),
                core::ProductionId(1),
                core::ProductionId(2),
                core::ProductionId(3)
            ]
        );
        let occurrences: Vec<_> = receipt.iter().map(|id| id.0 as usize).collect();
        let synthesis = derive_authored_rules(&grammar, &occurrences, |_| Ok::<_, Infallible>(()))
            .expect("original native fixture synthesis");
        let descriptors = derive_authored_descriptors(
            &grammar,
            &occurrences,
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
        .expect("complete captured native descriptor domain");
        let absorption = derive_absorption_rows(&grammar, &descriptors)
            .expect("original native absorption observations");
        let collect = |input: &str| {
            let session = parser
                .lexical_session(input)
                .expect("existing original lexical session");
            let source = OwnedTokenSource::from_admitted_session(
                &session,
                SourceAdapterLimits {
                    nodes: 1024,
                    edges: 4096,
                    text_bytes: 65536,
                },
            )
            .expect("original token-kind observations");
            let mut walker = WpdaWalker::new_for_category(
                native_scalar_fixture::GeneratedNativeScalarWpdaEngine,
                0,
                0,
            )
            .with_semantic_key_cache_entries(cache_capacity);
            walker
                .run_to_end_of_input(10_000, &source)
                .expect("original generated engine walk");
            let resolved = walker.resolve_at_end_of_input(&source);
            let WpdaResolveResult::Accepted { roots, .. } = resolved else {
                panic!("generated engine must accept {input:?}: {resolved:?}");
            };
            assert!(!roots.is_empty());
            let mut terms = Vec::new();
            let mut weights = Vec::new();
            let mut generated_family = Vec::new();
            let mut key_cache =
                mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(
                    cache_capacity,
                );
            for root in roots {
                let readings = walker
                    .realize_root_to_terms_with_weights(
                        root,
                        Some(256),
                        RealizeRequestMode::BoundedEnumeration,
                    )
                    .expect("original generated semantic actions");
                assert!(readings.len() < 256, "root {root:?} exhausted for {input:?}");
                for (term, weight) in readings {
                    let key = native_scalar_fixture::GeneratedNativeScalarWpdaEngine
                        .semantic_content_key(&term, &mut key_cache)
                        .expect("bounded original native key")
                        .expect("generated native category has an exact key");
                    generated_family.push((key.as_bytes().to_vec(), weight));
                    terms.push(
                        term.downcast_ref::<Pattern>()
                            .expect("generated Pattern carrier")
                            .clone(),
                    );
                    weights.push(weight);
                }
            }
            assert!(
                !terms.is_empty(),
                "acceptance realizes original generated terms for {input:?}"
            );
            let actions = OwnedActionProvider::new(&source, &descriptors, |_| Ok(()))
                .expect("complete owned native actions");
            let owned_engine = OwnedWpdaEngine::new(
                &descriptors,
                &actions,
                0,
                &[],
                &absorption,
                |_| Ok(()),
                |_| Ok(()),
            )
            .expect("original native routing for owned carrier");
            let mut owned_walker = WpdaWalker::new_for_category(owned_engine, 0, 0)
                .with_semantic_key_cache_entries(cache_capacity);
            owned_walker
                .run_to_end_of_input(10_000, &source)
                .expect("owned consumer of the same native source");
            let resolved = owned_walker.resolve_at_end_of_input(&source);
            let WpdaResolveResult::Accepted { roots, .. } = resolved else {
                panic!("owned engine must accept native input {input:?}: {resolved:?}");
            };
            assert!(!roots.is_empty());
            let mut owned_family = Vec::new();
            let mut owned_cache =
                mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(
                    cache_capacity,
                );
            for root in roots {
                let readings = owned_walker
                    .realize_root_to_terms_with_weights(
                        root,
                        Some(256),
                        RealizeRequestMode::BoundedEnumeration,
                    )
                    .expect("owned native semantic actions");
                assert!(readings.len() < 256, "owned root {root:?} exhausted for {input:?}");
                for (value, weight) in readings {
                    let term = value
                        .downcast_ref::<OwnedTerm>()
                        .expect("owned native carrier");
                    assert_eq!(term.syntax, term.value, "native identity carrier for {input:?}");
                    let key = actions
                        .semantic_content_key(&value, &mut owned_cache)
                        .expect("bounded owned native key")
                        .expect("captured native profile has an exact key");
                    owned_family.push((key.as_bytes().to_vec(), weight));
                }
            }
            // Compare complete finite observations, including native variables and
            // transparent projections. Reuse the original exact-key worker rather
            // than inventing a second serializer or filtering a ground sublanguage.
            generated_family.sort();
            generated_family.dedup();
            owned_family.sort();
            owned_family.dedup();
            assert_eq!(
                owned_family, generated_family,
                "complete native weighted family for {input:?}"
            );
            if let Some(expected) = expected_family(input) {
                assert_eq!(
                    generated_family, expected,
                    "source-derived complete generated family for {input:?}"
                );
                assert_eq!(
                    owned_family, expected,
                    "source-derived complete owned family for {input:?}"
                );
            }
            (terms, weights)
        };
        // This macro fixture has no explicit precedence for category-leading
        // concatenation: its original binder RHS starts at floor zero. Preserve
        // that baseline independently of the actual DDL's explicit precedence
        // acceptance test, which requires Alt(Concat(a, Star(b)), c).
        let (terms, weights) = collect("ab*|c");
        assert_eq!(terms.len(), weights.len());
        let literal = |term: &Pattern, text: &str| {
            matches!(term,
        Pattern::PLiteral(scalar) if matches!(scalar.as_ref(), Scalar::StringLit(value) if value == text))
        };
        assert!(
            terms.iter().any(|term| matches!(term,
        Pattern::PConcat(first, rest) if literal(first, "a") && matches!(rest.as_ref(),
            Pattern::PAlt(second, third) if literal(third, "c") && matches!(second.as_ref(),
                Pattern::PStar(body) if literal(body, "b"))))),
            "original unranked binder behavior must remain unchanged: {terms:?}"
        );

        let (terms, weights) = collect("a");
        assert_eq!(terms.len(), weights.len(), "each original reading retains its full weight");
        assert_eq!(
            terms.len(),
            2,
            "literal and the original variable equivalence class: {terms:?}"
        );
        let expected_variable = mettail_runtime::OrdVar(mettail_runtime::Var::Free(
            core::native_variable::get_or_create_var("a"),
        ));
        let mut counts = [0; 3];
        for term in &terms {
            match term {
                Pattern::PVar(variable) => {
                    assert_eq!(variable, &expected_variable, "actual shared native identity");
                    counts[0] += 1;
                },
                Pattern::PLiteral(scalar) => match scalar.as_ref() {
                    Scalar::SVar(variable) => {
                        assert_eq!(
                            variable, &expected_variable,
                            "projection preserves native identity"
                        );
                        counts[1] += 1;
                    },
                    Scalar::StringLit(text) => {
                        assert_eq!(text, "a");
                        counts[2] += 1;
                    },
                },
                other => panic!("unexpected original reading of a: {other:?}"),
            }
        }
        assert_eq!(counts[0] + counts[1], 1, "one representative of the proved variable class");
        assert_eq!(counts[2], 1, "the distinct literal class must survive");
        let (terms, _) = collect("a|aa");
        assert!(terms.iter().any(|term| matches!(term,
        Pattern::PAlt(left, right) if literal(left, "a") && matches!(right.as_ref(),
            Pattern::PConcat(first, second) if literal(first, "a") && literal(second, "a")))),
        "generated and owned parsers must retain the outer alternation when its RHS begins with a category-leading concatenation: {terms:?}"
    );
        for input in ["a*", "abc", "a|b|c", "a|ab", "aa|a", "(a*)*"] {
            collect(input);
        }
    }
}

mod postfix_fixture {
    mettail_macros::language! {
        name: OwnedGroupingPostfix,
        options { emit_tests: false, emit_simulator: false, emit_blockly: false },
        types { Expr },
        terms {
            A . |- "A" : Expr;
            Star . a:Expr |- a "*" : Expr;
        },
        equations {},
        rewrites {},
    }
}

/// Check the original generated lexer/parser, independently of owned admission.
#[test]
fn generated_postfix_facade_parses_a_and_a_star() {
    use postfix_fixture::Expr;
    assert!(matches!(Expr::parse("A").expect("generated leaf parser"), Expr::A));
    let term = Expr::parse("A*").expect("generated postfix parser");
    assert!(matches!(&term, Expr::Star(child) if matches!(child.as_ref(), Expr::A)));
}

/// This is explicitly owned semantic-admission coverage, not generated parity:
/// the static Boolean surface has no NonAssociative declaration. The captured
/// source rule stays unchanged while Core's runtime precedence metadata selects
/// the existing strict postfix contract.
#[test]
fn owned_grouping_boundary_admits_grouped_nonassociative_postfix() {
    let metadata = postfix_fixture::OwnedGroupingPostfixLanguage.metadata();
    let artifacts = metadata
        .generated_semantic_artifacts_v1()
        .expect("captured postfix fixture");
    let mut grammar: core::GrammarCoreV1 = postcard::from_bytes(artifacts.grammar_core_postcard)
        .expect("decode captured postfix grammar");
    let star = grammar
        .productions
        .iter_mut()
        .find(|production| production.label == "Star")
        .expect("actual Star production");
    star.precedence.binding_power = Some(10);
    star.precedence.associativity = core::Associativity::NonAssociative;
    let occurrences: Vec<_> = (0..grammar.productions.len()).collect();
    let synthesis = derive_authored_rules(&grammar, &occurrences, |_| Ok::<_, Infallible>(()))
        .expect("original synthesis of complete fixture");
    let descriptors = derive_authored_descriptors(
        &grammar,
        &occurrences,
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
    .expect("lossless postfix descriptors");
    let image = compile_parser_image(&grammar).expect("strict postfix runtime image");
    let host = FixtureHost(grammar.fingerprint().expect("fixture fingerprint"));
    let parser = core::RuntimeParser::new(
        &grammar,
        &image,
        RUNTIME_COMPILER_ABI,
        RUNTIME_UNICODE_ABI,
        &host,
    )
    .expect("admitted strict postfix fixture");
    let absorption = AbsorptionRows::new();
    for (input, expected, top_ranked) in [
        ("A*", true, true),
        ("A**", false, true),
        ("(A*)", true, false),
        ("(A*)*", true, true),
        ("((A*))", true, false),
    ] {
        let session = parser.lexical_session(input).expect("postfix corpus lexes");
        let source = OwnedTokenSource::from_admitted_session(
            &session,
            SourceAdapterLimits {
                nodes: 1024,
                edges: 4096,
                text_bytes: 65536,
            },
        )
        .expect("retained token bindings");
        let actions = OwnedActionProvider::new(&source, &descriptors, |_| Ok(()))
            .expect("complete original action domain");
        let engine = OwnedWpdaEngine::new(
            &descriptors,
            &actions,
            0,
            &[],
            &absorption,
            |_| Ok(()),
            |_| Ok(()),
        )
        .expect("postfix owned routing");
        let mut walker = WpdaWalker::new_for_category(engine, 0, 0);
        walker
            .run_to_end_of_input(10_000, &source)
            .expect("bounded postfix walk");
        let mut terms = Vec::new();
        if let WpdaResolveResult::Accepted { roots, .. } = walker.resolve_at_end_of_input(&source) {
            for root in roots {
                for (value, _) in walker
                    .realize_root_to_terms_with_weights(
                        root,
                        Some(16),
                        RealizeRequestMode::BoundedEnumeration,
                    )
                    .expect("postfix realization protocol")
                {
                    terms.push(
                        value
                            .downcast_ref::<OwnedTerm>()
                            .expect("owned carrier")
                            .clone(),
                    );
                }
            }
        }
        assert_eq!(!terms.is_empty(), expected, "declared strictness for {input:?}");
        for term in terms {
            assert_eq!(term.production.is_some(), top_ranked, "grouping boundary at {input:?}");
            assert_eq!(term.syntax, term.value, "grouping changes no constructor value");
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum TreeNode {
    Constructor(String, usize),
    Variable(mettail_runtime::OrdVar),
}

type Tree = Vec<TreeNode>;

type BinderDispatchPolicy = for<'event> fn(
    mettail_prattail::wpda_rule_analysis::authored_synthesis::AuthoredSynthesisEvent<'event>,
) -> Result<(), Infallible>;

fn binder_dispatch_policy(
    _: mettail_prattail::wpda_rule_analysis::authored_synthesis::AuthoredSynthesisEvent<'_>,
) -> Result<(), Infallible> {
    Ok(())
}

fn binder_dispatch_descriptors(
    grammar: &core::GrammarCoreV1,
) -> mettail_prattail::wpda_rule_analysis::authored_descriptors::OwnedWpdaDescriptors<
    BinderDispatchPolicy,
> {
    let occurrences: Vec<_> = grammar
        .wpda_original_occurrences
        .as_ref()
        .unwrap()
        .iter()
        .map(|id| id.0 as usize)
        .collect();
    let synthesis = derive_authored_rules(
        grammar,
        &occurrences,
        binder_dispatch_policy as BinderDispatchPolicy,
    )
    .unwrap();
    derive_authored_descriptors(
        grammar,
        &occurrences,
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

#[derive(Clone, Debug, PartialEq, Eq)]
enum BinderDispatchObservation {
    Token(String),
    Ident(String),
    Binder(Vec<String>, u16),
    Term(u16, u16, Vec<BinderDispatchObservation>),
    Optional(Option<Vec<BinderDispatchObservation>>),
    Collection(Vec<BinderDispatchObservation>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct BinderDispatchTerm {
    category: u16,
    rule: u16,
    arguments: Vec<BinderDispatchObservation>,
}

struct BinderDispatchActions;

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(64))]

    #[test]
    fn generated_owned_scope_category_observations(
        wrappers in proptest::collection::vec(0u8..8, 0..8),
        optional_depth in 0usize..4,
        refined_scope in proptest::bool::ANY,
        cycle_to_owner in proptest::bool::ANY,
    ) {
        use core::{
            AuthoredName, AuthoredNameId, AuthoredNode as N, AuthoredParam as P,
            AuthoredParamId, AuthoredParamsId, AuthoredRule, AuthoredRuleId,
            AuthoredRuleStore, AuthoredType as T, AuthoredTypeId, SourceObservation,
        };
        use mettail_prattail::wpda_rule_analysis::authored::AuthoredRuleReader;
        use mettail_prattail::wpda_rule_analysis::binder::scope_categories::{
            authored_rule_scope_observation, authored_type_base_categories,
            category_is_binder_scoped, RuleScopeObservation,
            try_authored_rule_scope_observation, try_category_is_binder_scoped,
            ScopeObservationError,
        };
        use mettail_prattail::wpda_walker::WpdaEngine;
        fn name(store: &mut AuthoredRuleStore, text: &str) -> AuthoredNameId {
            let equality_class = store.len() as u32;
            AuthoredNameId(store.try_push(N::Name(AuthoredName { spelling: text.into(), equality_class })).unwrap())
        }
        fn ty(store: &mut AuthoredRuleStore, value: T) -> AuthoredTypeId {
            AuthoredTypeId(store.try_push(N::Type(value)).unwrap())
        }
        fn rule(
            store: &mut AuthoredRuleStore, category: AuthoredNameId, label: AuthoredNameId,
            params: Vec<AuthoredParamId>,
        ) -> AuthoredRuleId {
            let params = AuthoredParamsId(store.try_push(N::Params(params)).unwrap());
            AuthoredRuleId(store.try_push(N::Rule(AuthoredRule {
                label, category, term_context: Some(params), syntax_pattern: None, items: vec![],
                source_body_present: SourceObservation::Unavailable,
                explicit_fold: SourceObservation::Unavailable,
            })).unwrap())
        }
        let mut store = AuthoredRuleStore::new();
        let categories: Vec<String> = ["Owner", "Left", "Right", "Pattern", "Body", "Leaf", "Unused"]
            .into_iter().map(str::to_owned).collect();
        let names: Vec<_> = categories.iter().map(|text| name(&mut store, text)).collect();
        let bases: Vec<_> = names.iter().map(|name| ty(&mut store, T::Base(*name))).collect();
        let variable = name(&mut store, "x");
        let body_name = name(&mut store, "body");
        let mut full = bases[1];
        let mut expected = vec!["Left".to_owned()];
        for wrapper in wrappers {
            full = match wrapper {
                0 => ty(&mut store, T::Arrow { domain: bases[2], codomain: full }),
                1 => ty(&mut store, T::Map { key: full, value: bases[2] }),
                2 => ty(&mut store, T::Collection { kind: core::CollectionKind::List, element: full }),
                3 => ty(&mut store, T::MultiBinder { inner: full }),
                4 => ty(&mut store, T::Refined { variable, base: full, predicate: "true".into() }),
                5 => ty(&mut store, T::Multi { inner: full }),
                6 => ty(&mut store, T::KeyedPathMap { key: bases[2], value: full }),
                _ => ty(&mut store, T::Arrow { domain: full, codomain: full }),
            };
            match wrapper {
                0 | 6 => expected.insert(0, "Right".into()),
                1 => expected.push("Right".into()),
                7 => expected.extend(expected.clone()),
                _ => {},
            }
        }
        proptest::prop_assert_eq!(authored_type_base_categories(&store, full).unwrap(), expected.clone());
        let plain = AuthoredParamId(store.try_push(N::Param(P::Simple { name: variable, ty: full })).unwrap());
        let arrow = ty(&mut store, T::Arrow { domain: bases[3], codomain: bases[4] });
        let scope_ty = if refined_scope {
            ty(&mut store, T::Refined { variable, base: arrow, predicate: "true".into() })
        } else {
            arrow
        };
        let mut scope = AuthoredParamId(store.try_push(N::Param(P::Abstraction {
            binder: variable, body: body_name, ty: scope_ty,
        })).unwrap());
        for _ in 0..optional_depth {
            let params = AuthoredParamsId(store.try_push(N::Params(vec![scope])).unwrap());
            scope = AuthoredParamId(store.try_push(N::Param(P::Optional { params })).unwrap());
        }
        let owner = rule(&mut store, names[0], variable, vec![plain, scope]);
        let body_param = AuthoredParamId(store.try_push(N::Param(P::Simple { name: variable, ty: bases[5] })).unwrap());
        let body = rule(&mut store, names[4], variable, vec![body_param]);
        let leaf_param = AuthoredParamId(store.try_push(N::Param(P::Simple {
            name: variable, ty: if cycle_to_owner { bases[0] } else { bases[4] },
        })).unwrap());
        let leaf = rule(&mut store, names[5], variable, vec![leaf_param]);
        let reader = AuthoredRuleReader::new(&store).unwrap();
        let rows: Vec<_> = [owner, body, leaf].into_iter()
            .map(|rule| authored_rule_scope_observation(&reader, &store, rule).unwrap().unwrap()).collect();
        let has_right = expected.iter().any(|name| name == "Right");
        expected.extend(["Pattern".into(), "Body".into()]);
        let expected_row = RuleScopeObservation {
            category: "Owner", references: expected.iter().map(String::as_str).collect(), opens_scope: true,
            domains: if refined_scope { vec![] } else { vec!["Pattern".into()] },
            codomains: if refined_scope { vec![] } else { vec!["Body".into()] },
        };
        proptest::prop_assert_eq!(&rows[0], &expected_row);
        let actual = category_is_binder_scoped(&categories, rows);
        let expected = if refined_scope {
            vec![true, false, false, false, false, false, false]
        } else {
            vec![true, cycle_to_owner, cycle_to_owner && has_right, true, true, true, false]
        };
        proptest::prop_assert_eq!(&actual, &expected);
        let mut total = 0usize;
        {
            let mut admit = |slots| { total += slots; Ok::<_, &'static str>(()) };
            let rows: Vec<_> = [owner, body, leaf].into_iter()
                .map(|rule| try_authored_rule_scope_observation(&reader, &store, rule, &mut admit).unwrap().unwrap()).collect();
            proptest::prop_assert_eq!(try_category_is_binder_scoped(&categories, rows, &mut admit).unwrap(), expected.clone());
        }
        proptest::prop_assert!(total > store.len());
        for limit in [total, total - 1, 0] {
            let mut remaining = limit;
            let mut admitted = 0usize;
            let mut admit = |slots| -> Result<(), &'static str> {
                remaining = remaining.checked_sub(slots).ok_or("scope capacity")?;
                admitted += slots;
                Ok(())
            };
            let result = (|| {
                let mut rows = Vec::new();
                for rule in [owner, body, leaf] {
                    rows.push(try_authored_rule_scope_observation(&reader, &store, rule, &mut admit)?.unwrap());
                }
                try_category_is_binder_scoped(&categories, rows, &mut admit).map_err(ScopeObservationError::Admission)
            })();
            proptest::prop_assert_eq!(result.is_ok(), limit == total);
            proptest::prop_assert!(admitted <= limit);
            if let Ok(result) = result {
                proptest::prop_assert_eq!(result, expected.clone());
            }
        }
        proptest::prop_assert!(authored_type_base_categories(&store, AuthoredTypeId(u32::MAX)).is_err());
        proptest::prop_assert!(authored_type_base_categories(&store, AuthoredTypeId(variable.0)).is_err());
        with_binder_dispatch("A", |descriptors, _, engine| {
            for category in 0..descriptors.synthesis.categories.len() {
                assert_eq!(engine.category_is_binder_scoped(category as u16),
                    retained_source_fixture::OwnedRetainedSourceWpdaEngine.category_is_binder_scoped(category as u16));
            }
        });
    }
}

impl mettail_prattail::wpda_owned::engine::OwnedEngineActions for BinderDispatchActions {
    fn action_signature(
        &self,
        category: u16,
        rule: u16,
    ) -> Option<mettail_prattail::wpda_runtime::ActionSignature<'_>> {
        use mettail_prattail::wpda_walker::WpdaEngine;
        retained_source_fixture::OwnedRetainedSourceWpdaEngine.action_signature(category, rule)
    }

    fn execute_action(
        &self,
        category: u16,
        rule: u16,
        builder: &mut mettail_prattail::wpda_runtime::SemanticBuilder,
        args: Vec<mettail_prattail::wpda_runtime::ActionArg>,
    ) -> Result<(), mettail_prattail::wpda_runtime::ActionInvocationError> {
        fn observe(
            arg: &mettail_prattail::wpda_runtime::ActionArg,
            builder: &mut mettail_prattail::wpda_runtime::SemanticBuilder,
        ) -> BinderDispatchObservation {
            use mettail_prattail::wpda_runtime::ActionArg;
            match arg {
                ActionArg::Token { text, .. } => BinderDispatchObservation::Token(text.clone()),
                ActionArg::Ident { name, .. } => BinderDispatchObservation::Ident(name.clone()),
                ActionArg::BinderScope(handle) => {
                    BinderDispatchObservation::Binder(handle.names.clone(), handle.depth)
                },
                ActionArg::Term { value, .. } => {
                    let child = value.downcast_ref::<BinderDispatchTerm>().unwrap();
                    BinderDispatchObservation::Term(
                        child.category,
                        child.rule,
                        child.arguments.clone(),
                    )
                },
                ActionArg::Optional(args) => BinderDispatchObservation::Optional(
                    args.as_ref()
                        .map(|args| args.iter().map(|arg| observe(arg, builder)).collect()),
                ),
                ActionArg::CollectionId(id) => {
                    let args = builder.drain_collection(*id);
                    BinderDispatchObservation::Collection(
                        args.iter().map(|arg| observe(arg, builder)).collect(),
                    )
                },
                ActionArg::SelectedCollection(items) => BinderDispatchObservation::Collection(
                    items
                        .items()
                        .iter()
                        .map(|arg| observe(arg, builder))
                        .collect(),
                ),
                other => panic!("unexpected observer input {other:?}"),
            }
        }
        let arguments = args.iter().map(|arg| observe(arg, builder)).collect();
        builder.push_term(BinderDispatchTerm { category, rule, arguments });
        Ok(())
    }

    fn term_category(&self, value: &(dyn std::any::Any + Send + Sync)) -> Option<u16> {
        value
            .downcast_ref::<BinderDispatchTerm>()
            .map(|term| term.category)
    }
}

fn with_binder_dispatch<T>(
    input: &str,
    test: impl FnOnce(
        &mettail_prattail::wpda_rule_analysis::authored_descriptors::OwnedWpdaDescriptors<
            BinderDispatchPolicy,
        >,
        &OwnedTokenSource,
        &OwnedWpdaEngine<'_, BinderDispatchPolicy>,
    ) -> T,
) -> T {
    let grammar = retained_source_grammar();
    let descriptors = binder_dispatch_descriptors(&grammar);
    let image = compile_parser_image(&grammar).unwrap();
    let host = FixtureHost(grammar.fingerprint().unwrap());
    let parser = core::RuntimeParser::new(
        &grammar,
        &image,
        RUNTIME_COMPILER_ABI,
        RUNTIME_UNICODE_ABI,
        &host,
    )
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
    let absorption = derive_absorption_rows(&grammar, &descriptors).unwrap();
    let actions = BinderDispatchActions;
    let engine =
        OwnedWpdaEngine::new(&descriptors, &actions, 0, &[], &absorption, |_| Ok(()), |_| Ok(()))
            .unwrap();
    test(&descriptors, &source, &engine)
}

fn assert_original_binder_step(
    engine: &OwnedWpdaEngine<'_, BinderDispatchPolicy>,
    source: &OwnedTokenSource,
    state: mettail_prattail::wpda_runtime::WpdaState,
    symbol: mettail_prattail::wpda_runtime::StackSymbolV2,
    pos: usize,
) {
    use mettail_prattail::wpda_walker::WpdaEngine;
    let gss = mettail_prattail::gss::WpdaGss::new();
    let top = mettail_prattail::gss::WpdaGssNode { pos, symbol };
    let original = retained_source_fixture::OwnedRetainedSourceWpdaEngine.step(
        &state,
        &gss,
        Some(&top),
        pos,
        source,
        mettail_prattail::wpda_runtime::FrameCtx::EMPTY,
    );
    let actual = engine.step(
        &state,
        &gss,
        Some(&top),
        pos,
        source,
        mettail_prattail::wpda_runtime::FrameCtx::EMPTY,
    );
    assert_eq!(format!("{actual:?}"), format!("{original:?}"), "state {state:?}, top {top:?}");
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(64))]

    #[test]
    fn generated_owned_binder_dispatch_observations(
        bp in proptest::num::u8::ANY, word in "[a-z]{1,8}", pos in 0usize..4,
    ) {
        use mettail_prattail::wpda_runtime::{StackSymbolV2, WpdaState};
        with_binder_dispatch(&format!("many({word},{word}:A)"), |descriptors, source, engine| {
            for (category, rows) in descriptors.binder_shapes.iter().enumerate() {
                for (rule, shape) in rows.iter().enumerate() {
                    let Some(shape) = shape else { continue };
                    for position in 1..=shape.positions.len() + 1 {
                        assert_original_binder_step(engine, source, WpdaState::BinderRule {
                            result_src_idx: category as u16, rule_idx: rule as u16,
                            body_src_idx: 0, outer_bp: bp,
                        }, StackSymbolV2::rule_at(category as u16, rule as u16, position as u8, Some(bp)), pos);
                    }
                }
            }
            for &(marker, category, rule, frame, sub_pos) in &descriptors.traversal_markers.binder_metadata {
                assert_original_binder_step(engine, source, WpdaState::BinderListLoop {
                    result_src_idx: category, rule_idx: rule, frame_idx: frame, outer_bp: bp, sub_pos,
                }, StackSymbolV2::binder_list_loop_at(marker, bp), pos);
                assert_original_binder_step(engine, source, WpdaState::Unwinding,
                    StackSymbolV2::binder_list_loop_at(marker, bp), pos);
            }
        });
    }

    #[test]
    fn generated_owned_optional_dispatch_continuations(
        bp in proptest::num::u8::ANY, word in "[a-z]{1,8}", present in proptest::bool::ANY,
    ) {
        use mettail_prattail::wpda_runtime::{StackSymbolV2, WpdaState};
        let input = if present { format!("nested{{{word}({word}:A)}}") } else { "nested".into() };
        with_binder_dispatch(&input, |descriptors, source, engine| {
            for &(marker, category, rule, group, sub_pos) in &descriptors.traversal_markers.optional_metadata {
                assert_original_binder_step(engine, source, WpdaState::OptionalGroup {
                    result_src_idx: category, rule_idx: rule, group_idx: group, sub_pos, outer_bp: bp,
                }, StackSymbolV2::optional_group_at(marker, bp), 0);
                assert_original_binder_step(engine, source, WpdaState::Unwinding,
                    StackSymbolV2::optional_group_at(marker, bp), 0);
            }
        });
    }

    #[test]
    fn generated_owned_binder_admission_boundary(choice in 0usize..32) {
        use mettail_prattail::wpda_owned::engine::OwnedEngineError;
        let grammar = retained_source_grammar();
        let mut descriptors = binder_dispatch_descriptors(&grammar);
        let absorption = derive_absorption_rows(&grammar, &descriptors).unwrap();
        let actions = BinderDispatchActions;
        let mut spent = 0usize;
        let engine = OwnedWpdaEngine::new(&descriptors, &actions, 0, &[], &absorption,
            |_| Ok(()), |slots| { spent += slots; Ok(()) });
        proptest::prop_assert!(engine.is_ok());
        drop(engine);
        proptest::prop_assert!(spent > 0);
        let removed = descriptors.binder_shapes.pop().unwrap();
        proptest::prop_assert!(OwnedWpdaEngine::new(&descriptors, &actions, 0, &[], &absorption,
            |_| Ok(()), |_| Ok(())).is_err());
        descriptors.binder_shapes.push(removed);
        descriptors.binder_shapes.push(vec![]);
        proptest::prop_assert!(OwnedWpdaEngine::new(&descriptors, &actions, 0, &[], &absorption,
            |_| Ok(()), |_| Ok(())).is_err());
        descriptors.binder_shapes.pop();
        let removed = descriptors.binder_shapes[0].pop().unwrap();
        proptest::prop_assert!(OwnedWpdaEngine::new(&descriptors, &actions, 0, &[], &absorption,
            |_| Ok(()), |_| Ok(())).is_err());
        descriptors.binder_shapes[0].push(removed);
        descriptors.binder_shapes[0].push(None);
        proptest::prop_assert!(OwnedWpdaEngine::new(&descriptors, &actions, 0, &[], &absorption,
            |_| Ok(()), |_| Ok(())).is_err());
        descriptors.binder_shapes[0].pop();
        let removed = descriptors.binder_scoped_categories.pop().unwrap();
        proptest::prop_assert!(OwnedWpdaEngine::new(&descriptors, &actions, 0, &[], &absorption,
            |_| Ok(()), |_| Ok(())).is_err());
        descriptors.binder_scoped_categories.push(removed);
        descriptors.binder_scoped_categories.push(false);
        proptest::prop_assert!(OwnedWpdaEngine::new(&descriptors, &actions, 0, &[], &absorption,
            |_| Ok(()), |_| Ok(())).is_err());
        descriptors.binder_scoped_categories.pop();
        for budget in [spent, spent - 1] {
            let mut remaining = budget;
            let result = OwnedWpdaEngine::new(&descriptors, &actions, 0, &[], &absorption,
                |_| Ok(()), |slots| {
                    remaining = remaining.checked_sub(slots).ok_or_else(|| OwnedEngineError::Source("capacity".into()))?;
                    Ok(())
                });
            proptest::prop_assert_eq!(result.is_ok(), budget == spent);
        }
        let keys: Vec<_> = descriptors.traversal_markers.ids.keys().copied().collect();
        let removed = descriptors.traversal_markers.ids.remove(&keys[choice % keys.len()]).unwrap();
        let result = OwnedWpdaEngine::new(&descriptors, &actions, 0, &[], &absorption,
            |_| Ok(()), |_| Ok(()));
        proptest::prop_assert!(result.is_err());
        drop(result);
        descriptors.traversal_markers.ids.insert(keys[choice % keys.len()], removed);
        descriptors.traversal_markers.ids.insert(keys[choice % keys.len()], u32::MAX);
        let result = OwnedWpdaEngine::new(&descriptors, &actions, 0, &[], &absorption,
            |_| Ok(()), |_| Ok(()));
        proptest::prop_assert!(result.is_err());
        drop(result);
        descriptors.traversal_markers.ids.insert(keys[choice % keys.len()], removed);
        {
            use mettail_prattail::wpda_rule_analysis::binder::traversal::{
                TraversalBuildError, TraversalMarkerTable,
            };
            let shape = descriptors.binder_shapes.iter().flatten().flatten().next().unwrap();
            let fail_at = choice % 4;
            let source_rows = vec![vec![0usize, 1, 2, 3]];
            let mut calls = Vec::new();
            let mut retained = Vec::new();
            let result = TraversalMarkerTable::try_build_with_retained(&source_rows, |index| {
                calls.push(*index);
                if *index == fail_at { Err("classification") } else { Ok(Some(shape)) }
            }, |category, rule, _| retained.push((category, rule)));
            proptest::prop_assert!(matches!(result, Err(TraversalBuildError::Classify("classification"))), "first classifier refusal");
            proptest::prop_assert_eq!(calls, (0..=fail_at).collect::<Vec<_>>());
            proptest::prop_assert_eq!(retained, (0..fail_at).map(|rule| (0, rule)).collect::<Vec<_>>());
            let mut wide = shape.clone();
            wide.positions = (0..256).map(|_| mettail_prattail::wpda_rule_analysis::binder::BinderPosition::Literal("x".into())).collect();
            let mut calls = 0;
            let result = TraversalMarkerTable::try_build_with(&source_rows, |_| {
                calls += 1;
                Ok::<_, Infallible>(Some(&wide))
            });
            proptest::prop_assert!(matches!(result, Err(TraversalBuildError::Width(_))), "original width refusal");
            proptest::prop_assert_eq!(calls, 1);
        }
        let result = OwnedWpdaEngine::new(&descriptors, &actions, u16::MAX, &[], &absorption,
            |_| Ok(()), |_| Ok(()));
        proptest::prop_assert!(matches!(result, Err(OwnedEngineError::MissingCategory(_))), "invalid category refuses");
    }
}

#[test]
fn owned_binder_optional_walker_preserves_action_observations() {
    use BinderDispatchObservation as O;
    let inputs = [
        "marked(first,x:A,last)",
        "many(:A)",
        "many(x:A)",
        "many(x,y:A)",
        "nested",
        "nested{tag}",
        "nested{tag(x:A)}",
        "siblings(tag,y,z:B,A,x:A,A)",
        "collected(A,B;x:A)",
    ];
    for input in inputs {
        with_binder_dispatch(input, |descriptors, source, engine| {
            let actions = BinderDispatchActions;
            let absorption =
                derive_absorption_rows(&retained_source_grammar(), descriptors).unwrap();
            let observer_engine = OwnedWpdaEngine::new(
                descriptors,
                &actions,
                0,
                &[],
                &absorption,
                |_| Ok(()),
                |_| Ok(()),
            )
            .unwrap();
            let mut walker = WpdaWalker::new_for_category(observer_engine, 0, 0);
            walker.run_to_end_of_input(10_000, source).unwrap();
            let resolved = walker.resolve_at_end_of_input(source);
            let WpdaResolveResult::Accepted { roots, .. } = resolved else {
                panic!("owned binder observer must accept {input}: {resolved:?}");
            };
            let a = descriptors.label_index[&("Expr".into(), "A".into())].1;
            let b = descriptors.label_index[&("Expr".into(), "B".into())].1;
            let expected_label = match input {
                "marked(first,x:A,last)" => "Marked",
                "many(:A)" | "many(x:A)" | "many(x,y:A)" => "Many",
                "nested" | "nested{tag}" | "nested{tag(x:A)}" => "Nested",
                "siblings(tag,y,z:B,A,x:A,A)" => "Siblings",
                _ => "Collected",
            };
            let expected_rule = descriptors.label_index[&("Expr".into(), expected_label.into())].1;
            let variable_rule = descriptors.label_index[&("Expr".into(), "EVar".into())].1;
            let term = |rule, literal: &str| O::Term(0, rule, vec![O::Token(literal.into())]);
            let expected = match input {
                "marked(first,x:A,last)" => vec![
                    O::Token("first".into()),
                    O::Binder(vec!["x".into()], 0),
                    term(a, "A"),
                    O::Token("last".into()),
                ],
                "many(:A)" => vec![O::Binder(vec![], 0), term(a, "A")],
                "many(x:A)" => vec![O::Binder(vec!["x".into()], 0), term(a, "A")],
                "many(x,y:A)" => vec![O::Binder(vec!["x".into(), "y".into()], 0), term(a, "A")],
                "nested" => vec![O::Optional(None)],
                "nested{tag}" => {
                    vec![O::Optional(Some(vec![O::Token("tag".into()), O::Optional(None)]))]
                },
                "nested{tag(x:A)}" => vec![O::Optional(Some(vec![
                    O::Token("tag".into()),
                    O::Optional(Some(vec![O::Binder(vec!["x".into()], 0), term(a, "A")])),
                ]))],
                "siblings(tag,y,z:B,A,x:A,A)" => vec![
                    O::Token("tag".into()),
                    O::Binder(vec!["y".into(), "z".into()], 0),
                    term(b, "B"),
                    term(a, "A"),
                    O::Binder(vec!["x".into()], 0),
                    term(a, "A"),
                    term(a, "A"),
                ],
                _ => vec![
                    O::Collection(vec![term(a, "A"), term(b, "B")]),
                    O::Binder(vec!["x".into()], 0),
                    term(a, "A"),
                ],
            };
            let mut count = 0;
            for root in roots {
                for (value, _) in walker
                    .realize_root_to_terms_with_weights(
                        root,
                        Some(128),
                        RealizeRequestMode::BoundedEnumeration,
                    )
                    .unwrap()
                {
                    let value = value.downcast_ref::<BinderDispatchTerm>().unwrap();
                    assert_eq!(value.category, 0);
                    if value.rule == expected_rule {
                        assert_eq!(value.arguments, expected, "{input}: root rule {}", value.rule);
                        count += 1;
                    } else {
                        assert_eq!(input, "nested", "unexpected root rule {}", value.rule);
                        assert_eq!(value.rule, variable_rule);
                        assert_eq!(value.arguments, vec![O::Token("nested".into())]);
                    }
                }
            }
            assert!(count > 0, "{input}");
            let _ = engine;
        });
    }
}

fn generated_tree(term: &fixture::Expr) -> Tree {
    let mut out = Vec::new();
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        match term {
            fixture::Expr::A => out.push(TreeNode::Constructor("A".into(), 0)),
            fixture::Expr::B => out.push(TreeNode::Constructor("B".into(), 0)),
            fixture::Expr::Wrap(child) => {
                out.push(TreeNode::Constructor("Wrap".into(), 1));
                pending.push(child);
            },
            fixture::Expr::Group(child) => {
                out.push(TreeNode::Constructor("Group".into(), 1));
                pending.push(child);
            },
            fixture::Expr::Pair(left, right) => {
                out.push(TreeNode::Constructor("Pair".into(), 2));
                pending.push(right);
                pending.push(left);
            },
            fixture::Expr::Add(left, right) => {
                out.push(TreeNode::Constructor("Add".into(), 2));
                pending.push(right);
                pending.push(left);
            },
            fixture::Expr::Star(child) => {
                out.push(TreeNode::Constructor("Star".into(), 1));
                pending.push(child);
            },
            fixture::Expr::Choose(condition, then_branch, else_branch) => {
                out.push(TreeNode::Constructor("Choose".into(), 3));
                pending.push(else_branch);
                pending.push(then_branch);
                pending.push(condition);
            },
            fixture::Expr::EVar(variable) => out.push(TreeNode::Variable(variable.clone())),
        }
    }
    out
}

// The owned provider publishes a constructor reading as a reduction source
// (`DynamicValue::Source`) since e614f1d5, so this oracle reads the value
// through its source view. Before this change it expected `DynamicValue::Term`.
fn owned_tree(grammar: &core::GrammarCoreV1, value: &core::DynamicValue) -> Tree {
    let mut out = Vec::new();
    for event in value.view() {
        match event.expect("an owned fixture reading has a complete source view") {
            core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::Term {
                head: core::RuntimeSourceHead::Constructor(constructor),
                fields,
                ..
            }) => {
                let production = grammar
                    .productions
                    .iter()
                    .find(|production| production.constructor == constructor)
                    .expect("every realized constructor belongs to this captured fixture");
                out.push(TreeNode::Constructor(production.label.clone(), fields));
            },
            core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::FreeVariable {
                category,
                variable,
            }) => {
                assert_eq!(category, core::CategoryId(0));
                out.push(TreeNode::Variable(mettail_runtime::OrdVar(mettail_runtime::Var::Free(
                    variable.clone(),
                ))));
            },
            core::RuntimeSourceViewEvent::End => {},
            other => panic!(
                "fixture readings contain only constructors and actual native variables: {other:?}"
            ),
        }
    }
    out
}

/// One event of a structural template reading, read through its source view.
#[derive(Debug, PartialEq, Eq)]
enum TemplateEvent {
    Term {
        category: core::CategoryId,
        constructor: core::ConstructorId,
        span: core::SourceSpan,
        fields: usize,
    },
    Hole {
        id: u32,
        category: core::CategoryId,
    },
    End,
}

// The owned walker publishes a structural reading as a reduction source
// (`DynamicValue::Source`) since e614f1d5, and the original parser publishes
// `DynamicValue::Term`. This oracle compares both through their source views:
// the category, constructor, span and width of each term, each template hole,
// and each closing event. Before this change the test compared the two values
// directly and walked `DynamicValue::Term` fields to count the holes.
fn template_reading(value: &core::DynamicValue) -> Vec<TemplateEvent> {
    value
        .view()
        .map(|event| match event.expect("a structural reading has a complete source view") {
            core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::Term {
                category,
                head: core::RuntimeSourceHead::Constructor(constructor),
                span,
                fields,
                ..
            }) => TemplateEvent::Term { category, constructor, span, fields },
            core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::Scalar(
                core::DynamicValue::TemplateHole { id, category },
            )) => TemplateEvent::Hole { id: *id, category: *category },
            core::RuntimeSourceViewEvent::End => TemplateEvent::End,
            other => panic!("unexpected template payload: {other:?}"),
        })
        .collect()
}

#[test]
fn owned_and_generated_engines_drive_the_same_walker_to_real_terms() {
    let metadata = fixture::OwnedEngineParityLanguage.metadata();
    let artifacts = metadata
        .generated_semantic_artifacts_v1()
        .expect("fixture embeds its exact captured grammar");
    let grammar: core::GrammarCoreV1 =
        postcard::from_bytes(artifacts.grammar_core_postcard).expect("captured grammar decodes");
    let source_occurrences = [0, 1, 2, 3, 4, 5, 6, 7];
    assert_eq!(
        grammar.wpda_original_occurrences,
        Some(
            source_occurrences
                .iter()
                .map(|id| core::ProductionId(*id as u32))
                .collect()
        )
    );
    assert_eq!(
        grammar
            .productions
            .iter()
            .map(|production| production.label.as_str())
            .collect::<Vec<_>>(),
        ["A", "B", "Wrap", "Pair", "Add", "Star", "Choose", "Group"]
    );
    let synthesis =
        derive_authored_rules(&grammar, &source_occurrences, |_| Ok::<_, Infallible>(()))
            .expect("original synthesis handles the complete explicit fixture roster");
    assert_eq!(
        synthesis.per_category[0].len(),
        9,
        "object category retains the original synthesized variable rule"
    );
    let descriptors = derive_authored_descriptors(
        &grammar,
        &source_occurrences,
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
    .expect("original descriptors cover the fixture without collection/cast/factoring rows");
    let image = compile_parser_image(&grammar).expect("existing runtime compiler handles fixture");
    let host = FixtureHost(grammar.fingerprint().expect("fixture fingerprint"));
    let parser = core::RuntimeParser::new(
        &grammar,
        &image,
        RUNTIME_COMPILER_ABI,
        RUNTIME_UNICODE_ABI,
        &host,
    )
    .expect("existing runtime parser admits fixture lexer and semantic workers");
    let absorption = derive_absorption_rows(&grammar, &descriptors)
        .expect("original iterative eligibility queries produce explicit receipts");
    for label in ["Add", "Choose"] {
        let &(result, rule) = descriptors
            .label_index
            .get(&("Expr".into(), label.into()))
            .expect("original operator coordinates");
        assert_eq!(
            absorption.get(&(0, result, rule)),
            Some(&None),
            "nonnative Expr has an original None answer, not a missing receipt"
        );
    }

    // Both low-level walkers deliberately share the original variable-cache
    // epoch. Compare actual FreeVar identity, never a displayed name or ID.
    // Exercise the original binary, postfix, and mixfix transition callbacks,
    // including composed weights across grouping and nested operators.
    for input in [
        "A",
        "(A)",
        "(A*)*",
        "B",
        "w(A)",
        "pair(A,B)",
        "w(pair(A,w(B)))",
        "(pair(B,A))",
        "x",
        "w(x)",
        "A+B",
        "A*",
        "A?B:A",
        "A+B*",
        "(A+B)*",
        "A?B:(A+B)",
        "w(A?B:A)*",
    ] {
        let session = parser
            .lexical_session(input)
            .expect("existing lexer accepts corpus bytes");
        let source = OwnedTokenSource::from_admitted_session(
            &session,
            SourceAdapterLimits {
                nodes: 1_024,
                edges: 4_096,
                text_bytes: 65_536,
            },
        )
        .expect("exact retained token bindings cover the fixture lattice");
        let actions = OwnedActionProvider::new(&source, &descriptors, |_| Ok(()))
            .expect("actual action provider admits every original fixture rule");
        let engine = OwnedWpdaEngine::new(
            &descriptors,
            &actions,
            0,
            &[],
            &absorption,
            |_| Ok(()),
            |_| Ok(()),
        )
        .expect("owned engine admits the entire fixture");
        // Match the actual generated parse_Expr facade's category seed.
        let mut walker = WpdaWalker::new_for_category(engine, 0, 0);
        walker
            .run_to_end_of_input(10_000, &source)
            .expect("owned walker finishes corpus input");
        let resolved = walker.resolve_at_end_of_input(&source);
        let WpdaResolveResult::Accepted { roots, .. } = resolved else {
            panic!("owned engine must accept complete corpus input {input:?}: {resolved:?}");
        };
        assert!(!roots.is_empty(), "acceptance must carry actual forest roots");
        let mut actual = Vec::new();
        for root in roots {
            let terms = walker
                .realize_root_to_terms_with_weights(
                    root,
                    Some(16),
                    RealizeRequestMode::BoundedEnumeration,
                )
                .expect("real reducer workers realize the owned forest");
            assert!(terms.len() < 16, "owned root {root:?} exhausted below the cap for {input:?}");
            for (value, weight) in terms {
                let value = value
                    .downcast_ref::<OwnedTerm>()
                    .expect("provider publishes the explicit category carrier");
                assert_eq!(value.category, 0);
                assert_eq!(
                    value.syntax, value.value,
                    "non-native fixture retains constructor semantics"
                );
                actual.push((owned_tree(&grammar, &value.syntax), weight));
            }
        }
        actual.sort();
        actual.dedup();
        assert!(!actual.is_empty(), "owned realization must produce terms for {input:?}");
        let mut generated_walker =
            WpdaWalker::new_for_category(fixture::OwnedEngineParityWpdaEngine, 0, 0);
        generated_walker
            .run_to_end_of_input(10000, &source)
            .expect("generated walker");
        let WpdaResolveResult::Accepted { roots, .. } =
            generated_walker.resolve_at_end_of_input(&source)
        else {
            panic!("generated engine must accept the exact same source {input:?}");
        };
        let mut generated = Vec::new();
        for root in roots {
            let terms = generated_walker
                .realize_root_to_terms_with_weights(
                    root,
                    Some(16),
                    RealizeRequestMode::BoundedEnumeration,
                )
                .expect("generated readings");
            assert!(
                terms.len() < 16,
                "generated root {root:?} exhausted below the cap for {input:?}"
            );
            for (term, weight) in terms {
                let term = term
                    .downcast_ref::<fixture::Expr>()
                    .expect("generated carrier");
                generated.push((generated_tree(term), weight));
            }
        }
        generated.sort();
        generated.dedup();
        assert!(!generated.is_empty(), "generated realization must produce terms for {input:?}");
        // Authored paren syntax does not replace the original universal
        // grouping branch. Both consumer families must retain BOTH readings;
        // their full composed weights are compared immediately below.
        if matches!(input, "(A)" | "(A*)*") {
            let node = |label: &str, arity| TreeNode::Constructor(label.into(), arity);
            let mut expected = if input == "(A)" {
                vec![vec![node("A", 0)], vec![node("Group", 1), node("A", 0)]]
            } else {
                vec![
                    vec![node("Star", 1), node("Star", 1), node("A", 0)],
                    vec![node("Star", 1), node("Group", 1), node("Star", 1), node("A", 0)],
                ]
            };
            expected.sort();
            for (label, family) in [("generated", &generated), ("owned", &actual)] {
                let mut trees: Vec<_> = family.iter().map(|(tree, _)| tree.clone()).collect();
                trees.sort();
                assert_eq!(
                    trees, expected,
                    "{label} retains exactly both grouping branches for {input:?}"
                );
            }
        }
        assert_eq!(
            actual, generated,
            "all bounded corpus trees and full composed weights for {input:?}"
        );
    }

    // The retained authored object declaration still contributes its real
    // synthetic Var row. Final Core category authority must independently
    // refuse that row when variables are forbidden; do not filter it out.
    {
        let mut forbidden = grammar.clone();
        forbidden.categories[0].admits_variables = false;
        let forbidden_image = compile_parser_image(&forbidden)
            .expect("compile the category-authority counterexample");
        let forbidden_host =
            FixtureHost(forbidden.fingerprint().expect("counterexample fingerprint"));
        let forbidden_parser = core::RuntimeParser::new(
            &forbidden,
            &forbidden_image,
            RUNTIME_COMPILER_ABI,
            RUNTIME_UNICODE_ABI,
            &forbidden_host,
        )
        .expect("category-authority counterexample retains the original lexer");
        let session = forbidden_parser
            .lexical_session("x")
            .expect("identifier still lexes");
        let source = OwnedTokenSource::from_admitted_session(
            &session,
            SourceAdapterLimits {
                nodes: 1024,
                edges: 4096,
                text_bytes: 65536,
            },
        )
        .expect("counterexample retains actual token bindings");
        assert!(
            matches!(
                OwnedActionProvider::new(&source, &descriptors, |_| Ok(())),
                Err(mettail_prattail::wpda_owned::actions::OwnedActionBuildError::Unsupported {
                    category: 0,
                    rule: 8,
                    feature: "declared category forbids variables",
                })
            ),
            "provider must reject the retained variable row before any action executes"
        );
    }

    // Structural input uses the same complete owned engine and provider. The
    // original Core parser is the hole oracle; generated text APIs cannot
    // represent structural template holes and are not used as a fake oracle.
    for (prefix, suffix) in [("", ""), ("w(", ")"), ("pair(", ",A)")] {
        for declared in [None, Some(core::CategoryId(0))] {
            let mut pieces = Vec::new();
            if !prefix.is_empty() {
                pieces.push(core::RuntimeTemplatePiece::Text(prefix.into()));
            }
            pieces.push(core::RuntimeTemplatePiece::Hole(0));
            if !suffix.is_empty() {
                pieces.push(core::RuntimeTemplatePiece::Text(suffix.into()));
            }
            let holes = [core::RuntimeTemplateHole { id: 0, category: declared }];
            let session = parser
                .lexical_template_session(&pieces, &holes)
                .expect("original structural lexer");
            let source = OwnedTokenSource::from_admitted_session(
                &session,
                SourceAdapterLimits {
                    nodes: 1024,
                    edges: 4096,
                    text_bytes: 65536,
                },
            )
            .expect("structural source");
            let actions = OwnedActionProvider::new(&source, &descriptors, |_| Ok(()))
                .expect("whole provider");
            let engine = OwnedWpdaEngine::new(
                &descriptors,
                &actions,
                0,
                &[],
                &absorption,
                |_| Ok(()),
                |_| Ok(()),
            )
            .expect("whole engine");
            let mut walker = WpdaWalker::new_for_category(engine, 0, 0);
            walker
                .run_to_end_of_input(10000, &source)
                .expect("structural category continuation");
            let WpdaResolveResult::Accepted { roots, .. } = walker.resolve_at_end_of_input(&source)
            else {
                panic!("structural input {prefix:?},hole,{suffix:?} must complete");
            };
            for mode in
                [RealizeRequestMode::SingleResultElection, RealizeRequestMode::BoundedEnumeration]
            {
                let mut actual = Vec::new();
                for &root in &roots {
                    let terms = walker
                        .realize_root_to_terms_with_weights(root, Some(16), mode)
                        .expect("structural action in each reader");
                    if matches!(mode, RealizeRequestMode::BoundedEnumeration) {
                        assert!(
                            terms.len() < 16,
                            "structural root {root:?} exhausted below the cap"
                        );
                    }
                    for (value, _) in terms {
                        let term = value
                            .downcast_ref::<OwnedTerm>()
                            .expect("owned structural carrier");
                        assert_eq!(term.category, 0);
                        let reading = template_reading(&term.syntax);
                        let mut count = 0;
                        for event in &reading {
                            if let TemplateEvent::Hole { id, category } = event {
                                assert_eq!((*id, *category), (0, core::CategoryId(0)));
                                count += 1;
                            }
                        }
                        assert_eq!(count, 1);
                        actual.push(reading);
                    }
                }
                assert!(!actual.is_empty(), "acceptance must realize structural values");
                let expected = parser
                    .parse_template(&pieces, &holes, Some(core::CategoryId(0)))
                    .expect("original category-hole parser")
                    .iter()
                    .map(|result| template_reading(&result.syntax))
                    .collect::<Vec<_>>();
                assert!(
                    actual.iter().all(|reading| expected.contains(reading)),
                    "owned category seed retains original hole construction and surrounding suffix"
                );
                if matches!(mode, RealizeRequestMode::BoundedEnumeration) {
                    assert!(
                        expected.iter().all(|reading| actual.contains(reading)),
                        "bounded owned readings retain every original fixture result"
                    );
                }
            }
        }
    }
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(64))]

    #[test]
    fn generated_exact_keys_are_independent_of_cache_capacity(
        shapes in proptest::collection::vec((proptest::prelude::any::<bool>(), proptest::prelude::any::<bool>()), 0..24),
    ) {
        use proptest::prelude::*;
        use mettail_prattail::wpda_walker::WpdaEngine;
        use std::sync::Arc;
        use fixture::Expr;
        let engine = fixture::OwnedEngineParityWpdaEngine;
        let mut term = Arc::new(Expr::A);
        let mut owners: Vec<Arc<dyn std::any::Any + Send + Sync>> = vec![term.clone()];
        for (pair, leaf) in shapes {
            term = Arc::new(if pair {
                Expr::Pair(term, Arc::new(if leaf { Expr::A } else { Expr::B }))
            } else {
                Expr::Wrap(term)
            });
            owners.push(term.clone());
            owners.push(Arc::new(term.as_ref().clone()));
        }
        for capacity in [0, 1, 7, usize::MAX] {
            let mut cache = mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(capacity);
            for owner in owners.iter().chain(owners.iter().rev()) {
                let expected = engine.semantic_fingerprint(owner).expect("generated exact observation");
                let actual = engine.semantic_content_key(owner, &mut cache)?
                    .expect("generated category key");
                prop_assert_eq!(actual.as_bytes(), expected.as_slice());
                prop_assert!(cache.len() <= capacity);
            }
        }
    }
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(64))]

    #[test]
    fn typed_unary_publication_generated_and_owned_input_contract(text in "[a-zA-Z0-9]{0,32}") {
        use mettail_prattail::wpda_owned::engine::OwnedEngineActions;
        use mettail_prattail::wpda_runtime::{ActionArg, ActionContext, SemanticBuilder};
        use mettail_prattail::wpda_walker::WpdaEngine;
        use native_scalar_fixture::{Pattern, Scalar};
        use proptest::prelude::*;
        use std::sync::Arc;

        let engine = native_scalar_fixture::GeneratedNativeScalarWpdaEngine;
        let metadata = native_scalar_fixture::GeneratedNativeScalarLanguage.metadata();
        let artifacts = metadata.generated_semantic_artifacts_v1().unwrap();
        let grammar: core::GrammarCoreV1 = postcard::from_bytes(artifacts.grammar_core_postcard).unwrap();
        let occurrences: Vec<_> = grammar.wpda_original_occurrences.as_ref().unwrap()
            .iter().map(|id| id.0 as usize).collect();
        let synthesis = derive_authored_rules(&grammar, &occurrences, |_| Ok::<_, Infallible>(())).unwrap();
        let descriptors = derive_authored_descriptors(&grammar, &occurrences, synthesis,
            DescriptorOptions {
                crosscat_lex_compat_gate: true, prefix_factoring: false, mixfix_factoring: false,
                accept_continue: false, recovery_base: 0xFE00, max_mixfix_slice: usize::MAX,
            }, |_, _, _, _| Ok::<_, Infallible>(()), |_, _| Ok::<_, Infallible>(false)).unwrap();
        let image = compile_parser_image(&grammar).unwrap();
        let host = FixtureHost(grammar.fingerprint().unwrap());
        let parser = core::RuntimeParser::new(&grammar, &image, RUNTIME_COMPILER_ABI,
            RUNTIME_UNICODE_ABI, &host).unwrap();
        let session = parser.lexical_session("a").unwrap();
        let source = OwnedTokenSource::from_admitted_session(&session,
            SourceAdapterLimits { nodes: 1024, edges: 4096, text_bytes: 65536 }).unwrap();
        let actions = OwnedActionProvider::new(&source, &descriptors, |_| Ok(())).unwrap();
        let generated_signature = engine.action_signature(0, 0).unwrap();
        let owned_signature = actions.action_signature(0, 0).unwrap();
        prop_assert_eq!(generated_signature, owned_signature);
        prop_assert_eq!(generated_signature.arity, 1);
        prop_assert_eq!(generated_signature.expected_input_cats, &[1]);
        prop_assert_eq!(generated_signature.output_cat, 0);
        let context = ActionContext { source_positions: Some((0, 1)), result_category: Some(0) };
        for wrong_category in [true, false] {
            let scalar = Arc::new(Scalar::StringLit(text.clone()));
            let generated_arg = if wrong_category {
                ActionArg::Term { value: Arc::new(Pattern::PLiteral(scalar)), type_name: std::any::type_name::<Pattern>() }
            } else {
                ActionArg::Term { value: scalar, type_name: std::any::type_name::<Scalar>() }
            };
            let generated = SemanticBuilder::invoke_selected_action_with(generated_signature,
                vec![generated_arg], |builder, args| engine.execute_action_with_context(0, 0, builder, args, context)).unwrap();
            let owned_arg = ActionArg::Term {
                value: Arc::new(OwnedTerm {
                    source: None,
                    category: if wrong_category { 0 } else { 1 }, production: None,
                    syntax: core::DynamicValue::Text(text.clone()), value: core::DynamicValue::Text(text.clone()),
                    span: core::SourceSpan { start: 0, end: 1 },
                }),
                type_name: std::any::type_name::<OwnedTerm>(),
            };
            let owned = SemanticBuilder::invoke_selected_action_with(owned_signature,
                vec![owned_arg], |builder, args| actions.execute_action_with_context(0, 0, builder, args, context)).unwrap();
            prop_assert_eq!(generated.is_none(), wrong_category);
            prop_assert_eq!(owned.is_none(), wrong_category);
            if !wrong_category {
                let generated = generated.unwrap().try_into_term::<Pattern>().unwrap();
                prop_assert_eq!(generated, Pattern::PLiteral(Arc::new(Scalar::StringLit(text.clone()))));
                let owned = owned.unwrap().try_into_term::<OwnedTerm>().unwrap();
                prop_assert_eq!(owned.category, 0);
                prop_assert_eq!(&owned.syntax, &owned.value);
                // The owned value is a reduction source view since e614f1d5. Before this
                // change the test required `DynamicValue::Term` with the fields `[Text(text)]`.
                // The view closes the text leaf and then the term, so two `End` events follow
                // the text.
                let literal = grammar.productions.iter()
                    .find(|production| production.label == "PLiteral")
                    .expect("the fixture declares PLiteral").constructor;
                let events = owned.value.view().collect::<Result<Vec<_>, _>>()
                    .expect("the owned publication has a complete source view");
                let [core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::Term {
                        head: core::RuntimeSourceHead::Constructor(constructor), fields: 1, ..
                    }),
                    core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::Text(field)),
                    core::RuntimeSourceViewEvent::End,
                    core::RuntimeSourceViewEvent::End] = events.as_slice()
                else {
                    panic!("declared constructor with one text field: {events:?}")
                };
                prop_assert_eq!(*constructor, literal);
                prop_assert_eq!(*field, text.as_str());
            }
        }
    }
}

fn leading_route_rows(
    action: &mettail_prattail::wpda_walker::WpdaStepAction<
        mettail_prattail::automata::lex_weight::LexicographicWeight,
    >,
) -> Vec<(
    mettail_prattail::wpda_runtime::StackSymbolV2,
    Option<mettail_prattail::wpda_runtime::StackSymbolV2>,
    mettail_prattail::automata::lex_weight::LexicographicWeight,
    mettail_prattail::wpda_runtime::WpdaState,
)> {
    use mettail_prattail::wpda_runtime::{SymbolKind, WpdaState};
    use mettail_prattail::wpda_walker::{ForkActionKind, WpdaStepAction};
    let mut rows = Vec::new();
    match action {
        WpdaStepAction::ReplaceAndPush {
            replace_symbol,
            push_symbol,
            weight,
            new_state,
        } if replace_symbol.kind == SymbolKind::RuleAt(1)
            && push_symbol.kind == SymbolKind::CategoryEntry =>
        {
            rows.push((*replace_symbol, Some(*push_symbol), weight.clone(), new_state.clone()));
        },
        WpdaStepAction::Fork { branches, .. } => {
            for branch in branches {
                match &branch.action_kind {
                    ForkActionKind::Push
                        if matches!(branch.new_state, WpdaState::EnterLeadingChild { .. }) =>
                    {
                        rows.push((
                            branch.symbol,
                            None,
                            branch.weight.clone(),
                            branch.new_state.clone(),
                        ));
                    },
                    ForkActionKind::ReplaceAndPush { replace_symbol }
                        if replace_symbol.kind == SymbolKind::RuleAt(1)
                            && branch.symbol.kind == SymbolKind::CategoryEntry =>
                    {
                        rows.push((
                            *replace_symbol,
                            Some(branch.symbol),
                            branch.weight.clone(),
                            branch.new_state.clone(),
                        ));
                    },
                    _ => {},
                }
            }
        },
        _ => {},
    }
    rows
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(128))]

    #[test]
    fn leading_routes_match_generated_and_owned_frame_contracts(
        caller_floor in proptest::prelude::any::<u8>(),
        slot in proptest::prelude::any::<u8>(),
        text in "[a-z]",
    ) {
        use mettail_prattail::gss::{WpdaGss, WpdaGssNode};
        use mettail_prattail::wpda_rule_analysis::authored_synthesis::AuthoredRuleOrigin;
        use mettail_prattail::wpda_runtime::{lex_one, lex_w, FrameCtx, SliceTokenSource, StackSymbolV2, SymbolKind, WpdaState, WpdaTokenSource};
        use mettail_prattail::wpda_walker::{WpdaEngine, WpdaStepAction};
        use proptest::prelude::*;

        let metadata = native_scalar_fixture::GeneratedNativeScalarLanguage.metadata();
        let artifacts = metadata.generated_semantic_artifacts_v1().unwrap();
        let original: core::GrammarCoreV1 = postcard::from_bytes(artifacts.grammar_core_postcard).unwrap();
        for ranked in [false, true] {
            let mut grammar = original.clone();
            if ranked {
                for production in &mut grammar.productions {
                    let power = match production.label.as_str() {
                        "PAlt" => Some(10), "PConcat" => Some(20), "PStar" => Some(30), _ => None,
                    };
                    if let Some(power) = power {
                        production.precedence.binding_power = Some(power);
                        production.precedence.associativity = core::Associativity::Left;
                    }
                }
            }
            let occurrences: Vec<_> = grammar.wpda_original_occurrences.as_ref().unwrap()
                .iter().map(|id| id.0 as usize).collect();
            let synthesis = derive_authored_rules(&grammar, &occurrences, |_| Ok::<_, Infallible>(())).unwrap();
            let descriptors = derive_authored_descriptors(&grammar, &occurrences, synthesis,
                DescriptorOptions {
                    crosscat_lex_compat_gate: true, prefix_factoring: false, mixfix_factoring: false,
                    accept_continue: false, recovery_base: 0xFE00, max_mixfix_slice: usize::MAX,
                }, |_, _, _, _| Ok::<_, Infallible>(()), |_, _| Ok::<_, Infallible>(false)).unwrap();
            let owner = descriptors.synthesis.categories.iter().position(|name| name == "Pattern").unwrap() as u16;
            let rule = descriptors.synthesis.per_category[usize::from(owner)].iter().position(|row| {
                matches!(row.origin, AuthoredRuleOrigin::User { production_index, .. }
                    if grammar.productions[production_index].label == "PConcat")
            }).unwrap() as u16;
            let powers = descriptors.leading_binding_powers.get(&(owner, rule));
            prop_assert_eq!(powers.is_some(), ranked);
            let floors = powers.map_or_else(|| vec![caller_floor], |p| vec![p.entry - 1, p.entry, p.entry + 1]);
            let absorption = derive_absorption_rows(&grammar, &descriptors).unwrap();
            let image = compile_parser_image(&grammar).unwrap();
            let host = FixtureHost(grammar.fingerprint().unwrap());
            let parser = core::RuntimeParser::new(&grammar, &image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI, &host).unwrap();
            let session = parser.lexical_session(&text).unwrap();
            let source = OwnedTokenSource::from_admitted_session(&session,
                SourceAdapterLimits { nodes: 1024, edges: 4096, text_bytes: 65536 }).unwrap();
            let actions = OwnedActionProvider::new(&source, &descriptors, |_| Ok(())).unwrap();
            let owned = OwnedWpdaEngine::new(&descriptors, &actions, owner, &[], &absorption, |_| Ok(()), |_| Ok(())).unwrap();
            let generated = native_scalar_fixture::GeneratedNativeScalarWpdaEngine;
            let kinds = [source.peek_kind(0).unwrap()];
            let texts = [source.peek_text(0).unwrap()];
            let ordinary = SliceTokenSource::with_texts(&kinds, &texts);
            let gss = WpdaGss::new();
            let callers = [None, Some(SymbolKind::Return), Some(SymbolKind::RuleAt(slot)),
                Some(SymbolKind::GroupingMarker), Some(SymbolKind::CollectionMarker),
                Some(SymbolKind::MixfixMarker), Some(SymbolKind::InfixContinuation),
                Some(SymbolKind::CategoryEntry), Some(SymbolKind::OptionalGroupAt),
                Some(SymbolKind::BinderListLoopAt)];
            for tokens in [&source as &dyn WpdaTokenSource, &ordinary as &dyn WpdaTokenSource] {
                for &floor in &floors {
                    let admitted = powers.is_none_or(|p| floor <= p.entry);
                    let inner_bp = powers.map_or(0, |p| p.left);
                    for kind in callers {
                        let top = kind.map(|kind| {
                            let mut symbol = StackSymbolV2::category_entry(owner);
                            symbol.kind = kind;
                            symbol.bp = Some(floor);
                            WpdaGssNode { pos: 0, symbol }
                        });
                        let state = WpdaState::PrefixDispatch { pos: 0, cur_bp: floor };
                        let action = owned.step(&state, &gss, top.as_ref(), 0, tokens, FrameCtx::EMPTY);
                        if !ranked {
                            let expected = generated.step(&state, &gss, top.as_ref(), 0, tokens, FrameCtx::EMPTY);
                            prop_assert_eq!(format!("{action:?}"), format!("{expected:?}"));
                        }
                        let rows: Vec<_> = leading_route_rows(&action).into_iter()
                            .filter(|row| row.0.category_src_idx == owner && row.0.rule_index_in_category == rule).collect();
                        prop_assert_eq!(rows.len(), usize::from(admitted));
                        if !admitted {
                            let WpdaStepAction::Fork { branches, .. } = &action else {
                                return Err(TestCaseError::fail("unrelated native alternatives must survive"));
                            };
                            prop_assert!(!branches.is_empty());
                        }
                        for (continuation, child, weight, next_state) in rows {
                            prop_assert_eq!(continuation, StackSymbolV2::rule_at(owner, rule, 1, Some(floor)));
                            prop_assert_eq!(weight, lex_w(0.0, owner, rule));
                            if let Some(child) = child {
                                prop_assert!(kind.is_none());
                                prop_assert_eq!(child, StackSymbolV2::category_entry_goal(owner));
                                prop_assert_eq!(next_state, WpdaState::PrefixDispatch { pos: 0, cur_bp: inner_bp });
                            } else {
                                prop_assert!(kind.is_some());
                                prop_assert_eq!(&next_state, &WpdaState::EnterLeadingChild { source_src_idx: owner, inner_bp });
                                let caller = WpdaGssNode { pos: 0, symbol: continuation };
                                let child_action = owned.step(&next_state, &gss, Some(&caller), 0, tokens, FrameCtx::EMPTY);
                                if !ranked {
                                    prop_assert_eq!(format!("{child_action:?}"), format!("{:?}", generated.step(&next_state, &gss, Some(&caller), 0, tokens, FrameCtx::EMPTY)));
                                }
                                let WpdaStepAction::Push { symbol, weight, new_state } = child_action else {
                                    return Err(TestCaseError::fail("leading child requires a second push"));
                                };
                                prop_assert_eq!(symbol, StackSymbolV2::category_entry_goal(owner));
                                prop_assert_eq!(weight, lex_one());
                                prop_assert_eq!(new_state, WpdaState::PrefixDispatch { pos: 0, cur_bp: inner_bp });
                            }
                        }
                    }
                }
            }
        }
    }
}
