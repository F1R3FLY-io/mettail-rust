use std::sync::Arc;

use mettail_prattail::wpda_owned::engine::OwnedEngineActions;
use mettail_prattail::wpda_owned::semantic_keys::OwnedSemanticKeys;
use mettail_prattail::wpda_rule_analysis::authored_descriptors::OwnedWpdaDescriptors;
use mettail_prattail::wpda_rule_analysis::authored_synthesis::AuthoredSynthesisEvent;
use mettail_prattail::wpda_rule_analysis::synthetic::SyntheticRole;
use mettail_prattail::wpda_runtime::{ActionArg, ActionContext, BinderHandle, SemanticBuilder};
use mettail_prattail::wpda_walker::WpdaEngine;
use proptest::prelude::*;

use super::*;

mod fixture {
    mettail_macros::language! {
        name: OwnedMultipleLambda,
        options { emit_tests: false, emit_simulator: false, emit_blockly: false },
        types { Expr; Name; },
        terms {
            A . |- "A" : Expr;
            Pair . left:Expr, right:Expr |- "pair" "(" left "," right ")" : Expr;
            Bind . ^x.body:[Expr -> Expr] |- "bind" "(" x ":" body ")" : Expr;
            N . |- "N" : Name;
        },
        equations {},
        rewrites {},
    }
}

type Policy = for<'a> fn(AuthoredSynthesisEvent<'a>) -> Result<(), Infallible>;

fn admit(_: AuthoredSynthesisEvent<'_>) -> Result<(), Infallible> {
    Ok(())
}

fn with_source<T>(
    input: &str,
    test: impl FnOnce(
        &core::GrammarCoreV1,
        &OwnedTokenSource<'_, '_, '_, '_>,
        &OwnedWpdaDescriptors<Policy>,
    ) -> T,
) -> T {
    let metadata = fixture::OwnedMultipleLambdaLanguage.metadata();
    let bytes = metadata.generated_grammar_core_v1().unwrap_or_else(|| {
        panic!(
            "GrammarCore unavailable: {}",
            metadata
                .generated_grammar_core_refusal_v1()
                .unwrap_or("no refusal reason")
        )
    });
    let grammar: core::GrammarCoreV1 = postcard::from_bytes(bytes).unwrap();
    let occurrences: Vec<_> = grammar
        .wpda_original_occurrences
        .as_ref()
        .unwrap()
        .iter()
        .map(|id| id.0 as usize)
        .collect();
    let synthesis = derive_authored_rules(&grammar, &occurrences, admit as Policy).unwrap();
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
    test(&grammar, &source, &descriptors)
}

fn parse(
    grammar: &core::GrammarCoreV1,
    source: &OwnedTokenSource<'_, '_, '_, '_>,
    descriptors: &OwnedWpdaDescriptors<Policy>,
) -> Vec<OwnedTerm> {
    let actions = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
    let keys = OwnedSemanticKeys::new(source, descriptors).unwrap();
    let absorption = derive_absorption_rows(grammar, descriptors).unwrap();
    let engine =
        OwnedWpdaEngine::new(descriptors, &actions, 0, &[], &absorption, |_| Ok(()), |_| Ok(()))
            .unwrap();
    let mut walker = WpdaWalker::new_for_category(engine, 0, 0);
    walker.run_to_end_of_input(10_000, source).unwrap();
    let result = walker.resolve_at_end_of_input(source);
    let WpdaResolveResult::Accepted { roots, .. } = result else {
        panic!("owned MLam parse: {result:?}")
    };
    let mut actual = Vec::new();
    let mut actual_keys = Vec::new();
    for root in roots {
        let terms = walker
            .realize_root_to_terms_with_weights(
                root,
                Some(16),
                RealizeRequestMode::BoundedEnumeration,
            )
            .unwrap();
        assert!(!terms.is_empty() && terms.len() < 16);
        for (term, weight) in terms {
            let mut cache =
                mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(32);
            actual_keys.push((
                keys.content_key(&term, &mut cache)
                    .unwrap()
                    .unwrap()
                    .as_bytes()
                    .to_vec(),
                weight,
            ));
            actual.push(term.downcast_ref::<OwnedTerm>().unwrap().clone());
        }
    }
    let mut original = WpdaWalker::new_for_category(fixture::OwnedMultipleLambdaWpdaEngine, 0, 0);
    original.run_to_end_of_input(10_000, source).unwrap();
    let result = original.resolve_at_end_of_input(source);
    let WpdaResolveResult::Accepted { roots, .. } = result else {
        panic!("original MLam parse: {result:?}")
    };
    let mut expected_keys = Vec::new();
    for root in roots {
        let terms = original
            .realize_root_to_terms_with_weights(
                root,
                Some(16),
                RealizeRequestMode::BoundedEnumeration,
            )
            .unwrap();
        assert!(!terms.is_empty() && terms.len() < 16);
        for (term, weight) in terms {
            let mut cache =
                mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(32);
            expected_keys.push((
                fixture::OwnedMultipleLambdaWpdaEngine
                    .semantic_content_key(&term, &mut cache)
                    .unwrap()
                    .unwrap()
                    .as_bytes()
                    .to_vec(),
                weight,
            ));
        }
    }
    actual_keys.sort();
    actual_keys.dedup();
    expected_keys.sort();
    expected_keys.dedup();
    assert!(!actual_keys.is_empty());
    assert_eq!(actual_keys, expected_keys);
    actual
}

fn check_scope(term: &OwnedTerm, names: &[String]) {
    let source = term.source.as_ref().unwrap();
    let node = source.node();
    assert_eq!(term.production, None);
    assert_eq!(node.origin.production, None);
    assert_eq!(node.origin.authored, None);
    assert!(node.origin.engine_rule.is_some());
    let core::RuntimeSourceKind::Action { head, arguments, fields, .. } = &node.kind else {
        panic!("expected the selected MLam action")
    };
    assert_eq!(*head, core::RuntimeSourceHead::MLam { domain: node.origin.category });
    assert_eq!(
        fields,
        &[core::RuntimeSourceField::Scope {
            binder: vec![0],
            body: vec![1],
            multiple: true,
            optional: false
        }]
    );
    let core::RuntimeSourcePayload::Binder { names: actual_names, variables, .. } =
        &arguments[0].payload
    else {
        panic!("expected the original binder payload")
    };
    assert_eq!(actual_names, names);
    let expected: Vec<_> = names
        .iter()
        .map(|name| core::native_variable::get_or_create_var(name))
        .collect();
    assert_eq!(variables, &expected);
    let core::RuntimeSourcePayload::Term(body) = &arguments[1].payload else {
        panic!("expected the original body source")
    };
    assert_eq!(body.node().origin.category, node.origin.category);
    for projection in [core::RuntimeSourceProjection::Syntax, core::RuntimeSourceProjection::Value]
    {
        let mut scopes = Vec::new();
        let mut bound = Vec::new();
        for event in source.view(projection) {
            match event.unwrap() {
                core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::Scope {
                    variables,
                    multiple,
                }) => {
                    assert!(multiple);
                    scopes.push(variables.to_vec());
                },
                core::RuntimeSourceViewEvent::Value(
                    core::RuntimeSourceViewValue::BoundVariable { variable, .. },
                ) => {
                    assert_eq!(variable.scope.0, 0);
                    bound.push(variable.binder.0 as usize);
                },
                _ => {},
            }
        }
        assert_eq!(scopes, vec![expected.clone()]);
        let expected_bound = if names.is_empty() {
            vec![]
        } else {
            vec![
                0,
                names
                    .iter()
                    .position(|name| Some(name) == names.last())
                    .unwrap(),
            ]
        };
        assert_eq!(bound, expected_bound);
    }
}

fn invoke(
    actions: &OwnedActionProvider<'_, '_, '_, '_, '_>,
    source: &OwnedTokenSource<'_, '_, '_, '_>,
    category: u16,
    rule: u16,
    args: Vec<ActionArg>,
) -> Option<OwnedTerm> {
    let mut builder = SemanticBuilder::new();
    let result = actions.execute_action_with_context(
        category,
        rule,
        &mut builder,
        args,
        ActionContext {
            source_positions: Some((0, source.next_pos(0, 0).unwrap() as u32)),
            result_category: Some(category),
        },
    );
    let term = builder.take_result::<OwnedTerm>();
    if result.is_err() {
        assert!(term.is_none());
    }
    term
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_owned_mlam_parse_preserves_original_scope(
        seed in 0u32..1000,
        order in proptest::collection::vec(0usize..4, 0..6),
        reverse in any::<bool>(),
    ) {
        let name = |n| format!("v{seed}_{n}");
        let mut generated: Vec<_> = order.into_iter().map(name).collect();
        if reverse { generated.reverse(); }
        let rows = [vec![], vec![name(0)], vec![name(0), name(1), name(0)], generated];
        for names in rows {
            let body = if names.is_empty() { "A".to_string() } else {
                format!("pair({},{})", names[0], names.last().unwrap())
            };
            let input = format!("^[{}].{{{body}}}", names.join(","));
            with_source(&input, |grammar, source, descriptors| {
                let terms = parse(grammar, source, descriptors);
                for term in terms { check_scope(&term, &names); }
            });
        }
    }

    #[test]
    fn generated_owned_mlam_refuses_wrong_body_and_role(seed in 0u32..1000, count in 0usize..6) {
        with_source("A", |grammar, source, descriptors| {
            let actions = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
            let &(home, rule) = &descriptors.label_index[&("Expr".into(), "MLamExpr".into())];
            assert_eq!(descriptors.synthesis.per_category[usize::from(home)][usize::from(rule)].synthetic_role, Some(SyntheticRole::MLam));
            let &(name_category, name_rule) = &descriptors.label_index[&("Name".into(), "N".into())];
            let keyword = |text: &str| ActionArg::Token {
                kind: mettail_prattail::automata::TokenKind::Fixed(text.to_owned()),
                text: text.to_owned(),
                pos: 0,
                occurrence: None,
            };
            let wrong = invoke(&actions, source, name_category, name_rule, vec![keyword("N")]).unwrap();
            let &(expr_category, atom_rule) = &descriptors.label_index[&("Expr".into(), "A".into())];
            let atom = invoke(&actions, source, expr_category, atom_rule, vec![keyword("A")]).unwrap();
            let term = |value: OwnedTerm| ActionArg::Term {
                value: Arc::new(value), type_name: std::any::type_name::<OwnedTerm>(),
            };
            let names: Vec<_> = (0..count).map(|i| format!("v{seed}_{i}")).collect();
            assert!(invoke(&actions, source, home, rule, vec![
                ActionArg::BinderScope(BinderHandle::new(names, 0)), term(wrong),
            ]).is_none());
            assert!(invoke(&actions, source, home, rule, vec![term(atom.clone()), term(atom)]).is_none());
            let keys = OwnedSemanticKeys::new(source, descriptors).unwrap();
            let parsed = parse(grammar, source, descriptors).pop().unwrap();
            let forged = core::RuntimeSource::new(core::RuntimeSourceNode {
                origin: core::RuntimeSourceOrigin { engine_rule: Some(rule), production: None, authored: None, ..parsed.source.as_ref().unwrap().node().origin.clone() },
                kind: core::RuntimeSourceKind::Action {
                    head: core::RuntimeSourceHead::Lam { domain: parsed.source.as_ref().unwrap().node().origin.category },
                    arguments: vec![], fields: vec![], reduction: None, native_value: None,
                },
            });
            let syntax = core::DynamicValue::Source { source: forged.clone(), projection: core::RuntimeSourceProjection::Syntax };
            let invalid: Arc<dyn std::any::Any + Send + Sync> = Arc::new(OwnedTerm { source: Some(forged), syntax: syntax.clone(), value: syntax, production: None, ..parsed });
            let mut cache = mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(32);
            assert!(keys.content_key(&invalid, &mut cache).is_err());
            assert!(cache.is_empty());
            assert!(OwnedActionProvider::new(source, descriptors, |_| Err(mettail_prattail::wpda_owned::actions::OwnedActionBuildError::Source("denied".into()))).is_err());
        });
    }
}
