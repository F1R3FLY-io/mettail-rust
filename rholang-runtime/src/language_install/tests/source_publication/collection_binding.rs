use super::*;
use mettail_prattail::runtime_backend::{
    compile_parser_image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI,
};
use mettail_prattail::wpda_owned::actions::{OwnedActionProvider, OwnedTerm};
use mettail_prattail::wpda_owned::engine::OwnedEngineActions;
use mettail_prattail::wpda_owned::semantic_keys::OwnedSemanticKeys;
use mettail_prattail::wpda_owned::source::{OwnedTokenSource, SourceAdapterLimits};
use mettail_prattail::wpda_rule_analysis::authored_descriptors::{
    derive_authored_descriptors, DescriptorOptions, OwnedWpdaDescriptors,
};
use mettail_prattail::wpda_rule_analysis::authored_synthesis::{
    derive_authored_rules, AuthoredSynthesisEvent,
};
use mettail_prattail::wpda_rule_analysis::synthetic::SyntheticRole;
use mettail_prattail::wpda_runtime::{
    ActionArg, ActionContext, ActionInvocationError, SemanticBuilder, WpdaTokenSource,
};
use std::convert::Infallible;

type Policy = for<'a> fn(AuthoredSynthesisEvent<'a>) -> Result<(), Infallible>;

fn fixture_value(kind: CollectionKind, heterogeneous: bool) -> RhoValue {
    let (name, carrier) = match kind {
        CollectionKind::List => ("list", l([s("vec"), s("Expr")])),
        CollectionKind::Bag => ("bag", l([s("bag"), s("Expr")])),
        CollectionKind::Set => ("set", l([s("set"), s("Expr")])),
        CollectionKind::Map => {
            ("map", l([s("map"), s(if heterogeneous { "Name" } else { "Expr" }), s("Expr")]))
        },
        CollectionKind::PathMap => unreachable!(),
    };
    m([
        ("mettail", s("language/3")),
        ("name", s("GeneratedCollectionBinding")),
        (
            "types",
            l([
                s("Expr"),
                s("Name"),
                m([
                    ("name", s("Items")),
                    ("carrier", carrier),
                    ("admits_variables", RhoValue::Boolean(false)),
                    (
                        "collection",
                        m([
                            ("kind", s(name)),
                            ("open", s("[items")),
                            ("close", s("]")),
                            ("sep", s(",")),
                            ("key_val_sep", s(":")),
                        ]),
                    ),
                ]),
            ]),
        ),
        (
            "terms",
            l([
                m([
                    ("label", s("Atom")),
                    ("category", s("Expr")),
                    ("syntax", l([l([s("lit"), s("a")])])),
                ]),
                m([
                    ("label", s("Other")),
                    ("category", s("Expr")),
                    ("syntax", l([l([s("lit"), s("b")])])),
                ]),
                m([
                    ("label", s("NameAtom")),
                    ("category", s("Name")),
                    ("syntax", l([l([s("lit"), s("n")])])),
                ]),
                m([
                    ("label", s("NameOther")),
                    ("category", s("Name")),
                    ("syntax", l([l([s("lit"), s("m")])])),
                ]),
            ]),
        ),
    ])
}

fn with_provider<T>(
    fixture: &Fixture,
    test: impl FnOnce(
        &OwnedTokenSource<'_, '_, '_, '_>,
        &OwnedWpdaDescriptors<Policy>,
        &OwnedActionProvider<'_, '_, '_, '_, '_>,
    ) -> T,
) -> T {
    let grammar = &fixture.installed.language_core().grammar;
    let occurrences: Vec<_> = grammar
        .wpda_original_occurrences
        .as_ref()
        .unwrap()
        .iter()
        .map(|id| id.0 as usize)
        .collect();
    let policy: Policy = |_| Ok(());
    let synthesis = derive_authored_rules(grammar, &occurrences, policy).unwrap();
    let mut descriptors = derive_authored_descriptors(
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
    .unwrap();
    let image = compile_parser_image(grammar).unwrap();
    let host = PublicationHost(grammar.fingerprint().unwrap());
    let parser =
        RuntimeParser::new(grammar, &image, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI, &host)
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
    let provider = OwnedActionProvider::new(&source, &descriptors, |_| Ok(())).unwrap();
    let result = test(&source, &descriptors, &provider);
    drop(provider);
    let (category, rule) = coordinate(&descriptors);
    descriptors.synthesis.per_category[category as usize][rule as usize].synthetic_role = None;
    assert!(OwnedActionProvider::new(&source, &descriptors, |_| Ok(())).is_err());
    descriptors.synthesis.per_category[category as usize][rule as usize].synthetic_role =
        Some(SyntheticRole::Apply);
    assert!(OwnedActionProvider::new(&source, &descriptors, |_| Ok(())).is_err());
    result
}

fn parsed_term(fixture: &Fixture, input: &str, category: &str) -> OwnedTerm {
    let source = fixture.source(&[RuntimeTemplatePiece::Text(input.into())], &[], category);
    let origin = &source.node().origin;
    OwnedTerm {
        category: origin.engine_category,
        production: origin.production,
        syntax: DynamicValue::Source {
            source: source.clone(),
            projection: RuntimeSourceProjection::Syntax,
        },
        value: DynamicValue::Source {
            source: source.clone(),
            projection: RuntimeSourceProjection::Value,
        },
        span: origin.span,
        source: Some(source),
    }
}

fn argument(term: &OwnedTerm) -> ActionArg {
    ActionArg::Term {
        value: Arc::new(term.clone()),
        type_name: std::any::type_name::<OwnedTerm>(),
    }
}

fn coordinate(descriptors: &OwnedWpdaDescriptors<Policy>) -> (u16, u16) {
    descriptors
        .synthesis
        .per_category
        .iter()
        .enumerate()
        .find_map(|(category, rows)| {
            rows.iter()
                .position(|row| row.synthetic_role == Some(SyntheticRole::Collection))
                .map(|rule| (category as u16, rule as u16))
        })
        .unwrap()
}

fn invoke(
    provider: &OwnedActionProvider<'_, '_, '_, '_, '_>,
    source: &OwnedTokenSource<'_, '_, '_, '_>,
    category: u16,
    rule: u16,
    args: Vec<ActionArg>,
    entries: Vec<ActionArg>,
) -> (Result<(), ActionInvocationError>, Option<OwnedTerm>, usize) {
    let mut builder = SemanticBuilder::new();
    builder.adopt_collection_stack(vec![entries]);
    let result = provider.execute_action_with_context(
        category,
        rule,
        &mut builder,
        args,
        ActionContext {
            source_positions: Some((0, source.next_pos(0, 0).unwrap() as u32)),
            result_category: Some(category),
        },
    );
    let remaining = builder.collection_stack_len();
    (result, builder.take_result::<OwnedTerm>(), remaining)
}

fn entries(
    items: &[OwnedTerm],
    map: bool,
    projection: RuntimeSourceProjection,
) -> Vec<DynamicValue> {
    let field = |item: &OwnedTerm| match projection {
        RuntimeSourceProjection::Syntax => item.syntax.clone(),
        RuntimeSourceProjection::Value => item.value.clone(),
        _ => unreachable!(),
    };
    if map {
        items
            .chunks_exact(2)
            .map(|pair| DynamicValue::Sequence(vec![field(&pair[0]), field(&pair[1])]))
            .collect()
    } else {
        items.iter().map(field).collect()
    }
}

fn malformed(term: &OwnedTerm) -> DynamicValue {
    DynamicValue::Source {
        source: RuntimeSource::new(RuntimeSourceNode {
            origin: term.source.as_ref().unwrap().node().origin.clone(),
            kind: RuntimeSourceKind::Action {
                head: RuntimeSourceHead::Constructor(ConstructorId(0)),
                arguments: vec![],
                fields: vec![RuntimeSourceField::Value { path: vec![99] }],
                native_value: None,
                reduction: None,
            },
        }),
        projection: RuntimeSourceProjection::Syntax,
    }
}

/// Regression for the double classification of a declared map whose key and
/// value categories are equal. The binder classifier and the collection
/// classifier both claimed the generated Class-5 rule, so the shared WPDA
/// preparation refused the language with "synthetic source observation
/// mismatch". The rule must have one classifier: the collection classifier.
#[test]
fn generated_homogeneous_map_rule_has_only_the_collection_classifier() {
    let fixture = Fixture::from_value(fixture_value(CollectionKind::Map, false));
    let key = parsed_term(&fixture, "a", "Expr");
    let value = parsed_term(&fixture, "b", "Expr");
    with_provider(&fixture, |source, descriptors, provider| {
        let (category, rule) = coordinate(descriptors);
        let signature = provider
            .action_signature(category, rule)
            .expect("the homogeneous Map rule is an admitted collection action");
        assert_eq!(signature.arity, 1);
        assert_eq!(signature.expected_input_cats, &[u16::MAX]);
        assert_eq!(signature.output_cat, category);
        let (result, term, remaining) = invoke(
            provider,
            source,
            category,
            rule,
            vec![ActionArg::CollectionId(0)],
            vec![argument(&key), argument(&value)],
        );
        result.expect("the collection action accepts one key and value pair");
        assert_eq!(remaining, 0);
        let term = term.expect("complete homogeneous Map result");
        let node = term
            .source
            .as_ref()
            .expect("the collection result retains its source")
            .node();
        assert!(matches!(
            &node.kind,
            RuntimeSourceKind::Action {
                head: RuntimeSourceHead::Collection { kind: CollectionKind::Map },
                ..
            }
        ));
    });
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_collection_source_binding_preserves_admitted_row(
        selector in 0usize..4, width in 0usize..5, reverse in any::<bool>(), heterogeneous in any::<bool>(),
    ) {
        let kind = [CollectionKind::List, CollectionKind::Bag, CollectionKind::Set, CollectionKind::Map][selector];
        let map = kind == CollectionKind::Map;
        let count = if map { width.min(2) } else { width };
        let fixture = Fixture::from_value(fixture_value(kind, map && heterogeneous));
        let a = parsed_term(&fixture, "a", "Expr");
        let b = parsed_term(&fixture, "b", "Expr");
        let keys = if map && heterogeneous {
            vec![parsed_term(&fixture, "n", "Name"), parsed_term(&fixture, "m", "Name")]
        } else { vec![a.clone(), b.clone()] };
        let mut indices: Vec<_> = (0..count).collect();
        if reverse { indices.reverse(); }
        let mut items = Vec::new();
        for &ordinal in &indices {
            let index = ordinal % 2;
            if map { items.push(keys[index].clone()); }
            items.push(if index == 0 { a.clone() } else { b.clone() });
        }
        with_provider(&fixture, |source, descriptors, provider| {
            let (category, rule) = coordinate(descriptors);
            let signature = provider.action_signature(category, rule).unwrap();
            assert_eq!(signature.arity, 1);
            assert_eq!(signature.expected_input_cats, &[u16::MAX]);
            assert_eq!(signature.output_cat, category);
            let (result, term, remaining) = invoke(provider, source, category, rule,
                vec![ActionArg::CollectionId(0)], items.iter().map(argument).collect());
            result.unwrap();
            assert_eq!(remaining, 0);
            let term = term.expect("complete generated collection result");
            assert_eq!(term.category, category);
            assert_eq!(term.production, None);
            let node = term.source.as_ref().unwrap().node();
            assert_eq!(node.origin.engine_category, category);
            assert_eq!(node.origin.engine_rule, Some(rule));
            assert_eq!(node.origin.production, None);
            assert_eq!(node.origin.authored, None);
            let RuntimeSourceKind::Action { head, arguments, fields, native_value, reduction } = &node.kind else { panic!("collection action") };
            assert_eq!(*head, RuntimeSourceHead::Collection { kind });
            assert_eq!(fields, &[RuntimeSourceField::Value { path: vec![0] }]);
            assert_eq!(arguments.len(), 1);
            assert_eq!(arguments[0].path, vec![0]);
            assert!(native_value.is_none() && reduction.is_none());
            let RuntimeSourcePayload::Term(collection) = &arguments[0].payload else { panic!("one collection field") };
            let RuntimeSourceKind::Collection { kind: actual, items: retained, syntax_order, value_order } = &collection.node().kind else { panic!("normalized collection") };
            assert_eq!(*actual, kind);
            assert_eq!(retained.len(), count);
            for (index, source) in retained.iter().enumerate() {
                if map {
                    let RuntimeSourceKind::Leaf { syntax, value } = &source.node().kind else { panic!("shared ordered source pair") };
                    for projected in [syntax, value] {
                        let DynamicValue::Sequence(pair) = projected else { panic!("exact pair") };
                        assert_eq!(pair.len(), 2);
                        for (actual, expected) in pair.iter().zip(&items[index * 2..index * 2 + 2]) {
                            let DynamicValue::Source { source: actual, .. } = actual else { panic!("shared field source") };
                            assert!(std::ptr::eq(actual.node(), expected.source.as_ref().unwrap().node()));
                        }
                    }
                } else {
                    assert!(std::ptr::eq(source.node(), items[index].source.as_ref().unwrap().node()));
                }
            }
            for (projection, actual_order) in [(RuntimeSourceProjection::Syntax, syntax_order), (RuntimeSourceProjection::Value, value_order)] {
                let (expected, order) = DynamicValue::collection_with_order(kind, entries(&items, map, projection)).unwrap();
                assert_eq!(*actual_order, order);
                let selected = DynamicValue::Source { source: collection.clone(), projection };
                assert_eq!(selected.semantic_key().unwrap(), expected.semantic_key().unwrap());
                assert!(DynamicValue::Source { source: term.source.as_ref().unwrap().clone(), projection }.semantic_key().is_ok());
            }
            let keys = OwnedSemanticKeys::new(source, descriptors).unwrap();
            let owner: Arc<dyn std::any::Any + Send + Sync> = Arc::new(term.clone());
            let mut cache = mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(32);
            let first = keys.content_key(&owner, &mut cache).unwrap().unwrap();
            assert_eq!(Some(first), keys.content_key(&owner, &mut cache).unwrap());
        });
        if !map || !heterogeneous {
            let inner = indices.iter().map(|&ordinal| {
                let index = ordinal % 2;
                let value = if index == 0 { "a" } else { "b" };
                if map { format!("{value}:{value}") } else { value.into() }
            }).collect::<Vec<_>>().join(",");
            let input = format!("[items{inner}]");
            let value = fixture.text(&input, "Items");
            let source = fixture.source(&[RuntimeTemplatePiece::Text(input)], &[], "Items");
            prop_assert!(matches!(source.node().kind, RuntimeSourceKind::Action { head: RuntimeSourceHead::Collection { kind: actual }, .. } if actual == kind), "actual parser preserves the collection head");
            let image = fixture.installed.semantic_image().unwrap();
            let layout = image.stored_layouts.iter().position(|row| {
                matches!(row.origin, StoredLayoutOrigin::Generated { role: StoredLayoutRole::Literal, home, domain: None }
                    if fixture.installed.language_core().grammar.categories[home.0 as usize].name == "Items")
            }).unwrap();
            let mut work = 0;
            let mut cancel = || false;
            let mut budget = ReflectedCodecBudget::new(&mut work, WORK, BYTES, &mut cancel);
            let fingerprint = owner(&fixture.installed);
            let context = ReflectedPositionalContext::new(&fingerprint, &mut budget).unwrap();
            let head = context.head(&value, &mut budget).unwrap().unwrap();
            prop_assert_eq!(ReflectedStoredField::decode(head.label()), Some(ReflectedStoredField::Outer { layout: layout as u32 }));
            prop_assert_eq!(head.children().len(), 1);
            fixture.key(&value, image.stored_layouts[layout].result_sort);
        }
    }

    #[test]
    fn generated_collection_source_binding_refuses_incomplete_action(
        fault in 0usize..9, value_fault in any::<bool>(),
    ) {
        let fixture = Fixture::from_value(fixture_value(CollectionKind::Map, true));
        let key = parsed_term(&fixture, "n", "Name");
        let value = parsed_term(&fixture, "a", "Expr");
        with_provider(&fixture, |source, descriptors, provider| {
            let (category, rule) = coordinate(descriptors);
            let mut args = vec![ActionArg::CollectionId(0)];
            let mut terms = vec![key.clone(), value.clone()];
            match fault {
                0 => args.clear(),
                1 => args = vec![argument(&value)],
                2 => { terms.pop(); },
                3 => terms[0] = value.clone(),
                4 => terms[1] = key.clone(),
                5 => terms.extend([key.clone(), value.clone()]),
                6 => {
                    let bad = malformed(&value);
                    terms[1].source = None;
                    if value_fault { terms[1].value = bad; } else { terms[1].syntax = bad; }
                },
                7 => {},
                8 => {
                    let original = terms[1].source.as_ref().unwrap().node();
                    let mut origin = original.origin.clone();
                    origin.grammar_fingerprint[0] ^= 1;
                    terms[1].source = Some(RuntimeSource::new(RuntimeSourceNode {
                        origin,
                        kind: RuntimeSourceKind::Leaf {
                            syntax: terms[1].syntax.clone(),
                            value: terms[1].value.clone(),
                        },
                    }));
                },
                _ => unreachable!(),
            }
            let mut drained: Vec<_> = terms.iter().map(argument).collect();
            if fault == 7 { drained.push(ActionArg::Token { kind: mettail_prattail::automata::TokenKind::Ident, text: "x".into(), pos: 0, occurrence: None }); }
            let expected_normalizer_error = if matches!(fault, 5 | 6) {
                let syntax = DynamicValue::collection_with_order(CollectionKind::Map, entries(&terms, true, RuntimeSourceProjection::Syntax));
                let error = match syntax {
                    Err(error) => error,
                    Ok(_) => DynamicValue::collection_with_order(CollectionKind::Map, entries(&terms, true, RuntimeSourceProjection::Value)).unwrap_err(),
                };
                Some(ActionInvocationError::RuntimeSemantic(RuntimeError::from(error)))
            } else { None };
            let (result, term, remaining) = invoke(provider, source, category, rule, args, drained);
            if let Some(expected) = expected_normalizer_error { assert_eq!(result, Err(expected)); }
            assert!(term.is_none(), "refusal must not publish a partial collection");
            assert_eq!(remaining, usize::from(fault <= 1));
            if fault == 8 { assert_eq!(result, Err(ActionInvocationError::InvalidActionContext)); }
            if matches!(fault, 0 | 5 | 6 | 8) { assert!(result.is_err(), "original arity or normalizer error propagates"); }
            else { result.unwrap(); }
        });
    }
}
