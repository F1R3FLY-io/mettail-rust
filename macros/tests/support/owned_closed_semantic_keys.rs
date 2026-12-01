use std::any::Any;
use std::collections::BTreeMap;
use std::sync::Arc;

use mettail_prattail::wpda_owned::semantic_keys::OwnedSemanticKeys;
use mettail_prattail::wpda_walker::WpdaEngine;
use mettail_runtime::{Binder, FreeVar, OrdVar, Scope, Var};

use super::*;

mod fixture {
    mettail_macros::language! {
        name: OwnedClosedKeys,
        options { emit_tests: false, emit_simulator: false, emit_blockly: false },
        types { Expr; View; },
        terms {
            Atom . |- "A" : Expr;
            Pair . left:Expr, right:Expr |- "(" left "," right ")" : Expr;
            Single . ^x.body:[Expr -> Expr] |- "single" "(" x ":" body ")" : Expr;
            Many . ^[xs].body:[Expr* -> Expr] |- "many" "(" xs.*sep(",") ":" body ")" : Expr;
            Maybe . *opt(^x.body:[Expr -> Expr]) |- "maybe" *opt("(" x ":" body ")") : Expr;
            List . values:Vec(Expr) |- "[" values.*sep(",") "]" : Expr;
            Bag . values:HashBag(Expr) |- "bag" "[" values.*sep(",") "]" : Expr;
            Set . values:HashSet(Expr) |- "set" "[" values.*sep(",") "]" : Expr;
            Map . values:HashMap(Expr, Expr) |- "map" "[" values.*sep(",") "]" : Expr;
            Lift . value:Expr |- value : View;
        },
        equations {},
        rewrites {},
    }
}

struct SourceFixture {
    rows: BTreeMap<String, (core::RuntimeSourceOrigin, core::RuntimeSourceHead)>,
    variable: core::RuntimeSourceOrigin,
}

impl SourceFixture {
    fn action(
        &self,
        label: &str,
        arguments: Vec<core::RuntimeSourceArgument>,
        fields: Vec<core::RuntimeSourceField>,
    ) -> core::RuntimeSource {
        let (origin, head) = &self.rows[label];
        core::RuntimeSource::new(core::RuntimeSourceNode {
            origin: origin.clone(),
            kind: core::RuntimeSourceKind::Action {
                head: *head,
                arguments,
                fields,
                reduction: None,
                native_value: None,
            },
        })
    }

    fn variable(&self, variable: FreeVar<String>) -> core::RuntimeSource {
        let syntax = core::DynamicValue::NativeVariable {
            category: self.variable.category,
            variable,
        };
        core::RuntimeSource::new(core::RuntimeSourceNode {
            origin: self.variable.clone(),
            kind: core::RuntimeSourceKind::Leaf { value: syntax.clone(), syntax },
        })
    }

    fn terms(&self, label: &str, children: Vec<core::RuntimeSource>) -> core::RuntimeSource {
        let fields = (0..children.len())
            .map(|index| core::RuntimeSourceField::Value { path: vec![index] })
            .collect();
        let arguments = children
            .into_iter()
            .enumerate()
            .map(|(index, child)| core::RuntimeSourceArgument {
                path: vec![index],
                payload: core::RuntimeSourcePayload::Term(child),
            })
            .collect();
        self.action(label, arguments, fields)
    }

    fn scope(
        &self,
        label: &str,
        variables: Vec<FreeVar<String>>,
        body: core::RuntimeSource,
        multiple: bool,
        optional: Option<bool>,
    ) -> core::RuntimeSource {
        let binder = if optional.is_some() {
            vec![0, 0]
        } else {
            vec![0]
        };
        let body_path = if optional.is_some() {
            vec![0, 1]
        } else {
            vec![1]
        };
        let mut arguments = Vec::new();
        if let Some(present) = optional {
            arguments.push(core::RuntimeSourceArgument {
                path: vec![0],
                payload: core::RuntimeSourcePayload::Optional { present },
            });
        }
        if optional != Some(false) {
            arguments.push(core::RuntimeSourceArgument {
                path: binder.clone(),
                payload: core::RuntimeSourcePayload::Binder {
                    names: variables
                        .iter()
                        .map(|v| v.pretty_name.clone().unwrap())
                        .collect(),
                    variables,
                    depth: 0,
                    raw: None,
                },
            });
            arguments.push(core::RuntimeSourceArgument {
                path: body_path.clone(),
                payload: core::RuntimeSourcePayload::Term(body),
            });
        }
        self.action(
            label,
            arguments,
            vec![core::RuntimeSourceField::Scope {
                binder,
                body: body_path,
                multiple,
                optional: optional.is_some(),
            }],
        )
    }

    fn map_pair(&self, children: Vec<core::RuntimeSource>) -> core::RuntimeSource {
        let mut origin = self.rows["Map"].0.clone();
        origin.engine_rule = None;
        origin.production = None;
        origin.authored = None;
        let syntax = core::DynamicValue::Sequence(
            children
                .into_iter()
                .map(|source| core::DynamicValue::Source {
                    source,
                    projection: core::RuntimeSourceProjection::Syntax,
                })
                .collect(),
        );
        core::RuntimeSource::new(core::RuntimeSourceNode {
            origin,
            kind: core::RuntimeSourceKind::Leaf { value: syntax.clone(), syntax },
        })
    }

    fn collection(
        &self,
        label: &str,
        kind: core::CollectionKind,
        children: Vec<core::RuntimeSource>,
    ) -> core::RuntimeSource {
        let mut origin = self.rows[label].0.clone();
        origin.engine_rule = None;
        origin.production = None;
        origin.authored = None;
        let order: Vec<_> = (0..children.len()).collect();
        let child = core::RuntimeSource::new(core::RuntimeSourceNode {
            origin,
            kind: core::RuntimeSourceKind::Collection {
                kind,
                items: children,
                syntax_order: order.clone(),
                value_order: order,
            },
        });
        self.terms(label, vec![child])
    }
}

fn with_keys(test: impl FnOnce(&SourceFixture, &OwnedSemanticKeys)) {
    let metadata = fixture::OwnedClosedKeysLanguage.metadata();
    assert!(metadata.generated_semantic_artifacts_v1().is_none());
    let semantic_refusal = metadata
        .generated_semantic_artifact_refusal_v1()
        .expect("the full Set/Map semantic export must retain its refusal");
    assert!(semantic_refusal.contains("Expr::Set"), "{semantic_refusal}");
    let bytes = metadata.generated_grammar_core_v1().unwrap_or_else(|| {
        panic!(
            "GrammarCore artifact unavailable: {}",
            metadata
                .generated_grammar_core_refusal_v1()
                .unwrap_or("the generator supplied no refusal reason")
        )
    });
    let grammar: core::GrammarCoreV1 =
        postcard::from_bytes(bytes).expect("generated GrammarCore bytes must decode exactly");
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
    let fingerprint = grammar.fingerprint().unwrap();
    let host = FixtureHost(fingerprint);
    let parser = core::RuntimeParser::new(
        &grammar,
        &image,
        RUNTIME_COMPILER_ABI,
        RUNTIME_UNICODE_ABI,
        &host,
    )
    .unwrap();
    let session = parser.lexical_session("A").unwrap();
    let source = OwnedTokenSource::from_admitted_session(
        &session,
        SourceAdapterLimits {
            nodes: 1024,
            edges: 4096,
            text_bytes: 65536,
        },
    )
    .unwrap();
    let keys =
        OwnedSemanticKeys::new(&source, &descriptors).expect("original closed source profile");
    let rows = grammar
        .productions
        .iter()
        .map(|production| {
            let category = &grammar
                .categories
                .iter()
                .find(|category| category.id == production.result)
                .unwrap()
                .name;
            let (engine_category, engine_rule) =
                descriptors.label_index[&(category.clone(), production.label.clone())];
            (
                production.label.clone(),
                (
                    core::RuntimeSourceOrigin {
                        grammar_fingerprint: fingerprint,
                        category: production.result,
                        engine_category,
                        engine_rule: Some(engine_rule),
                        production: Some(production.id),
                        authored: production.authored,
                        span: core::SourceSpan::default(),
                    },
                    core::RuntimeSourceHead::Constructor(production.constructor),
                ),
            )
        })
        .collect();
    let (engine_category, engine_rule) = descriptors.label_index[&("Expr".into(), "EVar".into())];
    let variable = core::RuntimeSourceOrigin {
        grammar_fingerprint: fingerprint,
        category: grammar
            .categories
            .iter()
            .find(|category| category.name == "Expr")
            .unwrap()
            .id,
        engine_category,
        engine_rule: Some(engine_rule),
        production: None,
        authored: None,
        span: core::SourceSpan::default(),
    };
    test(&SourceFixture { rows, variable }, &keys);
}

fn owned(source: core::RuntimeSource) -> Arc<dyn Any + Send + Sync> {
    let origin = &source.node().origin;
    let syntax = core::DynamicValue::Source {
        source: source.clone(),
        projection: core::RuntimeSourceProjection::Syntax,
    };
    Arc::new(OwnedTerm {
        category: origin.engine_category,
        production: origin.production,
        span: origin.span,
        source: Some(source),
        value: syntax.clone(),
        syntax,
    })
}

fn typed(value: fixture::Expr) -> Arc<dyn Any + Send + Sync> {
    Arc::new(value)
}

fn variable(value: FreeVar<String>) -> fixture::Expr {
    fixture::Expr::EVar(OrdVar(Var::Free(value)))
}

proptest::proptest! {
    #![proptest_config(proptest::test_runner::Config::with_cases(64))]

    #[test]
    fn generated_owned_closed_semantic_keys(
        seed in 0u32..1000,
        count in 0usize..5,
        reverse in proptest::bool::ANY,
        present in proptest::bool::ANY,
    ) {
        with_keys(|fixture, keys| {
            use fixture::Expr;
            let x = FreeVar::fresh_named(format!("x{seed}"));
            let y = FreeVar::fresh_named(format!("y{seed}"));
            let z = FreeVar::fresh_named(format!("z{seed}"));
            let shared = fixture.variable(x.clone());
            let closed = fixture.scope("Single", vec![x.clone()], shared.clone(), false, None);
            let open = fixture.scope("Single", vec![y.clone()], shared.clone(), false, None);
            let alpha = fixture.scope("Single", vec![z.clone()], fixture.variable(z.clone()), false, None);
            let closed_t = Expr::Single(Scope::new(Binder(x.clone()), Arc::new(variable(x.clone()))));
            let open_t = Expr::Single(Scope::new(Binder(y.clone()), Arc::new(variable(x.clone()))));
            let alpha_t = Expr::Single(Scope::new(Binder(z.clone()), Arc::new(variable(z.clone()))));
            let mut names: Vec<_> = (0..count).map(|index| FreeVar::fresh_named(format!("m{seed}_{index}"))).collect();
            if reverse { names.reverse(); }
            let selected = names.last().cloned().unwrap_or_else(|| x.clone());
            let many = fixture.scope("Many", names.clone(), fixture.variable(selected.clone()), true, None);
            let many_t = Expr::Many(Scope::new(names.iter().cloned().map(Binder).collect::<Vec<_>>(), Arc::new(variable(selected))));
            let nested = fixture.scope("Single", vec![x.clone()],
                fixture.scope("Many", Vec::new(), shared.clone(), true, None), false, None);
            let nested_t = Expr::Single(Scope::new(Binder(x.clone()),
                Arc::new(Expr::Many(Scope::new(Vec::<Binder<String>>::new(), Arc::new(variable(x.clone())))))));
            let maybe = fixture.scope("Maybe", vec![x.clone()], shared.clone(), false, Some(present));
            let maybe_t = Expr::Maybe(present.then(|| Scope::new(Binder(x.clone()), Arc::new(variable(x.clone())))));
            let mut children = vec![closed.clone(), open.clone(), closed.clone()];
            let mut typed_children = vec![closed_t.clone(), open_t.clone(), closed_t.clone()];
            if reverse { children.reverse(); typed_children.reverse(); }
            let list = fixture.collection("List", core::CollectionKind::List, children.clone());
            let list_t = Expr::List(typed_children.clone());
            let bag = fixture.collection("Bag", core::CollectionKind::Bag, children.clone());
            let bag_t = Expr::Bag(typed_children.clone().into_iter().collect());
            let set_children = vec![closed.clone(), open.clone()];
            let set_t = Expr::Set(vec![closed_t.clone(), open_t.clone()].into_iter().collect());
            let set = fixture.collection("Set", core::CollectionKind::Set, set_children);
            let mut map_pairs = vec![
                (closed.clone(), many.clone(), closed_t.clone(), many_t.clone()),
                (open.clone(), closed.clone(), open_t.clone(), closed_t.clone()),
            ];
            map_pairs.truncate(count.min(2));
            if reverse { map_pairs.reverse(); }
            let map_t = Expr::Map(map_pairs.iter().map(|(_, _, key, value)| (key.clone(), value.clone())).collect());
            let map = fixture.collection("Map", core::CollectionKind::Map,
                map_pairs.into_iter().map(|(key, value, _, _)| fixture.map_pair(vec![key, value])).collect());
            let pair = fixture.terms("Pair", vec![closed.clone(), many.clone()]);
            let pair_t = Expr::Pair(Arc::new(closed_t.clone()), Arc::new(many_t.clone()));
            let lift = fixture.terms("Lift", vec![closed.clone()]);
            let mut rows: Vec<(Arc<dyn Any + Send + Sync>, Arc<dyn Any + Send + Sync>)> = vec![
                (owned(shared), typed(variable(x))),
                (owned(closed.clone()), typed(closed_t.clone())),
                (owned(open), typed(open_t)),
                (owned(alpha), typed(alpha_t)),
                (owned(many), typed(many_t)),
                (owned(nested), typed(nested_t)),
                (owned(maybe), typed(maybe_t)),
                (owned(list), typed(list_t)),
                (owned(bag), typed(bag_t)),
                (owned(set), typed(set_t)),
                (owned(map), typed(map_t)),
                (owned(pair), typed(pair_t)),
                (owned(lift), Arc::new(fixture::View::Lift(Arc::new(closed_t)))),
                (owned(fixture.action("Atom", Vec::new(), Vec::new())), typed(Expr::Atom)),
            ];
            let ordinary = fixture.rows["Atom"].clone();
            let syntax = core::DynamicValue::Term(Box::new(core::DynamicTerm {
                category: ordinary.0.category,
                constructor: match ordinary.1 { core::RuntimeSourceHead::Constructor(id) => id, _ => unreachable!() },
                fields: Vec::new(), span: core::SourceSpan::default(),
            }));
            rows.push((Arc::new(OwnedTerm {
                source: None, category: ordinary.0.engine_category, production: ordinary.0.production,
                value: syntax.clone(), syntax, span: core::SourceSpan::default(),
            }), typed(Expr::Atom)));
            for capacity in [0, 1, 64] {
                let mut actual_cache = mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(capacity);
                let mut expected_cache = mettail_runtime::exact_semantic_key::ContentKeyCache::with_max_entries(capacity);
                let mut observed = Vec::new();
                let mut expected = Vec::new();
                for (actual, original) in &rows {
                    let actual_key = keys.content_key(actual, &mut actual_cache).unwrap().unwrap();
                    let expected_key = fixture::OwnedClosedKeysWpdaEngine.semantic_content_key(original, &mut expected_cache).unwrap().unwrap();
                    assert_eq!(actual_key.as_bytes(), expected_key.as_bytes());
                    assert_eq!(Some(actual_key.as_bytes().to_vec()), fixture::OwnedClosedKeysWpdaEngine.semantic_fingerprint(original));
                    assert_eq!(actual_key, keys.content_key(actual, &mut actual_cache).unwrap().unwrap());
                    observed.push(actual_key);
                    expected.push(expected_key);
                }
                assert_eq!(observed[1], observed[3]);
                assert_ne!(observed[1], observed[2]);
                observed.sort();
                observed.dedup();
                expected.sort();
                expected.dedup();
                assert_eq!(observed, expected);
            }
            let mut cache = mettail_runtime::exact_semantic_key::ContentKeyCache::default();
            let key = keys.content_key(&rows[5].0, &mut cache).unwrap().unwrap();
            let mut exact = mettail_runtime::exact_semantic_key::ContentKeyCache::with_limits(64, key.len());
            assert_eq!(key, keys.content_key(&rows[5].0, &mut exact).unwrap().unwrap());
            let mut short = mettail_runtime::exact_semantic_key::ContentKeyCache::with_limits(64, key.len() - 1);
            assert!(matches!(keys.content_key(&rows[5].0, &mut short),
                Err(mettail_runtime::exact_semantic_key::ContentKeyCacheError::KeyBytesExhausted { .. })));
            assert!(short.is_empty());
            for malformed in [
                fixture.map_pair(Vec::new()),
                fixture.map_pair(vec![closed.clone()]),
                fixture.map_pair(vec![closed.clone(), closed.clone(), closed.clone()]),
                closed.clone(),
            ] {
                let invalid = owned(fixture.collection("Map", core::CollectionKind::Map, vec![malformed]));
                let mut cache = mettail_runtime::exact_semantic_key::ContentKeyCache::default();
                assert!(matches!(keys.content_key(&invalid, &mut cache),
                    Err(mettail_runtime::exact_semantic_key::ContentKeyCacheError::ConstructionInvariant)));
                assert!(cache.is_empty());
            }
            for fault in 0..3 {
                let (mut origin, mut head) = fixture.rows["Atom"].clone();
                match fault {
                    0 => head = core::RuntimeSourceHead::Lam { domain: origin.category },
                    1 => origin.production = None,
                    _ => origin.authored = None,
                }
                let invalid = owned(core::RuntimeSource::new(core::RuntimeSourceNode {
                    origin, kind: core::RuntimeSourceKind::Action {
                        head, arguments: Vec::new(), fields: Vec::new(), reduction: None, native_value: None,
                    },
                }));
                let mut cache = mettail_runtime::exact_semantic_key::ContentKeyCache::default();
                assert!(matches!(keys.content_key(&invalid, &mut cache),
                    Err(mettail_runtime::exact_semantic_key::ContentKeyCacheError::ConstructionInvariant)));
                assert!(cache.is_empty());
            }
        });
    }
}
