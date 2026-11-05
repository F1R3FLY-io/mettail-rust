use mettail_grammar_core::rewrite_family::{
    RewriteGraphDeclaration as Declaration, RewriteGraphError as Error,
    RewriteGraphRegistry as Registry,
};
use mettail_grammar_core::CanonicalValue as Value;
use proptest::prelude::*;
use std::collections::{BTreeMap, BTreeSet};

fn text(value: &str) -> Value {
    Value::String(value.into())
}

fn tagged(tag: &str, children: impl IntoIterator<Item = Value>) -> Value {
    Value::List(std::iter::once(text(tag)).chain(children).collect())
}

fn alias(mut value: Value, depth: usize) -> Value {
    for _ in 0..depth {
        value = tagged("rewrite", [value]);
    }
    value
}

fn rename_type(value: &Value, prefix: &str) -> Value {
    match value {
        Value::String(name) => text(&format!("{prefix}{name}")),
        Value::List(values) => Value::List(
            std::iter::once(values[0].clone())
                .chain(values[1..].iter().map(|value| rename_type(value, prefix)))
                .collect(),
        ),
        _ => panic!("the strategy generates only type values"),
    }
}

fn oracle(ordinary: &[u8], declarations: &[(u8, u8)]) -> Option<Vec<(u8, usize)>> {
    let ordinary_set: BTreeSet<_> = ordinary.iter().copied().collect();
    let parents: BTreeMap<_, _> = declarations.iter().copied().collect();
    if ordinary_set.len() != ordinary.len()
        || parents.len() != declarations.len()
        || parents.keys().any(|name| ordinary_set.contains(name))
    {
        return None;
    }
    let mut output = Vec::new();
    for &(start, _) in declarations {
        let mut visited = BTreeSet::new();
        let mut current = start;
        while !ordinary_set.contains(&current) {
            if !visited.insert(current) {
                return None;
            }
            current = *parents.get(&current)?;
        }
        output.push((current, visited.len()));
    }
    if output
        .iter()
        .map(|(root, _)| root)
        .collect::<BTreeSet<_>>()
        .len()
        > 1
    {
        return None;
    }
    Some(output)
}

fn recursive_types() -> impl Strategy<Value = (Value, Value)> {
    prop_oneof![
        Just((text("P"), text("P"))),
        Just((text("N"), text("N"))),
        Just((text("Rewrite"), text("Rewrite"))),
        (1usize..=4).prop_map(|depth| (alias(text("P"), depth), text(&format!("R{depth}")))),
    ]
    .prop_recursive(5, 96, 3, |inner| {
        prop_oneof![
            (prop::sample::select(vec!["multi", "vec", "bag", "set"]), inner.clone()).prop_map(
                |(tag, (source, expected))| (tagged(tag, [source]), tagged(tag, [expected]))
            ),
            (prop::sample::select(vec!["arrow", "map", "pathmap"]), inner.clone(), inner).prop_map(
                |(tag, (left, expected_left), (right, expected_right))| {
                    (tagged(tag, [left, right]), tagged(tag, [expected_left, expected_right]))
                }
            ),
        ]
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    #[test]
    fn registry_admission_matches_independent_reachability(
        ordinary in prop::collection::vec(0u8..16, 0..4),
        declarations in prop::collection::vec((0u8..16, 0u8..18), 0..12),
        prefix in prop::sample::select(vec!["Sort", "Rewrite", "α", "λ"]),
    ) {
        let names: Vec<_> = (0..18).map(|id| format!("{prefix}_{id}")).collect();
        let ordinary_names: Vec<_> = ordinary.iter().map(|id| names[*id as usize].as_str()).collect();
        let source: Vec<_> = declarations.iter().map(|(name, endpoint)| Declaration {
            name: &names[*name as usize], endpoint: &names[*endpoint as usize],
        }).collect();
        let expected = oracle(&ordinary, &declarations);
        let actual = Registry::admit(&ordinary_names, &source);
        prop_assert_eq!(actual.is_ok(), expected.is_some());
        if let (Ok(registry), Some(expected)) = (actual, expected) {
            prop_assert_eq!(registry.graphs().len(), source.len());
            for ((observed, declaration), (root, level)) in registry.graphs().iter().zip(&source).zip(expected) {
                prop_assert_eq!(observed.declaration, *declaration);
                prop_assert_eq!(observed.root, names[root as usize].as_str());
                prop_assert_eq!(observed.level, level);
                prop_assert_eq!(registry.graph(declaration.name), Some(*observed));
                prop_assert_eq!(registry.root(), Some(observed.root));
            }
            if source.is_empty() {
                prop_assert_eq!(registry.root(), None);
            }
        }
    }

    #[test]
    fn declared_identity_survives_permutation_and_renaming(
        choices in prop::collection::vec(any::<u8>(), 1..16),
        rotation in any::<usize>(),
        reverse in any::<bool>(),
        prefix in "[a-zA-Z_][a-zA-Z0-9_]{0,12}",
    ) {
        let names: Vec<_> = (0..=choices.len()).map(|id| format!("{prefix}_{id}")).collect();
        let ordinary = [names[0].as_str()];
        let mut source: Vec<_> = choices.iter().enumerate().map(|(index, choice)| Declaration {
            name: &names[index + 1], endpoint: &names[(*choice as usize) % (index + 1)],
        }).collect();
        let original = Registry::admit(&ordinary, &source).unwrap();
        let expected: BTreeMap<_, _> = original.graphs().iter().map(|graph| (graph.declaration.name, *graph)).collect();
        let count = source.len();
        source.rotate_left(rotation % count);
        if reverse { source.reverse(); }
        let registry = Registry::admit(&ordinary, &source).unwrap();
        for (declaration, observed) in source.iter().zip(registry.graphs()) {
            prop_assert_eq!(observed.declaration, *declaration);
            prop_assert_eq!(*observed, expected[declaration.name]);
            prop_assert_eq!(registry.resolve_alias(declaration.endpoint), original.resolve_alias(declaration.endpoint));
            prop_assert_eq!(registry.normalize_type(&text(declaration.name)).unwrap(), text(declaration.name));
        }
        let renamed: Vec<_> = names.iter().map(|name| format!("renamed_{name}_尾")).collect();
        let renamed_ordinary = [renamed[0].as_str()];
        let renamed_source: Vec<_> = choices.iter().enumerate().map(|(index, choice)| Declaration {
            name: &renamed[index + 1], endpoint: &renamed[(*choice as usize) % (index + 1)],
        }).collect();
        let renamed_registry = Registry::admit(&renamed_ordinary, &renamed_source).unwrap();
        for (index, graph) in renamed_registry.graphs().iter().enumerate() {
            prop_assert_eq!(graph.level, original.graphs()[index].level);
            prop_assert_eq!(graph.root, renamed[0].as_str());
            prop_assert_eq!(
                renamed_registry.resolve_alias(graph.declaration.endpoint).map(str::to_owned),
                original.resolve_alias(original.graphs()[index].declaration.endpoint)
                    .map(|name| format!("renamed_{name}_尾")),
            );
        }
    }

    #[test]
    fn nested_aliases_follow_exact_declared_edges(depth in 1usize..18) {
        let names: Vec<_> = (0..=depth).map(|index| format!("Sort{index}")).collect();
        let ordinary = [names[0].as_str()];
        let declarations: Vec<_> = (1..=depth).map(|index| Declaration {
            name: &names[index], endpoint: &names[index - 1],
        }).collect();
        let registry = Registry::admit(&ordinary, &declarations).unwrap();
        for level in 1..=depth {
            let result = registry.normalize_type(&alias(text(&names[0]), level)).unwrap();
            prop_assert_eq!(result, text(&names[level]));
            prop_assert_eq!(registry.resolve_alias(&names[level - 1]), Ok(names[level].as_str()));
        }
        prop_assert_eq!(registry.normalize_type(&alias(text(&names[0]), depth + 1)), Err(Error::MissingAlias));
    }

    #[test]
    fn same_endpoint_graphs_keep_identity_and_refuse_implicit_choice(prefix in "[a-zA-Z]{1,12}") {
        let p = format!("{prefix}P");
        let r = format!("{prefix}R");
        let s = format!("{prefix}S");
        let ordinary = [p.as_str()];
        let declarations = [Declaration { name: &r, endpoint: &p }, Declaration { name: &s, endpoint: &p }];
        let registry = Registry::admit(&ordinary, &declarations).unwrap();
        prop_assert_eq!(registry.graphs().len(), 2);
        prop_assert_eq!(registry.graph(&r).unwrap().declaration.name, r.as_str());
        prop_assert_eq!(registry.graph(&s).unwrap().declaration.name, s.as_str());
        prop_assert_eq!(registry.resolve_alias(&p), Err(Error::AmbiguousAlias));
        prop_assert_eq!(registry.normalize_type(&alias(text(&p), 1)), Err(Error::AmbiguousAlias));
        prop_assert_eq!(registry.normalize_type(&text(&r)).unwrap(), text(&r));
        prop_assert_eq!(registry.normalize_type(&text(&s)).unwrap(), text(&s));
    }

    #[test]
    fn recursive_normalization_keeps_complete_structure(
        (source, expected) in recursive_types(),
        prefix in "[a-zA-Z_]{1,12}",
    ) {
        let ordinary = ["P", "N", "Rewrite"];
        let declarations = [
            Declaration { name: "R1", endpoint: "P" },
            Declaration { name: "R2", endpoint: "R1" },
            Declaration { name: "R3", endpoint: "R2" },
            Declaration { name: "R4", endpoint: "R3" },
        ];
        let registry = Registry::admit(&ordinary, &declarations).unwrap();
        let normalized = registry.normalize_type(&source).unwrap();
        prop_assert_eq!(&normalized, &expected);
        prop_assert_eq!(registry.normalize_type(&normalized).unwrap(), expected.clone());
        let legacy = Registry::admit(&["P", "N", "Rewrite", "R1", "R2", "R3", "R4"], &[]).unwrap();
        prop_assert_eq!(legacy.normalize_type(&expected).unwrap(), expected);
        prop_assert_eq!(
            registry.normalize_type(&alias(tagged("vec", [source.clone()]), 1)),
            Err(Error::StructuralAliasOperand),
        );
        let renamed_ordinary: Vec<_> = ordinary.iter().map(|name| format!("{prefix}{name}")).collect();
        let renamed_names: Vec<_> = declarations.iter().map(|graph| format!("{prefix}{}", graph.name)).collect();
        let renamed_endpoints: Vec<_> = declarations.iter().map(|graph| format!("{prefix}{}", graph.endpoint)).collect();
        let ordinary_refs: Vec<_> = renamed_ordinary.iter().map(String::as_str).collect();
        let renamed_declarations: Vec<_> = renamed_names.iter().zip(&renamed_endpoints)
            .map(|(name, endpoint)| Declaration { name, endpoint }).collect();
        let renamed = Registry::admit(&ordinary_refs, &renamed_declarations).unwrap();
        prop_assert_eq!(renamed.normalize_type(&rename_type(&source, &prefix)).unwrap(), rename_type(&normalized, &prefix));
        let mut reordered = declarations;
        reordered.reverse();
        prop_assert_eq!(Registry::admit(&ordinary, &reordered).unwrap().normalize_type(&source).unwrap(), normalized);
    }

    #[test]
    fn unrelated_invalid_graph_prevents_type_publication(missing in "Missing[a-z]{1,12}") {
        let declarations = [
            Declaration { name: "R", endpoint: "P" },
            Declaration { name: "Broken", endpoint: &missing },
        ];
        let result = Registry::admit(&["P"], &declarations)
            .and_then(|registry| registry.normalize_type(&alias(text("P"), 1)));
        prop_assert_eq!(result, Err(Error::MissingParent { graph: 1 }));
    }
}

#[test]
fn namespace_conflicts_and_cycles_have_no_registry() {
    assert_eq!(
        Registry::admit(&["P", "P"], &[]).unwrap_err(),
        Error::DuplicateOrdinary { first: 0, second: 1 }
    );
    let graph = Declaration { name: "R", endpoint: "P" };
    assert_eq!(
        Registry::admit(&["P"], &[graph, graph]).unwrap_err(),
        Error::DuplicateGraph { first: 0, second: 1 }
    );
    assert_eq!(
        Registry::admit(&["P", "R"], &[graph]).unwrap_err(),
        Error::NamespaceCollision { ordinary: 1, graph: 0 }
    );
    assert_eq!(
        Registry::admit(&["P"], &[Declaration { name: "R", endpoint: "R" }]).unwrap_err(),
        Error::Cycle { graph: 0 }
    );
    assert_eq!(
        Registry::admit(
            &["P"],
            &[
                Declaration { name: "R", endpoint: "S" },
                Declaration { name: "S", endpoint: "R" }
            ]
        )
        .unwrap_err(),
        Error::Cycle { graph: 0 }
    );
    assert_eq!(
        Registry::admit(&["P", "Q"], &[graph, Declaration { name: "S", endpoint: "Q" }])
            .unwrap_err(),
        Error::ConflictingRoots { graph: 1 }
    );
}

#[test]
fn all_type_tags_keep_arity_order_and_legacy_values() {
    let ordinary = ["P", "Q", "Rewrite"];
    let registry = Registry::admit(&ordinary, &[]).unwrap();
    assert_eq!(registry.root(), None);
    assert!(registry.graphs().is_empty());
    for name in ordinary {
        assert_eq!(registry.normalize_type(&text(name)).unwrap(), text(name));
    }
    for (tag, arity) in [
        ("arrow", 2),
        ("multi", 1),
        ("vec", 1),
        ("bag", 1),
        ("set", 1),
        ("map", 2),
        ("pathmap", 2),
    ] {
        let value = tagged(tag, [text("P"), text("Q")].into_iter().take(arity));
        assert_eq!(registry.normalize_type(&value).unwrap(), value);
        for length in 0..=3 {
            if length != arity {
                assert_eq!(
                    registry.normalize_type(&tagged(tag, (0..length).map(|_| text("P")))),
                    Err(Error::InvalidType)
                );
            }
        }
    }
    assert_eq!(registry.normalize_type(&text("Unknown")), Err(Error::UnknownType));
    assert_eq!(registry.normalize_type(&alias(text("P"), 1)), Err(Error::MissingAlias));
    for invalid in [
        Value::Nil,
        Value::Integer(3),
        Value::List(vec![]),
        tagged("unknown", [text("P")]),
        tagged("rewrite", []),
        tagged("rewrite", [text("P"), text("Q")]),
    ] {
        assert_eq!(registry.normalize_type(&invalid), Err(Error::InvalidType));
    }
    assert_eq!(
        registry.normalize_type(&alias(tagged("vec", [text("P")]), 1)),
        Err(Error::StructuralAliasOperand)
    );
}

#[test]
fn deep_error_cleanup_uses_the_reserved_heap_frontier() {
    fn dismantle(value: Value) {
        let mut pending = vec![value];
        while let Some(value) = pending.pop() {
            if let Value::List(mut values) = value {
                pending.append(&mut values);
            }
        }
    }
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let registry = Registry::admit(&["P"], &[]).unwrap();
            let mut value = text("P");
            for _ in 0..8192 {
                value = tagged("vec", [value]);
            }
            let input = tagged("arrow", [value, text("Unknown")]);
            assert_eq!(registry.normalize_type(&input), Err(Error::UnknownType));
            dismantle(input);
        })
        .unwrap()
        .join()
        .unwrap();
}
