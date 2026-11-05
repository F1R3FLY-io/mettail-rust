use super::{core, RhoValue};
use crate::canonical::{
    value_to_language_core, value_to_language_core_with_resolver, value_to_projected_language_core,
    LanguageValueResolver,
};
use crate::core_value::{language_core_to_data_fragment, language_core_to_value};
use proptest::prelude::*;
use std::collections::BTreeMap;

fn s(value: &str) -> RhoValue {
    RhoValue::String(value.into())
}

fn l(values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    RhoValue::List(values.into_iter().collect())
}

fn m(values: impl IntoIterator<Item = (&'static str, RhoValue)>) -> RhoValue {
    RhoValue::Map(
        values
            .into_iter()
            .map(|(key, value)| (key.into(), value))
            .collect(),
    )
}

fn set(value: &mut RhoValue, key: &str, field: RhoValue) {
    let RhoValue::Map(fields) = value else {
        panic!("map fixture")
    };
    fields.insert(key.into(), field);
}

fn graph(name: &str, endpoint: &str) -> RhoValue {
    m([("name", s(name)), ("endpoint", s(endpoint))])
}

fn language(name: &str, root: &str, graphs: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    m([
        ("mettail", s("language/3")),
        ("name", s(name)),
        ("types", l([s(root)])),
        ("rewrite_graphs", l(graphs)),
    ])
}

fn graph_rows(language: &core::LanguageCoreV1) -> Vec<(String, String)> {
    language
        .theory
        .sorts
        .iter()
        .filter_map(|sort| match &sort.kind {
            core::TheorySortKindV1::RewriteGraph { endpoint, rewrites } => {
                assert!(rewrites.is_empty());
                Some((sort.name.clone(), endpoint.clone()))
            },
            _ => None,
        })
        .collect()
}

struct Values(BTreeMap<String, RhoValue>);

impl LanguageValueResolver for Values {
    fn resolve_language(&self, name: &str) -> Result<Option<RhoValue>, String> {
        Ok(self.0.get(name).cloned())
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn canonical_graph_declarations_preserve_complete_ordered_rosters(
        seed in any::<u16>(),
        parents in prop::collection::vec(any::<u16>(), 1..16),
        shift in any::<usize>(),
    ) {
        let root = format!("Expr{seed}");
        let mut expected = Vec::<(String, String)>::new();
        for (index, parent) in parents.into_iter().enumerate() {
            let endpoint = if index == 0 || parent % 2 == 0 {
                root.clone()
            } else {
                expected[usize::from(parent) % index].0.clone()
            };
            expected.push((format!("Graph{seed}_{index}"), endpoint));
        }
        let count = expected.len();
        expected.rotate_left(shift % count);
        let value = language("Ordered", &root, expected.iter().map(|(name, endpoint)| graph(name, endpoint)));
        let actual = value_to_language_core(&value).unwrap();
        prop_assert_eq!(graph_rows(&actual), expected);
        prop_assert_eq!(actual.grammar.categories.len(), 1);
        prop_assert_eq!(&actual.grammar.categories[0].name, &root);
        let encoded = language_core_to_value(&actual).unwrap();
        let decoded = value_to_language_core(&encoded).unwrap();
        prop_assert_eq!(&decoded, &actual);
        prop_assert_eq!(language_core_to_value(&decoded).unwrap(), encoded);
        let fragment = language_core_to_data_fragment(&actual).unwrap();
        prop_assert_eq!(crate::core_value::decode_language_core_data_fragment(&fragment).unwrap().unwrap(), actual);
        let mut old_version = value.clone();
        set(&mut old_version, "mettail", s("language/2"));
        prop_assert!(value_to_language_core(&old_version).is_err());
        let empty = language("Legacy", &root, []);
        let mut absent = empty.clone();
        let RhoValue::Map(fields) = &mut absent else { unreachable!() };
        fields.remove("rewrite_graphs");
        prop_assert_eq!(value_to_language_core(&empty).unwrap(), value_to_language_core(&absent).unwrap());
        let mut invalid_limit = value;
        set(&mut invalid_limit, "oslf", m([("limits", m([("max_steps", RhoValue::Integer(0))]))]));
        let error = value_to_language_core(&invalid_limit).unwrap_err();
        let message = format!("{error:?}");
        prop_assert!(message.contains("invalid LanguageCore"));
    }

    #[test]
    fn canonical_graph_declarations_reject_invalid_registries(seed in any::<u16>(), failure in 0u8..6) {
        let root = format!("Root{seed}");
        let name = format!("Graph{seed}");
        let second = format!("Next{seed}");
        let rows = match failure {
            0 => vec![graph(&name, &root), graph(&name, &root)],
            1 => vec![graph(&root, &root)],
            2 => vec![graph(&name, "Missing")],
            3 => vec![graph(&name, &name)],
            4 => vec![graph(&name, &second), graph(&second, &name)],
            _ => vec![graph(&name, &root), graph(&second, "Other")],
        };
        let mut value = language("Invalid", &root, rows);
        if failure == 5 { set(&mut value, "types", l([s(&root), s("Other")])); }
        prop_assert!(value_to_language_core(&value).is_err());
    }

    #[test]
    fn canonical_graph_declarations_require_closed_records(seed in any::<u16>(), failure in 0u8..9) {
        let mut row = graph(&format!("Graph{seed}"), "Expr");
        match failure {
            0 => set(&mut row, "extra", RhoValue::Nil),
            1 => set(&mut row, "name", RhoValue::Integer(i128::from(seed))),
            2 => set(&mut row, "endpoint", l([s("Expr")])),
            3 => set(&mut row, "name", s("")),
            4 => set(&mut row, "endpoint", s("")),
            5 => row = m([("name", s("Graph"))]),
            6 => row = m([("endpoint", s("Expr"))]),
            7 => row = l([s("Graph"), s("Expr")]),
            _ => row = RhoValue::Nil,
        }
        let value = language("Malformed", "Expr", [row]);
        prop_assert!(value_to_language_core(&value).is_err());
        let mut wrong_list = language("WrongList", "Expr", []);
        set(&mut wrong_list, "rewrite_graphs", graph("Graph", "Expr"));
        prop_assert!(value_to_language_core(&wrong_list).is_err());
    }

    #[test]
    fn canonical_graph_declarations_resolve_only_after_composition(seed in any::<u16>(), count in 2usize..12, cut in any::<usize>()) {
        let root = format!("Expr{seed}");
        let expected: Vec<_> = (0..count).rev().map(|index| {
            (format!("Graph{seed}_{index}"), if index == 0 { root.clone() } else { format!("Graph{seed}_{}", index - 1) })
        }).collect();
        let cut = 1 + cut % (count - 1);
        let base = language("Base", &root, expected[..cut].iter().map(|(name, endpoint)| graph(name, endpoint)));
        let mut local = language("Local", &root, expected[cut..].iter().map(|(name, endpoint)| graph(name, endpoint)));
        set(&mut local, "types", l([]));
        set(&mut local, "extends", l([s("Base")]));
        let resolver = Values(BTreeMap::from([("Base".into(), base)]));
        let actual = value_to_language_core_with_resolver(&local, &resolver).unwrap();
        prop_assert_eq!(graph_rows(&actual), expected);
        for endpoint in [&root, "Missing"] {
            let mut duplicate = local.clone();
            let mut rows = match &local {
                RhoValue::Map(fields) => match &fields["rewrite_graphs"] { RhoValue::List(rows) => rows.clone(), _ => unreachable!() },
                _ => unreachable!(),
            };
            rows.push(graph(&format!("Graph{seed}_{}", count - 1), endpoint));
            set(&mut duplicate, "rewrite_graphs", l(rows));
            prop_assert!(value_to_language_core_with_resolver(&duplicate, &resolver).is_err());
        }
    }

    #[test]
    fn canonical_graph_declarations_export_only_admitted_categories(seed in any::<u16>()) {
        let root = format!("Expr{seed}");
        let renamed = format!("Value{seed}");
        let mut value = language("Exports", &root, [graph("Step", &root), graph("Higher", "Step")]);
        set(&mut value, "exports", l([l([s(&root), s(&renamed)])]));
        let actual = value_to_language_core(&value).unwrap();
        prop_assert_eq!(graph_rows(&actual), vec![("Step".into(), renamed.clone()), ("Higher".into(), "Step".into())]);
        prop_assert_eq!(&actual.grammar.categories[0].name, &renamed);
        let mut invalid = language("InvalidExport", &root, [graph("Step", &renamed)]);
        set(&mut invalid, "exports", l([l([s(&root), s(&renamed)])]));
        prop_assert!(value_to_language_core(&invalid).is_err());
        set(&mut value, "exports", l([l([s(&root), s("Step")])]));
        prop_assert!(value_to_language_core(&value).is_err());
        set(&mut value, "exports", l([l([s("Step"), s("RenamedStep")])]));
        prop_assert!(value_to_language_core(&value).is_err());
    }
}

#[test]
fn canonical_graph_declarations_preserve_legacy_omission_and_unnamed_rules() {
    let empty = language("Legacy", "Expr", []);
    let mut absent = empty.clone();
    let RhoValue::Map(fields) = &mut absent else {
        unreachable!()
    };
    fields.remove("rewrite_graphs");
    let old = value_to_language_core(&absent).unwrap();
    assert_eq!(value_to_language_core(&empty).unwrap(), old);
    assert_eq!(
        language_core_to_value(&value_to_language_core(&empty).unwrap()).unwrap(),
        language_core_to_value(&old).unwrap()
    );
    let merged = super::compose_value(&absent, None).unwrap();
    let RhoValue::Map(ref fields) = merged else {
        unreachable!()
    };
    assert!(!fields.contains_key("rewrite_graphs"));
    for graphs in [l([]), l([graph("Step", "Expr")])] {
        let mut old_version = empty.clone();
        set(&mut old_version, "mettail", s("language/2"));
        set(&mut old_version, "rewrite_graphs", graphs);
        assert!(value_to_language_core(&old_version).is_err());
    }
    set(&mut absent, "mettail", s("language/2"));
    assert!(value_to_language_core(&absent).is_ok());
    let mut value = language("Unnamed", "Expr", [graph("Step", "Expr")]);
    set(
        &mut value,
        "terms",
        l([m([
            ("label", s("Zero")),
            ("category", s("Expr")),
            ("syntax", l([l([s("lit"), s("zero")])])),
        ])]),
    );
    set(
        &mut value,
        "rewrites",
        l([m([
            ("name", s("Identity")),
            ("left", l([s("Zero")])),
            ("right", l([s("Zero")])),
        ])]),
    );
    let actual = value_to_language_core(&value).unwrap();
    assert_eq!(actual.theory.rewrites.len(), 1);
    assert_eq!(graph_rows(&actual), vec![("Step".into(), "Expr".into())]);
}

#[test]
fn canonical_graph_declarations_keep_existing_composition_projections() {
    let base = language("Base", "Expr", [graph("Step", "Expr")]);
    let resolver = Values(BTreeMap::from([("Base".into(), base)]));
    for relation in ["extends", "includes", "mixins"] {
        let mut local = language("Local", "Expr", []);
        set(&mut local, "types", l([]));
        set(&mut local, relation, l([s("Base")]));
        let actual = value_to_language_core_with_resolver(&local, &resolver).unwrap();
        assert_eq!(graph_rows(&actual).len(), usize::from(relation == "extends"));
        assert_eq!(actual.grammar.categories[0].name, "Expr");
        if relation != "extends" {
            let RhoValue::Map(ref composed) =
                super::compose_value(&local, Some(&resolver)).unwrap()
            else {
                unreachable!()
            };
            assert!(!composed.contains_key("rewrite_graphs"));
        }
    }
    let mut duplicate = language("Duplicate", "Expr", [graph("Step", "Expr")]);
    set(&mut duplicate, "extends", l([s("Base")]));
    assert!(value_to_language_core_with_resolver(&duplicate, &resolver).is_err());
}

#[test]
fn canonical_graph_declarations_retain_projection_path_and_final_limits() {
    let mut value = language("Projected", "Bool", [graph("Step", "Bool")]);
    set(
        &mut value,
        "terms",
        l([m([
            ("label", s("BTrue")),
            ("category", s("Bool")),
            ("syntax", l([l([s("lit"), s("yes")])])),
        ])]),
    );
    let base = value_to_language_core(&value).unwrap();
    set(&mut value, "mettail", s("language/4"));
    set(
        &mut value,
        "projections",
        l([m([
            ("name", s("Boolean")),
            ("guest", s("Bool")),
            ("host", s("Bool")),
            ("direction", s("bidirectional")),
            ("kind", s("rules")),
            (
                "rules",
                l([m([
                    ("name", s("Yes")),
                    ("direction", s("bidirectional")),
                    ("bindings", l([])),
                    ("premises", l([])),
                    ("guest", l([s("ast-sexp"), s("BTrue"), l([s("sequence")])])),
                    ("host", l([s("ast-boolean-true")])),
                ])]),
            ),
        ])]),
    );
    let host = core::ProjectionHostSignatureV1 {
        signature_fingerprint: [7; 32],
        codec_profile_fingerprint: [9; 32],
        sorts: vec![core::TheorySortV1 {
            name: "Bool".into(),
            kind: core::TheorySortKindV1::Syntax {
                literal: Some(core::TheoryLiteralCarrierV1::Boolean),
            },
        }],
        constructors: Vec::new(),
    };
    let actual = value_to_projected_language_core(&value, &host).unwrap();
    assert_eq!(actual.base, base);
    let mut limited = language("Limited", "Expr", [graph("Step", "Expr")]);
    set(&mut limited, "oslf", m([("limits", m([("max_steps", RhoValue::Integer(0))]))]));
    let error = value_to_language_core(&limited).unwrap_err();
    assert!(format!("{error:?}").contains("invalid LanguageCore"));
}
