use super::{core, RhoValue};
use crate::canonical::{
    value_to_language_core, value_to_language_core_with_resolver, LanguageValueResolver,
};
use crate::core_value::language_core_to_value;
use proptest::prelude::*;
use std::collections::BTreeMap;

fn s(value: &str) -> RhoValue {
    RhoValue::String(value.into())
}
fn l(values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    RhoValue::List(values.into_iter().collect())
}
fn m(values: impl IntoIterator<Item = (&'static str, RhoValue)>) -> RhoValue {
    RhoValue::Map(values.into_iter().map(|(k, v)| (k.into(), v)).collect())
}
fn fields(value: &mut RhoValue) -> &mut BTreeMap<String, RhoValue> {
    let RhoValue::Map(fields) = value else {
        panic!("map fixture")
    };
    fields
}
fn rule(index: usize, owner: u8) -> RhoValue {
    let mut value = m([
        ("name", s(&format!("Rule{}", 1000 - index))),
        ("left", l([s("Zero")])),
        ("right", l([s("One")])),
    ]);
    if owner != 0 {
        fields(&mut value).insert("graph".into(), s(if owner == 1 { "First" } else { "Second" }));
    }
    value
}
fn fixture(owners: &[u8], offset: usize) -> RhoValue {
    m([
        ("mettail", s("language/3")),
        ("name", s("Membership")),
        ("types", l([s("Expr")])),
        (
            "rewrite_graphs",
            l(["First", "Second"].map(|name| m([("name", s(name)), ("endpoint", s("Expr"))]))),
        ),
        (
            "terms",
            l([("Zero", "zero"), ("One", "one")].map(|(name, text)| {
                m([
                    ("label", s(name)),
                    ("category", s("Expr")),
                    ("syntax", l([l([s("lit"), s(text)])])),
                ])
            })),
        ),
        (
            "rewrites",
            l(owners
                .iter()
                .enumerate()
                .map(|(index, owner)| rule(offset + index, *owner))),
        ),
    ])
}
fn members(theory: &core::TheoryCoreV1, name: &str) -> Vec<u32> {
    let sort = theory.sorts.iter().find(|sort| sort.name == name).unwrap();
    let core::TheorySortKindV1::RewriteGraph { rewrites, .. } = &sort.kind else {
        panic!("graph sort")
    };
    rewrites.clone()
}
struct Values(RhoValue);
impl LanguageValueResolver for Values {
    fn resolve_language(&self, name: &str) -> Result<Option<RhoValue>, String> {
        Ok((name == "Membership").then(|| self.0.clone()))
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn canonical_graph_membership_preserves_exact_source_positions(owners in prop::collection::vec(0u8..3,1..12)) {
        let value=fixture(&owners,0);
        let actual=value_to_language_core(&value).unwrap();
        for (owner,name) in [(1,"First"),(2,"Second")] {
            let expected: Vec<_>=owners.iter().enumerate().filter_map(|(i,v)|(*v==owner).then_some(i as u32)).collect();
            prop_assert_eq!(members(&actual.theory,name),expected);
        }
        let names: Vec<_>=actual.theory.rewrites.iter().map(|r|r.name.clone()).collect();
        prop_assert_eq!(names,(0..owners.len()).map(|i|format!("Rule{}",1000-i)).collect::<Vec<_>>());
        let encoded=language_core_to_value(&actual).unwrap();
        prop_assert_eq!(value_to_language_core(&encoded).unwrap(),actual);
    }

    #[test]
    fn canonical_graph_membership_uses_actual_append_indices(owners in prop::collection::vec(0u8..3,1..10),offset in 0usize..6) {
        let mut initial=value_to_language_core(&fixture(&[0],0)).unwrap().theory;
        let original=initial.rewrites.pop().unwrap();
        for index in 0..offset {
            let mut copy=original.clone(); copy.name=format!("Earlier{index}"); initial.rewrites.push(copy);
        }
        let raw:Vec<_>=owners.iter().enumerate().map(|(i,v)|rule(i,*v)).collect();
        crate::theory_compile::compile_surface_rules(&[],&raw,&mut initial).unwrap();
        prop_assert_eq!(initial.rewrites.len(),offset+owners.len());
        for (owner,name) in [(1,"First"),(2,"Second")] {
            let expected:Vec<_>=owners.iter().enumerate().filter_map(|(i,v)|(*v==owner).then_some((offset+i) as u32)).collect();
            prop_assert_eq!(members(&initial,name),expected);
        }
    }

    #[test]
    fn canonical_graph_membership_preserves_composed_rule_order(owners in prop::collection::vec(0u8..3,2..12),cut in any::<usize>()) {
        let cut=1+cut%(owners.len()-1);
        let base=fixture(&owners[..cut],0);
        let mut local=fixture(&owners[cut..],cut);
        fields(&mut local).insert("name".into(),s("Derived"));
        fields(&mut local).remove("rewrite_graphs");
        fields(&mut local).insert("extends".into(),l([s("Membership")]));
        let actual=value_to_language_core_with_resolver(&local,&Values(base)).unwrap();
        for (owner,name) in [(1,"First"),(2,"Second")] {
            let expected:Vec<_>=owners.iter().enumerate().filter_map(|(i,v)|(*v==owner).then_some(i as u32)).collect();
            prop_assert_eq!(members(&actual.theory,name),expected);
        }
        prop_assert_eq!(actual.theory.rewrites.len(),owners.len());
    }

    #[test]
    fn canonical_graph_membership_rejects_invalid_selections(failure in 0u8..8) {
        let mut value=fixture(&[],0);
        let mut invalid=rule(0,1);
        let selection=match failure {
            0=>RhoValue::Nil,1=>RhoValue::Integer(1),2=>l([s("First")]),3=>s(""),
            4=>s("Missing"),5=>s("Expr"),_=>s("First"),
        };
        fields(&mut invalid).insert("graph".into(),selection);
        if failure==6 {
            fields(&mut value).insert("equations".into(),l([invalid]));
        } else {
            fields(&mut value).insert("rewrites".into(),l([invalid]));
        }
        if failure==7 {
            fields(&mut value).insert("mettail".into(),s("language/2"));
            fields(&mut value).remove("rewrite_graphs");
        }
        let before=value.clone();
        prop_assert!(value_to_language_core(&value).is_err());
        prop_assert_eq!(value,before);
    }
}

#[test]
fn canonical_graph_membership_preserves_ordinary_control_and_refuses_ambiguous_alias() {
    let mut value = fixture(&[0], 0);
    let mut family = rule(1, 2);
    fields(&mut family)
        .insert("context".into(), l([l([s("typed"), s("f"), l([s("rewrite"), s("Expr")])])]));
    fields(&mut family).insert("left".into(), l([s("s"), l([s("f")])]));
    fields(&mut family).insert("right".into(), l([s("t"), l([s("f")])]));
    let before = family.clone();
    fields(&mut value).insert("rewrites".into(), l([rule(0, 0), family.clone(), rule(2, 1)]));
    let failure = value_to_language_core(&value).unwrap_err();
    assert!(format!("{failure:?}").contains("AmbiguousAlias"), "{failure:?}");
    assert_eq!(family, before);
    let mut ordinary = rule(1, 2);
    fields(&mut ordinary).insert("context".into(), l([l([s("typed"), s("source"), s("Expr")])]));
    fields(&mut ordinary).insert("left".into(), s("source"));
    fields(&mut ordinary).insert("right".into(), s("target"));
    fields(&mut ordinary).insert("premises".into(), l([l([s("~>"), s("source"), s("target")])]));
    fields(&mut value).insert("rewrites".into(), l([rule(0, 0), ordinary, rule(2, 1)]));
    let actual = value_to_language_core(&value).unwrap();
    assert_eq!(actual.theory.rewrites.len(), 3);
    assert_eq!(members(&actual.theory, "First"), vec![2]);
    assert_eq!(members(&actual.theory, "Second"), vec![1]);
    assert!(!actual.theory.rewrites[1].arena.variables.is_empty());
}

#[test]
fn canonical_graph_membership_refuses_both_endpoint_mismatches_and_late_failures() {
    for (left, right) in [("Other", "Other"), ("Zero", "Other"), ("Other", "Zero")] {
        let mut value = fixture(&[], 0);
        fields(&mut value).insert("types".into(), l([s("Expr"), s("OtherSort")]));
        let RhoValue::List(terms) = fields(&mut value).get_mut("terms").unwrap() else {
            unreachable!()
        };
        terms.push(m([
            ("label", s("Other")),
            ("category", s("OtherSort")),
            ("syntax", l([l([s("lit"), s("other")])])),
        ]));
        let mut wrong = rule(1, 1);
        fields(&mut wrong).insert("left".into(), l([s(left)]));
        fields(&mut wrong).insert("right".into(), l([s(right)]));
        fields(&mut value).insert("rewrites".into(), l([rule(0, 1), wrong]));
        let error = value_to_language_core(&value).unwrap_err();
        let message = format!("{error:?}");
        assert!(message.contains("$.rewrites[1]"));
        if left == right {
            assert!(
                message.contains("both rewrite endpoints must have graph endpoint sort `Expr`"),
                "{message}"
            );
        } else {
            assert!(message.contains("returns") && message.contains("expected"), "{message}");
        }
    }
    let mut value = fixture(&[1], 0);
    let mut broken = rule(1, 2);
    fields(&mut broken).insert("right".into(), l([s("MissingConstructor")]));
    fields(&mut value).insert("rewrites".into(), l([rule(0, 1), broken]));
    assert!(value_to_language_core(&value).is_err());
    let mut initial = value_to_language_core(&fixture(&[], 0)).unwrap().theory;
    assert!(crate::theory_compile::compile_surface_rules(&[rule(0, 1)], &[], &mut initial).is_err());
}
