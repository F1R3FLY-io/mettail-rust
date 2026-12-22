//! A hole inside a set or a map, in a term that is built and in a pattern.
//!
//!     cargo test -p rholang-codegen --test flt_hole_in_a_collection
//!
//! A set and a map are reflected as their native carriers, `ESet` and
//! `EMap`. Both walks used to refuse a hole under a carrier with
//! `ArityMismatch`. A list, and so a tuple, is a positional node and was
//! never refused; they are here as the control.

use std::collections::BTreeMap;

use mettail_rholang_codegen::{
    reflect_flt_construction, reflect_flt_pattern, reflect_ground_term_par, CollectionType,
    FltHole, FltReflectError, GroundTerm,
};
use models::rhoapi::expr::ExprInstance;
use models::rhoapi::var::VarInstance;
use models::rhoapi::Par;

const FP: &str = "0123456789abcdef";

fn u() -> GroundTerm {
    GroundTerm::nullary("Unit")
}

fn v() -> GroundTerm {
    GroundTerm::nullary("Vee")
}

fn hole(name: &str) -> GroundTerm {
    GroundTerm::new("^free", vec![GroundTerm::nullary(name)])
}

fn set(elements: Vec<GroundTerm>) -> GroundTerm {
    GroundTerm::collection(CollectionType::HashSet, "^dynamic-set", elements)
}

fn map(entries: Vec<(GroundTerm, GroundTerm)>) -> GroundTerm {
    GroundTerm::collection(
        CollectionType::HashMap,
        "^dynamic-map",
        entries
            .into_iter()
            .map(|(key, value)| GroundTerm::map_entry(key, value))
            .collect(),
    )
}

fn bag(elements: Vec<GroundTerm>) -> GroundTerm {
    GroundTerm::collection(CollectionType::HashBag, "^dynamic-bag", elements)
}

fn list(elements: Vec<GroundTerm>) -> GroundTerm {
    GroundTerm::new("^dynamic-list", elements)
}

fn wrap(inner: GroundTerm) -> GroundTerm {
    GroundTerm::new("Some", vec![inner])
}

fn tuple(first: GroundTerm, rest: Vec<GroundTerm>) -> GroundTerm {
    GroundTerm::new("Tup", vec![first, list(rest)])
}

/// `template` built with each hole filled by the reflection of its value.
fn built(template: &GroundTerm, values: &[(&str, GroundTerm)]) -> Result<Par, FltReflectError> {
    let fills: BTreeMap<String, Par> = values
        .iter()
        .map(|(name, value)| (name.to_string(), reflect_ground_term_par(value, FP)))
        .collect();
    reflect_flt_construction(template, &fills, FP)
}

/// A term built with a hole inside a collection is, byte for byte, the
/// reflection of the term with the value in the hole's place.
#[test]
fn a_term_built_with_a_hole_in_a_collection_is_the_term_with_the_value() {
    let x = || hole("x");
    let y = || hole("y");
    let cases: Vec<(&str, GroundTerm, Vec<(&str, GroundTerm)>, GroundTerm)> = vec![
        (
            "set, hole first",
            wrap(set(vec![x(), v()])),
            vec![("x", u())],
            wrap(set(vec![u(), v()])),
        ),
        (
            "set, hole last",
            wrap(set(vec![v(), x()])),
            vec![("x", u())],
            wrap(set(vec![v(), u()])),
        ),
        ("set of one hole", wrap(set(vec![x()])), vec![("x", u())], wrap(set(vec![u()]))),
        (
            "set, two holes",
            wrap(set(vec![x(), y()])),
            vec![("x", u()), ("y", v())],
            wrap(set(vec![u(), v()])),
        ),
        (
            "set, the hole twice",
            wrap(set(vec![x(), x()])),
            vec![("x", u())],
            wrap(set(vec![u()])),
        ),
        (
            "set, the hole's value already there",
            wrap(set(vec![x(), u()])),
            vec![("x", u())],
            wrap(set(vec![u()])),
        ),
        (
            "map, hole as key",
            wrap(map(vec![(x(), v())])),
            vec![("x", u())],
            wrap(map(vec![(u(), v())])),
        ),
        (
            "map, hole as value",
            wrap(map(vec![(v(), x())])),
            vec![("x", u())],
            wrap(map(vec![(v(), u())])),
        ),
        (
            "map, holes as key and value",
            wrap(map(vec![(x(), y()), (v(), v())])),
            vec![("x", u()), ("y", v())],
            wrap(map(vec![(u(), v()), (v(), v())])),
        ),
        (
            "tuple, hole first",
            tuple(x(), vec![v()]),
            vec![("x", u())],
            tuple(u(), vec![v()]),
        ),
        (
            "tuple, hole in the rest",
            tuple(v(), vec![x()]),
            vec![("x", u())],
            tuple(v(), vec![u()]),
        ),
        ("list", wrap(list(vec![x(), v()])), vec![("x", u())], wrap(list(vec![u(), v()]))),
        (
            "a set in a list in a set",
            wrap(set(vec![wrap(list(vec![wrap(set(vec![x(), v()]))])), v()])),
            vec![("x", u())],
            wrap(set(vec![wrap(list(vec![wrap(set(vec![u(), v()]))])), v()])),
        ),
        (
            "a set as the hole's value",
            wrap(set(vec![x(), v()])),
            vec![("x", wrap(set(vec![u()])))],
            wrap(set(vec![wrap(set(vec![u()])), v()])),
        ),
    ];
    for (name, template, values, filled) in cases {
        assert_eq!(built(&template, &values), Ok(reflect_ground_term_par(&filled, FP)), "{name}");
    }
}

fn only_expr(par: &Par) -> &ExprInstance {
    par.exprs[0].expr_instance.as_ref().expect("an expression")
}

/// The argument of a `Some` node: after its tag and its marker.
fn argument(par: &Par) -> &Par {
    match only_expr(par) {
        ExprInstance::EListBody(list) => list.ps.last().expect("an argument"),
        other => panic!("not a node: {other:?}"),
    }
}

fn free_level(par: &Par) -> Option<i32> {
    match par.exprs.first()?.expr_instance.as_ref()? {
        ExprInstance::EVarBody(var) => match var.v.as_ref()?.var_instance.as_ref()? {
            VarInstance::FreeVar(level) => Some(*level),
            _ => None,
        },
        _ => None,
    }
}

/// A pattern with a hole inside a set is the `ESet` with a free variable
/// among its elements, the other elements as the ground reflector gives
/// them, and no remainder: it matches a set of the same size.
#[test]
fn a_pattern_with_a_hole_in_a_set_is_the_set_with_a_free_variable() {
    let reflection =
        reflect_flt_pattern(&wrap(set(vec![hole("x"), v()])), &[FltHole::new("x")], FP)
            .expect("a pattern");
    assert_eq!(reflection.free_count, 1);
    assert_eq!(reflection.hole_bindings, [("x".to_string(), 0)]);
    assert!(reflection.linearity_guards.is_empty());
    let carrier = argument(&reflection.pattern);
    assert!(carrier.connective_used);
    let ExprInstance::ESetBody(set_body) = only_expr(carrier) else {
        panic!("not a set: {carrier:?}");
    };
    assert!(set_body.remainder.is_none());
    assert!(set_body.connective_used);
    assert_eq!(set_body.ps.len(), 2);
    let levels: Vec<Option<i32>> = set_body.ps.iter().map(free_level).collect();
    assert_eq!(levels.iter().filter(|level| **level == Some(0)).count(), 1);
    let ground = reflect_ground_term_par(&v(), FP);
    assert_eq!(
        set_body
            .ps
            .iter()
            .filter(|element| **element == ground)
            .count(),
        1
    );

    let two = reflect_flt_pattern(
        &wrap(set(vec![hole("x"), hole("y")])),
        &[FltHole::new("x"), FltHole::new("y")],
        FP,
    )
    .expect("a pattern");
    assert_eq!(two.free_count, 2);
    assert_eq!(two.hole_bindings, [("x".to_string(), 0), ("y".to_string(), 1)]);

    // The same hole twice is two elements held equal by a guard, so it
    // asks for a set of two equal elements, which no set is.
    let twice =
        reflect_flt_pattern(&wrap(set(vec![hole("x"), hole("x")])), &[FltHole::new("x")], FP)
            .expect("a pattern");
    assert_eq!(twice.free_count, 2);
    assert_eq!(twice.linearity_guards, [(0, 1)]);
    let ExprInstance::ESetBody(set_body) = only_expr(argument(&twice.pattern)) else {
        panic!("not a set");
    };
    assert_eq!(set_body.ps.len(), 2);
}

/// The same for a map: the hole is the key or the value of an entry of
/// the `EMap`.
#[test]
fn a_pattern_with_a_hole_in_a_map_is_the_map_with_a_free_variable() {
    for (name, entry, key_is_hole) in
        [("key", (hole("x"), v()), true), ("value", (v(), hole("x")), false)]
    {
        let reflection = reflect_flt_pattern(&wrap(map(vec![entry])), &[FltHole::new("x")], FP)
            .expect("a pattern");
        assert_eq!(reflection.hole_bindings, [("x".to_string(), 0)], "{name}");
        let carrier = argument(&reflection.pattern);
        assert!(carrier.connective_used, "{name}");
        let ExprInstance::EMapBody(map_body) = only_expr(carrier) else {
            panic!("not a map: {carrier:?}");
        };
        assert!(map_body.remainder.is_none(), "{name}");
        let [entry] = map_body.kvs.as_slice() else {
            panic!("not one entry");
        };
        let (key, value) = (entry.key.as_ref().unwrap(), entry.value.as_ref().unwrap());
        let ground = reflect_ground_term_par(&v(), FP);
        if key_is_hole {
            assert_eq!((free_level(key), value), (Some(0), &ground), "{name}");
        } else {
            assert_eq!((key, free_level(value)), (&ground, Some(0)), "{name}");
        }
    }
}

/// A list and a tuple with a hole are patterns as before, and a set or a
/// map with no hole is the ground carrier as before.
#[test]
fn what_worked_before_is_unchanged() {
    for template in [
        wrap(list(vec![hole("x"), v()])),
        tuple(hole("x"), vec![v()]),
        tuple(v(), vec![hole("x")]),
    ] {
        let reflection =
            reflect_flt_pattern(&template, &[FltHole::new("x")], FP).expect("a pattern");
        assert_eq!(reflection.hole_bindings, [("x".to_string(), 0)]);
    }
    for ground in [
        wrap(set(vec![u(), v()])),
        wrap(map(vec![(u(), v())])),
        wrap(bag(vec![u(), v()])),
    ] {
        let reflection = reflect_flt_pattern(&ground, &[FltHole::new("x")], FP).expect("a pattern");
        assert_eq!(reflection.pattern, reflect_ground_term_par(&ground, FP));
        assert_eq!(built(&ground, &[("x", u())]), Ok(reflect_ground_term_par(&ground, FP)));
    }
}

/// Still refused: a hole inside a bag, and inside a map with a child that
/// is no entry.
#[test]
fn a_hole_in_a_bag_is_still_refused() {
    let refused = Err(FltReflectError::ArityMismatch { hole: "x".to_string() });
    let in_bag = wrap(bag(vec![hole("x"), v()]));
    assert_eq!(reflect_flt_pattern(&in_bag, &[FltHole::new("x")], FP).map(|_| ()), refused);
    assert_eq!(built(&in_bag, &[("x", u())]).map(|_| ()), refused);
    let malformed =
        wrap(GroundTerm::collection(CollectionType::HashMap, "^dynamic-map", vec![hole("x")]));
    assert_eq!(reflect_flt_pattern(&malformed, &[FltHole::new("x")], FP).map(|_| ()), refused);
    assert_eq!(built(&malformed, &[("x", u())]).map(|_| ()), refused);
}
