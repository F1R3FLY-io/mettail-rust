//! The ground sorts a theory has without declaring them, in the image.
//!
//! The stored theory holds only what its author wrote. A ground sort it
//! mentions, and the element sort's own constructors, are resolved here,
//! where the image is built, by the rule `mettail-elab` uses where it
//! builds the grammar core (`predeclare_ground_sorts`): the same names in
//! the same order. The image is not stored; a node derives it from the
//! stored theory. Its digest changes only for a theory that mentions a
//! ground sort it does not declare.

use crate::generate::Constructor;
use crate::Sort;
use mettail_elab::canonical::RhoValue;
use mettail_grammar_core::{
    GroundSort, ScalarKind, ELEMENT_SORT, LIST_CONSTRUCTOR, MAP_CONSTRUCTOR, PATH_MAP_CONSTRUCTOR,
    PROCESS_SORT, SET_CONSTRUCTOR, TUPLE_CONSTRUCTOR,
};
use std::collections::BTreeSet;

/// The ground sort names the term declarations mention: in a result sort
/// or anywhere in a context.
fn mentioned(value: &RhoValue, sorts: bool, found: &mut BTreeSet<String>) {
    match value {
        RhoValue::String(name) if sorts => {
            if GroundSort::of_name(name).is_some() {
                found.insert(name.clone());
            }
        },
        RhoValue::List(values) => {
            for value in values {
                mentioned(value, sorts, found);
            }
        },
        RhoValue::Map(values) => {
            for (key, value) in values {
                mentioned(value, sorts || key == "context" || key == "category", found);
            }
        },
        _ => {},
    }
}

/// Add to `sorts` each ground sort the terms mention and the theory does
/// not declare, and to `constructors` the element sort's own constructors
/// when the element sort is one of them. Order: the scalars in the order
/// of `ScalarKind::ALL`, the process sort, the element sort; then one cast
/// for each scalar with a written form, the list, the tuple, the set, the
/// map and the path map.
pub(crate) fn resolve(
    sorts: &mut Vec<String>,
    constructors: &mut Vec<Constructor>,
    terms: Option<&RhoValue>,
) {
    let mut found = BTreeSet::new();
    if let Some(terms) = terms {
        mentioned(terms, false, &mut found);
    }
    let declared = |sorts: &[String], name: &str| sorts.iter().any(|sort| sort == name);
    let element = found.contains(ELEMENT_SORT) && !declared(sorts, ELEMENT_SORT);
    if element {
        for kind in ScalarKind::ALL {
            if kind.has_written_form() {
                found.insert(kind.sort_name().to_string());
            }
        }
    }
    let ground = ScalarKind::ALL
        .iter()
        .map(|kind| kind.sort_name())
        .chain([PROCESS_SORT, ELEMENT_SORT]);
    for name in ground {
        if found.contains(name) && !declared(sorts, name) {
            sorts.push(name.to_string());
        }
    }
    if !element {
        return;
    }
    let named = |name: &str| Some(Sort::Named(name.to_string()));
    let of = |kind: &str| {
        Some(Sort::Collection {
            kind: kind.to_string(),
            of: ELEMENT_SORT.to_string(),
        })
    };
    let mut add = |label: String, arguments: Vec<Option<Sort>>| {
        constructors.push(Constructor {
            label,
            result: ELEMENT_SORT.to_string(),
            arguments,
        });
    };
    for kind in ScalarKind::ALL {
        if kind.has_written_form() {
            add(kind.element_constructor(), vec![named(kind.sort_name())]);
        }
    }
    add(LIST_CONSTRUCTOR.to_string(), vec![of("vec")]);
    add(TUPLE_CONSTRUCTOR.to_string(), vec![named(ELEMENT_SORT), of("vec")]);
    add(SET_CONSTRUCTOR.to_string(), vec![of("set")]);
    add(
        MAP_CONSTRUCTOR.to_string(),
        vec![Some(Sort::Map {
            kind: "map".to_string(),
            key: ELEMENT_SORT.to_string(),
            value: ELEMENT_SORT.to_string(),
        })],
    );
    add(PATH_MAP_CONSTRUCTOR.to_string(), vec![of("vec")]);
}
