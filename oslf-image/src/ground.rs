//! The ground sorts a theory has without declaring them, in the image.
//!
//! The stored theory holds only what its author wrote. A ground sort it
//! mentions, and the element sort's own constructors, are resolved here,
//! where the image is built, by the rule `mettail-elab` uses where it
//! builds the grammar core (`predeclare_ground_sorts`): the same names in
//! the same order, found by the same walk
//! (`mettail_elab::canonical::ground_sorts_mentioned`). The image is not stored; a node derives it from the
//! stored theory. Its digest changes only for a theory that mentions a
//! ground sort it does not declare.

use crate::generate::Constructor;
use crate::Sort;
use mettail_elab::canonical::RhoValue;
use mettail_grammar_core::{
    ScalarKind, ELEMENT_SORT, LIST_CONSTRUCTOR, MAP_CONSTRUCTOR, PATH_MAP_CONSTRUCTOR,
    PROCESS_SORT, SET_CONSTRUCTOR, TUPLE_CONSTRUCTOR,
};

/// Add to `sorts` each ground sort the terms mention and the theory does
/// not declare, and to `constructors` the element sort's own constructors
/// when the element sort is one of them. Order: the scalars in the order
/// of `ScalarKind::ALL`, the process sort, the element sort; then one cast
/// for each scalar, the list, the tuple, the set, the map and the path map.
///
/// The image has one cast more than the grammar core. `ByteArray` has no
/// written form, so the core has no production for it and nothing can
/// write `F1r3langByteArray`. A byte array is still an element when it
/// comes through a hole, and the node's reader names it under that cast,
/// so the image has the cast, and the sort with it, for a pattern to name.
pub(crate) fn resolve(
    sorts: &mut Vec<String>,
    constructors: &mut Vec<Constructor>,
    terms: Option<&RhoValue>,
) {
    let mut found = mettail_elab::canonical::ground_sorts_mentioned(terms);
    let declared = |sorts: &[String], name: &str| sorts.iter().any(|sort| sort == name);
    let element = found.contains(ELEMENT_SORT) && !declared(sorts, ELEMENT_SORT);
    if element {
        for kind in ScalarKind::ALL {
            found.insert(kind.sort_name().to_string());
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
        add(kind.element_constructor(), vec![named(kind.sort_name())]);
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
