//! A collection value spelled out in a term.
//!
//! A collection is no constructor of a theory. In a term it is a node with a
//! reserved label, which no constructor can carry, over its elements:
//! `(^dynamic-list a b)`, `(^dynamic-set a)`, `(^dynamic-bag a)`, and
//! `(^dynamic-map (^kv k v))` over its entries. Such a node is sorted by the
//! collection sort of the position it stands at, never by its own label.
//!
//! A value the checker does not look inside is a leaf with a reserved label
//! over one string: `(^scalar/Int "..")` for a ground scalar of that kind
//! and `(^process "..")` for a process. Two leaves are the same value when
//! their labels and strings are the same.

use crate::{Literal, Sort, Term};

/// The label of an entry of a map.
pub(crate) const ENTRY: &str = "^kv";

const MAP: &str = "^dynamic-map";
const PATH_MAP: &str = "^dynamic-pathmap";

/// The reserved label of a collection of `kind`, as a sort names it.
fn label_of(kind: &str) -> Option<&'static str> {
    Some(match kind {
        "vec" => "^dynamic-list",
        "set" => "^dynamic-set",
        "bag" => "^dynamic-bag",
        "map" => MAP,
        "pathmap" => PATH_MAP,
        _ => return None,
    })
}

/// What a reserved label is, in words.
fn noun(label: &str) -> Option<&'static str> {
    Some(match label {
        "^dynamic-list" => "a list",
        "^dynamic-set" => "a set",
        "^dynamic-bag" => "a bag",
        MAP => "a map",
        PATH_MAP => "a path map",
        _ => return None,
    })
}

/// Whether a node with a reserved leaf label is well formed at `expected`.
/// `None` when `label` is not a leaf label. Like a literal, a leaf is
/// accepted at any sort of the theory, since the image does not record
/// which sorts are scalars; it is refused at a collection sort.
pub(crate) fn leaf(
    label: &str,
    arguments: &[Term],
    expected: Option<&Sort>,
) -> Option<Result<(), String>> {
    let kind = match label.strip_prefix("^scalar/") {
        Some(kind) if !kind.is_empty() => "a scalar",
        _ if label == "^process" => "a process",
        _ => return None,
    };
    if !matches!(arguments, [Term::Literal(Literal::String(_))]) {
        return Some(Err(format!("`({label} ...)` is {kind} and holds one string, nothing else")));
    }
    Some(match expected {
        Some(sort @ (Sort::Collection { .. } | Sort::Map { .. })) => {
            Err(format!("`({label} ...)` is {kind} and is used at sort {sort}"))
        },
        _ => Ok(()),
    })
}

/// Whether `term` is an entry of a map.
pub(crate) fn is_entry(term: &Term) -> bool {
    matches!(term, Term::Apply(label, _) if label == ENTRY)
}

/// The terms inside a collection node, each with the sort it must have.
/// `None` when `label` is not a reserved collection label; then the node is
/// a constructor application or an error for the caller to name.
/// `expected` is the sort of the position; `None` is a position with no
/// first-order sort.
pub(crate) fn children<'a>(
    label: &str,
    arguments: &'a [Term],
    expected: Option<&Sort>,
) -> Option<Result<Vec<(&'a Term, Sort)>, String>> {
    if label == ENTRY {
        return Some(Err(format!("`({ENTRY} ...)` is an entry of a map and stands only in one")));
    }
    let noun = noun(label)?;
    Some(match expected {
        Some(Sort::Collection { kind, of }) if label_of(kind) == Some(label) => Ok(arguments
            .iter()
            .map(|argument| (argument, Sort::Named(of.clone())))
            .collect()),
        Some(Sort::Map { kind, key, value }) if label_of(kind) == Some(label) && label == MAP => {
            let mut children = Vec::with_capacity(arguments.len() * 2);
            for argument in arguments {
                match argument {
                    Term::Apply(entry, pair) if entry == ENTRY && pair.len() == 2 => {
                        children.push((&pair[0], Sort::Named(key.clone())));
                        children.push((&pair[1], Sort::Named(value.clone())));
                    },
                    other => {
                        return Some(Err(format!(
                            "`{other}` stands in a map, where an entry `({ENTRY} key value)` is required"
                        )))
                    },
                }
            }
            Ok(children)
        },
        Some(sort @ Sort::Map { kind, .. }) if label_of(kind) == Some(label) => Err(format!(
            "`({label} ...)` at sort {sort}: the entries of a path map are not read in a term"
        )),
        Some(sort) => Err(format!("`({label} ...)` is {noun} and is used at sort {sort}")),
        None => Err(format!(
            "`({label} ...)` is {noun} and stands at a position with no collection sort"
        )),
    })
}

/// The sort of a node inside a collection, as [`child_sort`] carries it.
#[derive(Clone)]
pub(crate) enum Inside {
    /// A term of this sort, or of no first-order sort.
    Sort(Option<Sort>),
    /// An entry of a map with these key and value sorts. An entry has no
    /// sort of its own.
    Entry { key: String, value: String },
}

/// What stands at argument `index` of a node with a reserved label, given
/// what the node itself is. `None` when `label` is not reserved or does not
/// fit.
pub(crate) fn child_sort(label: &str, index: usize, node: &Inside) -> Option<Inside> {
    match node {
        Inside::Entry { key, value } if label == ENTRY => match index {
            0 => Some(Inside::Sort(Some(Sort::Named(key.clone())))),
            1 => Some(Inside::Sort(Some(Sort::Named(value.clone())))),
            _ => None,
        },
        Inside::Sort(Some(Sort::Collection { kind, of })) if label_of(kind) == Some(label) => {
            Some(Inside::Sort(Some(Sort::Named(of.clone()))))
        },
        Inside::Sort(Some(Sort::Map { kind, key, value }))
            if label_of(kind) == Some(label) && label == MAP =>
        {
            Some(Inside::Entry { key: key.clone(), value: value.clone() })
        },
        _ => None,
    }
}
