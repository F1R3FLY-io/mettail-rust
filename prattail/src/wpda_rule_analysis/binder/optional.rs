//! Original optional binder classifier over shallow borrowed syntax observations.
//!
//! The frame loop is shared without rebuilding syntax or deriving another
//! automaton. Macro syntax uses borrowed AST handles; an owned-image adapter
//! supplies validated immutable handles. Helpers run only at their original
//! field sites, including on paths that later refuse classification.

use super::{
    ActionArgKind, BinderNumericError, BinderPosition, CollectionSepInfo, ParamKind,
    ParameterAction,
};
use mettail_ast::grammar::DelimitedRegionKind;
use mettail_ast::types::CollectionType;
use std::collections::HashMap;

/// One syntax node, preserving borrowed payloads and opaque operation identity.
pub enum BinderSyntaxObservation<'syntax, N, O> {
    Literal(&'syntax str),
    Param(N),
    TokenKind {
        name: N,
        bind: Option<N>,
    },
    GuestBody {
        open: N,
        close: N,
        bind: N,
        kind: DelimitedRegionKind,
    },
    Op(O),
}

/// Only operations understood by the original optional-body classifier.
/// Other operations retain their handles and are rejected without traversal.
pub enum OptionalOperationObservation<'syntax, N, S, O> {
    Opt {
        inner: S,
    },
    Sep {
        collection: N,
        separator: &'syntax str,
        source: Option<O>,
    },
    Other(O),
}

/// Read immutable syntax one node at a time, without eager recursive projection.
///
/// Every sequence and operation handle must belong to the reader. For a sequence,
/// `at` returns a node exactly when its index is below `sequence_len`; observations
/// and lengths remain unchanged throughout classification. Name conversion must
/// yield its exact, stable authored spelling. The macro adapter satisfies these
/// laws with slice indexing and borrowed identifiers; image adapters must validate
/// their handles before entering this classifier.
///
/// These laws and the original frame-loop correspondence are modeled in
/// `BinderOptionalProjection.v`. They do not certify arbitrary reader or helper
/// implementations, allocation failure, or unwinding.
pub trait BinderSyntaxReader<'syntax> {
    type Sequence: Copy;
    type Name: Copy + ToString;
    type Operation: Copy;

    fn sequence_len(&self, sequence: Self::Sequence) -> usize;
    fn at(
        &self,
        sequence: Self::Sequence,
        index: usize,
    ) -> Option<BinderSyntaxObservation<'syntax, Self::Name, Self::Operation>>;
    fn operation(
        &self,
        operation: Self::Operation,
    ) -> OptionalOperationObservation<'syntax, Self::Name, Self::Sequence, Self::Operation>;
}

/// Retain the original first-position dispatch summary without traversing children.
pub fn optional_first_token_set(positions: &[BinderPosition]) -> Vec<String> {
    let Some(first) = positions.first() else {
        return Vec::new();
    };
    match first {
        BinderPosition::Literal(text) => vec![text.clone()],
        BinderPosition::OptionalGroup { first_token_set, .. } => first_token_set.clone(),
        _ => Vec::new(),
    }
}

#[derive(Debug)]
pub struct OptionalBody {
    pub positions: Vec<BinderPosition>,
    pub action_args: Vec<ActionArgKind>,
    pub parameter_actions: Vec<ParameterAction>,
}

/// Compile a syntax-pattern optional body into recursive binder/action models
/// without recursing on the native stack.
///
/// Each `Frame` is one suspended sequence. Completing a child optional appends
/// its two model nodes to the parent and resumes the parent's next item. This is
/// the construction-time PDA paired with the runtime optional-group PDA.
pub fn classify_optional_body<'syntax, R: BinderSyntaxReader<'syntax>>(
    reader: &R,
    root: R::Sequence,
    param_map: &HashMap<String, ParamKind>,
    next_group_idx: &mut u32,
    collection_slots_so_far: &mut u8,
    guest_nested_open_kinds: impl FnMut(&str) -> Vec<String>,
    kv_sep_for: impl FnMut(&CollectionType) -> Option<String>,
) -> Option<OptionalBody> {
    try_classify_optional_body(
        reader,
        root,
        param_map,
        next_group_idx,
        collection_slots_so_far,
        guest_nested_open_kinds,
        kv_sep_for,
    )
    .ok()
    .flatten()
}

/// Run the same optional frame worker with explicit numeric refusal.
///
/// The legacy wrapper erases numeric errors to its original None result. The
/// fallible main binder worker calls this entry directly so width failures are
/// not mistaken for structural nonmatches. On refusal, caller counters and
/// callbacks retain exactly the already-completed prefix; no descriptor escapes.
pub fn try_classify_optional_body<'syntax, R: BinderSyntaxReader<'syntax>>(
    reader: &R,
    root: R::Sequence,
    param_map: &HashMap<String, ParamKind>,
    next_group_idx: &mut u32,
    collection_slots_so_far: &mut u8,
    mut guest_nested_open_kinds: impl FnMut(&str) -> Vec<String>,
    mut kv_sep_for: impl FnMut(&CollectionType) -> Option<String>,
) -> Result<Option<OptionalBody>, BinderNumericError> {
    struct Frame<S> {
        items: S,
        next: usize,
        positions: Vec<BinderPosition>,
        args: Vec<ActionArgKind>,
        group_idx: Option<u32>,
    }

    let mut frames = vec![Frame {
        items: root,
        next: 0,
        positions: Vec::new(),
        args: Vec::new(),
        group_idx: None,
    }];

    let mut parameter_actions = Vec::new();
    let mut path = Vec::new();
    loop {
        let finished = frames
            .last()
            .is_some_and(|frame| frame.next == reader.sequence_len(frame.items));
        if finished {
            let Some(completed) = frames.pop() else {
                return Ok(None);
            };
            if let Some(parent) = frames.last_mut() {
                path.pop();
                let Some(group_idx) = completed.group_idx else {
                    return Ok(None);
                };
                if completed.positions.is_empty() {
                    return Ok(None);
                }
                let first_token_set = optional_first_token_set(&completed.positions);
                parent.positions.push(BinderPosition::OptionalGroup {
                    positions: completed.positions,
                    group_idx,
                    first_token_set,
                });
                parent.args.push(ActionArgKind::Optional(completed.args));
                continue;
            }
            return Ok(Some(OptionalBody {
                positions: completed.positions,
                action_args: completed.args,
                parameter_actions,
            }));
        }

        let Some(frame) = frames.last_mut() else {
            return Ok(None);
        };
        let item_idx = frame.next;
        frame.next += 1;
        match reader
            .at(frame.items, item_idx)
            .expect("optional frame cursor is in bounds")
        {
            BinderSyntaxObservation::Literal(text) => {
                frame
                    .positions
                    .push(BinderPosition::Literal(text.to_owned()));
            },
            BinderSyntaxObservation::TokenKind { name, bind } => {
                let kind_name = name.to_string();
                let param_name = bind
                    .map(|name| name.to_string())
                    .unwrap_or_else(|| format!("__tok_{kind_name}"));
                frame.positions.push(BinderPosition::TokenKindCapture {
                    kind_name,
                    param_name: param_name.clone(),
                });
                frame.args.push(ActionArgKind::TokenText { param_name });
            },
            BinderSyntaxObservation::GuestBody { open, close, bind, kind } => {
                let param_name = bind.to_string();
                frame.positions.push(BinderPosition::GuestBodyCapture {
                    open_kind: open.to_string(),
                    nested_open_kinds: guest_nested_open_kinds(&open.to_string()),
                    close_kind: close.to_string(),
                    param_name: param_name.clone(),
                });
                frame
                    .args
                    .push(ActionArgKind::GuestBody { param_name, kind });
            },
            BinderSyntaxObservation::Param(name) => {
                let param_name = name.to_string();
                let Some(kind) = param_map.get(&param_name) else {
                    return Ok(None);
                };
                let mut action_path = path.clone();
                action_path.push(frame.args.len());
                parameter_actions.push(ParameterAction {
                    name: param_name.clone(),
                    path: action_path,
                });
                match kind {
                    ParamKind::Binder => {
                        frame.positions.push(BinderPosition::BinderListLoop {
                            separator: String::new(),
                            close: String::new(),
                            inner_positions: vec![BinderPosition::BinderIdent],
                            collection_param_cat: None,
                            allow_empty: false,
                            allow_multi: false,
                            slot_idx: 0,
                        });
                        frame.args.push(ActionArgKind::BinderName);
                    },
                    ParamKind::Body { cat } | ParamKind::Simple { cat }
                        if mettail_ast::grammar::NonTerminalKind::classify(cat)
                            == mettail_ast::grammar::NonTerminalKind::Ident =>
                    {
                        frame.positions.push(BinderPosition::IdentTextCapture {
                            param_name: param_name.clone(),
                        });
                        frame.args.push(ActionArgKind::IdentText { param_name });
                    },
                    ParamKind::Body { cat } | ParamKind::Simple { cat } => {
                        frame.positions.push(BinderPosition::ParamParse {
                            cat: cat.clone(),
                            collection: None,
                        });
                        frame.args.push(ActionArgKind::Term(cat.clone()));
                    },
                    ParamKind::Guard => {
                        frame.positions.push(BinderPosition::GuardSlot);
                        frame.args.push(ActionArgKind::Predicate);
                    },
                    ParamKind::BinderList | ParamKind::SimpleCollection { .. } => return Ok(None),
                }
            },
            BinderSyntaxObservation::Op(operation) => match reader.operation(operation) {
                OptionalOperationObservation::Opt { inner } => {
                    let group_idx = *next_group_idx;
                    *next_group_idx = next_group_idx
                        .checked_add(1)
                        .ok_or(BinderNumericError::OptionalGroup)?;
                    path.push(frame.args.len());
                    frames.push(Frame {
                        items: inner,
                        next: 0,
                        positions: Vec::new(),
                        args: Vec::new(),
                        group_idx: Some(group_idx),
                    });
                },
                OptionalOperationObservation::Sep { collection, separator, source: None } => {
                    let close = match reader.at(frame.items, frame.next) {
                        Some(BinderSyntaxObservation::Literal(text)) => text.to_owned(),
                        _ => return Ok(None),
                    };
                    frame.next += 1;
                    let Some(kind) = param_map.get(&collection.to_string()) else {
                        return Ok(None);
                    };
                    let mut action_path = path.clone();
                    action_path.push(frame.args.len());
                    parameter_actions.push(ParameterAction {
                        name: collection.to_string(),
                        path: action_path,
                    });
                    match kind {
                        ParamKind::BinderList => {
                            frame.positions.push(BinderPosition::BinderListLoop {
                                separator: separator.to_owned(),
                                close,
                                inner_positions: vec![BinderPosition::BinderIdent],
                                collection_param_cat: None,
                                allow_empty: true,
                                allow_multi: true,
                                slot_idx: 0,
                            });
                            frame.args.push(ActionArgKind::BinderList);
                        },
                        ParamKind::SimpleCollection { elem_cat, coll_kind } => {
                            let slot_idx = *collection_slots_so_far;
                            *collection_slots_so_far = collection_slots_so_far
                                .checked_add(1)
                                .ok_or(BinderNumericError::OptionalSlot)?;
                            frame.positions.push(BinderPosition::ParamParse {
                                cat: elem_cat.clone(),
                                collection: Some(CollectionSepInfo {
                                    separator: separator.to_owned(),
                                    close,
                                    elem_cat: elem_cat.clone(),
                                    key_val_separator: kv_sep_for(coll_kind),
                                    slot_idx,
                                }),
                            });
                            frame.args.push(ActionArgKind::CollectionDrain {
                                elem_cat: elem_cat.clone(),
                                coll_kind: coll_kind.clone(),
                            });
                        },
                        _ => return Ok(None),
                    }
                },
                _ => return Ok(None),
            },
        }
    }
}
