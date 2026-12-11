use super::binder::optional::{
    BinderSyntaxObservation, BinderSyntaxReader, OptionalOperationObservation,
};
use super::binder::rule::{BinderRuleReader, MapZipObservation};
use super::binder::term_param::{TermParamLeafKind, TermParamObservation, TermParamReader};
use mettail_ast::grammar::DelimitedRegionKind;
use mettail_grammar_core::term_param_walk::{
    try_fold_term_param_leaves, BinderPresenceError, TermParamWalkEvent,
};
use std::borrow::Cow;
use std::collections::HashSet;
use std::convert::Infallible;
use std::ops::ControlFlow;

#[derive(Debug, Clone, Copy)]
pub enum FieldSlotSource<P, N> {
    TokenText {
        kind: N,
    },
    GuestBody {
        open: N,
        close: N,
        kind: DelimitedRegionKind,
    },
    Param(P),
}

pub struct FieldSlot<P, N> {
    pub name: String,
    pub source: FieldSlotSource<P, N>,
    pub optional: bool,
}

pub struct FieldLayout<P, N> {
    pub slots: Vec<FieldSlot<P, N>>,
}

pub type ReaderSlot<'s, R> =
    FieldSlot<<R as TermParamReader<'s>>::Param, <R as BinderSyntaxReader<'s>>::Name>;
pub type ReaderLayout<'s, R> =
    FieldLayout<<R as TermParamReader<'s>>::Param, <R as BinderSyntaxReader<'s>>::Name>;

#[derive(Clone, Copy, Debug)]
pub enum FieldLayoutEvent<P, S, N, Q, O> {
    Parameter(TermParamWalkEvent<P, S>),
    ReadTopLength(S),
    ReadTopIndex {
        params: S,
        index: usize,
    },
    ObserveTopParameter(P),
    ReadSpelling(N),
    ReserveText(usize),
    CopyText(usize),
    ReserveSlots(usize),
    PushSlot,
    ReadIdentity(P),
    CompareIdentity,
    CompareSpelling {
        candidate: N,
        query_bytes: usize,
    },
    CompareOptional {
        left: bool,
        right: bool,
    },
    AdvanceOrdinal,
    ReadSyntaxLength(Q),
    ReadSyntaxIndex {
        sequence: Q,
        index: usize,
    },
    ReadOperation(O),
    ReadMapZip(O),
    ReserveWork(usize),
    PushWork {
        sequence: Q,
        index: usize,
        optional: bool,
    },
    PopWork,
    ReadSlot,
    ReserveReached(usize),
    InsertReached,
    ContainsReached,
    SetTrailing,
    CheckTextSize {
        prefix: usize,
        bytes: usize,
    },
    PublishLayout,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FieldLayoutError<E> {
    Admission(E),
    Allocation,
    InvalidParameterIndex { index: usize },
    InvalidSyntaxIndex { index: usize },
    NonParameterDeclaration,
    SizeOverflow,
}

pub type LayoutEventFor<'s, R> = FieldLayoutEvent<
    <R as TermParamReader<'s>>::Param,
    <R as TermParamReader<'s>>::Parameters,
    <R as BinderSyntaxReader<'s>>::Name,
    <R as BinderSyntaxReader<'s>>::Sequence,
    <R as BinderSyntaxReader<'s>>::Operation,
>;

pub fn selected_scope_param_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    term_context: R::Parameters,
) -> Option<R::Param> {
    infallible(try_selected_scope_param_in(reader, term_context, &mut |_| {
        Ok::<_, Infallible>(())
    }))
}

fn try_selected_scope_param_in<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    term_context: R::Parameters,
    admit: &mut impl FnMut(LayoutEventFor<'s, R>) -> Result<(), E>,
) -> Result<Option<R::Param>, FieldLayoutError<E>> {
    for multiple in [true, false] {
        admit(FieldLayoutEvent::ReadTopLength(term_context))
            .map_err(FieldLayoutError::Admission)?;
        for index in 0..reader.params_len(term_context) {
            admit(FieldLayoutEvent::ReadTopIndex { params: term_context, index })
                .map_err(FieldLayoutError::Admission)?;
            let param = reader
                .param_at(term_context, index)
                .ok_or(FieldLayoutError::InvalidParameterIndex { index })?;
            admit(FieldLayoutEvent::ObserveTopParameter(param))
                .map_err(FieldLayoutError::Admission)?;
            if matches!(
                (multiple, reader.param(param)),
                (true, TermParamObservation::MultiAbstraction { .. })
                    | (false, TermParamObservation::Abstraction { .. })
            ) {
                return Ok(Some(param));
            }
        }
    }
    Ok(None)
}

pub fn field_layout_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    term_context: R::Parameters,
    syntax_pattern: Option<R::Sequence>,
) -> ReaderLayout<'s, R> {
    infallible(try_field_layout_in(reader, term_context, syntax_pattern, |_| {
        Ok::<_, Infallible>(())
    }))
}

pub fn try_field_layout_in<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    term_context: R::Parameters,
    syntax_pattern: Option<R::Sequence>,
    mut admit: impl FnMut(LayoutEventFor<'s, R>) -> Result<(), E>,
) -> Result<ReaderLayout<'s, R>, FieldLayoutError<E>> {
    let Some(syntax_pattern) = syntax_pattern else {
        let slots = try_declaration_order_in(reader, term_context, false, Vec::new(), &mut admit)?;
        admit(FieldLayoutEvent::PublishLayout).map_err(FieldLayoutError::Admission)?;
        return Ok(FieldLayout { slots });
    };
    let selected = try_selected_scope_param_in(reader, term_context, &mut admit)?;
    let mut slots = Vec::new();
    try_walk_pattern_in(
        reader,
        syntax_pattern,
        term_context,
        selected,
        false,
        &mut slots,
        &mut admit,
    )?;
    let mut reached = HashSet::new();
    for slot in &slots {
        admit(FieldLayoutEvent::ReadSlot).map_err(FieldLayoutError::Admission)?;
        if let FieldSlotSource::Param(param) = slot.source {
            admit(FieldLayoutEvent::ReadIdentity(param)).map_err(FieldLayoutError::Admission)?;
            let key = reader.param_key(param);
            admit(FieldLayoutEvent::ReserveReached(1)).map_err(FieldLayoutError::Admission)?;
            reached
                .try_reserve(1)
                .map_err(|_| FieldLayoutError::Allocation)?;
            admit(FieldLayoutEvent::InsertReached).map_err(FieldLayoutError::Admission)?;
            reached.insert(key);
        }
    }
    let declarations =
        try_declaration_order_in(reader, term_context, false, Vec::new(), &mut admit)?;
    let mut trailing = None;
    for slot in declarations {
        admit(FieldLayoutEvent::ReadSlot).map_err(FieldLayoutError::Admission)?;
        // Declaration order holds parameter slots only (`try_declaration_order_in`);
        // `NonParameterDeclaration` names a declaration-order slot of another source.
        let FieldSlotSource::Param(param) = slot.source else {
            return Err(FieldLayoutError::NonParameterDeclaration);
        };
        let is_selected = match selected {
            Some(scope) => try_same_param(reader, scope, param, &mut admit)?,
            None => false,
        };
        if is_selected {
            admit(FieldLayoutEvent::SetTrailing).map_err(FieldLayoutError::Admission)?;
            trailing = Some(slot);
        } else {
            admit(FieldLayoutEvent::ReadIdentity(param)).map_err(FieldLayoutError::Admission)?;
            let key = reader.param_key(param);
            admit(FieldLayoutEvent::ContainsReached).map_err(FieldLayoutError::Admission)?;
            if !reached.contains(&key) {
                try_push_slot::<R, E>(&mut slots, slot, &mut admit)?;
            }
        }
    }
    if let Some(slot) = trailing {
        try_push_slot::<R, E>(&mut slots, slot, &mut admit)?;
    }
    admit(FieldLayoutEvent::PublishLayout).map_err(FieldLayoutError::Admission)?;
    Ok(FieldLayout { slots })
}

pub fn push_declaration_order_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    term_context: R::Parameters,
    optional: bool,
    out: &mut Vec<ReaderSlot<'s, R>>,
) {
    *out = infallible(try_declaration_order_in(
        reader,
        term_context,
        optional,
        std::mem::take(out),
        &mut |_| Ok::<_, Infallible>(()),
    ));
}

fn try_declaration_order_in<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    term_context: R::Parameters,
    optional: bool,
    out: Vec<ReaderSlot<'s, R>>,
    admit: &mut impl FnMut(LayoutEventFor<'s, R>) -> Result<(), E>,
) -> Result<Vec<ReaderSlot<'s, R>>, FieldLayoutError<E>> {
    try_fold_term_param_leaves(
        reader,
        term_context,
        optional,
        out,
        admit,
        |admit, event| {
            admit(FieldLayoutEvent::Parameter(event)).map_err(FieldLayoutError::Admission)
        },
        |admit, slots, leaf| {
            let name = try_copy_name(reader, leaf_name(leaf.kind), admit)
                .map_err(BinderPresenceError::Admission)?;
            try_push_slot::<R, E>(
                slots,
                FieldSlot {
                    name,
                    source: FieldSlotSource::Param(leaf.kind.param()),
                    optional: leaf.is_optional,
                },
                admit,
            )
            .map_err(BinderPresenceError::Admission)?;
            Ok(ControlFlow::Continue(()))
        },
    )
    .map_err(from_parameter_error)
}

pub fn find_param_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    term_context: R::Parameters,
    name: &str,
) -> Option<(R::Param, bool)> {
    infallible(try_find_param_in(reader, term_context, name, &mut |_| Ok::<_, Infallible>(())))
}

fn try_find_param_in<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    term_context: R::Parameters,
    name: &str,
    admit: &mut impl FnMut(LayoutEventFor<'s, R>) -> Result<(), E>,
) -> Result<Option<(R::Param, bool)>, FieldLayoutError<E>> {
    try_fold_term_param_leaves(
        reader,
        term_context,
        false,
        None,
        admit,
        |admit, event| {
            admit(FieldLayoutEvent::Parameter(event)).map_err(FieldLayoutError::Admission)
        },
        |admit, found, leaf| {
            let candidate = leaf_name(leaf.kind);
            admit(FieldLayoutEvent::CompareSpelling { candidate, query_bytes: name.len() })
                .map_err(FieldLayoutError::Admission)
                .map_err(BinderPresenceError::Admission)?;
            if reader.name_matches_spelling(candidate, name) {
                *found = Some((leaf.kind.param(), leaf.is_optional));
                Ok(ControlFlow::Break(()))
            } else {
                Ok(ControlFlow::Continue(()))
            }
        },
    )
    .map_err(from_parameter_error)
}

fn try_push_named_param_in<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    name: String,
    term_context: R::Parameters,
    selected: Option<R::Param>,
    out: &mut Vec<ReaderSlot<'s, R>>,
    admit: &mut impl FnMut(LayoutEventFor<'s, R>) -> Result<(), E>,
) -> Result<(), FieldLayoutError<E>> {
    if let Some((param, optional)) = try_find_param_in(reader, term_context, &name, admit)? {
        if let Some(scope) = selected {
            if try_same_param(reader, scope, param, admit)? {
                return Ok(());
            }
        }
        try_push_slot::<R, E>(
            out,
            FieldSlot {
                name,
                source: FieldSlotSource::Param(param),
                optional,
            },
            admit,
        )?;
    }
    Ok(())
}

pub fn walk_pattern_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    exprs: R::Sequence,
    term_context: R::Parameters,
    selected: Option<R::Param>,
    optional: bool,
    out: &mut Vec<ReaderSlot<'s, R>>,
) {
    infallible(try_walk_pattern_in(
        reader,
        exprs,
        term_context,
        selected,
        optional,
        out,
        &mut |_| Ok::<_, Infallible>(()),
    ))
}

fn try_push_syntax_work<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    sequence: R::Sequence,
    optional: bool,
    work: &mut Vec<(R::Sequence, usize, bool)>,
    admit: &mut impl FnMut(LayoutEventFor<'s, R>) -> Result<(), E>,
) -> Result<(), FieldLayoutError<E>> {
    admit(FieldLayoutEvent::ReadSyntaxLength(sequence)).map_err(FieldLayoutError::Admission)?;
    let len = reader.sequence_len(sequence);
    admit(FieldLayoutEvent::ReserveWork(len)).map_err(FieldLayoutError::Admission)?;
    work.try_reserve(len)
        .map_err(|_| FieldLayoutError::Allocation)?;
    for index in (0..len).rev() {
        admit(FieldLayoutEvent::PushWork { sequence, index, optional })
            .map_err(FieldLayoutError::Admission)?;
        work.push((sequence, index, optional));
    }
    Ok(())
}

fn try_walk_pattern_in<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    exprs: R::Sequence,
    term_context: R::Parameters,
    selected: Option<R::Param>,
    optional: bool,
    out: &mut Vec<ReaderSlot<'s, R>>,
    admit: &mut impl FnMut(LayoutEventFor<'s, R>) -> Result<(), E>,
) -> Result<(), FieldLayoutError<E>> {
    let mut work = Vec::new();
    try_push_syntax_work(reader, exprs, optional, &mut work, admit)?;
    while !work.is_empty() {
        admit(FieldLayoutEvent::PopWork).map_err(FieldLayoutError::Admission)?;
        let (sequence, index, optional) = work.pop().expect("nonempty syntax work");
        admit(FieldLayoutEvent::ReadSyntaxIndex { sequence, index })
            .map_err(FieldLayoutError::Admission)?;
        match reader
            .at(sequence, index)
            .ok_or(FieldLayoutError::InvalidSyntaxIndex { index })?
        {
            BinderSyntaxObservation::Literal(_) => {},
            BinderSyntaxObservation::TokenKind { name, bind } => {
                let field_name = try_token_name(reader, name, bind, admit)?;
                try_push_slot::<R, E>(
                    out,
                    FieldSlot {
                        name: field_name,
                        source: FieldSlotSource::TokenText { kind: name },
                        optional,
                    },
                    admit,
                )?;
            },
            BinderSyntaxObservation::Param(name) => {
                let name = try_copy_name(reader, name, admit)?;
                try_push_named_param_in(reader, name, term_context, selected, out, admit)?;
            },
            BinderSyntaxObservation::GuestBody { open, close, bind, kind } => {
                let name = try_copy_name(reader, bind, admit)?;
                try_push_slot::<R, E>(
                    out,
                    FieldSlot {
                        name,
                        source: FieldSlotSource::GuestBody { open, close, kind },
                        optional,
                    },
                    admit,
                )?;
            },
            BinderSyntaxObservation::Op(operation) => {
                admit(FieldLayoutEvent::ReadOperation(operation))
                    .map_err(FieldLayoutError::Admission)?;
                match reader.operation(operation) {
                    OptionalOperationObservation::Opt { inner } => {
                        try_push_syntax_work(reader, inner, true, &mut work, admit)?;
                    },
                    OptionalOperationObservation::Sep { collection, source: None, .. } => {
                        let name = try_copy_name(reader, collection, admit)?;
                        try_push_named_param_in(reader, name, term_context, selected, out, admit)?;
                    },
                    OptionalOperationObservation::Sep { source: Some(source), .. } => {
                        admit(FieldLayoutEvent::ReadMapZip(source))
                            .map_err(FieldLayoutError::Admission)?;
                        if let MapZipObservation::Map { source: zip, .. } =
                            reader.map_zip_operation(source)
                        {
                            admit(FieldLayoutEvent::ReadMapZip(zip))
                                .map_err(FieldLayoutError::Admission)?;
                            if let MapZipObservation::Zip { left, .. } =
                                reader.map_zip_operation(zip)
                            {
                                let name = try_copy_name(reader, left, admit)?;
                                try_push_named_param_in(
                                    reader,
                                    name,
                                    term_context,
                                    selected,
                                    out,
                                    admit,
                                )?;
                            }
                        }
                    },
                    OptionalOperationObservation::Other(_) => {},
                }
            },
        }
    }
    Ok(())
}

fn try_token_name<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    kind: <R as BinderSyntaxReader<'s>>::Name,
    bind: Option<<R as BinderSyntaxReader<'s>>::Name>,
    admit: &mut impl FnMut(LayoutEventFor<'s, R>) -> Result<(), E>,
) -> Result<String, FieldLayoutError<E>> {
    if let Some(bind) = bind {
        return try_copy_name(reader, bind, admit);
    }
    admit(FieldLayoutEvent::ReadSpelling(kind)).map_err(FieldLayoutError::Admission)?;
    let spelling = reader.name_spelling(kind);
    let prefix = "__tok_";
    admit(FieldLayoutEvent::CheckTextSize {
        prefix: prefix.len(),
        bytes: spelling.len(),
    })
    .map_err(FieldLayoutError::Admission)?;
    let len = prefix
        .len()
        .checked_add(spelling.len())
        .ok_or(FieldLayoutError::SizeOverflow)?;
    admit(FieldLayoutEvent::ReserveText(len)).map_err(FieldLayoutError::Admission)?;
    let mut name = String::new();
    name.try_reserve_exact(len)
        .map_err(|_| FieldLayoutError::Allocation)?;
    admit(FieldLayoutEvent::CopyText(prefix.len())).map_err(FieldLayoutError::Admission)?;
    name.push_str(prefix);
    admit(FieldLayoutEvent::CopyText(spelling.len())).map_err(FieldLayoutError::Admission)?;
    name.push_str(&spelling);
    Ok(name)
}

pub fn argument_ordinal_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    term_context: R::Parameters,
    slot: &ReaderSlot<'s, R>,
) -> Option<usize> {
    infallible(try_argument_ordinal_in(reader, term_context, slot, |_| Ok::<_, Infallible>(())))
}

pub fn try_argument_ordinal_in<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    term_context: R::Parameters,
    slot: &ReaderSlot<'s, R>,
    mut admit: impl FnMut(LayoutEventFor<'s, R>) -> Result<(), E>,
) -> Result<Option<usize>, FieldLayoutError<E>> {
    let FieldSlotSource::Param(param) = slot.source else {
        return Ok(None);
    };
    try_fold_term_param_leaves(
        reader,
        term_context,
        false,
        (0usize, None),
        &mut admit,
        |admit, event| {
            admit(FieldLayoutEvent::Parameter(event)).map_err(FieldLayoutError::Admission)
        },
        |admit, (ordinal, found), leaf| {
            let matches = try_same_param(reader, leaf.kind.param(), param, admit)
                .map_err(BinderPresenceError::Admission)?;
            if matches {
                admit(FieldLayoutEvent::CompareOptional {
                    left: leaf.is_optional,
                    right: slot.optional,
                })
                .map_err(FieldLayoutError::Admission)
                .map_err(BinderPresenceError::Admission)?;
                *found = (leaf.is_optional == slot.optional).then_some(*ordinal);
                return Ok(ControlFlow::Break(()));
            }
            admit(FieldLayoutEvent::AdvanceOrdinal)
                .map_err(FieldLayoutError::Admission)
                .map_err(BinderPresenceError::Admission)?;
            *ordinal = ordinal
                .checked_add(1)
                .ok_or(BinderPresenceError::Admission(FieldLayoutError::SizeOverflow))?;
            Ok(ControlFlow::Continue(()))
        },
    )
    .map(|(_, found)| found)
    .map_err(from_parameter_error)
}

fn leaf_name<P, N, T>(kind: TermParamLeafKind<P, N, T>) -> N {
    match kind {
        TermParamLeafKind::Simple { name, .. } | TermParamLeafKind::GuardBody { name, .. } => name,
        TermParamLeafKind::Abstraction { body, .. }
        | TermParamLeafKind::MultiAbstraction { body, .. } => body,
    }
}

fn try_copy_name<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    name: <R as BinderSyntaxReader<'s>>::Name,
    admit: &mut impl FnMut(LayoutEventFor<'s, R>) -> Result<(), E>,
) -> Result<String, FieldLayoutError<E>> {
    admit(FieldLayoutEvent::ReadSpelling(name)).map_err(FieldLayoutError::Admission)?;
    match reader.name_spelling(name) {
        Cow::Owned(value) => Ok(value),
        Cow::Borrowed(value) => {
            admit(FieldLayoutEvent::ReserveText(value.len()))
                .map_err(FieldLayoutError::Admission)?;
            let mut copied = String::new();
            copied
                .try_reserve_exact(value.len())
                .map_err(|_| FieldLayoutError::Allocation)?;
            admit(FieldLayoutEvent::CopyText(value.len())).map_err(FieldLayoutError::Admission)?;
            copied.push_str(value);
            Ok(copied)
        },
    }
}

fn try_push_slot<'s, R: BinderRuleReader<'s>, E>(
    slots: &mut Vec<ReaderSlot<'s, R>>,
    slot: ReaderSlot<'s, R>,
    admit: &mut impl FnMut(LayoutEventFor<'s, R>) -> Result<(), E>,
) -> Result<(), FieldLayoutError<E>> {
    admit(FieldLayoutEvent::ReserveSlots(1)).map_err(FieldLayoutError::Admission)?;
    slots
        .try_reserve(1)
        .map_err(|_| FieldLayoutError::Allocation)?;
    admit(FieldLayoutEvent::PushSlot).map_err(FieldLayoutError::Admission)?;
    slots.push(slot);
    Ok(())
}

fn try_same_param<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    left: R::Param,
    right: R::Param,
    admit: &mut impl FnMut(LayoutEventFor<'s, R>) -> Result<(), E>,
) -> Result<bool, FieldLayoutError<E>> {
    admit(FieldLayoutEvent::ReadIdentity(left)).map_err(FieldLayoutError::Admission)?;
    let left = reader.param_key(left);
    admit(FieldLayoutEvent::ReadIdentity(right)).map_err(FieldLayoutError::Admission)?;
    let right = reader.param_key(right);
    admit(FieldLayoutEvent::CompareIdentity).map_err(FieldLayoutError::Admission)?;
    Ok(left == right)
}

fn from_parameter_error<E>(error: BinderPresenceError<FieldLayoutError<E>>) -> FieldLayoutError<E> {
    match error {
        BinderPresenceError::Admission(error) => error,
        BinderPresenceError::Allocation => FieldLayoutError::Allocation,
        BinderPresenceError::InvalidParameterIndex { index } => {
            FieldLayoutError::InvalidParameterIndex { index }
        },
    }
}

fn infallible<T>(result: Result<T, FieldLayoutError<Infallible>>) -> T {
    match result {
        Ok(value) => value,
        Err(FieldLayoutError::Admission(error)) => match error {},
        Err(error) => panic!("field layout failed: {error:?}"),
    }
}

#[cfg(test)]
mod tests;
