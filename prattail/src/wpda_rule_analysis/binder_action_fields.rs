use super::binder::optional::BinderSyntaxReader;
use super::binder::rule::{BinderRuleReader, BinderTypeObservation};
use super::binder::term_param::{TermParamLeafKind, TermParamObservation, TermParamReader};
use super::binder::{ActionArgKind, BinderShape};
use super::field_layout::{FieldSlotSource, ReaderLayout, ReaderSlot};
use mettail_ast::types::CollectionType;
use mettail_grammar_core::allocation_policy::{AllocationFailure, AllocationPolicy};
use mettail_grammar_core::term_param_walk::{
    try_fold_term_param_leaves, BinderPresenceError, TermParamWalkEvent,
};
use std::collections::HashMap;
use std::convert::Infallible;
use std::ops::ControlFlow;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SelectedActionField {
    Value {
        path: Vec<usize>,
    },
    Scope {
        binder: Vec<usize>,
        body: Vec<usize>,
        multiple: bool,
        optional: bool,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FieldShapeTag {
    TokenText,
    IdentText,
    GuestBody,
    Term(String),
    Collection(String, CollectionType),
    Predicate,
    Scope,
    Unmodelled,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldShape {
    pub tag: FieldShapeTag,
    pub optional: bool,
}

#[derive(Clone, Copy, Debug)]
pub enum ActionSelectionEvent<P, S, N, T> {
    Parameter(TermParamWalkEvent<P, S>),
    Read,
    ReadParameter(P),
    ReadIdentity(P),
    ReadSpelling(N),
    ReadType(T),
    CompareNames(N, N),
    ReserveSlots(usize),
    ReserveText(usize),
    CopyText(usize),
    ReservePath(usize),
    CopyPath(usize),
    Write,
    Publish,
}

pub type SelectionEventFor<'s, R> = ActionSelectionEvent<
    <R as TermParamReader<'s>>::Param,
    <R as TermParamReader<'s>>::Parameters,
    <R as BinderSyntaxReader<'s>>::Name,
    <R as TermParamReader<'s>>::Type,
>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ActionSelectionError<E> {
    Admission(E),
    Allocation,
    SizeOverflow,
    InvalidParameterIndex(usize),
    Invalid(String),
}

/// A refusal of the copy, reservation and field-shape helpers: an admission refusal or a
/// failed reservation under the allocation policy `F`. Those helpers refuse in no other
/// way, so their static instantiation (`F = Infallible`, admission `Infallible`) has no
/// refusal value.
enum CopyError<E, F> {
    Admission(E),
    Allocation(F),
}

impl<E> From<CopyError<E, AllocationFailure>> for ActionSelectionError<E> {
    fn from(error: CopyError<E, AllocationFailure>) -> Self {
        match error {
            CopyError::Admission(error) => Self::Admission(error),
            CopyError::Allocation(AllocationFailure) => Self::Allocation,
        }
    }
}

fn reserve<T, P, S, N, Y, E, F: AllocationPolicy>(
    values: &mut Vec<T>,
    count: usize,
    admit: &mut impl FnMut(ActionSelectionEvent<P, S, N, Y>) -> Result<(), E>,
) -> Result<(), CopyError<E, F>> {
    admit(ActionSelectionEvent::ReserveSlots(count)).map_err(CopyError::Admission)?;
    F::reserve_exact(values, count).map_err(CopyError::Allocation)
}

fn copy_text<P, S, N, T, E, F: AllocationPolicy>(
    text: &str,
    admit: &mut impl FnMut(ActionSelectionEvent<P, S, N, T>) -> Result<(), E>,
) -> Result<String, CopyError<E, F>> {
    admit(ActionSelectionEvent::Read).map_err(CopyError::Admission)?;
    let mut result = String::new();
    admit(ActionSelectionEvent::ReserveText(text.len())).map_err(CopyError::Admission)?;
    F::reserve_text_exact(&mut result, text.len()).map_err(CopyError::Allocation)?;
    admit(ActionSelectionEvent::CopyText(text.len())).map_err(CopyError::Admission)?;
    result.push_str(text);
    Ok(result)
}

fn copy_name<'s, R: BinderRuleReader<'s>, E, F: AllocationPolicy>(
    reader: &'s R,
    name: <R as BinderSyntaxReader<'s>>::Name,
    admit: &mut impl FnMut(SelectionEventFor<'s, R>) -> Result<(), E>,
) -> Result<String, CopyError<E, F>> {
    admit(ActionSelectionEvent::ReadSpelling(name)).map_err(CopyError::Admission)?;
    match reader.name_spelling(name) {
        std::borrow::Cow::Borrowed(text) => copy_text(text, admit),
        std::borrow::Cow::Owned(text) => Ok(text),
    }
}

fn copy_path<P, S, N, T, E>(
    path: &[usize],
    admit: &mut impl FnMut(ActionSelectionEvent<P, S, N, T>) -> Result<(), E>,
) -> Result<Vec<usize>, ActionSelectionError<E>> {
    admit(ActionSelectionEvent::Read).map_err(ActionSelectionError::Admission)?;
    admit(ActionSelectionEvent::ReservePath(path.len()))
        .map_err(ActionSelectionError::Admission)?;
    let mut result = Vec::new();
    result
        .try_reserve_exact(path.len())
        .map_err(|_| ActionSelectionError::Allocation)?;
    admit(ActionSelectionEvent::CopyPath(path.len())).map_err(ActionSelectionError::Admission)?;
    result.extend_from_slice(path);
    Ok(result)
}

fn invalid<P, S, N, T, E>(
    name: &str,
    admit: &mut impl FnMut(ActionSelectionEvent<P, S, N, T>) -> Result<(), E>,
    message: impl FnOnce() -> String,
) -> ActionSelectionError<E> {
    let Some(bytes) = name.len().checked_add(128) else {
        return ActionSelectionError::SizeOverflow;
    };
    if let Err(error) = admit(ActionSelectionEvent::ReserveText(bytes)) {
        return ActionSelectionError::Admission(error);
    }
    if let Err(error) = admit(ActionSelectionEvent::CopyText(bytes)) {
        return ActionSelectionError::Admission(error);
    }
    ActionSelectionError::Invalid(message())
}

fn add_owner<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    owners: &mut HashMap<String, Vec<R::Param>>,
    name: <R as BinderSyntaxReader<'s>>::Name,
    param: R::Param,
    admit: &mut impl FnMut(SelectionEventFor<'s, R>) -> Result<(), E>,
) -> Result<(), ActionSelectionError<E>> {
    let name = copy_name(reader, name, admit)?;
    admit(ActionSelectionEvent::ReserveSlots(1)).map_err(ActionSelectionError::Admission)?;
    owners
        .try_reserve(1)
        .map_err(|_| ActionSelectionError::Allocation)?;
    admit(ActionSelectionEvent::Write).map_err(ActionSelectionError::Admission)?;
    let entries = owners.entry(name).or_default();
    reserve(entries, 1, admit)?;
    admit(ActionSelectionEvent::Write).map_err(ActionSelectionError::Admission)?;
    entries.push(param);
    Ok(())
}

pub fn try_action_leaves<'a, P, S, N, T, E>(
    args: &'a [ActionArgKind],
    admit: &mut impl FnMut(ActionSelectionEvent<P, S, N, T>) -> Result<(), E>,
) -> Result<Vec<(Vec<usize>, &'a ActionArgKind)>, ActionSelectionError<E>> {
    let mut frames = Vec::new();
    reserve(&mut frames, 1, admit)?;
    admit(ActionSelectionEvent::Write).map_err(ActionSelectionError::Admission)?;
    frames.push((args, 0));
    let mut path = Vec::new();
    let mut leaves = Vec::new();
    loop {
        admit(ActionSelectionEvent::Read).map_err(ActionSelectionError::Admission)?;
        let Some((items, next)) = frames.last_mut() else {
            break;
        };
        if *next == items.len() {
            admit(ActionSelectionEvent::Write).map_err(ActionSelectionError::Admission)?;
            frames.pop();
            path.pop();
            continue;
        }
        let index = *next;
        let items = *items;
        admit(ActionSelectionEvent::Write).map_err(ActionSelectionError::Admission)?;
        *next += 1;
        reserve(&mut path, 1, admit)?;
        admit(ActionSelectionEvent::Write).map_err(ActionSelectionError::Admission)?;
        path.push(index);
        admit(ActionSelectionEvent::Read).map_err(ActionSelectionError::Admission)?;
        match &items[index] {
            ActionArgKind::Optional(inner) => {
                reserve(&mut frames, 1, admit)?;
                admit(ActionSelectionEvent::Write).map_err(ActionSelectionError::Admission)?;
                frames.push((inner.as_slice(), 0));
            },
            kind => {
                let copied = copy_path(&path, admit)?;
                reserve(&mut leaves, 1, admit)?;
                admit(ActionSelectionEvent::Write).map_err(ActionSelectionError::Admission)?;
                leaves.push((copied, kind));
                path.pop();
            },
        }
    }
    Ok(leaves)
}

pub fn action_at_path<'a>(args: &'a [ActionArgKind], path: &[usize]) -> Option<&'a ActionArgKind> {
    let (first, rest) = path.split_first()?;
    let mut kind = args.get(*first)?;
    for &index in rest {
        let ActionArgKind::Optional(inner) = kind else {
            return None;
        };
        kind = inner.get(index)?;
    }
    (!matches!(kind, ActionArgKind::Optional(_))).then_some(kind)
}

fn parameter_path<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    owners: &HashMap<String, Vec<R::Param>>,
    occurrences: &mut HashMap<String, usize>,
    shape: &BinderShape,
    name: &str,
    param: R::Param,
    admit: &mut impl FnMut(SelectionEventFor<'s, R>) -> Result<(), E>,
) -> Result<Vec<usize>, ActionSelectionError<E>> {
    admit(ActionSelectionEvent::Read).map_err(ActionSelectionError::Admission)?;
    let Some(owner) = owners
        .get(name)
        .filter(|owners| owners.len() == 1)
        .and_then(|v| v.first())
    else {
        return Err(invalid(name, admit, || format!("ambiguous or missing parameter `{name}`")));
    };
    admit(ActionSelectionEvent::ReadIdentity(*owner)).map_err(ActionSelectionError::Admission)?;
    let owner_key = reader.param_key(*owner);
    admit(ActionSelectionEvent::ReadIdentity(param)).map_err(ActionSelectionError::Admission)?;
    if owner_key != reader.param_key(param) {
        return Err(invalid(name, admit, || {
            format!("action source `{name}` belongs to another parameter")
        }));
    }
    admit(ActionSelectionEvent::ReadParameter(param)).map_err(ActionSelectionError::Admission)?;
    let repeated = matches!(
        reader.param(param),
        TermParamObservation::Simple { .. } | TermParamObservation::GuardBody { .. }
    );
    let ordinal = if repeated {
        let copied = copy_text(name, admit)?;
        admit(ActionSelectionEvent::ReserveSlots(1)).map_err(ActionSelectionError::Admission)?;
        occurrences
            .try_reserve(1)
            .map_err(|_| ActionSelectionError::Allocation)?;
        admit(ActionSelectionEvent::Write).map_err(ActionSelectionError::Admission)?;
        *occurrences.entry(copied).or_default()
    } else {
        0
    };
    let mut matching = 0usize;
    let mut source = None;
    for entry in &shape.parameter_actions {
        admit(ActionSelectionEvent::Read).map_err(ActionSelectionError::Admission)?;
        if entry.name == name {
            if matching == ordinal {
                source = Some(entry);
                if repeated {
                    break;
                }
            }
            matching += 1;
            if !repeated && matching > 1 {
                return Err(invalid(name, admit, || format!("ambiguous action source `{name}`")));
            }
        }
    }
    let Some(source) = source else {
        return Err(invalid(name, admit, || {
            if repeated {
                format!("missing action occurrence {ordinal} for `{name}`")
            } else {
                format!("missing action source `{name}`")
            }
        }));
    };
    if repeated {
        admit(ActionSelectionEvent::Write).map_err(ActionSelectionError::Admission)?;
        *occurrences.get_mut(name).expect("inserted occurrence") = ordinal
            .checked_add(1)
            .ok_or(ActionSelectionError::SizeOverflow)?;
    }
    let mut count = 0usize;
    for entry in &shape.parameter_actions {
        admit(ActionSelectionEvent::Read).map_err(ActionSelectionError::Admission)?;
        if entry.path == source.path {
            count += 1;
        }
    }
    if count != 1 {
        return Err(invalid(name, admit, || format!("reused action path for `{name}`")));
    }
    copy_path(&source.path, admit)
}

fn kind_at<'a, P, S, N, T, E>(
    leaves: &[(Vec<usize>, &'a ActionArgKind)],
    path: &[usize],
    admit: &mut impl FnMut(ActionSelectionEvent<P, S, N, T>) -> Result<(), E>,
) -> Result<&'a ActionArgKind, ActionSelectionError<E>> {
    for (key, kind) in leaves {
        admit(ActionSelectionEvent::Read).map_err(ActionSelectionError::Admission)?;
        if key == path {
            return Ok(*kind);
        }
    }
    let bytes = path
        .len()
        .checked_mul(usize::BITS as usize + 2)
        .and_then(|bytes| bytes.checked_add(64))
        .ok_or(ActionSelectionError::SizeOverflow)?;
    admit(ActionSelectionEvent::ReserveText(bytes)).map_err(ActionSelectionError::Admission)?;
    admit(ActionSelectionEvent::CopyText(bytes)).map_err(ActionSelectionError::Admission)?;
    Err(ActionSelectionError::Invalid(format!("missing action path {path:?}")))
}

pub fn try_select_fields_in<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    rule: R::Rule,
    layout: &ReaderLayout<'s, R>,
    shape: &BinderShape,
    mut admit: impl FnMut(SelectionEventFor<'s, R>) -> Result<(), E>,
) -> Result<Vec<SelectedActionField>, ActionSelectionError<E>> {
    let mut owners = HashMap::new();
    admit(ActionSelectionEvent::Read).map_err(ActionSelectionError::Admission)?;
    if let Some(params) = reader.term_context(rule) {
        owners = try_fold_term_param_leaves(
            reader,
            params,
            false,
            owners,
            &mut admit,
            |admit, event| {
                admit(ActionSelectionEvent::Parameter(event))
                    .map_err(ActionSelectionError::Admission)
            },
            |admit, owners, leaf| {
                let param = leaf.kind.param();
                match leaf.kind {
                    TermParamLeafKind::Simple { name, .. }
                    | TermParamLeafKind::GuardBody { name, .. } => {
                        add_owner(reader, owners, name, param, admit)
                            .map_err(BinderPresenceError::Admission)?;
                    },
                    TermParamLeafKind::Abstraction { binder, body, .. }
                    | TermParamLeafKind::MultiAbstraction { binder, body, .. } => {
                        add_owner(reader, owners, binder, param, admit)
                            .map_err(BinderPresenceError::Admission)?;
                        add_owner(reader, owners, body, param, admit)
                            .map_err(BinderPresenceError::Admission)?;
                    },
                }
                Ok(ControlFlow::Continue(()))
            },
        )
        .map_err(|error| match error {
            BinderPresenceError::Admission(error) => error,
            BinderPresenceError::Allocation => ActionSelectionError::Allocation,
            BinderPresenceError::InvalidParameterIndex { index } => {
                ActionSelectionError::InvalidParameterIndex(index)
            },
        })?;
    }
    let leaves = try_action_leaves(&shape.action_args, &mut admit)?;
    let mut occurrences = HashMap::new();
    let mut selected = Vec::new();
    admit(ActionSelectionEvent::Read).map_err(ActionSelectionError::Admission)?;
    reserve(&mut selected, layout.slots.len(), &mut admit)?;
    for slot in &layout.slots {
        admit(ActionSelectionEvent::Read).map_err(ActionSelectionError::Admission)?;
        let scope = if let FieldSlotSource::Param(param) = slot.source {
            admit(ActionSelectionEvent::ReadParameter(param))
                .map_err(ActionSelectionError::Admission)?;
            match reader.param(param) {
                TermParamObservation::Abstraction { binder, body, ty } => {
                    Some((param, binder, body, ty, false))
                },
                TermParamObservation::MultiAbstraction { binder, body, ty } => {
                    Some((param, binder, body, ty, true))
                },
                _ => None,
            }
        } else {
            None
        };
        let field = if let Some((param, binder, body, ty, multiple)) = scope {
            let binder_name = copy_name(reader, binder, &mut admit)?;
            let body_name = copy_name(reader, body, &mut admit)?;
            let binder_path = parameter_path(
                reader,
                &owners,
                &mut occurrences,
                shape,
                &binder_name,
                param,
                &mut admit,
            )?;
            let body_path = parameter_path(
                reader,
                &owners,
                &mut occurrences,
                shape,
                &body_name,
                param,
                &mut admit,
            )?;
            admit(ActionSelectionEvent::ReadType(ty)).map_err(ActionSelectionError::Admission)?;
            let BinderTypeObservation::Arrow { codomain } = reader.ty(ty) else {
                return Err(invalid("", &mut admit, || "scope arrow type required".into()));
            };
            admit(ActionSelectionEvent::ReadType(codomain))
                .map_err(ActionSelectionError::Admission)?;
            let Some(category) = reader.value_category(codomain) else {
                return Err(invalid("", &mut admit, || "scope body category required".into()));
            };
            let binder_matches = matches!(
                (multiple, kind_at(&leaves, &binder_path, &mut admit)?),
                (false, ActionArgKind::BinderName) | (true, ActionArgKind::BinderList)
            );
            let body_kind = kind_at(&leaves, &body_path, &mut admit)?;
            admit(ActionSelectionEvent::ReadSpelling(category))
                .map_err(ActionSelectionError::Admission)?;
            let body_matches = matches!(body_kind, ActionArgKind::Term(actual) if reader.name_matches_spelling(category, actual));
            if !binder_matches
                || !body_matches
                || (binder_path.len() > 1) != slot.optional
                || (body_path.len() > 1) != slot.optional
            {
                return Err(invalid(&slot.name, &mut admit, || {
                    format!("scope `{}` has inconsistent binder/body actions", slot.name)
                }));
            }
            SelectedActionField::Scope {
                binder: binder_path,
                body: body_path,
                multiple,
                optional: slot.optional,
            }
        } else {
            let path = match slot.source {
                FieldSlotSource::Param(param) => parameter_path(
                    reader,
                    &owners,
                    &mut occurrences,
                    shape,
                    &slot.name,
                    param,
                    &mut admit,
                )?,
                _ => {
                    let mut found = None;
                    for (path, kind) in &leaves {
                        admit(ActionSelectionEvent::Read)
                            .map_err(ActionSelectionError::Admission)?;
                        if matches!(kind, ActionArgKind::TokenText { param_name } | ActionArgKind::GuestBody { param_name, .. } if param_name == &slot.name)
                        {
                            if found.is_some() {
                                return Err(invalid(&slot.name, &mut admit, || {
                                    format!("ambiguous capture `{}`", slot.name)
                                }));
                            }
                            found = Some(path);
                        }
                    }
                    let Some(path) = found else {
                        return Err(invalid(&slot.name, &mut admit, || {
                            format!("missing capture `{}`", slot.name)
                        }));
                    };
                    copy_path(path, &mut admit)?
                },
            };
            if !matches!(
                kind_at(&leaves, &path, &mut admit)?,
                ActionArgKind::TokenText { .. }
                    | ActionArgKind::IdentText { .. }
                    | ActionArgKind::GuestBody { .. }
                    | ActionArgKind::Term(_)
                    | ActionArgKind::Predicate
                    | ActionArgKind::CollectionDrain { .. }
            ) {
                return Err(invalid(&slot.name, &mut admit, || {
                    format!("invalid value action `{}`", slot.name)
                }));
            }
            SelectedActionField::Value { path }
        };
        admit(ActionSelectionEvent::Write).map_err(ActionSelectionError::Admission)?;
        selected.push(field);
    }
    admit(ActionSelectionEvent::Publish).map_err(ActionSelectionError::Admission)?;
    Ok(selected)
}

pub fn select_fields_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    rule: R::Rule,
    layout: &ReaderLayout<'s, R>,
    shape: &BinderShape,
) -> Result<Vec<SelectedActionField>, ActionSelectionError<Infallible>> {
    try_select_fields_in(reader, rule, layout, shape, |_| Ok(()))
}

fn declared_field_shape<'s, R: BinderRuleReader<'s>, E, F: AllocationPolicy>(
    reader: &'s R,
    slot: &ReaderSlot<'s, R>,
    admit: &mut impl FnMut(SelectionEventFor<'s, R>) -> Result<(), E>,
) -> Result<FieldShape, CopyError<E, F>> {
    admit(ActionSelectionEvent::Read).map_err(CopyError::Admission)?;
    let tag = match slot.source {
        FieldSlotSource::TokenText { .. } => FieldShapeTag::TokenText,
        FieldSlotSource::GuestBody { .. } => FieldShapeTag::GuestBody,
        FieldSlotSource::Param(param) => {
            admit(ActionSelectionEvent::ReadParameter(param)).map_err(CopyError::Admission)?;
            match reader.param(param) {
                TermParamObservation::GuardBody { .. } => FieldShapeTag::Predicate,
                TermParamObservation::Abstraction { .. }
                | TermParamObservation::MultiAbstraction { .. } => FieldShapeTag::Scope,
                TermParamObservation::Simple { ty, .. } => {
                    admit(ActionSelectionEvent::ReadType(ty)).map_err(CopyError::Admission)?;
                    if let Some(category) = reader.value_category(ty) {
                        let name = copy_name(reader, category, admit)?;
                        if mettail_ast::grammar::NonTerminalKind::classify(&name)
                            == mettail_ast::grammar::NonTerminalKind::Ident
                        {
                            FieldShapeTag::IdentText
                        } else {
                            FieldShapeTag::Term(name)
                        }
                    } else {
                        admit(ActionSelectionEvent::ReadType(ty)).map_err(CopyError::Admission)?;
                        let root = reader.value_type_root(ty);
                        admit(ActionSelectionEvent::ReadType(root))
                            .map_err(CopyError::Admission)?;
                        match reader.ty(root) {
                            BinderTypeObservation::Collection { coll_type, element } => {
                                admit(ActionSelectionEvent::ReadType(element))
                                    .map_err(CopyError::Admission)?;
                                match reader.value_category(element) {
                                    Some(category) => FieldShapeTag::Collection(
                                        copy_name(reader, category, admit)?,
                                        coll_type.clone(),
                                    ),
                                    None => FieldShapeTag::Unmodelled,
                                }
                            },
                            BinderTypeObservation::Map { key, value } => {
                                admit(ActionSelectionEvent::ReadType(key))
                                    .map_err(CopyError::Admission)?;
                                let key = reader.value_category(key);
                                admit(ActionSelectionEvent::ReadType(value))
                                    .map_err(CopyError::Admission)?;
                                let value = reader.value_category(value);
                                match (key, value) {
                                    (Some(key), Some(value)) => {
                                        admit(ActionSelectionEvent::CompareNames(key, value))
                                            .map_err(CopyError::Admission)?;
                                        if reader.names_equal(key, value) {
                                            FieldShapeTag::Collection(
                                                copy_name(reader, key, admit)?,
                                                CollectionType::HashMap,
                                            )
                                        } else {
                                            FieldShapeTag::Unmodelled
                                        }
                                    },
                                    _ => FieldShapeTag::Unmodelled,
                                }
                            },
                            _ => FieldShapeTag::Unmodelled,
                        }
                    }
                },
                TermParamObservation::Optional { .. } => FieldShapeTag::Unmodelled,
            }
        },
    };
    Ok(FieldShape { tag, optional: slot.optional })
}

fn value_field_shape<P, S, N, T, E, F: AllocationPolicy>(
    kind: &ActionArgKind,
    optional: bool,
    admit: &mut impl FnMut(ActionSelectionEvent<P, S, N, T>) -> Result<(), E>,
) -> Result<Option<FieldShape>, CopyError<E, F>> {
    admit(ActionSelectionEvent::Read).map_err(CopyError::Admission)?;
    let tag = match kind {
        ActionArgKind::TokenText { .. } => FieldShapeTag::TokenText,
        ActionArgKind::IdentText { .. } => FieldShapeTag::IdentText,
        ActionArgKind::GuestBody { .. } => FieldShapeTag::GuestBody,
        ActionArgKind::Term(category) => FieldShapeTag::Term(copy_text(category, admit)?),
        ActionArgKind::Predicate => FieldShapeTag::Predicate,
        ActionArgKind::CollectionDrain { elem_cat, coll_kind } => {
            FieldShapeTag::Collection(copy_text(elem_cat, admit)?, coll_kind.clone())
        },
        _ => return Ok(None),
    };
    Ok(Some(FieldShape { tag, optional }))
}

pub fn value_field_shape_infallible(kind: &ActionArgKind, optional: bool) -> Option<FieldShape> {
    let shape: Result<_, CopyError<Infallible, Infallible>> =
        value_field_shape(kind, optional, &mut |_: ActionSelectionEvent<(), (), (), ()>| Ok(()));
    match shape {
        Ok(shape) => shape,
        Err(CopyError::Admission(never)) => match never {},
        Err(CopyError::Allocation(never)) => match never {},
    }
}

fn selected_field_shape<P, S, N, T, E, F: AllocationPolicy>(
    shape: &BinderShape,
    field: &SelectedActionField,
    admit: &mut impl FnMut(ActionSelectionEvent<P, S, N, T>) -> Result<(), E>,
) -> Result<Option<FieldShape>, CopyError<E, F>> {
    admit(ActionSelectionEvent::Read).map_err(CopyError::Admission)?;
    match field {
        SelectedActionField::Scope { optional, .. } => Ok(Some(FieldShape {
            tag: FieldShapeTag::Scope,
            optional: *optional,
        })),
        SelectedActionField::Value { path } => {
            let mut args = shape.action_args.as_slice();
            for (index, &position) in path.iter().enumerate() {
                admit(ActionSelectionEvent::Read).map_err(CopyError::Admission)?;
                let Some(kind) = args.get(position) else {
                    return Ok(None);
                };
                if index + 1 == path.len() {
                    return value_field_shape(kind, path.len() > 1, admit);
                }
                let ActionArgKind::Optional(inner) = kind else {
                    return Ok(None);
                };
                args = inner;
            }
            Ok(None)
        },
    }
}

pub fn try_declared_field_shapes_in<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    layout: &ReaderLayout<'s, R>,
    admit: impl FnMut(SelectionEventFor<'s, R>) -> Result<(), E>,
) -> Result<Vec<FieldShape>, ActionSelectionError<E>> {
    declared_field_shapes_with::<R, E, AllocationFailure>(reader, layout, admit)
        .map_err(ActionSelectionError::from)
}

/// The declared field shapes under the allocation policy `F`.
fn declared_field_shapes_with<'s, R: BinderRuleReader<'s>, E, F: AllocationPolicy>(
    reader: &'s R,
    layout: &ReaderLayout<'s, R>,
    mut admit: impl FnMut(SelectionEventFor<'s, R>) -> Result<(), E>,
) -> Result<Vec<FieldShape>, CopyError<E, F>> {
    admit(ActionSelectionEvent::Read).map_err(CopyError::Admission)?;
    let mut fields = Vec::new();
    reserve(&mut fields, layout.slots.len(), &mut admit)?;
    for slot in &layout.slots {
        let field = declared_field_shape(reader, slot, &mut admit)?;
        admit(ActionSelectionEvent::Write).map_err(CopyError::Admission)?;
        fields.push(field);
    }
    admit(ActionSelectionEvent::Publish).map_err(CopyError::Admission)?;
    Ok(fields)
}

pub fn declared_field_shapes_in<'s, R: BinderRuleReader<'s>>(
    reader: &'s R,
    layout: &ReaderLayout<'s, R>,
) -> Vec<FieldShape> {
    let shapes: Result<_, CopyError<Infallible, Infallible>> =
        declared_field_shapes_with(reader, layout, |_| Ok(()));
    match shapes {
        Ok(shapes) => shapes,
        Err(CopyError::Admission(never)) => match never {},
        Err(CopyError::Allocation(never)) => match never {},
    }
}

pub fn try_field_shapes_agree_in<'s, R: BinderRuleReader<'s>, E>(
    reader: &'s R,
    layout: &ReaderLayout<'s, R>,
    shape: &BinderShape,
    selected: &[SelectedActionField],
    mut admit: impl FnMut(SelectionEventFor<'s, R>) -> Result<(), E>,
) -> Result<bool, ActionSelectionError<E>> {
    admit(ActionSelectionEvent::Read).map_err(ActionSelectionError::Admission)?;
    if layout.slots.len() != selected.len() {
        return Ok(false);
    }
    for (slot, field) in layout.slots.iter().zip(selected) {
        let declared = declared_field_shape(reader, slot, &mut admit)?;
        let actual = selected_field_shape(shape, field, &mut admit)?;
        admit(ActionSelectionEvent::Read).map_err(ActionSelectionError::Admission)?;
        if actual.as_ref() != Some(&declared) {
            return Ok(false);
        }
    }
    admit(ActionSelectionEvent::Publish).map_err(ActionSelectionError::Admission)?;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wpda_rule_analysis::authored::AuthoredRuleReader;
    use crate::wpda_rule_analysis::binder::ParameterAction;
    use crate::wpda_rule_analysis::field_layout::{field_layout_in, FieldLayout};
    use mettail_grammar_core::{
        AuthoredDelimitedRegionKind, AuthoredName, AuthoredNameId, AuthoredNode, AuthoredOperation,
        AuthoredOperationId, AuthoredParam, AuthoredParamId, AuthoredParamsId, AuthoredRule,
        AuthoredRuleId, AuthoredRuleStore, AuthoredSyntax, AuthoredSyntaxId, AuthoredType,
        AuthoredTypeId, SourceObservation,
    };
    use proptest::prelude::*;

    fn push(store: &mut AuthoredRuleStore, node: AuthoredNode) -> u32 {
        store.try_push(node).unwrap()
    }

    fn name(store: &mut AuthoredRuleStore, text: &str, equality_class: u32) -> AuthoredNameId {
        AuthoredNameId(push(
            store,
            AuthoredNode::Name(AuthoredName { spelling: text.into(), equality_class }),
        ))
    }

    fn shape(args: Vec<ActionArgKind>, parameter_actions: Vec<ParameterAction>) -> BinderShape {
        BinderShape {
            label: "Example".into(),
            result_cat: "Expr".into(),
            leading_category: None,
            leading_ident_capture: None,
            positions: Vec::new(),
            is_multi: false,
            has_binder: false,
            action_arity: args.len().try_into().unwrap(),
            action_args: args,
            parameter_actions,
            body_cat: None,
            param_cats: Vec::new(),
        }
    }

    fn nested_actions(mut args: Vec<ActionArgKind>, depth: usize) -> Vec<ActionArgKind> {
        for _ in 0..depth {
            args = vec![ActionArgKind::Optional(args)];
        }
        args
    }

    fn path(depth: usize, index: usize) -> Vec<usize> {
        let mut result = vec![0; depth];
        result.push(index);
        result
    }

    fn rule(
        store: &mut AuthoredRuleStore,
        category: AuthoredNameId,
        mut params: Vec<AuthoredParamId>,
        mut syntax: Vec<AuthoredSyntax>,
        depth: usize,
    ) -> AuthoredRuleId {
        for _ in 0..depth {
            let children = AuthoredParamsId(push(store, AuthoredNode::Params(params)));
            params = vec![AuthoredParamId(push(
                store,
                AuthoredNode::Param(AuthoredParam::Optional { params: children }),
            ))];
            let inner = AuthoredSyntaxId(push(store, AuthoredNode::Syntax(syntax)));
            let op = AuthoredOperationId(push(
                store,
                AuthoredNode::Operation(AuthoredOperation::Opt { inner }),
            ));
            syntax = vec![AuthoredSyntax::Op(op)];
        }
        let params = AuthoredParamsId(push(store, AuthoredNode::Params(params)));
        let syntax = AuthoredSyntaxId(push(store, AuthoredNode::Syntax(syntax)));
        AuthoredRuleId(push(
            store,
            AuthoredNode::Rule(AuthoredRule {
                label: category,
                category,
                source_body_present: SourceObservation::Known(false),
                explicit_fold: SourceObservation::Known(false),
                term_context: Some(params),
                syntax_pattern: Some(syntax),
                items: Vec::new(),
            }),
        ))
    }

    struct Repeated {
        store: AuthoredRuleStore,
        rule: AuthoredRuleId,
        parameters: Vec<AuthoredParamId>,
        alien: AuthoredParamId,
        shape: BinderShape,
        order: Vec<usize>,
    }

    fn repeated(mut order: Vec<usize>, depth: usize, ambiguous: bool) -> Repeated {
        order.extend([0, 1, 2]);
        let mut store = AuthoredRuleStore::new();
        let category = name(&mut store, "Expr", 0);
        let names = [name(&mut store, "a", 1), name(&mut store, "b", 1), name(&mut store, "g", 2)];
        let ty = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Base(category))));
        let parameters = vec![
            AuthoredParamId(push(
                &mut store,
                AuthoredNode::Param(AuthoredParam::Simple { name: names[0], ty }),
            )),
            AuthoredParamId(push(
                &mut store,
                AuthoredNode::Param(AuthoredParam::Simple { name: names[1], ty }),
            )),
            AuthoredParamId(push(
                &mut store,
                AuthoredNode::Param(AuthoredParam::GuardBody { name: names[2] }),
            )),
        ];
        let alien_name = name(&mut store, "a", 999);
        let alien = AuthoredParamId(push(
            &mut store,
            AuthoredNode::Param(AuthoredParam::Simple { name: alien_name, ty }),
        ));
        let mut declarations = parameters.clone();
        if ambiguous {
            declarations.push(alien);
        }
        let syntax = order
            .iter()
            .map(|&index| AuthoredSyntax::Param(names[index]))
            .collect();
        let rule = rule(&mut store, category, declarations, syntax, depth);
        let actions = order
            .iter()
            .map(|&index| {
                if index == 2 {
                    ActionArgKind::Predicate
                } else {
                    ActionArgKind::Term("Expr".into())
                }
            })
            .collect();
        let parameter_actions = order
            .iter()
            .enumerate()
            .map(|(index, &source)| ParameterAction {
                name: ["a", "b", "g"][source].into(),
                path: path(depth, index),
            })
            .collect();
        Repeated {
            store,
            rule,
            parameters,
            alien,
            shape: shape(nested_actions(actions, depth), parameter_actions),
            order,
        }
    }

    fn layout<'s>(
        reader: &'s AuthoredRuleReader<'s>,
        rule: AuthoredRuleId,
    ) -> ReaderLayout<'s, AuthoredRuleReader<'s>> {
        field_layout_in(reader, reader.term_context(rule).unwrap(), reader.syntax_pattern(rule))
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        #[test]
        fn selected_occurrences_preserve_source_order_identity_and_optional_paths(
            order in prop::collection::vec(0usize..3, 0..12), depth in 0usize..5,
        ) {
            let fixture = repeated(order, depth, false);
            let reader = AuthoredRuleReader::new(&fixture.store).unwrap();
            let fields = layout(&reader, fixture.rule);
            let expected: Vec<_> = fixture.order.iter().enumerate().map(|(index, _)| SelectedActionField::Value { path: path(depth, index) }).collect();
            let plain = select_fields_in(&reader, fixture.rule, &fields, &fixture.shape).unwrap();
            let checked = try_select_fields_in(&reader, fixture.rule, &fields, &fixture.shape, |_| Ok::<_, ()>(())).unwrap();
            prop_assert_eq!(&plain, &expected);
            prop_assert_eq!(checked, plain);
            prop_assert_eq!(fields.slots.len(), fixture.order.len());
            for (slot, &source) in fields.slots.iter().zip(&fixture.order) {
                prop_assert!(matches!(slot.source, FieldSlotSource::Param(param) if param == fixture.parameters[source]), "exact original parameter");
                prop_assert_eq!(slot.optional, depth > 0);
            }
        }

        #[test]
        fn missing_reused_and_invalid_action_paths_refuse(
            order in prop::collection::vec(0usize..3, 0..8), depth in 0usize..5, failure in 0usize..3,
        ) {
            let mut fixture = repeated(order, depth, false);
            match failure {
                0 => { fixture.shape.parameter_actions.pop(); },
                1 => { fixture.shape.parameter_actions[1].path = fixture.shape.parameter_actions[0].path.clone(); },
                _ => { fixture.shape.parameter_actions[0].path = vec![usize::MAX]; },
            }
            let reader = AuthoredRuleReader::new(&fixture.store).unwrap();
            let fields = layout(&reader, fixture.rule);
            prop_assert!(matches!(select_fields_in(&reader, fixture.rule, &fields, &fixture.shape), Err(ActionSelectionError::Invalid(_))), "invalid occurrence refuses");
        }

        #[test]
        fn same_spelling_distinct_source_parameters_cannot_replace_owners(
            depth in 0usize..5, ambiguous in any::<bool>(),
        ) {
            let fixture = repeated(vec![0], depth, ambiguous);
            let reader = AuthoredRuleReader::new(&fixture.store).unwrap();
            let mut fields = layout(&reader, fixture.rule);
            if !ambiguous { fields.slots[0].source = FieldSlotSource::Param(fixture.alien); }
            prop_assert!(matches!(select_fields_in(&reader, fixture.rule, &fields, &fixture.shape), Err(ActionSelectionError::Invalid(_))), "source ownership refuses");
        }

        #[test]
        fn captures_keep_their_namespace_and_optional_path(
            depth in 0usize..5, guest in any::<bool>(), duplicate in any::<bool>(),
        ) {
            let mut store = AuthoredRuleStore::new();
            let category = name(&mut store, "Expr", 0);
            let same = name(&mut store, "same", 1);
            let token = name(&mut store, "Tok", 2);
            let close = name(&mut store, "Close", 3);
            let ty = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Base(category))));
            let param = AuthoredParamId(push(&mut store, AuthoredNode::Param(AuthoredParam::Simple { name: same, ty })));
            let capture = if guest {
                AuthoredSyntax::GuestBody { open: token, close, bind: same, kind: AuthoredDelimitedRegionKind::Flt }
            } else { AuthoredSyntax::TokenKind { name: token, bind: Some(same) } };
            let original = rule(&mut store, category, vec![param], vec![capture, AuthoredSyntax::Param(same)], depth);
            let capture_kind = || if guest {
                ActionArgKind::GuestBody { param_name: "same".into(), kind: mettail_ast::grammar::DelimitedRegionKind::Flt }
            } else { ActionArgKind::TokenText { param_name: "same".into() } };
            let mut actions = vec![capture_kind(), ActionArgKind::Term("Expr".into())];
            if duplicate { actions.push(capture_kind()); }
            let shape = shape(nested_actions(actions, depth), vec![ParameterAction { name: "same".into(), path: path(depth, 1) }]);
            let reader = AuthoredRuleReader::new(&store).unwrap();
            let fields = layout(&reader, original);
            let answer = select_fields_in(&reader, original, &fields, &shape);
            if duplicate {
                prop_assert!(matches!(answer, Err(ActionSelectionError::Invalid(_))), "ambiguous capture refuses");
            } else {
                prop_assert_eq!(answer.unwrap(), vec![SelectedActionField::Value { path: path(depth, 0) }, SelectedActionField::Value { path: path(depth, 1) }]);
                prop_assert!(matches!(fields.slots[1].source, FieldSlotSource::Param(found) if found == param), "capture does not acquire parameter identity");
            }
        }

        #[test]
        fn scope_paths_preserve_mode_body_category_and_presence(
            depth in 0usize..5, multiple in any::<bool>(), nested_body in any::<bool>(), failure in 0usize..5,
        ) {
            let mut store = AuthoredRuleStore::new();
            let category = name(&mut store, "Expr", 0);
            let binder = name(&mut store, "x", 1);
            let body = name(&mut store, "body", 2);
            let base = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Base(category))));
            let codomain = if nested_body {
                AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Arrow { domain: base, codomain: base })))
            } else { base };
            let arrow = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Arrow { domain: base, codomain })));
            let scope = if multiple { AuthoredParam::MultiAbstraction { binder, body, ty: arrow } } else { AuthoredParam::Abstraction { binder, body, ty: arrow } };
            let param = AuthoredParamId(push(&mut store, AuthoredNode::Param(scope)));
            let original = rule(&mut store, category, vec![param], vec![AuthoredSyntax::Param(binder), AuthoredSyntax::Param(body)], depth);
            let binder_action = if multiple != (failure == 1) { ActionArgKind::BinderList } else { ActionArgKind::BinderName };
            let body_category = if failure == 2 { "Other" } else { "Expr" };
            let mut sources = vec![ParameterAction { name: "x".into(), path: path(depth, 0) }, ParameterAction { name: "body".into(), path: path(depth, 1) }];
            if failure == 4 { sources.push(sources[0].clone()); }
            let shape = shape(nested_actions(vec![binder_action, ActionArgKind::Term(body_category.into())], depth), sources);
            let reader = AuthoredRuleReader::new(&store).unwrap();
            let mut fields = layout(&reader, original);
            prop_assert_eq!(fields.slots.len(), 1);
            if failure == 3 { fields.slots[0].optional = !fields.slots[0].optional; }
            let answer = select_fields_in(&reader, original, &fields, &shape);
            if failure == 0 {
                prop_assert_eq!(answer.unwrap(), vec![SelectedActionField::Scope { binder: path(depth, 0), body: path(depth, 1), multiple, optional: depth > 0 }]);
            } else {
                prop_assert!(matches!(answer, Err(ActionSelectionError::Invalid(_))), "scope mismatch refuses");
            }
        }

        #[test]
        fn first_admission_refusal_returns_no_fields_or_later_events(
            order in prop::collection::vec(0usize..3, 0..6), depth in 0usize..4, cut in 0usize..10000,
        ) {
            let fixture = repeated(order, depth, false);
            let reader = AuthoredRuleReader::new(&fixture.store).unwrap();
            let fields = layout(&reader, fixture.rule);
            let mut full = Vec::new();
            let expected = try_select_fields_in(&reader, fixture.rule, &fields, &fixture.shape, |event| {
                full.push(format!("{event:?}")); Ok::<_, usize>(())
            }).unwrap();
            prop_assert_eq!(expected.len(), fields.slots.len());
            let cut = cut % full.len();
            let mut seen = Vec::new();
            let answer = try_select_fields_in(&reader, fixture.rule, &fields, &fixture.shape, |event| {
                seen.push(format!("{event:?}"));
                if seen.len() == cut + 1 { Err(cut) } else { Ok(()) }
            });
            prop_assert_eq!(answer, Err(ActionSelectionError::Admission(cut)));
            prop_assert_eq!(&seen, &full[..=cut]);
        }

        #[test]
        fn field_shape_gate_preserves_physical_kinds_identity_and_presence(
            kind in 0usize..8, refinements in 0usize..4, depth in 0usize..4,
            change_presence in any::<bool>(),
        ) {
            let mut store = AuthoredRuleStore::new();
            let category = name(&mut store, "Expr", 0);
            let ident = name(&mut store, "Ident", 1);
            let same = name(&mut store, "Expr", if kind == 5 { 99 } else { 0 });
            let param_name = name(&mut store, "value", 2);
            let base = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Base(category))));
            let other = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Base(same))));
            let ident_type = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Base(ident))));
            let arrow = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Arrow { domain: ident_type, codomain: base })));
            let (source, expected, action) = match kind {
                0 => (AuthoredType::Base(category), FieldShapeTag::Term("Expr".into()), ActionArgKind::Term("Expr".into())),
                1 => (AuthoredType::Base(ident), FieldShapeTag::IdentText, ActionArgKind::IdentText { param_name: "value".into() }),
                2 => (AuthoredType::Arrow { domain: ident_type, codomain: arrow }, FieldShapeTag::Term("Expr".into()), ActionArgKind::Term("Expr".into())),
                3 => (AuthoredType::Collection { kind: mettail_grammar_core::CollectionKind::List, element: arrow }, FieldShapeTag::Collection("Expr".into(), CollectionType::Vec), ActionArgKind::CollectionDrain { elem_cat: "Expr".into(), coll_kind: CollectionType::Vec }),
                4 | 5 => (AuthoredType::Map { key: base, value: other }, if kind == 4 { FieldShapeTag::Collection("Expr".into(), CollectionType::HashMap) } else { FieldShapeTag::Unmodelled }, ActionArgKind::CollectionDrain { elem_cat: "Expr".into(), coll_kind: CollectionType::HashMap }),
                6 => (AuthoredType::KeyedPathMap { key: base, value: other }, FieldShapeTag::Unmodelled, ActionArgKind::CollectionDrain { elem_cat: "Expr".into(), coll_kind: CollectionType::PathMap }),
                _ => (AuthoredType::Collection { kind: mettail_grammar_core::CollectionKind::Set, element: base }, FieldShapeTag::Collection("Expr".into(), CollectionType::HashSet), ActionArgKind::CollectionDrain { elem_cat: "Expr".into(), coll_kind: CollectionType::HashSet }),
            };
            let mut ty = AuthoredTypeId(push(&mut store, AuthoredNode::Type(source)));
            for index in 0..refinements {
                ty = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Refined { variable: param_name, base: ty, predicate: index.to_string() })));
            }
            let param = AuthoredParamId(push(&mut store, AuthoredNode::Param(AuthoredParam::Simple { name: param_name, ty })));
            let original = rule(&mut store, category, vec![param], vec![AuthoredSyntax::Param(param_name)], depth);
            let shape = shape(nested_actions(vec![action], depth), vec![ParameterAction { name: "value".into(), path: path(depth, 0) }]);
            let reader = AuthoredRuleReader::new(&store).unwrap();
            let mut fields = layout(&reader, original);
            prop_assert_eq!(declared_field_shapes_in(&reader, &fields), vec![FieldShape { tag: expected, optional: depth > 0 }]);
            let selected = select_fields_in(&reader, original, &fields, &shape).unwrap();
            if change_presence { fields.slots[0].optional = !fields.slots[0].optional; }
            let agree = try_field_shapes_agree_in(&reader, &fields, &shape, &selected, |_| Ok::<_, ()>(())).unwrap();
            prop_assert_eq!(agree, kind != 5 && kind != 6 && !change_presence);
            prop_assert!(!try_field_shapes_agree_in(&reader, &fields, &shape, &[], |_| Ok::<_, ()>(())).unwrap(), "missing physical field refuses");
        }

        #[test]
        fn field_shape_gate_preserves_first_refusal_without_publication(
            order in prop::collection::vec(0usize..3, 0..6), depth in 0usize..4, cut in 0usize..10000,
        ) {
            let fixture = repeated(order, depth, false);
            let reader = AuthoredRuleReader::new(&fixture.store).unwrap();
            let fields = layout(&reader, fixture.rule);
            let selected = select_fields_in(&reader, fixture.rule, &fields, &fixture.shape).unwrap();
            let mut full = Vec::new();
            prop_assert!(try_field_shapes_agree_in(&reader, &fields, &fixture.shape, &selected, |event| {
                full.push(format!("{event:?}")); Ok::<_, usize>(())
            }).unwrap(), "exact shapes agree");
            let cut = cut % full.len();
            let mut seen = Vec::new();
            let answer = try_field_shapes_agree_in(&reader, &fields, &fixture.shape, &selected, |event| {
                seen.push(format!("{event:?}"));
                if seen.len() == cut + 1 { Err(cut) } else { Ok(()) }
            });
            prop_assert_eq!(answer, Err(ActionSelectionError::Admission(cut)));
            prop_assert_eq!(&seen, &full[..=cut]);
        }
    }

    #[test]
    fn initial_refusal_precedes_the_rule_read() {
        let fixture = repeated(Vec::new(), 0, false);
        let reader = AuthoredRuleReader::new(&fixture.store).unwrap();
        let fields = FieldLayout { slots: Vec::new() };
        assert_eq!(
            try_select_fields_in(
                &reader,
                AuthoredRuleId(u32::MAX),
                &fields,
                &fixture.shape,
                |_| Err(7)
            ),
            Err(ActionSelectionError::Admission(7))
        );
    }
}
