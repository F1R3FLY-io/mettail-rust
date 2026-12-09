use super::*;
use crate::wpda_rule_analysis::authored::AuthoredRuleReader;
use crate::wpda_rule_analysis::authored_action::AuthoredActionContext;
use crate::wpda_rule_analysis::binder::rule::BinderRuleReader;
use crate::wpda_rule_analysis::binder::{ActionArgKind, BinderShape};
use crate::wpda_rule_analysis::binder_action_fields::{self, SelectedActionField};
use crate::wpda_rule_analysis::field_layout;
use mettail_ast::types::CollectionType;
use mettail_grammar_core::Production;

pub(super) struct RetainedAction {
    pub expected: Vec<u16>,
    slots: Vec<SourceSlot>,
    optionals: Vec<(Vec<usize>, usize)>,
    fields: Vec<RuntimeSourceField>,
}

struct SourceSlot {
    path: Vec<usize>,
    kind: SourceKind,
}

#[derive(Clone, Copy)]
enum SourceKind {
    Term(u16),
    GuestBody,
    Predicate,
    Binder {
        projection: BinderProjection,
        multiple: bool,
    },
    Text {
        identifier: bool,
    },
    Collection {
        category: u16,
        kind: CollectionKind,
    },
}

#[derive(Clone, Copy)]
pub(super) enum BinderProjection {
    Category(CategoryId),
    IdentifierList,
}

fn invalid(message: impl Into<String>) -> OwnedActionBuildError {
    OwnedActionBuildError::Source(message.into())
}

fn guest_capture_token_matches(
    grammar: &mettail_grammar_core::GrammarCoreV1,
    token: mettail_grammar_core::TokenId,
    open: &str,
    close: &str,
) -> bool {
    use mettail_grammar_core::{AuthoredNode, WpdaTokenObservation};

    let Some(store) = grammar.authored.as_ref() else {
        return false;
    };
    let Some(header) = store.declarations() else {
        return false;
    };
    let Some(bindings) = grammar.authored_bindings.as_ref() else {
        return false;
    };
    let name = |id: mettail_grammar_core::AuthoredNameId| match store.get(id.0) {
        Some(AuthoredNode::Name(name)) => Some(name),
        _ => None,
    };
    let Some((open_index, declaration)) = header.global_tokens.iter().find_map(|index| {
        let declaration = header.tokens.get(*index as usize)?;
        (name(declaration.name)?.spelling == open).then_some((*index as usize, declaration))
    }) else {
        return false;
    };
    if bindings
        .tokens
        .get(open_index)
        .map(|binding| binding.direct)
        != Some(token)
    {
        return false;
    }
    let Some(target) = declaration.push.and_then(name) else {
        return false;
    };
    let Some((mode_index, mode)) = header.modes.iter().enumerate().find(|(_, mode)| {
        name(mode.name).is_some_and(|name| name.equality_class == target.equality_class)
    }) else {
        return false;
    };
    let Some(mode_id) = bindings.modes.get(mode_index).copied() else {
        return false;
    };
    let Some(opener) = grammar.tokens.get(token.0 as usize) else {
        return false;
    };
    if opener.id != token || opener.transition.push != Some(mode_id) {
        return false;
    }
    let Some(observations) = grammar.wpda_token_observations.as_ref() else {
        return false;
    };
    if !matches!(observations.get(token.0 as usize),
        Some(Some(WpdaTokenObservation::Custom(actual))) if actual == open)
    {
        return false;
    }
    let Some(close_index) = mode.tokens.iter().find(|index| {
        header
            .tokens
            .get(**index as usize)
            .and_then(|declaration| name(declaration.name))
            .is_some_and(|name| name.spelling == close)
    }) else {
        return false;
    };
    let Some(close_token) = bindings
        .tokens
        .get(*close_index as usize)
        .map(|binding| binding.direct)
    else {
        return false;
    };
    let Some(closer) = grammar.tokens.get(close_token.0 as usize) else {
        return false;
    };
    closer.id == close_token
        && closer.mode == mode_id
        && closer.transition.pop
        && matches!(observations.get(close_token.0 as usize),
            Some(Some(WpdaTokenObservation::Custom(actual))) if actual == close)
}

pub(super) fn selected_fields(
    context: &AuthoredActionContext<'_, '_>,
    shape: &BinderShape,
    production: &Production,
    admit: &mut impl FnMut(usize, usize) -> Result<(), OwnedActionBuildError>,
) -> Result<Vec<RuntimeSourceField>, OwnedActionBuildError> {
    let (_, fields) = selected_layout(context, shape, production, admit)?;
    Ok(runtime_fields(fields))
}

fn selected_layout<'a>(
    context: &'a AuthoredActionContext<'_, '_>,
    shape: &BinderShape,
    production: &Production,
    admit: &mut impl FnMut(usize, usize) -> Result<(), OwnedActionBuildError>,
) -> Result<
    (field_layout::ReaderLayout<'a, AuthoredRuleReader<'a>>, Vec<SelectedActionField>),
    OwnedActionBuildError,
> {
    let rule = context
        .original_rule
        .ok_or_else(|| invalid("missing original binder rule"))?;
    if production.authored != Some(rule) {
        return Err(invalid("binder source production mismatch"));
    }
    if context.reader.term_context(rule).is_some() && rule != context.selected_rule.rule {
        return Err(invalid("typed selected rule mismatch"));
    }
    let rule = context.selected_rule.rule;
    let parameters = context
        .reader
        .term_context(rule)
        .ok_or_else(|| invalid("missing original binder parameters"))?;
    let layout = field_layout::try_field_layout_in(
        context.reader,
        parameters,
        context.reader.syntax_pattern(rule),
        |event| field_layout_admission(event, admit),
    )
    .map_err(|error| match error {
        field_layout::FieldLayoutError::Admission(error) => error,
        error => invalid(format!("{error:?}")),
    })?;
    let fields =
        binder_action_fields::try_select_fields_in(context.reader, rule, &layout, shape, |event| {
            selection_admission(event, admit)
        })
        .map_err(selection_error)?;
    if !binder_action_fields::try_field_shapes_agree_in(
        context.reader,
        &layout,
        shape,
        &fields,
        |event| selection_admission(event, admit),
    )
    .map_err(selection_error)?
    {
        return Err(invalid("binder field shape mismatch"));
    }
    Ok((layout, fields))
}

fn runtime_fields(fields: Vec<SelectedActionField>) -> Vec<RuntimeSourceField> {
    fields
        .into_iter()
        .map(|field| match field {
            SelectedActionField::Value { path } => RuntimeSourceField::Value { path },
            SelectedActionField::Scope { binder, body, multiple, optional } => {
                RuntimeSourceField::Scope { binder, body, multiple, optional }
            },
        })
        .collect()
}

fn selection_error(
    error: binder_action_fields::ActionSelectionError<OwnedActionBuildError>,
) -> OwnedActionBuildError {
    match error {
        binder_action_fields::ActionSelectionError::Admission(error) => error,
        error => invalid(format!("{error:?}")),
    }
}

fn capacity(
    count: usize,
    width: usize,
    admit: &mut impl FnMut(usize, usize) -> Result<(), OwnedActionBuildError>,
) -> Result<(), OwnedActionBuildError> {
    admit(
        count,
        count
            .checked_mul(width)
            .ok_or_else(|| invalid("selected-field capacity overflow"))?,
    )
}

fn parameter_admission<P, S>(
    event: mettail_grammar_core::term_param_walk::TermParamWalkEvent<P, S>,
    admit: &mut impl FnMut(usize, usize) -> Result<(), OwnedActionBuildError>,
) -> Result<(), OwnedActionBuildError> {
    match event {
        mettail_grammar_core::term_param_walk::TermParamWalkEvent::ReserveFrames(count) => {
            capacity(count, 5, admit)
        },
        _ => admit(0, 0),
    }
}

fn field_layout_admission<P, S, N, Q, O>(
    event: field_layout::FieldLayoutEvent<P, S, N, Q, O>,
    admit: &mut impl FnMut(usize, usize) -> Result<(), OwnedActionBuildError>,
) -> Result<(), OwnedActionBuildError> {
    use field_layout::FieldLayoutEvent as E;
    match event {
        E::Parameter(event) => parameter_admission(event, admit),
        E::ReserveText(bytes) => admit(0, bytes),
        E::ReserveSlots(count) => capacity(count, 32, admit),
        E::ReserveWork(count) => capacity(count, 13, admit),
        E::ReserveReached(count) => capacity(count, 4, admit),
        _ => admit(0, 0),
    }
}

fn selection_admission<P, S, N, T>(
    event: binder_action_fields::ActionSelectionEvent<P, S, N, T>,
    admit: &mut impl FnMut(usize, usize) -> Result<(), OwnedActionBuildError>,
) -> Result<(), OwnedActionBuildError> {
    use binder_action_fields::ActionSelectionEvent as E;
    match event {
        E::Parameter(event) => parameter_admission(event, admit),
        E::ReserveSlots(count) => capacity(count, 32, admit),
        E::ReserveText(bytes) => admit(0, bytes),
        E::ReservePath(count) => capacity(count, 8, admit),
        _ => admit(0, 0),
    }
}

pub(super) fn prepare(
    context: &AuthoredActionContext<'_, '_>,
    shape: &BinderShape,
    production: &Production,
    grammar: &mettail_grammar_core::GrammarCoreV1,
    categories: &[String],
    core_categories: &[CategoryId],
) -> Result<RetainedAction, OwnedActionBuildError> {
    let (layout, fields) = selected_layout(context, shape, production, &mut |_, _| Ok(()))?;
    let lookup = |name: &str| {
        categories
            .iter()
            .position(|category| category == name)
            .and_then(|index| u16::try_from(index).ok())
            .ok_or_else(|| OwnedActionBuildError::MissingCategory(name.into()))
    };
    let expected = shape
        .action_args
        .iter()
        .map(|kind| match kind {
            ActionArgKind::Term(name) => lookup(name),
            _ => Ok(ANY_CAT),
        })
        .collect::<Result<Vec<_>, _>>()?;
    if expected.len() != usize::from(shape.action_arity) {
        return Err(invalid("binder action arity mismatch"));
    }
    let mut raw = Vec::new();
    let mut syntax: Vec<_> = production
        .syntax
        .iter()
        .rev()
        .map(|item| (item, 0usize))
        .collect();
    while let Some((item, depth)) = syntax.pop() {
        match item {
            SyntaxItem::Token(_) => {},
            SyntaxItem::Sequence(items) => {
                syntax.extend(items.iter().rev().map(|item| (item, depth)))
            },
            SyntaxItem::Optional(items) => {
                syntax.extend(items.iter().rev().map(|item| (item, depth + 1)))
            },
            SyntaxItem::Separated { source, .. } => syntax.push((source, depth)),
            SyntaxItem::Category { .. }
            | SyntaxItem::Binder { .. }
            | SyntaxItem::CaptureIdent { .. }
            | SyntaxItem::CaptureToken { .. }
            | SyntaxItem::Repeat { .. }
            | SyntaxItem::Collection { key: None, .. }
            | SyntaxItem::ForeignLanguage { .. }
            | SyntaxItem::Guard { .. } => raw.push((item, depth)),
            _ => return Err(invalid("unsupported retained source slot")),
        }
    }
    let mut leaves = Vec::new();
    let mut optionals = Vec::new();
    let mut work: Vec<_> = shape
        .action_args
        .iter()
        .enumerate()
        .rev()
        .map(|(index, kind)| (vec![index], kind))
        .collect();
    while let Some((path, kind)) = work.pop() {
        if let ActionArgKind::Optional(inner) = kind {
            optionals.push((path.clone(), inner.len()));
            work.extend(inner.iter().enumerate().rev().map(|(index, kind)| {
                let mut child = path.clone();
                child.push(index);
                (child, kind)
            }));
        } else {
            leaves.push((path, kind));
        }
    }
    if leaves.len() != raw.len() {
        return Err(invalid("retained source raw arity mismatch"));
    }
    let mut slots = Vec::with_capacity(leaves.len());
    for ((path, kind), (item, depth)) in leaves.into_iter().zip(raw) {
        if path.len() != depth + 1 {
            return Err(invalid("retained source Optional depth mismatch"));
        }
        let (name, source_kind) = match (kind, item) {
            (ActionArgKind::Term(name), SyntaxItem::Category { category, slot }) => {
                let engine = lookup(name)?;
                if core_categories[usize::from(engine)] != *category {
                    return Err(invalid("retained term category mismatch"));
                }
                (slot, SourceKind::Term(engine))
            },
            (
                ActionArgKind::BinderName,
                SyntaxItem::Binder { category, slot, multiple: false, .. },
            ) => (
                slot,
                SourceKind::Binder {
                    projection: BinderProjection::Category(*category),
                    multiple: false,
                },
            ),
            (
                ActionArgKind::BinderList,
                SyntaxItem::Binder { category, slot, multiple: true, .. },
            ) => (
                slot,
                SourceKind::Binder {
                    projection: BinderProjection::Category(*category),
                    multiple: true,
                },
            ),
            (
                ActionArgKind::BinderList,
                SyntaxItem::Repeat { body, kind: CollectionKind::List, .. },
            ) => {
                let [SyntaxItem::CaptureIdent { slot }] = body.as_slice() else {
                    return Err(invalid("retained binder repetition requires one identifier slot"));
                };
                let token = mettail_grammar_core::runtime_identifier_token(grammar)
                    .ok_or_else(|| invalid("retained binder identifier token is unavailable"))?;
                if token.decoder != mettail_grammar_core::TokenDecoder::Text
                    || token.evaluation.is_some()
                {
                    return Err(invalid(
                        "retained binder repetition requires plain identifier text",
                    ));
                }
                (
                    slot,
                    SourceKind::Binder {
                        projection: BinderProjection::IdentifierList,
                        multiple: true,
                    },
                )
            },
            (
                ActionArgKind::GuestBody { param_name, .. },
                SyntaxItem::ForeignLanguage { slot, .. },
            ) if param_name == slot => (slot, SourceKind::GuestBody),
            (
                ActionArgKind::GuestBody { param_name, kind },
                SyntaxItem::CaptureToken { token, slot },
            ) if param_name == slot => {
                let Some(field) = layout
                    .slots
                    .iter()
                    .zip(&fields)
                    .find_map(|(field, selected)| {
                        matches!(selected, SelectedActionField::Value { path: selected_path }
                        if selected_path == &path)
                        .then_some(field)
                    })
                else {
                    return Err(invalid("retained guest capture source field"));
                };
                let field_layout::FieldSlotSource::GuestBody { open, close, kind: source_kind } =
                    field.source
                else {
                    return Err(invalid("retained guest capture source kind"));
                };
                if field.name != *param_name
                    || source_kind != *kind
                    || !guest_capture_token_matches(
                        grammar,
                        *token,
                        context.reader.name_spelling(open).as_ref(),
                        context.reader.name_spelling(close).as_ref(),
                    )
                {
                    return Err(invalid("retained guest capture token contract"));
                }
                (slot, SourceKind::GuestBody)
            },
            (ActionArgKind::Predicate, SyntaxItem::Guard { slot }) => (slot, SourceKind::Predicate),
            (ActionArgKind::IdentText { .. }, SyntaxItem::CaptureIdent { slot }) => {
                (slot, SourceKind::Text { identifier: true })
            },
            (ActionArgKind::TokenText { .. }, SyntaxItem::CaptureToken { slot, .. }) => {
                (slot, SourceKind::Text { identifier: false })
            },
            (
                ActionArgKind::CollectionDrain { elem_cat, coll_kind },
                SyntaxItem::Collection { key: None, element, kind, slot, .. },
            ) => {
                let engine = lookup(elem_cat)?;
                let expected_kind = match coll_kind {
                    CollectionType::Vec => CollectionKind::List,
                    CollectionType::HashBag => CollectionKind::Bag,
                    CollectionType::HashSet => CollectionKind::Set,
                    _ => return Err(invalid("unsupported keyed source collection")),
                };
                if core_categories[usize::from(engine)] != *element || expected_kind != *kind {
                    return Err(invalid("retained collection slot mismatch"));
                }
                (slot, SourceKind::Collection { category: engine, kind: *kind })
            },
            _ => return Err(invalid("retained source action kind mismatch")),
        };
        let named_capture = match kind {
            ActionArgKind::TokenText { param_name }
            | ActionArgKind::IdentText { param_name }
            | ActionArgKind::GuestBody { param_name, .. } => param_name == name,
            _ => false,
        };
        if !named_capture
            && !shape
                .parameter_actions
                .iter()
                .any(|action| action.path == path && action.name == *name)
        {
            return Err(invalid("retained source occurrence mismatch"));
        }
        slots.push(SourceSlot { path, kind: source_kind });
    }
    Ok(RetainedAction {
        expected,
        slots,
        optionals,
        fields: runtime_fields(fields),
    })
}

impl RetainedAction {
    pub(super) fn raw_arity(&self) -> usize {
        self.slots.len()
    }
}

fn argument<'a>(args: &'a [ActionArg], path: &[usize]) -> Option<Option<&'a ActionArg>> {
    let (first, rest) = path.split_first()?;
    let mut value = args.get(*first)?;
    for index in rest {
        match value {
            ActionArg::Optional(None) => return Some(None),
            ActionArg::Optional(Some(inner)) => value = inner.get(*index)?,
            _ => return None,
        }
    }
    Some(Some(value))
}

pub(super) fn pattern(
    names: &[String],
    multiple: bool,
    projection: BinderProjection,
    mut intern: impl FnMut(&str) -> moniker::FreeVar<String>,
) -> Option<(Vec<moniker::FreeVar<String>>, DynamicValue)> {
    if (!multiple && names.len() != 1)
        || (!multiple && matches!(projection, BinderProjection::IdentifierList))
    {
        return None;
    }
    let variables: Vec<_> = names.iter().map(|name| intern(name)).collect();
    let raw = match projection {
        BinderProjection::Category(category) => {
            let mut raw: Vec<_> = variables
                .iter()
                .map(|variable| DynamicValue::NativeVariable {
                    category,
                    variable: variable.clone(),
                })
                .collect();
            if multiple {
                DynamicValue::Sequence(raw)
            } else {
                raw.pop()?
            }
        },
        BinderProjection::IdentifierList => DynamicValue::Collection {
            kind: CollectionKind::List,
            entries: names.iter().cloned().map(DynamicValue::Text).collect(),
        },
    };
    Some((variables, raw))
}

fn wrap_optional(
    mut value: DynamicValue,
    args: &[ActionArg],
    path: &[usize],
) -> Option<DynamicValue> {
    for depth in (1..path.len()).rev() {
        value = match argument(args, &path[..depth])? {
            Some(ActionArg::Optional(Some(_))) => DynamicValue::Sequence(vec![value]),
            Some(ActionArg::Optional(None)) | None => DynamicValue::Sequence(Vec::new()),
            _ => return None,
        };
    }
    Some(value)
}

impl OwnedActionProvider<'_, '_, '_, '_, '_> {
    pub(super) fn execute_retained(
        &self,
        category: u16,
        rule: u16,
        row: &Row<'_>,
        retained: &RetainedAction,
        builder: &mut SemanticBuilder,
        args: &[ActionArg],
        span: SourceSpan,
    ) -> Result<(), ActionInvocationError> {
        let mut arguments = Vec::new();
        for (path, expected) in &retained.optionals {
            match argument(args, path) {
                Some(Some(ActionArg::Optional(inner))) => {
                    if inner.as_ref().is_some_and(|inner| inner.len() != *expected) {
                        return Ok(());
                    }
                    arguments.push(RuntimeSourceArgument {
                        path: path.clone(),
                        payload: RuntimeSourcePayload::Optional { present: inner.is_some() },
                    });
                },
                Some(None) => {},
                _ => return Ok(()),
            }
        }
        let mut values = vec![None; retained.slots.len()];
        let mut collections = Vec::new();
        let mut captures = Vec::new();
        let mut capture_paths = Vec::new();
        for (index, slot) in retained.slots.iter().enumerate() {
            let Some(arg) = argument(args, &slot.path) else {
                return Ok(());
            };
            let Some(arg) = arg else { continue };
            let payload = match (&slot.kind, arg) {
                (SourceKind::GuestBody, ActionArg::GuestBody(capture)) => {
                    use mettail_grammar_core::FltStructuralInput;
                    let selector = mettail_grammar_core::native_variable::get_or_create_var(
                        &capture.selector_name,
                    );
                    let Ok(bounds) = mettail_grammar_core::structural_flt_bounds(
                        &capture.open_src,
                        &capture.body_src,
                        capture.holes.len(),
                        capture.as_ref().pieces(),
                        &capture.close_src,
                    ) else {
                        return Ok(());
                    };
                    if mettail_grammar_core::validate_flt_structural(capture.as_ref(), bounds)
                        .is_err()
                    {
                        return Ok(());
                    }
                    let source = RuntimeSource::new(RuntimeSourceNode {
                        origin: self.source_origin(category, Some(rule), row.production, span)?,
                        kind: RuntimeSourceKind::GuestBody {
                            capture: std::sync::Arc::clone(capture),
                            selector,
                            bounds,
                        },
                    });
                    values[index] = Some(raw_term(
                        DynamicValue::Source {
                            source: source.clone(),
                            projection: RuntimeSourceProjection::ReductionSyntax,
                        },
                        span,
                    ));
                    RuntimeSourcePayload::Term(source)
                },
                (SourceKind::Predicate, ActionArg::Predicate(value)) => {
                    let Ok(predicate) = std::sync::Arc::clone(value)
                        .downcast::<mettail_grammar_core::BehavioralPred>()
                    else {
                        return Ok(());
                    };
                    let source = RuntimeSource::new(RuntimeSourceNode {
                        origin: self.source_origin(category, Some(rule), row.production, span)?,
                        kind: RuntimeSourceKind::Predicate(predicate),
                    });
                    values[index] = Some(raw_term(
                        DynamicValue::Source {
                            source: source.clone(),
                            projection: RuntimeSourceProjection::ReductionSyntax,
                        },
                        span,
                    ));
                    RuntimeSourcePayload::Term(source)
                },
                (SourceKind::Term(expected), ActionArg::Term { value, .. }) => {
                    let Some(term) = value.downcast_ref::<OwnedTerm>() else {
                        return Ok(());
                    };
                    if term.category != *expected {
                        return Ok(());
                    }
                    values[index] = Some(term.clone());
                    RuntimeSourcePayload::Term(self.source_of(term)?)
                },
                (SourceKind::Binder { multiple, .. }, ActionArg::BinderScope(handle)) => {
                    if !multiple && handle.names.len() != 1 {
                        return Ok(());
                    }
                    RuntimeSourcePayload::Binder {
                        names: handle.names.clone(),
                        variables: Vec::new(),
                        depth: handle.depth,
                        raw: None,
                    }
                },
                (SourceKind::Text { identifier: true }, ActionArg::Ident { name, pos }) => {
                    captures.push(name.clone());
                    capture_paths.push(slot.path.clone());
                    values[index] = Some(raw_term(DynamicValue::Text(name.clone()), span));
                    RuntimeSourcePayload::Text {
                        text: name.clone(),
                        identifier: true,
                        position: *pos,
                        occurrence: None,
                    }
                },
                (
                    SourceKind::Text { identifier: false },
                    ActionArg::Token { text, pos, occurrence, .. },
                ) => {
                    captures.push(text.clone());
                    capture_paths.push(slot.path.clone());
                    values[index] = Some(raw_term(DynamicValue::Text(text.clone()), span));
                    RuntimeSourcePayload::Text {
                        text: text.clone(),
                        identifier: false,
                        position: *pos,
                        occurrence: *occurrence,
                    }
                },
                (SourceKind::Collection { category, kind }, arg) => {
                    let Some(id) = arg.as_collection_id() else {
                        return Ok(());
                    };
                    collections.push((index, id, *category, *kind));
                    continue;
                },
                _ => return Ok(()),
            };
            arguments.push(RuntimeSourceArgument { path: slot.path.clone(), payload });
        }
        for (index, id, category, kind) in collections.into_iter().rev() {
            let drained = builder.drain_collection(id);
            let Some(term) = self.collection(category, None, kind, drained, span)? else {
                return Ok(());
            };
            arguments.push(RuntimeSourceArgument {
                path: retained.slots[index].path.clone(),
                payload: RuntimeSourcePayload::Term(self.source_of(&term)?),
            });
            values[index] = Some(term);
        }
        for field in &retained.fields {
            let RuntimeSourceField::Scope { binder, body, multiple, optional } = field else {
                continue;
            };
            let Some(binder_arg) = argument(args, binder) else {
                return Ok(());
            };
            let Some(body_arg) = argument(args, body) else {
                return Ok(());
            };
            match (binder_arg, body_arg) {
                (None, None) if *optional => continue,
                (Some(ActionArg::BinderScope(_)), Some(ActionArg::Term { .. })) => {},
                _ => return Ok(()),
            }
            let Some((index, slot)) = retained
                .slots
                .iter()
                .enumerate()
                .find(|(_, slot)| slot.path == *binder)
            else {
                return Err(ActionInvocationError::InvalidActionContext);
            };
            let SourceKind::Binder { projection, multiple: actual_multiple } = slot.kind else {
                return Err(ActionInvocationError::InvalidActionContext);
            };
            if actual_multiple != *multiple || values[index].is_some() {
                return Err(ActionInvocationError::InvalidActionContext);
            }
            let Some(source) = arguments.iter_mut().find(|arg| arg.path == *binder) else {
                return Err(ActionInvocationError::InvalidActionContext);
            };
            let RuntimeSourcePayload::Binder { names, variables, raw: retained_raw, .. } =
                &mut source.payload
            else {
                return Err(ActionInvocationError::InvalidActionContext);
            };
            let Some((identities, raw)) = pattern(names, *multiple, projection, |name| {
                mettail_grammar_core::native_variable::get_or_create_var(name)
            }) else {
                return Ok(());
            };
            *variables = identities;
            *retained_raw = Some(raw.clone());
            values[index] = Some(raw_term(raw, span));
        }
        let mut inputs = Vec::with_capacity(values.len());
        for (slot, value) in retained.slots.iter().zip(values) {
            let present = argument(args, &slot.path)
                .ok_or(ActionInvocationError::InvalidActionContext)?
                .is_some();
            let term = match value {
                Some(term) => term,
                None if !present => raw_term(DynamicValue::Sequence(Vec::new()), span),
                None => return Ok(()),
            };
            let syntax = wrap_optional(term.syntax, args, &slot.path)
                .ok_or(ActionInvocationError::InvalidActionContext)?;
            let value = wrap_optional(term.value, args, &slot.path)
                .ok_or(ActionInvocationError::InvalidActionContext)?;
            inputs.push(OwnedTerm { syntax, value, ..term });
        }
        let plan = row
            .plan
            .ok_or(ActionInvocationError::InvalidActionContext)?;
        let mut term = reduce(self.source.session(), category, plan, &inputs, &captures, span)?;
        term.production = row.production;
        arguments.sort_by(|left, right| left.path.cmp(&right.path));
        let source = RuntimeSource::new(RuntimeSourceNode {
            origin: self.source_origin(category, Some(rule), row.production, span)?,
            kind: RuntimeSourceKind::Action {
                head: mettail_grammar_core::RuntimeSourceHead::Constructor(plan.constructor),
                arguments,
                fields: retained.fields.clone(),
                native_value: plan.evaluation.as_ref().map(|_| term.value.clone()),
                reduction: Some(mettail_grammar_core::RuntimeSourceReduction {
                    input_paths: retained
                        .slots
                        .iter()
                        .map(|slot| slot.path.clone())
                        .collect(),
                    capture_paths,
                    fields: plan.fields.clone(),
                }),
            },
        });
        term.syntax = DynamicValue::Source {
            source: source.clone(),
            projection: RuntimeSourceProjection::ReductionSyntax,
        };
        if plan.evaluation.is_none() {
            term.value = DynamicValue::Source {
                source: source.clone(),
                projection: RuntimeSourceProjection::ReductionValue,
            };
        }
        term.source = Some(source);
        builder.push_term(term);
        Ok(())
    }
}

fn raw_term(value: DynamicValue, span: SourceSpan) -> OwnedTerm {
    OwnedTerm {
        source: None,
        category: ANY_CAT,
        production: None,
        syntax: value.clone(),
        value,
        span,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        #[test]
        fn generated_owned_repeat_text_projection(
            names in proptest::collection::vec("[a-z]{1,5}", 0..8),
        ) {
            let mut calls = Vec::new();
            let mut identities = std::collections::HashMap::new();
            let (variables, raw) = pattern(&names, true, BinderProjection::IdentifierList, |name| {
                calls.push(name.to_owned());
                identities.entry(name.to_owned())
                    .or_insert_with(|| moniker::FreeVar::fresh_named(name.to_owned())).clone()
            }).unwrap();
            prop_assert_eq!(&calls, &names);
            prop_assert_eq!(variables.len(), names.len());
            for (name, variable) in names.iter().zip(&variables) {
                prop_assert_eq!(variable, identities.get(name).unwrap());
            }
            let DynamicValue::Collection { kind, entries } = &raw else { panic!() };
            prop_assert_eq!(*kind, CollectionKind::List);
            let expected: Vec<_> = names.iter().cloned().map(DynamicValue::Text).collect();
            prop_assert_eq!(entries, &expected);
            let mut calls = 0;
            let rejected = pattern(&names, false, BinderProjection::IdentifierList, |_| {
                calls += 1;
                moniker::FreeVar::fresh_named("unused".to_owned())
            });
            prop_assert!(rejected.is_none());
            prop_assert_eq!(calls, 0);
        }

        #[test]
        fn generated_owned_binder_pattern_erasure(
            names in proptest::collection::vec("[a-z]{1,5}", 0..8),
            category in 0u32..32,
        ) {
            for multiple in [false, true] {
                let mut calls = Vec::new();
                let mut identities = std::collections::HashMap::new();
                let result = pattern(&names, multiple, BinderProjection::Category(CategoryId(category)), |name| {
                    calls.push(name.to_owned());
                    identities.entry(name.to_owned())
                        .or_insert_with(|| moniker::FreeVar::fresh_named(name.to_owned())).clone()
                });
                if !multiple && names.len() != 1 {
                    prop_assert!(result.is_none());
                    prop_assert!(calls.is_empty());
                    prop_assert!(identities.is_empty());
                    continue;
                }
                let (retained, raw) = result.unwrap();
                prop_assert_eq!(&calls, &names);
                prop_assert_eq!(retained.len(), names.len());
                for (name, variable) in names.iter().zip(&retained) {
                    prop_assert_eq!(variable, identities.get(name).unwrap());
                }
                let values = if multiple {
                    let DynamicValue::Sequence(values) = &raw else { panic!() };
                    values.as_slice()
                } else {
                    std::slice::from_ref(&raw)
                };
                prop_assert_eq!(values.len(), names.len());
                for (name, raw) in names.iter().zip(values) {
                    let DynamicValue::NativeVariable { category: actual_category, variable } = raw else { panic!() };
                    prop_assert_eq!(*actual_category, CategoryId(category));
                    prop_assert_eq!(variable, identities.get(name).unwrap());
                }
            }
        }
    }
}
