use super::{InstalledFltBindingError as Error, InstalledFltConstructor};
use mettail_ast::grammar::DelimitedRegionKind;
use mettail_grammar_core::term_param_walk::TermParamWalkEvent;
use mettail_grammar_core::{
    AuthoredNode, AuthoredParamId, AuthoredParamsId, AuthoredRuleId, AuthoredTypeId, FieldSource,
    InstalledLanguage, TheorySortId,
};
use mettail_prattail::wpda_rule_analysis::{
    action_occurrence::{ActionOccurrence, ActionSource},
    authored::AuthoredRuleReader,
    authored_action::{
        try_observe_authored_actions_admitted, AuthoredActionObservation,
        AuthoredActionObservationError,
    },
    authored_synthesis::AuthoredRuleOrigin,
    binder::optional::{BinderSyntaxObservation, BinderSyntaxReader},
    binder::rule::BinderRuleReader,
    binder::term_param::{TermParamObservation, TermParamReader},
    binder_action_fields::{self, ActionSelectionError, ActionSelectionEvent, SelectedActionField},
    field_layout::{self, FieldLayoutError, FieldLayoutEvent, FieldSlotSource, ReaderLayout},
};
use mettail_rholang_codegen::{DynamicReflectionError, ReflectedCodecBudget};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ComponentRole {
    Whole,
    Nested,
    Binder,
    Body,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum SourceField {
    Parameter {
        parameter: AuthoredParamId,
        ty: Option<AuthoredTypeId>,
    },
    TokenText {
        kind: String,
    },
    GuestBody {
        open: String,
        close: String,
        kind: DelimitedRegionKind,
    },
}

#[derive(Debug)]
pub(super) struct ArgumentComponent {
    pub path: Vec<usize>,
    pub slot: usize,
    pub source: SourceField,
    pub optional: bool,
    pub role: ComponentRole,
    pub argument: Option<(usize, TheorySortId)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SelectedArgumentComponents {
    Value((usize, usize)),
    Scope {
        binder: (usize, usize),
        body: (usize, usize),
        multiple: bool,
    },
}

#[derive(Debug)]
pub(super) struct SelectedArgumentField {
    pub slot: usize,
    pub shape: binder_action_fields::FieldShape,
    pub components: SelectedArgumentComponents,
}

#[derive(Debug)]
pub(super) struct ArgumentAlternative {
    pub production: usize,
    pub roster: Option<usize>,
    pub rule: Option<AuthoredRuleId>,
    pub positional: bool,
    pub engine: Option<(usize, usize)>,
    pub selected: Vec<SelectedArgumentField>,
    pub inputs: Vec<Vec<ArgumentComponent>>,
    pub raw_inputs: Vec<(usize, usize)>,
    pub fields: Vec<FieldSource>,
}

#[derive(Debug)]
pub(super) struct WholeArguments {
    pub sorts: Vec<TheorySortId>,
    pub ordinals: Vec<usize>,
}

#[derive(Debug)]
pub(super) struct InstalledArgumentPlan {
    pub alternatives: Vec<ArgumentAlternative>,
    pub whole: Option<WholeArguments>,
}

fn invalid(reason: &'static str) -> Error {
    Error::InconsistentBinding(reason)
}

fn reserve<T, C: FnMut() -> bool>(
    values: &mut Vec<T>,
    count: usize,
    slot_bytes: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), Error> {
    let bytes = count
        .checked_mul(slot_bytes)
        .ok_or(DynamicReflectionError::PayloadByteLimit)?;
    budget.charge(count, bytes)?;
    values
        .try_reserve_exact(count)
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    Ok(())
}

fn copy_text<C: FnMut() -> bool>(
    value: &str,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<String, Error> {
    budget.charge(value.len(), value.len())?;
    let mut result = String::new();
    result
        .try_reserve_exact(value.len())
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    result.push_str(value);
    Ok(result)
}

fn parameter_event<P, S, C: FnMut() -> bool>(
    event: TermParamWalkEvent<P, S>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    match event {
        TermParamWalkEvent::ReserveFrames(count) => {
            let bytes = count
                .checked_mul(5)
                .ok_or(DynamicReflectionError::PayloadByteLimit)?;
            budget.charge(count, bytes)
        },
        _ => budget.charge(1, 0),
    }
}

fn layout_event<P, S, N, Q, O, C: FnMut() -> bool>(
    event: FieldLayoutEvent<P, S, N, Q, O>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    match event {
        FieldLayoutEvent::Parameter(event) => parameter_event(event, budget),
        FieldLayoutEvent::ReserveText(bytes) => budget.charge(bytes, bytes),
        FieldLayoutEvent::CopyText(bytes) => budget.charge(bytes, 0),
        FieldLayoutEvent::ReserveSlots(count) => budget.charge(
            count,
            count
                .checked_mul(32)
                .ok_or(DynamicReflectionError::PayloadByteLimit)?,
        ),
        FieldLayoutEvent::ReserveWork(count) => budget.charge(
            count,
            count
                .checked_mul(13)
                .ok_or(DynamicReflectionError::PayloadByteLimit)?,
        ),
        FieldLayoutEvent::ReserveReached(count) => budget.charge(
            count,
            count
                .checked_mul(4)
                .ok_or(DynamicReflectionError::PayloadByteLimit)?,
        ),
        FieldLayoutEvent::CompareSpelling { query_bytes, .. } => budget.charge(query_bytes, 0),
        _ => budget.charge(1, 0),
    }
}

fn selection_event<P, S, N, T, C: FnMut() -> bool>(
    event: ActionSelectionEvent<P, S, N, T>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    match event {
        ActionSelectionEvent::Parameter(event) => parameter_event(event, budget),
        ActionSelectionEvent::ReserveSlots(count) => budget.charge(
            count,
            count
                .checked_mul(32)
                .ok_or(DynamicReflectionError::PayloadByteLimit)?,
        ),
        ActionSelectionEvent::ReserveText(bytes) => budget.charge(bytes, bytes),
        ActionSelectionEvent::CopyText(bytes) => budget.charge(bytes, 0),
        ActionSelectionEvent::ReservePath(count) => budget.charge(
            count,
            count
                .checked_mul(8)
                .ok_or(DynamicReflectionError::PayloadByteLimit)?,
        ),
        ActionSelectionEvent::CopyPath(count) => budget.charge(count, 0),
        _ => budget.charge(1, 0),
    }
}

fn layout_error(error: FieldLayoutError<DynamicReflectionError>) -> Error {
    match error {
        FieldLayoutError::Admission(error) => error.into(),
        FieldLayoutError::Allocation => DynamicReflectionError::AllocationFailed.into(),
        _ => invalid("authored field layout"),
    }
}

fn selection_error(error: ActionSelectionError<DynamicReflectionError>) -> Error {
    match error {
        ActionSelectionError::Admission(error) => error.into(),
        ActionSelectionError::Allocation => DynamicReflectionError::AllocationFailed.into(),
        _ => invalid("authored action field selection"),
    }
}

fn component<'s, C: FnMut() -> bool>(
    installed: &InstalledLanguage,
    reader: &'s AuthoredRuleReader<'s>,
    context: AuthoredParamsId,
    layout: &ReaderLayout<'s, AuthoredRuleReader<'s>>,
    slot_index: usize,
    path: Vec<usize>,
    role: ComponentRole,
    binding: InstalledFltConstructor<'_>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<ArgumentComponent, Error> {
    budget.charge(1, 0)?;
    let slot = layout
        .slots
        .get(slot_index)
        .ok_or_else(|| invalid("source field coordinate"))?;
    let (source, argument) = match slot.source {
        FieldSlotSource::Param(parameter) => {
            let ordinal = field_layout::try_argument_ordinal_in(reader, context, slot, |event| {
                layout_event(event, budget)
            })
            .map_err(layout_error)?
            .ok_or_else(|| invalid("source parameter association"))?;
            budget.charge(1, 0)?;
            let expected = *binding
                .signature
                .domain
                .get(ordinal)
                .ok_or_else(|| invalid("source semantic argument coordinate"))?;
            budget.charge(1, 0)?;
            let (ty, multiple) = match reader.param(parameter) {
                TermParamObservation::Simple { ty, .. }
                | TermParamObservation::Abstraction { ty, .. } => (Some(ty), false),
                TermParamObservation::MultiAbstraction { ty, .. } => (Some(ty), true),
                TermParamObservation::GuardBody { .. } => (None, false),
                TermParamObservation::Optional { .. } => {
                    return Err(invalid("non-leaf source parameter"))
                },
            };
            if let Some(ty) = ty {
                super::argument_types::check_argument_type(
                    installed.language_core(),
                    installed
                        .semantic_image()
                        .ok_or(Error::MissingSemanticImage)?,
                    installed
                        .core()
                        .authored
                        .as_ref()
                        .ok_or_else(|| invalid("authored source store"))?,
                    ty,
                    expected,
                    multiple,
                    budget,
                )?;
            } else {
                super::argument_types::check_guard_type(
                    installed.language_core(),
                    installed
                        .semantic_image()
                        .ok_or(Error::MissingSemanticImage)?,
                    expected,
                    budget,
                )?;
            }
            (SourceField::Parameter { parameter, ty }, Some((ordinal, expected)))
        },
        FieldSlotSource::TokenText { kind } => {
            budget.charge(1, 0)?;
            (
                SourceField::TokenText {
                    kind: copy_text(reader.name_spelling(kind).as_ref(), budget)?,
                },
                None,
            )
        },
        FieldSlotSource::GuestBody { open, close, kind } => {
            budget.charge(2, 0)?;
            (
                SourceField::GuestBody {
                    open: copy_text(reader.name_spelling(open).as_ref(), budget)?,
                    close: copy_text(reader.name_spelling(close).as_ref(), budget)?,
                    kind,
                },
                None,
            )
        },
    };
    Ok(ArgumentComponent {
        path,
        slot: slot_index,
        source,
        optional: slot.optional,
        role,
        argument,
    })
}

fn append_component<C: FnMut() -> bool>(
    inputs: &mut [Vec<ArgumentComponent>],
    value: ArgumentComponent,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(usize, usize), Error> {
    budget.charge(1, 0)?;
    let index = *value
        .path
        .first()
        .ok_or_else(|| invalid("empty action source path"))?;
    let input = inputs
        .get_mut(index)
        .ok_or_else(|| invalid("action input coordinate"))?;
    reserve(input, 1, 64, budget)?;
    let component = input.len();
    input.push(value);
    Ok((index, component))
}

fn flat_source<'s, C: FnMut() -> bool>(
    reader: &'s AuthoredRuleReader<'s>,
    context: AuthoredParamsId,
    pattern: Option<mettail_grammar_core::AuthoredSyntaxId>,
    layout: &ReaderLayout<'s, AuthoredRuleReader<'s>>,
    slot_index: usize,
    occurrence: ActionOccurrence,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), Error> {
    budget.charge(1, 0)?;
    let slot = layout
        .slots
        .get(slot_index)
        .ok_or_else(|| invalid("flat source field coordinate"))?;
    let syntax_index = match occurrence.source {
        ActionSource::Parameter { syntax_index, .. } | ActionSource::Capture { syntax_index } => {
            syntax_index
        },
        ActionSource::Legacy { .. } => return Err(invalid("legacy action has no typed source")),
    };
    budget.charge(1, 0)?;
    let syntax = reader
        .at(pattern.ok_or_else(|| invalid("typed action syntax"))?, syntax_index)
        .ok_or_else(|| invalid("original syntax coordinate"))?;
    match (occurrence.source, slot.source, syntax) {
        (
            ActionSource::Parameter { declaration_index, .. },
            FieldSlotSource::Param(actual),
            syntax,
        ) => {
            budget.charge(1, 0)?;
            let expected = reader
                .param_at(context, declaration_index)
                .ok_or_else(|| invalid("original declaration coordinate"))?;
            budget.charge(2, 0)?;
            if reader.param_key(expected) != reader.param_key(actual) || slot.optional {
                return Err(invalid("original parameter identity"));
            }
            budget.charge(1, 0)?;
            let TermParamObservation::Simple { name, .. } = reader.param(expected) else {
                return Err(invalid("flat action parameter kind"));
            };
            let matches = match syntax {
                BinderSyntaxObservation::Param(syntax_name) => {
                    budget.charge(1, 0)?;
                    reader.names_equal(name, syntax_name)
                },
                BinderSyntaxObservation::Op(operation) => {
                    budget.charge(1, 0)?;
                    match reader.operation(operation) {
                        mettail_prattail::wpda_rule_analysis::binder::optional::OptionalOperationObservation::Sep { collection, .. } => {
                            budget.charge(1, 0)?;
                            reader.names_equal(name, collection)
                        },
                        _ => false,
                    }
                },
                _ => false,
            };
            if !matches {
                return Err(invalid("original parameter syntax"));
            }
        },
        (
            ActionSource::Capture { .. },
            FieldSlotSource::TokenText { kind },
            BinderSyntaxObservation::TokenKind { name, .. },
        ) => {
            budget.charge(1, 0)?;
            if !reader.names_equal(kind, name) || slot.optional {
                return Err(invalid("original token capture"));
            }
        },
        (
            ActionSource::Capture { .. },
            FieldSlotSource::GuestBody { open, close, kind },
            BinderSyntaxObservation::GuestBody {
                open: actual_open,
                close: actual_close,
                kind: actual_kind,
                ..
            },
        ) => {
            budget.charge(2, 0)?;
            if !reader.names_equal(open, actual_open)
                || !reader.names_equal(close, actual_close)
                || kind != actual_kind
                || slot.optional
            {
                return Err(invalid("original guest capture"));
            }
        },
        _ => return Err(invalid("original action source kind")),
    }
    Ok(())
}

fn build_alternative<'s, C: FnMut() -> bool>(
    installed: &InstalledLanguage,
    reader: &'s AuthoredRuleReader<'s>,
    binding: InstalledFltConstructor<'_>,
    production_index: usize,
    roster: usize,
    rule_id: AuthoredRuleId,
    engine: (usize, usize),
    observation: AuthoredActionObservation<'_>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<ArgumentAlternative, Error> {
    budget.charge(2, 0)?;
    let production = installed
        .core()
        .productions
        .get(production_index)
        .ok_or_else(|| invalid("original production coordinate"))?;
    let store = installed
        .core()
        .authored
        .as_ref()
        .ok_or_else(|| invalid("authored source store"))?;
    let Some(AuthoredNode::Rule(rule)) = store.get(rule_id.0) else {
        return Err(invalid("original rule coordinate"));
    };
    let context = rule
        .term_context
        .ok_or_else(|| invalid("typed source context"))?;
    let layout = field_layout::try_field_layout_in(reader, context, rule.syntax_pattern, |event| {
        layout_event(event, budget)
    })
    .map_err(layout_error)?;
    budget.charge(1, 0)?;
    let reduction = installed
        .core()
        .reductions
        .get(production.reduction as usize)
        .ok_or_else(|| invalid("original reduction coordinate"))?;
    if reduction.constructor != production.constructor
        || reduction.output_category != production.result
    {
        return Err(invalid("original reduction constructor"));
    }
    let shapes = binder_action_fields::try_declared_field_shapes_in(reader, &layout, |event| {
        selection_event(event, budget)
    })
    .map_err(selection_error)?;
    let mut selected_fields = Vec::new();
    reserve(&mut selected_fields, layout.slots.len(), 42, budget)?;
    let mut inputs = Vec::new();
    let action_arity = match &observation {
        AuthoredActionObservation::Binder(shape) => shape.action_args.len(),
        AuthoredActionObservation::Collection { inputs, .. }
        | AuthoredActionObservation::Atomic { inputs, .. }
        | AuthoredActionObservation::Infix { inputs, .. } => inputs.len(),
        AuthoredActionObservation::Unsupported(_) => {
            return Err(invalid("unsupported authored action"))
        },
    };
    reserve(&mut inputs, action_arity, 16, budget)?;
    inputs.resize_with(action_arity, Vec::new);
    let raw_inputs = match observation {
        AuthoredActionObservation::Binder(shape) => {
            let selected = binder_action_fields::try_select_fields_in(
                reader,
                rule_id,
                &layout,
                &shape,
                |event| selection_event(event, budget),
            )
            .map_err(selection_error)?;
            if !binder_action_fields::try_field_shapes_agree_in(
                reader,
                &layout,
                &shape,
                &selected,
                |event| selection_event(event, budget),
            )
            .map_err(selection_error)?
            {
                return Err(invalid("authored action field shape"));
            }
            for (slot, (selected, shape)) in selected.into_iter().zip(shapes).enumerate() {
                let components = match selected {
                    SelectedActionField::Value { path } => {
                        let role = if path.len() == 1 {
                            ComponentRole::Whole
                        } else {
                            ComponentRole::Nested
                        };
                        let value = component(
                            installed, reader, context, &layout, slot, path, role, binding, budget,
                        )?;
                        SelectedArgumentComponents::Value(append_component(
                            &mut inputs,
                            value,
                            budget,
                        )?)
                    },
                    SelectedActionField::Scope { binder, body, multiple, .. } => {
                        let binder = component(
                            installed,
                            reader,
                            context,
                            &layout,
                            slot,
                            binder,
                            ComponentRole::Binder,
                            binding,
                            budget,
                        )?;
                        let binder = append_component(&mut inputs, binder, budget)?;
                        let body = component(
                            installed,
                            reader,
                            context,
                            &layout,
                            slot,
                            body,
                            ComponentRole::Body,
                            binding,
                            budget,
                        )?;
                        let body = append_component(&mut inputs, body, budget)?;
                        SelectedArgumentComponents::Scope { binder, body, multiple }
                    },
                };
                selected_fields.push(SelectedArgumentField { slot, shape, components });
            }
            let leaves = binder_action_fields::try_action_leaves(
                &shape.action_args,
                &mut |event: ActionSelectionEvent<(), (), (), ()>| selection_event(event, budget),
            )
            .map_err(selection_error)?;
            connect_raw_inputs(
                &inputs,
                leaves.iter().map(|(path, _)| path.as_slice()),
                reduction.input_arity as usize,
                budget,
            )?
        },
        AuthoredActionObservation::Collection { inputs: occurrences, .. }
        | AuthoredActionObservation::Atomic { inputs: occurrences, .. }
        | AuthoredActionObservation::Infix { inputs: occurrences, .. } => {
            if occurrences.len() != layout.slots.len() {
                return Err(invalid("flat source field width"));
            }
            let mut previous = None;
            for (slot, (occurrence, shape)) in occurrences.into_iter().zip(shapes).enumerate() {
                budget.charge(1, 0)?;
                let syntax = match occurrence.source {
                    ActionSource::Parameter { syntax_index, .. }
                    | ActionSource::Capture { syntax_index } => syntax_index,
                    ActionSource::Legacy { .. } => {
                        return Err(invalid("legacy action has no typed source"))
                    },
                };
                if previous.is_some_and(|previous| previous >= syntax) {
                    return Err(invalid("flat source occurrence order"));
                }
                previous = Some(syntax);
                flat_source(
                    reader,
                    context,
                    rule.syntax_pattern,
                    &layout,
                    slot,
                    occurrence,
                    budget,
                )?;
                let mut path = Vec::new();
                reserve(&mut path, 1, 8, budget)?;
                path.push(occurrence.input_index);
                let value = component(
                    installed,
                    reader,
                    context,
                    &layout,
                    slot,
                    path,
                    ComponentRole::Whole,
                    binding,
                    budget,
                )?;
                let coordinate = append_component(&mut inputs, value, budget)?;
                selected_fields.push(SelectedArgumentField {
                    slot,
                    shape,
                    components: SelectedArgumentComponents::Value(coordinate),
                });
            }
            connect_raw_inputs(
                &inputs,
                inputs
                    .iter()
                    .flat_map(|group| group.iter().map(|value| value.path.as_slice())),
                reduction.input_arity as usize,
                budget,
            )?
        },
        AuthoredActionObservation::Unsupported(_) => {
            return Err(invalid("unsupported authored action"))
        },
    };
    let mut fields = Vec::new();
    reserve(&mut fields, reduction.fields.len(), 3, budget)?;
    for field in &reduction.fields {
        budget.charge(1, 0)?;
        if let FieldSource::Input(input) = field {
            if raw_inputs.get(*input as usize).is_none() {
                return Err(invalid("missing reduction input source"));
            }
        }
        fields.push(field.clone());
    }
    Ok(ArgumentAlternative {
        production: production_index,
        roster: Some(roster),
        rule: Some(rule_id),
        positional: false,
        engine: Some(engine),
        selected: selected_fields,
        inputs,
        raw_inputs,
        fields,
    })
}

pub(super) fn connect_raw_inputs<'a, C: FnMut() -> bool>(
    inputs: &[Vec<ArgumentComponent>],
    paths: impl Iterator<Item = &'a [usize]>,
    expected: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Vec<(usize, usize)>, Error> {
    let mut output = Vec::new();
    reserve(&mut output, expected, 16, budget)?;
    for path in paths {
        budget.charge(1, 0)?;
        if output.len() == expected {
            return Err(invalid("raw source input width"));
        }
        let input = *path
            .first()
            .ok_or_else(|| invalid("empty raw source path"))?;
        let group = inputs
            .get(input)
            .ok_or_else(|| invalid("raw action coordinate"))?;
        let mut coordinate = None;
        for (index, component) in group.iter().enumerate() {
            budget.charge(component.path.len().max(path.len()), 0)?;
            if component.path.as_slice() == path {
                if coordinate.replace((input, index)).is_some() {
                    return Err(invalid("ambiguous raw source path"));
                }
            }
        }
        output.push(coordinate.ok_or_else(|| invalid("missing raw source path"))?);
    }
    if output.len() != expected {
        return Err(invalid("raw source input width"));
    }
    Ok(output)
}

fn components_for<'a>(
    alternative: &'a ArgumentAlternative,
    field: &FieldSource,
) -> Option<&'a ArgumentComponent> {
    match field {
        FieldSource::Input(input) => {
            let &(group, component) = alternative.raw_inputs.get(*input as usize)?;
            alternative.inputs.get(group)?.get(component)
        },
        _ => None,
    }
}

fn same_component<C: FnMut() -> bool>(
    left: &ArgumentComponent,
    right: &ArgumentComponent,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<bool, Error> {
    budget.charge(1, 0)?;
    if left.argument != right.argument || left.optional != right.optional || left.role != right.role
    {
        return Ok(false);
    }
    Ok(match (&left.source, &right.source) {
        (SourceField::Parameter { .. }, SourceField::Parameter { .. }) => true,
        (SourceField::TokenText { kind: left }, SourceField::TokenText { kind: right }) => {
            budget.charge(left.len().max(right.len()), 0)?;
            left == right
        },
        (
            SourceField::GuestBody { open: lo, close: lc, kind: lk },
            SourceField::GuestBody { open: ro, close: rc, kind: rk },
        ) => {
            budget.charge(lo.len().max(ro.len()), 0)?;
            budget.charge(lc.len().max(rc.len()), 0)?;
            lo == ro && lc == rc && lk == rk
        },
        _ => false,
    })
}

fn same_mapping<C: FnMut() -> bool>(
    left: &ArgumentAlternative,
    right: &ArgumentAlternative,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<bool, Error> {
    budget.charge(1, 0)?;
    if left.fields.len() != right.fields.len() {
        return Ok(false);
    }
    for (left_field, right_field) in left.fields.iter().zip(&right.fields) {
        budget.charge(1, 0)?;
        match (components_for(left, left_field), components_for(right, right_field)) {
            (Some(left), Some(right)) => {
                if !same_component(left, right, budget)? {
                    return Ok(false);
                }
            },
            (None, None) if left_field == right_field => {},
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn whole_arguments<C: FnMut() -> bool>(
    alternative: &ArgumentAlternative,
    binding: InstalledFltConstructor<'_>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Option<WholeArguments>, Error> {
    let mut sorts = Vec::new();
    let mut ordinals = Vec::new();
    let mut seen = Vec::new();
    reserve(&mut sorts, alternative.fields.len(), 4, budget)?;
    reserve(&mut ordinals, alternative.fields.len(), 8, budget)?;
    reserve(&mut seen, binding.signature.domain.len(), 1, budget)?;
    seen.resize(binding.signature.domain.len(), false);
    for field in &alternative.fields {
        budget.charge(1, 0)?;
        let Some(component) = components_for(alternative, field) else {
            return Ok(None);
        };
        if component.optional || component.role != ComponentRole::Whole {
            return Ok(None);
        }
        let Some((ordinal, sort)) = component.argument else {
            return Ok(None);
        };
        let present = seen
            .get_mut(ordinal)
            .ok_or_else(|| invalid("semantic argument coordinate"))?;
        *present = true;
        sorts.push(sort);
        ordinals.push(ordinal);
    }
    for seen in seen {
        budget.charge(1, 0)?;
        if !seen {
            return Err(invalid("unrepresented semantic argument"));
        }
    }
    Ok(Some(WholeArguments { sorts, ordinals }))
}

fn retain_positional_alternative<C: FnMut() -> bool>(
    installed: &InstalledLanguage,
    binding: InstalledFltConstructor<'_>,
    plan: &mut InstalledArgumentPlan,
    production_index: usize,
    roster: Option<usize>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), Error> {
    budget.charge(1, 0)?;
    let production = &installed.core().productions[production_index];
    let whole = plan
        .whole
        .as_ref()
        .ok_or_else(|| invalid("conflicting positional alternative"))?;
    if whole.sorts.len() != binding.signature.domain.len() {
        return Err(invalid("conflicting positional alternative width"));
    }
    for (position, ((sort, ordinal), expected)) in whole
        .sorts
        .iter()
        .zip(&whole.ordinals)
        .zip(&binding.signature.domain)
        .enumerate()
    {
        budget.charge(1, 0)?;
        if *ordinal != position || sort != expected {
            return Err(invalid("conflicting positional argument mapping"));
        }
    }
    budget.charge(1, 0)?;
    let reduction = installed
        .core()
        .reductions
        .get(production.reduction as usize)
        .ok_or_else(|| invalid("positional reduction coordinate"))?;
    if reduction.constructor != production.constructor
        || reduction.output_category != production.result
        || reduction.fields.len() != whole.sorts.len()
    {
        return Err(invalid("positional reduction contract"));
    }
    let mut fields = Vec::new();
    reserve(&mut fields, reduction.fields.len(), 3, budget)?;
    for field in &reduction.fields {
        budget.charge(1, 0)?;
        fields.push(field.clone());
    }
    let mut position = plan.alternatives.len();
    for (index, alternative) in plan.alternatives.iter().enumerate() {
        budget.charge(1, 0)?;
        if alternative.production > production_index {
            position = index;
            break;
        }
    }
    reserve(&mut plan.alternatives, 1, 84, budget)?;
    budget.charge(plan.alternatives.len() - position, 0)?;
    plan.alternatives.insert(
        position,
        ArgumentAlternative {
            production: production_index,
            roster,
            rule: production.authored,
            positional: true,
            engine: None,
            selected: Vec::new(),
            inputs: Vec::new(),
            raw_inputs: Vec::new(),
            fields,
        },
    );
    Ok(())
}

pub(super) fn legacy_layout_origin<C: FnMut() -> bool>(
    installed: &InstalledLanguage,
    row: &mettail_grammar_core::StoredLayout<
        TheorySortId,
        mettail_grammar_core::TheoryConstructorId,
    >,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Option<(usize, usize)>, Error> {
    use mettail_grammar_core::StoredLayoutOrigin;
    budget.charge(1, 0)?;
    let StoredLayoutOrigin::Authored { production, occurrence, rule, .. } = row.origin else {
        return Ok(None);
    };
    budget.charge(1, 0)?;
    let Some(AuthoredNode::Rule(original)) = installed
        .core()
        .authored
        .as_ref()
        .and_then(|store| store.get(rule.0))
    else {
        return Err(invalid("legacy stored original rule"));
    };
    if original.term_context.is_some() {
        return Ok(None);
    }
    let prepared = mettail_prattail::wpda_owned::backend::installed_descriptors(installed)
        .ok_or_else(|| invalid("legacy stored descriptors"))?;
    let (category, engine_rule) = row
        .engine
        .map(|(category, rule)| (usize::from(category), usize::from(rule)))
        .ok_or_else(|| invalid("legacy stored engine coordinate"))?;
    budget.charge(3, 0)?;
    let selected = prepared
        .descriptors
        .synthesis
        .per_category
        .get(category)
        .and_then(|rows| rows.get(engine_rule))
        .ok_or_else(|| invalid("legacy stored engine coordinate"))?;
    if selected.synthetic_role.is_some()
        || !matches!(selected.origin, AuthoredRuleOrigin::User { production_index, roster_index }
            if production_index == production.0 as usize && roster_index == occurrence as usize)
        || prepared
            .descriptors
            .original_occurrences
            .get(occurrence as usize)
            != Some(&(production.0 as usize))
        || installed
            .core()
            .productions
            .get(production.0 as usize)
            .is_none_or(|source| source.authored != Some(rule) || source.result != row.category)
    {
        return Err(invalid("legacy stored source authority"));
    }
    Ok(Some((category, engine_rule)))
}

fn check_legacy_layout<C: FnMut() -> bool>(
    installed: &InstalledLanguage,
    reader: &AuthoredRuleReader<'_>,
    store: &mettail_grammar_core::AuthoredRuleStore,
    original: &mettail_grammar_core::AuthoredRule,
    selected_rule: AuthoredRuleId,
    row: &mettail_grammar_core::StoredLayout<
        TheorySortId,
        mettail_grammar_core::TheoryConstructorId,
    >,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), Error> {
    use binder_action_fields::{FieldShape, FieldShapeTag};
    use mettail_ast::types::CollectionType;
    use mettail_grammar_core::{
        AuthoredLegacyItem, AuthoredParam, CollectionKind, NonTerminalKind,
    };
    let mismatch = || invalid("stored selected source layout");
    let grammar = &installed.language_core().grammar;
    budget.charge(1, 0)?;
    let special = matches!(
        original.items.as_slice(),
        [AuthoredLegacyItem::NonTerminal { kind: NonTerminalKind::Var, .. }]
    ) || matches!(original.items.as_slice(),
            [AuthoredLegacyItem::NonTerminal { kind, .. }] if kind.is_literal());
    if special {
        return if row.fields.is_empty() {
            Ok(())
        } else {
            Err(mismatch())
        };
    }
    budget.charge(1, 0)?;
    let Some(AuthoredNode::Rule(selected)) = store.get(selected_rule.0) else {
        return Err(invalid("legacy selected rule"));
    };
    if let Some(params) = selected.term_context {
        let layout =
            field_layout::try_field_layout_in(reader, params, selected.syntax_pattern, |event| {
                layout_event(event, budget)
            })
            .map_err(layout_error)?;
        let shapes = binder_action_fields::try_declared_field_shapes_in(reader, &layout, |event| {
            selection_event(event, budget)
        })
        .map_err(selection_error)?;
        if layout.slots.len() != row.fields.len() || shapes.len() != row.fields.len() {
            return Err(mismatch());
        }
        for (index, ((slot, shape), field)) in layout
            .slots
            .iter()
            .zip(&shapes)
            .zip(&row.fields)
            .enumerate()
        {
            budget.charge(1, 0)?;
            let scope = if matches!(shape.tag, FieldShapeTag::Scope) {
                let FieldSlotSource::Param(param) = slot.source else {
                    return Err(mismatch());
                };
                budget.charge(1, 0)?;
                match store.get(param.0) {
                    Some(AuthoredNode::Param(AuthoredParam::Abstraction { ty, .. })) => {
                        Some((*ty, false))
                    },
                    Some(AuthoredNode::Param(AuthoredParam::MultiAbstraction { ty, .. })) => {
                        Some((*ty, true))
                    },
                    _ => return Err(mismatch()),
                }
            } else {
                None
            };
            super::check_stored_field_shape(
                grammar,
                field,
                index,
                shape,
                scope.map(|(_, multiple)| multiple),
                budget,
            )?;
            if let Some((ty, multiple)) = scope {
                super::argument_types::check_argument_type(
                    installed.language_core(),
                    installed.semantic_image().ok_or_else(mismatch)?,
                    store,
                    ty,
                    field.nominal_sort.ok_or_else(mismatch)?,
                    multiple,
                    budget,
                )?;
            }
        }
        return Ok(());
    }
    let mut index = 0usize;
    for item in &selected.items {
        budget.charge(1, 0)?;
        let (name, collection) = match item {
            AuthoredLegacyItem::Terminal(_) => continue,
            AuthoredLegacyItem::NonTerminal { ident, kind: NonTerminalKind::Category } => {
                (*ident, None)
            },
            AuthoredLegacyItem::Collection { kind, element, .. } => (*element, Some(*kind)),
            _ => return Err(mismatch()),
        };
        budget.charge(1, 0)?;
        let Some(AuthoredNode::Name(name)) = store.get(name.0) else {
            return Err(mismatch());
        };
        let name = copy_text(&name.spelling, budget)?;
        let tag = match collection {
            None => FieldShapeTag::Term(name),
            Some(kind) => FieldShapeTag::Collection(
                name,
                match kind {
                    CollectionKind::List => CollectionType::Vec,
                    CollectionKind::Bag => CollectionType::HashBag,
                    CollectionKind::Set => CollectionType::HashSet,
                    CollectionKind::Map => CollectionType::HashMap,
                    CollectionKind::PathMap => CollectionType::PathMap,
                },
            ),
        };
        let field = row.fields.get(index).ok_or_else(mismatch)?;
        super::check_stored_field_shape(
            grammar,
            field,
            index,
            &FieldShape { tag, optional: false },
            None,
            budget,
        )?;
        index = index.checked_add(1).ok_or_else(mismatch)?;
    }
    if index != row.fields.len() {
        return Err(mismatch());
    }
    Ok(())
}

pub(super) fn build_plans<C: FnMut() -> bool>(
    installed: &InstalledLanguage,
    constructors: &[InstalledFltConstructor<'_>],
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Vec<Option<InstalledArgumentPlan>>, Error> {
    let mut has_typed_source = false;
    for production in &installed.core().productions {
        budget.charge(1, 0)?;
        if let Some(rule) = production.authored {
            budget.charge(1, 0)?;
            let Some(AuthoredNode::Rule(rule)) = installed
                .core()
                .authored
                .as_ref()
                .and_then(|store| store.get(rule.0))
            else {
                return Err(invalid("original rule coordinate"));
            };
            has_typed_source |= rule.term_context.is_some();
        }
    }
    let image = installed
        .semantic_image()
        .ok_or_else(|| invalid("installed source image"))?;
    let mut has_legacy_layout = false;
    for row in &image.stored_layouts {
        has_legacy_layout |= legacy_layout_origin(installed, row, budget)?.is_some();
    }
    if !has_typed_source && !has_legacy_layout {
        return Ok(Vec::new());
    }
    let prepared = mettail_prattail::wpda_owned::backend::installed_descriptors(installed)
        .ok_or_else(|| invalid("original installed descriptors"))?;
    budget.charge(prepared.observation_slots, prepared.observation_bytes)?;
    let admitted = prepared.admission.admitted_grammar();
    let reader = AuthoredRuleReader::new_admitted(admitted)
        .map_err(|_| invalid("admitted original reader"))?;
    let rows = try_observe_authored_actions_admitted(
        admitted,
        prepared.descriptors,
        |_, _| Ok::<_, Error>(()),
        |context, observation| {
            budget.charge(1, 0)?;
            let AuthoredRuleOrigin::User { production_index, roster_index } =
                context.selected_rule.origin
            else {
                return Ok(None);
            };
            let production = installed
                .core()
                .productions
                .get(production_index)
                .ok_or_else(|| invalid("original production coordinate"))?;
            if production.authored != context.original_rule
                || prepared.descriptors.original_occurrences.get(roster_index)
                    != Some(&production_index)
            {
                return Err(invalid("original production authority"));
            }
            let rule_id = context
                .original_rule
                .ok_or_else(|| invalid("original rule authority"))?;
            budget.charge(1, 0)?;
            let Some(AuthoredNode::Rule(original)) = installed
                .core()
                .authored
                .as_ref()
                .and_then(|store| store.get(rule_id.0))
            else {
                return Err(invalid("original rule coordinate"));
            };
            if original.term_context.is_none() {
                for row in &image.stored_layouts {
                    budget.charge(1, 0)?;
                    if row
                        .engine
                        .map(|(category, rule)| (usize::from(category), usize::from(rule)))
                        == Some((context.category_index, context.rule_index))
                    {
                        if legacy_layout_origin(installed, row, budget)?
                            != Some((context.category_index, context.rule_index))
                        {
                            return Err(invalid("legacy stored source authority"));
                        }
                        check_legacy_layout(
                            installed,
                            context.reader,
                            &prepared.descriptors.synthesis.store,
                            original,
                            context.selected_rule.rule,
                            row,
                            budget,
                        )?;
                    }
                }
                return Ok(None);
            }
            if context.selected_rule.rule != rule_id {
                return Err(invalid("typed source changed during normalization"));
            }
            let mut binding = None;
            for constructor in constructors {
                budget.charge(1, 0)?;
                if constructor.signature.grammar.is_some_and(|grammar| {
                    grammar.constructor == production.constructor
                        && grammar.category == production.result
                }) {
                    if binding.replace(*constructor).is_some() {
                        return Err(invalid("ambiguous semantic constructor binding"));
                    }
                }
            }
            let Some(binding) = binding else {
                return Ok(None);
            };
            let alternative = build_alternative(
                installed,
                &reader,
                binding,
                production_index,
                roster_index,
                rule_id,
                (context.category_index, context.rule_index),
                observation,
                budget,
            )?;
            Ok(Some((binding.signature.id.0 as usize, alternative)))
        },
    )
    .map_err(|error| match error {
        AuthoredActionObservationError::Admission(error)
        | AuthoredActionObservationError::Observation(error) => error,
        AuthoredActionObservationError::Source(_) => invalid("original action source authority"),
    })?;
    if !has_typed_source {
        return Ok(Vec::new());
    }
    let mut plans = Vec::new();
    reserve(&mut plans, constructors.len(), 17, budget)?;
    plans.resize_with(constructors.len(), || None::<InstalledArgumentPlan>);
    for row in rows.into_iter().flatten().flatten() {
        let (index, alternative) = row;
        budget.charge(1, 0)?;
        let plan = plans
            .get_mut(index)
            .ok_or_else(|| invalid("semantic constructor coordinate"))?;
        if let Some(plan) = plan {
            if !same_mapping(&plan.alternatives[0], &alternative, budget)? {
                return Err(invalid("conflicting source argument alternatives"));
            }
            reserve(&mut plan.alternatives, 1, 84, budget)?;
            plan.alternatives.push(alternative);
        } else {
            let whole = whole_arguments(&alternative, constructors[index], budget)?;
            let mut alternatives = Vec::new();
            reserve(&mut alternatives, 1, 84, budget)?;
            alternatives.push(alternative);
            *plan = Some(InstalledArgumentPlan { alternatives, whole });
        }
    }
    for (production_index, production) in installed.core().productions.iter().enumerate() {
        budget.charge(1, 0)?;
        let typed = if let Some(rule) = production.authored {
            budget.charge(1, 0)?;
            let Some(AuthoredNode::Rule(rule)) = installed
                .core()
                .authored
                .as_ref()
                .and_then(|store| store.get(rule.0))
            else {
                return Err(invalid("original rule coordinate"));
            };
            rule.term_context.is_some()
        } else {
            false
        };
        for (constructor, plan) in constructors.iter().zip(&mut plans) {
            budget.charge(1, 0)?;
            if constructor.signature.grammar.is_none_or(|grammar| {
                grammar.constructor != production.constructor
                    || grammar.category != production.result
            }) {
                continue;
            }
            if let Some(plan) = plan {
                let mut found = false;
                for alternative in &plan.alternatives {
                    budget.charge(1, 0)?;
                    found |= alternative.production == production_index;
                }
                if !found {
                    if typed {
                        return Err(invalid("missing source argument alternative"));
                    }
                    let mut retained = false;
                    for (roster, original) in
                        prepared.descriptors.original_occurrences.iter().enumerate()
                    {
                        budget.charge(1, 0)?;
                        if *original == production_index {
                            retain_positional_alternative(
                                installed,
                                *constructor,
                                plan,
                                production_index,
                                Some(roster),
                                budget,
                            )?;
                            retained = true;
                        }
                    }
                    if !retained {
                        retain_positional_alternative(
                            installed,
                            *constructor,
                            plan,
                            production_index,
                            None,
                            budget,
                        )?;
                    }
                }
            } else if typed {
                return Err(invalid("missing typed source argument plan"));
            }
        }
    }
    budget.charge(1, 0)?;
    Ok(plans)
}
