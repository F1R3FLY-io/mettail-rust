use std::convert::Infallible;

use moniker::{Binder, BoundVar, OnFreeFn, ScopeState};

use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RuntimeSourceViewError {
    MissingArgument,
    InvalidField,
    InvalidScope,
    MissingCollectionItem,
    IndexOverflow,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RuntimeSourceViewSite {
    ReadSource,
    ReadDynamic,
    ReadField,
    ReadArgument,
    ReadFrame,
    ReadName,
    ComparePath {
        candidate_len: usize,
        requested_len: usize,
    },
    CloseVariable {
        binder_count: usize,
        source_name_bytes: usize,
    },
    ReserveTasks(usize),
    PushTask,
    PopTask,
    ReserveFrames(usize),
    PushFrame,
    ReserveBinders(usize),
    CopyBinder {
        name_bytes: usize,
    },
    EmitEvent,
}

#[derive(Debug, PartialEq, Eq)]
pub enum RuntimeSourceViewAdmissionError<E> {
    View(RuntimeSourceViewError),
    Admission(E),
    Allocation,
}

impl<E> From<RuntimeSourceViewError> for RuntimeSourceViewAdmissionError<E> {
    fn from(error: RuntimeSourceViewError) -> Self {
        Self::View(error)
    }
}

pub(super) fn admit_view<E>(
    admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    site: RuntimeSourceViewSite,
) -> Result<(), RuntimeSourceViewAdmissionError<E>> {
    admit(site).map_err(RuntimeSourceViewAdmissionError::Admission)
}

pub(super) fn no_admission(_: RuntimeSourceViewSite) -> Result<(), Infallible> {
    Ok(())
}

pub(super) fn unadmitted<T>(
    result: Result<T, RuntimeSourceViewAdmissionError<Infallible>>,
) -> Result<T, RuntimeSourceViewError> {
    match result {
        Ok(value) => Ok(value),
        Err(RuntimeSourceViewAdmissionError::View(error)) => Err(error),
        Err(RuntimeSourceViewAdmissionError::Admission(error)) => match error {},
        Err(RuntimeSourceViewAdmissionError::Allocation) => {
            panic!("runtime source view allocation failed")
        },
    }
}

#[derive(Debug, PartialEq, Eq, Hash)]
pub enum RuntimeSourceSelector<'a> {
    Free(&'a FreeVar<String>),
    Bound(BoundVar<String>),
}

impl RuntimeSourceSelector<'_> {
    pub fn as_var(&self) -> moniker::Var<&str> {
        match self {
            Self::Free(variable) => moniker::Var::Free(FreeVar {
                unique_id: variable.unique_id,
                pretty_name: variable.pretty_name.as_deref(),
            }),
            Self::Bound(variable) => moniker::Var::Bound(BoundVar {
                scope: variable.scope,
                binder: variable.binder,
                pretty_name: variable.pretty_name.as_deref(),
            }),
        }
    }
}

#[derive(Debug)]
pub enum RuntimeSourceViewValue<'a> {
    GuestBody {
        capture: &'a GuestBodyData,
        selector: RuntimeSourceSelector<'a>,
        bounds: FltTemplateBounds,
    },
    Predicate(&'a BehavioralPred),
    Term {
        origin: Option<&'a RuntimeSourceOrigin>,
        category: CategoryId,
        head: RuntimeSourceHead,
        span: SourceSpan,
        fields: usize,
    },
    Sequence(usize),
    Collection {
        kind: CollectionKind,
        length: usize,
    },
    Scope {
        variables: &'a [FreeVar<String>],
        multiple: bool,
    },
    Optional(bool),
    FreeVariable {
        category: CategoryId,
        variable: &'a FreeVar<String>,
    },
    BoundVariable {
        category: CategoryId,
        variable: BoundVar<String>,
    },
    Scalar(&'a DynamicValue),
    Text(&'a str),
    Unit,
}

#[derive(Debug)]
pub enum RuntimeSourceViewEvent<'a> {
    Value(RuntimeSourceViewValue<'a>),
    End,
}

struct Frame {
    parent: Option<usize>,
    binders: Vec<Binder<String>>,
}

enum Task<'a> {
    Source(&'a RuntimeSource, RuntimeSourceProjection, Option<usize>),
    Dynamic(&'a DynamicValue, Option<&'a RuntimeSourceOrigin>, Option<usize>),
    Field(
        &'a RuntimeSource,
        &'a RuntimeSourceField,
        RuntimeSourceProjection,
        Option<usize>,
    ),
    RawField(&'a RuntimeSource, usize, RuntimeSourceProjection, Option<usize>),
    RawInput(ReductionInputRef<'a>, usize, RuntimeSourceProjection, Option<usize>),
    Scope {
        variables: &'a [FreeVar<String>],
        body: &'a RuntimeSource,
        multiple: bool,
        projection: RuntimeSourceProjection,
        parent: Option<usize>,
    },
    Emit(RuntimeSourceViewValue<'a>),
    End,
}

pub struct RuntimeSourceView<'a> {
    pending: Vec<Task<'a>>,
    frames: Vec<Frame>,
    stopped: bool,
}

impl RuntimeSource {
    pub fn view(&self, projection: RuntimeSourceProjection) -> RuntimeSourceView<'_> {
        unadmitted(self.try_view(projection, &mut no_admission))
            .expect("runtime source view initialization")
    }

    pub fn try_view<E>(
        &self,
        projection: RuntimeSourceProjection,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<RuntimeSourceView<'_>, RuntimeSourceViewAdmissionError<E>> {
        RuntimeSourceView::initial(Task::Source(self, projection, None), admit)
    }
}

impl<'a> RuntimeSourceView<'a> {
    pub fn dynamic(value: &'a DynamicValue) -> Self {
        unadmitted(Self::try_dynamic(value, &mut no_admission))
            .expect("runtime source view initialization")
    }

    pub fn try_dynamic<E>(
        value: &'a DynamicValue,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<Self, RuntimeSourceViewAdmissionError<E>> {
        Self::initial(Task::Dynamic(value, None, None), admit)
    }

    fn initial<E>(
        task: Task<'a>,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<Self, RuntimeSourceViewAdmissionError<E>> {
        let mut view = Self {
            pending: Vec::new(),
            frames: Vec::new(),
            stopped: false,
        };
        view.push(task, admit)?;
        Ok(view)
    }

    fn reserve_tasks<E>(
        &mut self,
        count: usize,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<(), RuntimeSourceViewAdmissionError<E>> {
        admit_view(admit, RuntimeSourceViewSite::ReserveTasks(count))?;
        self.pending
            .len()
            .checked_add(count)
            .ok_or(RuntimeSourceViewError::IndexOverflow)?;
        self.pending
            .try_reserve(count)
            .map_err(|_| RuntimeSourceViewAdmissionError::Allocation)
    }

    fn reserve_children<E>(
        &mut self,
        width: usize,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<(), RuntimeSourceViewAdmissionError<E>> {
        let count = width
            .checked_add(1)
            .ok_or(RuntimeSourceViewError::IndexOverflow)?;
        self.reserve_tasks(count, admit)
    }

    fn push_reserved<E>(
        &mut self,
        task: Task<'a>,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<(), RuntimeSourceViewAdmissionError<E>> {
        admit_view(admit, RuntimeSourceViewSite::PushTask)?;
        self.pending.push(task);
        Ok(())
    }

    fn push<E>(
        &mut self,
        task: Task<'a>,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<(), RuntimeSourceViewAdmissionError<E>> {
        self.reserve_tasks(1, admit)?;
        self.push_reserved(task, admit)
    }

    fn emit<E>(
        event: RuntimeSourceViewEvent<'a>,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<Option<RuntimeSourceViewEvent<'a>>, RuntimeSourceViewAdmissionError<E>> {
        admit_view(admit, RuntimeSourceViewSite::EmitEvent)?;
        Ok(Some(event))
    }

    fn emit_value<E>(
        value: RuntimeSourceViewValue<'a>,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<Option<RuntimeSourceViewEvent<'a>>, RuntimeSourceViewAdmissionError<E>> {
        Self::emit(RuntimeSourceViewEvent::Value(value), admit)
    }

    fn leaf<E>(
        &mut self,
        value: RuntimeSourceViewValue<'a>,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<Option<RuntimeSourceViewEvent<'a>>, RuntimeSourceViewAdmissionError<E>> {
        self.push(Task::End, admit)?;
        Self::emit_value(value, admit)
    }

    fn validate_field<E>(
        source: &RuntimeSource,
        field: &RuntimeSourceField,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<(), RuntimeSourceViewAdmissionError<E>> {
        match field {
            RuntimeSourceField::Value { path } => match source.argument_in(path, admit)? {
                Some(Some(RuntimeSourcePayload::Term(_) | RuntimeSourcePayload::Text { .. }))
                | Some(None) => Ok(()),
                None => Err(RuntimeSourceViewError::MissingArgument.into()),
                _ => Err(RuntimeSourceViewError::InvalidField.into()),
            },
            RuntimeSourceField::Scope { binder, body, multiple, optional } => {
                match (source.argument_in(binder, admit)?, source.argument_in(body, admit)?) {
                    (
                        Some(Some(RuntimeSourcePayload::Binder { variables, names, .. })),
                        Some(Some(RuntimeSourcePayload::Term(_))),
                    ) if variables.len() == names.len() && (*multiple || variables.len() == 1) => {
                        Ok(())
                    },
                    (Some(None), Some(None)) if *optional => Ok(()),
                    (None, _) | (_, None) => Err(RuntimeSourceViewError::MissingArgument.into()),
                    _ => Err(RuntimeSourceViewError::InvalidScope.into()),
                }
            },
            _ => Ok(()),
        }
    }

    fn selector<E>(
        &self,
        variable: &'a FreeVar<String>,
        mut frame: Option<usize>,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<RuntimeSourceSelector<'a>, RuntimeSourceViewAdmissionError<E>> {
        let mut state = ScopeState::new();
        while let Some(index) = frame {
            admit_view(admit, RuntimeSourceViewSite::ReadFrame)?;
            let current = self
                .frames
                .get(index)
                .ok_or(RuntimeSourceViewError::InvalidScope)?;
            if current.binders.len() > u32::MAX as usize {
                return Err(RuntimeSourceViewError::IndexOverflow.into());
            }
            admit_view(admit, RuntimeSourceViewSite::ReadName)?;
            let source_name_bytes = variable.pretty_name.as_ref().map_or(0, String::len);
            admit_view(
                admit,
                RuntimeSourceViewSite::CloseVariable {
                    binder_count: current.binders.len(),
                    source_name_bytes,
                },
            )?;
            if let Some(variable) = current.binders.call(state, variable) {
                return Ok(RuntimeSourceSelector::Bound(variable));
            }
            frame = current.parent;
            if frame.is_some() {
                if state.depth().0 == u32::MAX {
                    return Err(RuntimeSourceViewError::IndexOverflow.into());
                }
                state = state.incr();
            }
        }
        Ok(RuntimeSourceSelector::Free(variable))
    }

    fn step<E>(
        &mut self,
        raw_only: bool,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<Option<RuntimeSourceViewEvent<'a>>, RuntimeSourceViewAdmissionError<E>> {
        loop {
            admit_view(admit, RuntimeSourceViewSite::PopTask)?;
            let Some(task) = self.pending.pop() else {
                return Ok(None);
            };
            match task {
                Task::End => return Self::emit(RuntimeSourceViewEvent::End, admit),
                Task::Emit(value) => return self.leaf(value, admit),
                Task::Source(source, projection, frame) => {
                    if raw_only && !projection.is_reduction() {
                        return Err(RuntimeSourceViewError::InvalidField.into());
                    }
                    admit_view(admit, RuntimeSourceViewSite::ReadSource)?;
                    let node = source.node();
                    if raw_only
                        && matches!(
                            &node.kind,
                            RuntimeSourceKind::Action { head, .. }
                                if !matches!(head, RuntimeSourceHead::Constructor(_))
                        )
                    {
                        return Err(RuntimeSourceViewError::InvalidField.into());
                    }
                    match &node.kind {
                        RuntimeSourceKind::GuestBody { capture, selector, bounds } => {
                            let selector = self.selector(selector, frame, admit)?;
                            return self.leaf(
                                RuntimeSourceViewValue::GuestBody {
                                    capture,
                                    selector,
                                    bounds: *bounds,
                                },
                                admit,
                            );
                        },
                        RuntimeSourceKind::Predicate(predicate) => {
                            return self.leaf(RuntimeSourceViewValue::Predicate(predicate), admit);
                        },
                        RuntimeSourceKind::Leaf { syntax, value } => {
                            let value = if projection.is_value() { value } else { syntax };
                            self.push(Task::Dynamic(value, Some(&node.origin), frame), admit)?;
                        },
                        RuntimeSourceKind::Action { head, fields, native_value, .. } => {
                            let projection = if matches!(head, RuntimeSourceHead::Constructor(_)) {
                                projection
                            } else if projection.is_value() {
                                RuntimeSourceProjection::Value
                            } else {
                                RuntimeSourceProjection::Syntax
                            };
                            let raw = projection.is_reduction()
                                && matches!(head, RuntimeSourceHead::Constructor(_));
                            if projection.is_value() {
                                if let Some(value) = native_value {
                                    if raw {
                                        for index in 0..source.reduction_width_in(admit)? {
                                            if let ReductionFieldRef::Input(path) =
                                                source.reduction_field_in(index, admit)?
                                            {
                                                source.reduction_input_in(path, admit)?;
                                            }
                                        }
                                    } else {
                                        for index in 0..fields.len() {
                                            admit_view(admit, RuntimeSourceViewSite::ReadField)?;
                                            Self::validate_field(source, &fields[index], admit)?;
                                        }
                                    }
                                    self.push(
                                        Task::Dynamic(value, Some(&node.origin), frame),
                                        admit,
                                    )?;
                                    continue;
                                }
                            }
                            let width = if raw {
                                source.reduction_width_in(admit)?
                            } else {
                                fields.len()
                            };
                            self.reserve_children(width, admit)?;
                            self.push_reserved(Task::End, admit)?;
                            if raw {
                                for index in (0..width).rev() {
                                    self.push_reserved(
                                        Task::RawField(source, index, projection, frame),
                                        admit,
                                    )?;
                                }
                            } else {
                                for index in (0..width).rev() {
                                    admit_view(admit, RuntimeSourceViewSite::ReadField)?;
                                    self.push_reserved(
                                        Task::Field(source, &fields[index], projection, frame),
                                        admit,
                                    )?;
                                }
                            }
                            return Self::emit_value(
                                RuntimeSourceViewValue::Term {
                                    origin: Some(&node.origin),
                                    category: node.origin.category,
                                    head: *head,
                                    span: node.origin.span,
                                    fields: width,
                                },
                                admit,
                            );
                        },
                        RuntimeSourceKind::Collection {
                            kind,
                            items,
                            syntax_order,
                            value_order,
                        } => {
                            let order = if projection.is_value() {
                                value_order
                            } else {
                                syntax_order
                            };
                            for position in 0..order.len() {
                                admit_view(admit, RuntimeSourceViewSite::ReadField)?;
                                if order[position] >= items.len() {
                                    return Err(
                                        RuntimeSourceViewError::MissingCollectionItem.into()
                                    );
                                }
                            }
                            self.reserve_children(order.len(), admit)?;
                            self.push_reserved(Task::End, admit)?;
                            for position in (0..order.len()).rev() {
                                admit_view(admit, RuntimeSourceViewSite::ReadField)?;
                                self.push_reserved(
                                    Task::Source(&items[order[position]], projection, frame),
                                    admit,
                                )?;
                            }
                            return Self::emit_value(
                                RuntimeSourceViewValue::Collection {
                                    kind: *kind,
                                    length: order.len(),
                                },
                                admit,
                            );
                        },
                    }
                },
                Task::Dynamic(value, origin, frame) => {
                    admit_view(admit, RuntimeSourceViewSite::ReadDynamic)?;
                    match value {
                        DynamicValue::Source { source, projection } => {
                            if raw_only && !projection.is_reduction() {
                                return Err(RuntimeSourceViewError::InvalidField.into());
                            }
                            self.push(Task::Source(source, *projection, frame), admit)?;
                        },
                        DynamicValue::Term(term) => {
                            self.reserve_children(term.fields.len(), admit)?;
                            self.push_reserved(Task::End, admit)?;
                            for index in (0..term.fields.len()).rev() {
                                admit_view(admit, RuntimeSourceViewSite::ReadField)?;
                                self.push_reserved(
                                    Task::Dynamic(&term.fields[index], None, frame),
                                    admit,
                                )?;
                            }
                            return Self::emit_value(
                                RuntimeSourceViewValue::Term {
                                    origin,
                                    category: term.category,
                                    head: RuntimeSourceHead::Constructor(term.constructor),
                                    span: term.span,
                                    fields: term.fields.len(),
                                },
                                admit,
                            );
                        },
                        DynamicValue::Sequence(values) => {
                            self.reserve_children(values.len(), admit)?;
                            self.push_reserved(Task::End, admit)?;
                            for index in (0..values.len()).rev() {
                                admit_view(admit, RuntimeSourceViewSite::ReadField)?;
                                self.push_reserved(
                                    Task::Dynamic(&values[index], None, frame),
                                    admit,
                                )?;
                            }
                            return Self::emit_value(
                                RuntimeSourceViewValue::Sequence(values.len()),
                                admit,
                            );
                        },
                        DynamicValue::Collection { kind, entries } => {
                            self.reserve_children(entries.len(), admit)?;
                            self.push_reserved(Task::End, admit)?;
                            for index in (0..entries.len()).rev() {
                                admit_view(admit, RuntimeSourceViewSite::ReadField)?;
                                self.push_reserved(
                                    Task::Dynamic(&entries[index], None, frame),
                                    admit,
                                )?;
                            }
                            return Self::emit_value(
                                RuntimeSourceViewValue::Collection {
                                    kind: *kind,
                                    length: entries.len(),
                                },
                                admit,
                            );
                        },
                        DynamicValue::NativeVariable { category, variable } => {
                            let value = match self.selector(variable, frame, admit)? {
                                RuntimeSourceSelector::Free(variable) => {
                                    RuntimeSourceViewValue::FreeVariable {
                                        category: *category,
                                        variable,
                                    }
                                },
                                RuntimeSourceSelector::Bound(variable) => {
                                    RuntimeSourceViewValue::BoundVariable {
                                        category: *category,
                                        variable,
                                    }
                                },
                            };
                            return self.leaf(value, admit);
                        },
                        DynamicValue::Text(value) => {
                            return self.leaf(RuntimeSourceViewValue::Text(value), admit)
                        },
                        DynamicValue::Unit => {
                            return self.leaf(RuntimeSourceViewValue::Unit, admit)
                        },
                        _ => return self.leaf(RuntimeSourceViewValue::Scalar(value), admit),
                    }
                },
                Task::RawField(source, index, projection, frame) => {
                    match source.reduction_field_in(index, admit)? {
                        ReductionFieldRef::Input(path) => {
                            let (wrappers, input) = source.reduction_input_in(path, admit)?;
                            self.push(Task::RawInput(input, wrappers, projection, frame), admit)?;
                        },
                        ReductionFieldRef::Text(text) => {
                            return self.leaf(RuntimeSourceViewValue::Text(text), admit)
                        },
                        ReductionFieldRef::EmptySequence => {
                            return self.leaf(RuntimeSourceViewValue::Sequence(0), admit)
                        },
                        ReductionFieldRef::Unit => {
                            return self.leaf(RuntimeSourceViewValue::Unit, admit)
                        },
                    }
                },
                Task::RawInput(input, wrappers, projection, frame) => {
                    admit_view(admit, RuntimeSourceViewSite::ReadField)?;
                    if wrappers > 0 {
                        self.reserve_children(1, admit)?;
                        self.push_reserved(Task::End, admit)?;
                        self.push_reserved(
                            Task::RawInput(input, wrappers - 1, projection, frame),
                            admit,
                        )?;
                        return Self::emit_value(RuntimeSourceViewValue::Sequence(1), admit);
                    }
                    match input {
                        ReductionInputRef::Source(child) => {
                            self.push(Task::Source(child, projection, frame), admit)?
                        },
                        ReductionInputRef::Dynamic(value) => {
                            self.push(Task::Dynamic(value, None, frame), admit)?
                        },
                        ReductionInputRef::Text(text) => {
                            return self.leaf(RuntimeSourceViewValue::Text(text), admit)
                        },
                        ReductionInputRef::Absent => {
                            return self.leaf(RuntimeSourceViewValue::Sequence(0), admit)
                        },
                    }
                },
                Task::Field(source, selected, projection, frame) => {
                    admit_view(admit, RuntimeSourceViewSite::ReadField)?;
                    match selected {
                        RuntimeSourceField::Value { path } => {
                            let value = source
                                .argument_in(path, admit)?
                                .ok_or(RuntimeSourceViewError::MissingArgument)?;
                            admit_view(admit, RuntimeSourceViewSite::ReadSource)?;
                            let RuntimeSourceKind::Action { arguments, .. } = &source.node().kind
                            else {
                                return Err(RuntimeSourceViewError::InvalidField.into());
                            };
                            let mut optional = false;
                            for index in 0..arguments.len() {
                                admit_view(admit, RuntimeSourceViewSite::ReadArgument)?;
                                let argument = &arguments[index];
                                if argument.path.len() < path.len() {
                                    admit_view(
                                        admit,
                                        RuntimeSourceViewSite::ComparePath {
                                            candidate_len: argument.path.len(),
                                            requested_len: path.len(),
                                        },
                                    )?;
                                    if path.starts_with(&argument.path)
                                        && matches!(
                                            argument.payload,
                                            RuntimeSourcePayload::Optional { .. }
                                        )
                                    {
                                        optional = true;
                                        break;
                                    }
                                }
                            }
                            let child = match value {
                                Some(RuntimeSourcePayload::Term(child)) => {
                                    Some(Task::Source(child, projection, frame))
                                },
                                Some(RuntimeSourcePayload::Text { text, .. }) => {
                                    Some(Task::Emit(RuntimeSourceViewValue::Text(text)))
                                },
                                None if optional => None,
                                _ => return Err(RuntimeSourceViewError::InvalidField.into()),
                            };
                            if optional {
                                self.reserve_children(usize::from(child.is_some()), admit)?;
                                self.push_reserved(Task::End, admit)?;
                                let present = child.is_some();
                                if let Some(child) = child {
                                    self.push_reserved(child, admit)?;
                                }
                                return Self::emit_value(
                                    RuntimeSourceViewValue::Optional(present),
                                    admit,
                                );
                            }
                            if let Some(child) = child {
                                self.push(child, admit)?;
                            }
                        },
                        RuntimeSourceField::Scope { binder, body, multiple, optional } => {
                            let binder = source
                                .argument_in(binder, admit)?
                                .ok_or(RuntimeSourceViewError::MissingArgument)?;
                            let body = source
                                .argument_in(body, admit)?
                                .ok_or(RuntimeSourceViewError::MissingArgument)?;
                            let scope = match (binder, body) {
                                (
                                    Some(RuntimeSourcePayload::Binder { variables, names, .. }),
                                    Some(RuntimeSourcePayload::Term(body)),
                                ) if variables.len() == names.len()
                                    && (*multiple || variables.len() == 1) =>
                                {
                                    Some(Task::Scope {
                                        variables,
                                        body,
                                        multiple: *multiple,
                                        projection,
                                        parent: frame,
                                    })
                                },
                                (None, None) if *optional => None,
                                _ => return Err(RuntimeSourceViewError::InvalidScope.into()),
                            };
                            if *optional {
                                self.reserve_children(usize::from(scope.is_some()), admit)?;
                                self.push_reserved(Task::End, admit)?;
                                let present = scope.is_some();
                                if let Some(scope) = scope {
                                    self.push_reserved(scope, admit)?;
                                }
                                return Self::emit_value(
                                    RuntimeSourceViewValue::Optional(present),
                                    admit,
                                );
                            }
                            if let Some(scope) = scope {
                                self.push(scope, admit)?;
                            }
                        },
                        RuntimeSourceField::Text { value, .. } => {
                            return self.leaf(RuntimeSourceViewValue::Text(value), admit)
                        },
                        RuntimeSourceField::EmptySequence => {
                            return self.leaf(RuntimeSourceViewValue::Sequence(0), admit)
                        },
                        RuntimeSourceField::Unit => {
                            return self.leaf(RuntimeSourceViewValue::Unit, admit)
                        },
                    }
                },
                Task::Scope {
                    variables,
                    body,
                    multiple,
                    projection,
                    parent,
                } => {
                    if variables.len() > u32::MAX as usize {
                        return Err(RuntimeSourceViewError::IndexOverflow.into());
                    }
                    admit_view(admit, RuntimeSourceViewSite::ReserveFrames(1))?;
                    self.frames
                        .len()
                        .checked_add(1)
                        .ok_or(RuntimeSourceViewError::IndexOverflow)?;
                    self.frames
                        .try_reserve(1)
                        .map_err(|_| RuntimeSourceViewAdmissionError::Allocation)?;
                    let mut binders = Vec::new();
                    admit_view(admit, RuntimeSourceViewSite::ReserveBinders(variables.len()))?;
                    binders
                        .try_reserve(variables.len())
                        .map_err(|_| RuntimeSourceViewAdmissionError::Allocation)?;
                    for position in 0..variables.len() {
                        admit_view(admit, RuntimeSourceViewSite::ReadName)?;
                        let variable = &variables[position];
                        let name_bytes = variable.pretty_name.as_ref().map_or(0, String::len);
                        admit_view(admit, RuntimeSourceViewSite::CopyBinder { name_bytes })?;
                        binders.push(Binder(variable.clone()));
                    }
                    let index = self.frames.len();
                    admit_view(admit, RuntimeSourceViewSite::PushFrame)?;
                    self.frames.push(Frame { parent, binders });
                    self.reserve_children(1, admit)?;
                    self.push_reserved(Task::End, admit)?;
                    self.push_reserved(Task::Source(body, projection, Some(index)), admit)?;
                    return Self::emit_value(
                        RuntimeSourceViewValue::Scope { variables, multiple },
                        admit,
                    );
                },
            }
        }
    }

    pub fn try_next<E>(
        &mut self,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<Option<RuntimeSourceViewEvent<'a>>, RuntimeSourceViewAdmissionError<E>> {
        self.next_with_mode(false, admit)
    }

    pub fn try_next_raw<E>(
        &mut self,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<Option<RuntimeSourceViewEvent<'a>>, RuntimeSourceViewAdmissionError<E>> {
        self.next_with_mode(true, admit)
    }

    fn next_with_mode<E>(
        &mut self,
        raw_only: bool,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<Option<RuntimeSourceViewEvent<'a>>, RuntimeSourceViewAdmissionError<E>> {
        if self.stopped {
            return Ok(None);
        }
        match self.step(raw_only, admit) {
            Ok(None) => {
                self.stopped = true;
                Ok(None)
            },
            Ok(event) => Ok(event),
            Err(error) => {
                self.pending.clear();
                self.stopped = true;
                Err(error)
            },
        }
    }
}

impl<'a> Iterator for RuntimeSourceView<'a> {
    type Item = Result<RuntimeSourceViewEvent<'a>, RuntimeSourceViewError>;

    fn next(&mut self) -> Option<Self::Item> {
        unadmitted(self.try_next(&mut no_admission)).transpose()
    }
}

#[cfg(test)]
mod tests;
