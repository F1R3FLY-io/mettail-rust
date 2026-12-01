use super::*;
use moniker::{Binder, BoundVar, OnFreeFn, ScopeState};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RuntimeSourceViewError {
    MissingArgument,
    InvalidField,
    InvalidScope,
    MissingCollectionItem,
    IndexOverflow,
}

#[derive(Debug)]
pub enum RuntimeSourceViewValue<'a> {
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
}

impl RuntimeSource {
    pub fn view(&self, projection: RuntimeSourceProjection) -> RuntimeSourceView<'_> {
        RuntimeSourceView {
            pending: vec![Task::Source(self, projection, None)],
            frames: Vec::new(),
        }
    }
}

impl<'a> RuntimeSourceView<'a> {
    pub fn dynamic(value: &'a DynamicValue) -> Self {
        Self {
            pending: vec![Task::Dynamic(value, None, None)],
            frames: Vec::new(),
        }
    }

    fn leaf(&mut self, value: RuntimeSourceViewValue<'a>) -> RuntimeSourceViewEvent<'a> {
        self.pending.push(Task::End);
        RuntimeSourceViewEvent::Value(value)
    }

    fn validate_field(
        source: &RuntimeSource,
        field: &RuntimeSourceField,
    ) -> Result<(), RuntimeSourceViewError> {
        match field {
            RuntimeSourceField::Value { path } => match source.argument(path) {
                Some(Some(RuntimeSourcePayload::Term(_) | RuntimeSourcePayload::Text { .. }))
                | Some(None) => Ok(()),
                None => Err(RuntimeSourceViewError::MissingArgument),
                _ => Err(RuntimeSourceViewError::InvalidField),
            },
            RuntimeSourceField::Scope { binder, body, multiple, optional } => {
                match (source.argument(binder), source.argument(body)) {
                    (
                        Some(Some(RuntimeSourcePayload::Binder { variables, names, .. })),
                        Some(Some(RuntimeSourcePayload::Term(_))),
                    ) if variables.len() == names.len() && (*multiple || variables.len() == 1) => {
                        Ok(())
                    },
                    (Some(None), Some(None)) if *optional => Ok(()),
                    (None, _) | (_, None) => Err(RuntimeSourceViewError::MissingArgument),
                    _ => Err(RuntimeSourceViewError::InvalidScope),
                }
            },
            _ => Ok(()),
        }
    }

    fn variable(
        &self,
        category: CategoryId,
        variable: &'a FreeVar<String>,
        mut frame: Option<usize>,
    ) -> Result<RuntimeSourceViewValue<'a>, RuntimeSourceViewError> {
        let mut state = ScopeState::new();
        while let Some(index) = frame {
            let current = &self.frames[index];
            if current.binders.len() > u32::MAX as usize {
                return Err(RuntimeSourceViewError::IndexOverflow);
            }
            if let Some(variable) = current.binders.call(state, variable) {
                return Ok(RuntimeSourceViewValue::BoundVariable { category, variable });
            }
            frame = current.parent;
            if frame.is_some() {
                if state.depth().0 == u32::MAX {
                    return Err(RuntimeSourceViewError::IndexOverflow);
                }
                state = state.incr();
            }
        }
        Ok(RuntimeSourceViewValue::FreeVariable { category, variable })
    }

    fn step(&mut self) -> Result<Option<RuntimeSourceViewEvent<'a>>, RuntimeSourceViewError> {
        while let Some(task) = self.pending.pop() {
            match task {
                Task::End => return Ok(Some(RuntimeSourceViewEvent::End)),
                Task::Emit(value) => return Ok(Some(self.leaf(value))),
                Task::Source(source, projection, frame) => {
                    let node = source.node();
                    match &node.kind {
                        RuntimeSourceKind::Leaf { syntax, value } => {
                            let value = if projection.is_value() { value } else { syntax };
                            self.pending
                                .push(Task::Dynamic(value, Some(&node.origin), frame));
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
                                        for index in 0..source.reduction_width()? {
                                            if let ReductionFieldRef::Input(path) =
                                                source.reduction_field(index)?
                                            {
                                                source.reduction_input(path)?;
                                            }
                                        }
                                    } else {
                                        for field in fields {
                                            Self::validate_field(source, field)?;
                                        }
                                    }
                                    self.pending.push(Task::Dynamic(
                                        value,
                                        Some(&node.origin),
                                        frame,
                                    ));
                                    continue;
                                }
                            }
                            let width = if raw {
                                source.reduction_width()?
                            } else {
                                fields.len()
                            };
                            self.pending.push(Task::End);
                            if raw {
                                self.pending.extend(
                                    (0..width).rev().map(|index| {
                                        Task::RawField(source, index, projection, frame)
                                    }),
                                );
                            } else {
                                self.pending.extend(
                                    fields
                                        .iter()
                                        .rev()
                                        .map(|field| Task::Field(source, field, projection, frame)),
                                );
                            }
                            return Ok(Some(RuntimeSourceViewEvent::Value(
                                RuntimeSourceViewValue::Term {
                                    origin: Some(&node.origin),
                                    category: node.origin.category,
                                    head: *head,
                                    span: node.origin.span,
                                    fields: width,
                                },
                            )));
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
                            if order.iter().any(|&index| index >= items.len()) {
                                return Err(RuntimeSourceViewError::MissingCollectionItem);
                            }
                            self.pending.push(Task::End);
                            self.pending.extend(
                                order
                                    .iter()
                                    .rev()
                                    .map(|&index| Task::Source(&items[index], projection, frame)),
                            );
                            return Ok(Some(RuntimeSourceViewEvent::Value(
                                RuntimeSourceViewValue::Collection {
                                    kind: *kind,
                                    length: order.len(),
                                },
                            )));
                        },
                    }
                },
                Task::Dynamic(value, origin, frame) => match value {
                    DynamicValue::Source { source, projection } => {
                        self.pending.push(Task::Source(source, *projection, frame));
                    },
                    DynamicValue::Term(term) => {
                        self.pending.push(Task::End);
                        self.pending.extend(
                            term.fields
                                .iter()
                                .rev()
                                .map(|field| Task::Dynamic(field, None, frame)),
                        );
                        return Ok(Some(RuntimeSourceViewEvent::Value(
                            RuntimeSourceViewValue::Term {
                                origin,
                                category: term.category,
                                head: RuntimeSourceHead::Constructor(term.constructor),
                                span: term.span,
                                fields: term.fields.len(),
                            },
                        )));
                    },
                    DynamicValue::Sequence(values) => {
                        self.pending.push(Task::End);
                        self.pending.extend(
                            values
                                .iter()
                                .rev()
                                .map(|value| Task::Dynamic(value, None, frame)),
                        );
                        return Ok(Some(RuntimeSourceViewEvent::Value(
                            RuntimeSourceViewValue::Sequence(values.len()),
                        )));
                    },
                    DynamicValue::Collection { kind, entries } => {
                        self.pending.push(Task::End);
                        self.pending.extend(
                            entries
                                .iter()
                                .rev()
                                .map(|value| Task::Dynamic(value, None, frame)),
                        );
                        return Ok(Some(RuntimeSourceViewEvent::Value(
                            RuntimeSourceViewValue::Collection {
                                kind: *kind,
                                length: entries.len(),
                            },
                        )));
                    },
                    DynamicValue::NativeVariable { category, variable } => {
                        let value = self.variable(*category, variable, frame)?;
                        return Ok(Some(self.leaf(value)));
                    },
                    DynamicValue::Text(value) => {
                        return Ok(Some(self.leaf(RuntimeSourceViewValue::Text(value))));
                    },
                    DynamicValue::Unit => {
                        return Ok(Some(self.leaf(RuntimeSourceViewValue::Unit)));
                    },
                    _ => return Ok(Some(self.leaf(RuntimeSourceViewValue::Scalar(value)))),
                },
                Task::RawField(source, index, projection, frame) => {
                    match source.reduction_field(index)? {
                        ReductionFieldRef::Input(path) => {
                            let (wrappers, input) = source.reduction_input(path)?;
                            self.pending
                                .push(Task::RawInput(input, wrappers, projection, frame));
                        },
                        ReductionFieldRef::Text(text) => {
                            return Ok(Some(self.leaf(RuntimeSourceViewValue::Text(text))));
                        },
                        ReductionFieldRef::EmptySequence => {
                            return Ok(Some(self.leaf(RuntimeSourceViewValue::Sequence(0))));
                        },
                        ReductionFieldRef::Unit => {
                            return Ok(Some(self.leaf(RuntimeSourceViewValue::Unit)));
                        },
                    }
                },
                Task::RawInput(input, wrappers, projection, frame) => {
                    if wrappers > 0 {
                        self.pending.push(Task::End);
                        self.pending
                            .push(Task::RawInput(input, wrappers - 1, projection, frame));
                        return Ok(Some(RuntimeSourceViewEvent::Value(
                            RuntimeSourceViewValue::Sequence(1),
                        )));
                    }
                    match input {
                        ReductionInputRef::Source(child) => {
                            self.pending.push(Task::Source(child, projection, frame))
                        },
                        ReductionInputRef::Dynamic(value) => {
                            self.pending.push(Task::Dynamic(value, None, frame))
                        },
                        ReductionInputRef::Text(text) => {
                            return Ok(Some(self.leaf(RuntimeSourceViewValue::Text(text))));
                        },
                        ReductionInputRef::Absent => {
                            return Ok(Some(self.leaf(RuntimeSourceViewValue::Sequence(0))));
                        },
                    }
                },
                Task::Field(source, selected, projection, frame) => match selected {
                    RuntimeSourceField::Value { path } => {
                        let value = source
                            .argument(path)
                            .ok_or(RuntimeSourceViewError::MissingArgument)?;
                        let RuntimeSourceKind::Action { arguments, .. } = &source.node().kind
                        else {
                            return Err(RuntimeSourceViewError::InvalidField);
                        };
                        let optional = arguments.iter().any(|argument| {
                            argument.path.len() < path.len()
                                && path.starts_with(&argument.path)
                                && matches!(argument.payload, RuntimeSourcePayload::Optional { .. })
                        });
                        let child = match value {
                            Some(RuntimeSourcePayload::Term(child)) => {
                                Some(Task::Source(child, projection, frame))
                            },
                            Some(RuntimeSourcePayload::Text { text, .. }) => {
                                Some(Task::Emit(RuntimeSourceViewValue::Text(text)))
                            },
                            None if optional => None,
                            _ => return Err(RuntimeSourceViewError::InvalidField),
                        };
                        if optional {
                            self.pending.push(Task::End);
                            let present = child.is_some();
                            if let Some(child) = child {
                                self.pending.push(child);
                            }
                            return Ok(Some(RuntimeSourceViewEvent::Value(
                                RuntimeSourceViewValue::Optional(present),
                            )));
                        }
                        if let Some(child) = child {
                            self.pending.push(child);
                        }
                    },
                    RuntimeSourceField::Scope { binder, body, multiple, optional } => {
                        let binder = source
                            .argument(binder)
                            .ok_or(RuntimeSourceViewError::MissingArgument)?;
                        let body = source
                            .argument(body)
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
                            _ => return Err(RuntimeSourceViewError::InvalidScope),
                        };
                        if *optional {
                            self.pending.push(Task::End);
                            let present = scope.is_some();
                            if let Some(scope) = scope {
                                self.pending.push(scope);
                            }
                            return Ok(Some(RuntimeSourceViewEvent::Value(
                                RuntimeSourceViewValue::Optional(present),
                            )));
                        }
                        if let Some(scope) = scope {
                            self.pending.push(scope);
                        }
                    },
                    RuntimeSourceField::Text { value, .. } => {
                        return Ok(Some(self.leaf(RuntimeSourceViewValue::Text(value))));
                    },
                    RuntimeSourceField::EmptySequence => {
                        return Ok(Some(self.leaf(RuntimeSourceViewValue::Sequence(0))));
                    },
                    RuntimeSourceField::Unit => {
                        return Ok(Some(self.leaf(RuntimeSourceViewValue::Unit)));
                    },
                },
                Task::Scope {
                    variables,
                    body,
                    multiple,
                    projection,
                    parent,
                } => {
                    if variables.len() > u32::MAX as usize {
                        return Err(RuntimeSourceViewError::IndexOverflow);
                    }
                    let index = self.frames.len();
                    self.frames.push(Frame {
                        parent,
                        binders: variables.iter().cloned().map(Binder).collect(),
                    });
                    self.pending.push(Task::End);
                    self.pending
                        .push(Task::Source(body, projection, Some(index)));
                    return Ok(Some(RuntimeSourceViewEvent::Value(
                        RuntimeSourceViewValue::Scope { variables, multiple },
                    )));
                },
            }
        }
        Ok(None)
    }
}

impl<'a> Iterator for RuntimeSourceView<'a> {
    type Item = Result<RuntimeSourceViewEvent<'a>, RuntimeSourceViewError>;

    fn next(&mut self) -> Option<Self::Item> {
        match self.step() {
            Ok(value) => value.map(Ok),
            Err(error) => {
                self.pending.clear();
                Some(Err(error))
            },
        }
    }
}

#[cfg(test)]
mod tests;
