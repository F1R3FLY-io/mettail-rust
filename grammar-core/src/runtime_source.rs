use crate::{
    AuthoredRuleId, BehavioralPred, CategoryId, CollectionKind, ConstructorId, DynamicTerm,
    DynamicValue, FieldSource, FltTemplateBounds, GuestBodyData, GuestBodyPiece, ProductionId,
    SourceSpan,
};
use moniker::FreeVar;
use std::collections::HashSet;
use std::fmt;
use std::sync::Arc;

pub struct RuntimeSource(Option<Arc<RuntimeSourceNode>>);

mod view;
pub use view::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RuntimeSourceProjection {
    Syntax,
    Value,
    ReductionSyntax,
    ReductionValue,
}

impl RuntimeSourceProjection {
    pub(crate) fn is_reduction(self) -> bool {
        matches!(self, Self::ReductionSyntax | Self::ReductionValue)
    }

    pub(crate) fn is_value(self) -> bool {
        matches!(self, Self::Value | Self::ReductionValue)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuntimeSourceReduction {
    pub input_paths: Vec<Vec<usize>>,
    pub capture_paths: Vec<Vec<usize>>,
    pub fields: Vec<FieldSource>,
}

pub(crate) enum ReductionFieldRef<'a> {
    Input(&'a [usize]),
    Text(&'a str),
    EmptySequence,
    Unit,
}

pub(crate) enum ReductionInputRef<'a> {
    Source(&'a RuntimeSource),
    Dynamic(&'a DynamicValue),
    Text(&'a str),
    Absent,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RuntimeSourceHead {
    Constructor(ConstructorId),
    Apply { domain: CategoryId },
    MApply { domain: CategoryId },
    Lam { domain: CategoryId },
    MLam { domain: CategoryId },
    Collection { kind: CollectionKind },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuntimeSourceOrigin {
    pub grammar_fingerprint: [u8; 32],
    pub category: CategoryId,
    pub engine_category: u16,
    pub engine_rule: Option<u16>,
    pub production: Option<ProductionId>,
    pub authored: Option<AuthoredRuleId>,
    pub span: SourceSpan,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RuntimeSourceField {
    Value {
        path: Vec<usize>,
    },
    Scope {
        binder: Vec<usize>,
        body: Vec<usize>,
        multiple: bool,
        optional: bool,
    },
    Text {
        capture: u16,
        value: String,
    },
    EmptySequence,
    Unit,
}

#[derive(Debug)]
pub struct RuntimeSourceArgument {
    pub path: Vec<usize>,
    pub payload: RuntimeSourcePayload,
}

#[derive(Debug)]
pub enum RuntimeSourcePayload {
    Term(RuntimeSource),
    Binder {
        names: Vec<String>,
        variables: Vec<FreeVar<String>>,
        depth: u16,
        raw: Option<DynamicValue>,
    },
    Text {
        text: String,
        identifier: bool,
        position: usize,
        occurrence: Option<u32>,
    },
    Optional {
        present: bool,
    },
}

#[derive(Debug)]
pub enum RuntimeSourceKind {
    GuestBody {
        capture: Arc<GuestBodyData>,
        selector: FreeVar<String>,
        bounds: FltTemplateBounds,
    },
    Predicate(Arc<BehavioralPred>),
    Leaf {
        syntax: DynamicValue,
        value: DynamicValue,
    },
    Action {
        head: RuntimeSourceHead,
        arguments: Vec<RuntimeSourceArgument>,
        fields: Vec<RuntimeSourceField>,
        native_value: Option<DynamicValue>,
        reduction: Option<RuntimeSourceReduction>,
    },
    Collection {
        kind: CollectionKind,
        items: Vec<RuntimeSource>,
        syntax_order: Vec<usize>,
        value_order: Vec<usize>,
    },
}

#[derive(Debug)]
pub struct RuntimeSourceNode {
    pub origin: RuntimeSourceOrigin,
    pub kind: RuntimeSourceKind,
}

impl RuntimeSource {
    pub fn new(node: RuntimeSourceNode) -> Self {
        Self(Some(Arc::new(node)))
    }

    pub fn node(&self) -> &RuntimeSourceNode {
        self.0.as_deref().expect("live source handle")
    }

    pub fn argument(&self, path: &[usize]) -> Option<Option<&RuntimeSourcePayload>> {
        view::unadmitted(self.argument_in(path, &mut view::no_admission))
            .expect("unadmitted source argument lookup")
    }

    fn argument_in<E>(
        &self,
        path: &[usize],
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<Option<Option<&RuntimeSourcePayload>>, RuntimeSourceViewAdmissionError<E>> {
        view::admit_view(admit, RuntimeSourceViewSite::ReadSource)?;
        let RuntimeSourceKind::Action { arguments, .. } = &self.node().kind else {
            return Ok(None);
        };
        for index in 0..arguments.len() {
            view::admit_view(admit, RuntimeSourceViewSite::ReadArgument)?;
            let argument = &arguments[index];
            view::admit_view(
                admit,
                RuntimeSourceViewSite::ComparePath {
                    candidate_len: argument.path.len(),
                    requested_len: path.len(),
                },
            )?;
            if argument.path == path {
                return Ok(Some(Some(&argument.payload)));
            }
        }
        for index in 0..arguments.len() {
            view::admit_view(admit, RuntimeSourceViewSite::ReadArgument)?;
            let argument = &arguments[index];
            view::admit_view(
                admit,
                RuntimeSourceViewSite::ComparePath {
                    candidate_len: argument.path.len(),
                    requested_len: path.len(),
                },
            )?;
            if path.starts_with(&argument.path)
                && matches!(argument.payload, RuntimeSourcePayload::Optional { present: false })
            {
                return Ok(Some(None));
            }
        }
        Ok(None)
    }

    pub(crate) fn reduction_width(&self) -> Result<usize, RuntimeSourceViewError> {
        view::unadmitted(self.reduction_width_in(&mut view::no_admission))
    }

    fn reduction_width_in<E>(
        &self,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<usize, RuntimeSourceViewAdmissionError<E>> {
        view::admit_view(admit, RuntimeSourceViewSite::ReadSource)?;
        match &self.node().kind {
            RuntimeSourceKind::Action { fields, reduction, .. } => Ok(reduction
                .as_ref()
                .map_or(fields.len(), |plan| plan.fields.len())),
            _ => Err(RuntimeSourceViewError::InvalidField.into()),
        }
    }

    pub(crate) fn reduction_field(
        &self,
        index: usize,
    ) -> Result<ReductionFieldRef<'_>, RuntimeSourceViewError> {
        view::unadmitted(self.reduction_field_in(index, &mut view::no_admission))
    }

    fn reduction_field_in<E>(
        &self,
        index: usize,
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<ReductionFieldRef<'_>, RuntimeSourceViewAdmissionError<E>> {
        view::admit_view(admit, RuntimeSourceViewSite::ReadSource)?;
        let RuntimeSourceKind::Action { fields, reduction, .. } = &self.node().kind else {
            return Err(RuntimeSourceViewError::InvalidField.into());
        };
        view::admit_view(admit, RuntimeSourceViewSite::ReadField)?;
        if let Some(plan) = reduction {
            return match plan.fields.get(index) {
                Some(FieldSource::Input(input)) => {
                    view::admit_view(admit, RuntimeSourceViewSite::ReadField)?;
                    plan.input_paths
                        .get(usize::from(*input))
                        .map(|path| ReductionFieldRef::Input(path))
                        .ok_or_else(|| RuntimeSourceViewError::MissingArgument.into())
                },
                Some(FieldSource::Text(capture)) => {
                    view::admit_view(admit, RuntimeSourceViewSite::ReadField)?;
                    let path = plan
                        .capture_paths
                        .get(usize::from(*capture))
                        .ok_or(RuntimeSourceViewError::MissingArgument)?;
                    match self.argument_in(path, admit)? {
                        Some(Some(RuntimeSourcePayload::Text { text, .. })) => {
                            Ok(ReductionFieldRef::Text(text))
                        },
                        _ => Err(RuntimeSourceViewError::MissingArgument.into()),
                    }
                },
                Some(FieldSource::EmptySequence) => Ok(ReductionFieldRef::EmptySequence),
                Some(FieldSource::Unit) => Ok(ReductionFieldRef::Unit),
                None => Err(RuntimeSourceViewError::MissingArgument.into()),
            };
        }
        match fields.get(index) {
            Some(RuntimeSourceField::Value { path }) => Ok(ReductionFieldRef::Input(path)),
            Some(RuntimeSourceField::Text { value, .. }) => Ok(ReductionFieldRef::Text(value)),
            Some(RuntimeSourceField::EmptySequence) => Ok(ReductionFieldRef::EmptySequence),
            Some(RuntimeSourceField::Unit) => Ok(ReductionFieldRef::Unit),
            _ => Err(RuntimeSourceViewError::InvalidField.into()),
        }
    }

    pub(crate) fn reduction_input(
        &self,
        path: &[usize],
    ) -> Result<(usize, ReductionInputRef<'_>), RuntimeSourceViewError> {
        view::unadmitted(self.reduction_input_in(path, &mut view::no_admission))
    }

    fn reduction_input_in<E>(
        &self,
        path: &[usize],
        admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
    ) -> Result<(usize, ReductionInputRef<'_>), RuntimeSourceViewAdmissionError<E>> {
        if path.is_empty() {
            return Err(RuntimeSourceViewError::MissingArgument.into());
        }
        let mut wrappers = 0usize;
        for depth in 1..path.len() {
            match self.argument_in(&path[..depth], admit)? {
                Some(Some(RuntimeSourcePayload::Optional { present: true })) => {
                    wrappers = wrappers
                        .checked_add(1)
                        .ok_or(RuntimeSourceViewError::IndexOverflow)?;
                },
                Some(Some(RuntimeSourcePayload::Optional { present: false })) | Some(None) => {
                    return Ok((wrappers, ReductionInputRef::Absent));
                },
                _ => return Err(RuntimeSourceViewError::InvalidField.into()),
            }
        }
        let value = match self.argument_in(path, admit)? {
            Some(Some(RuntimeSourcePayload::Term(source))) => ReductionInputRef::Source(source),
            Some(Some(RuntimeSourcePayload::Binder { raw: Some(value), .. })) => {
                ReductionInputRef::Dynamic(value)
            },
            Some(Some(RuntimeSourcePayload::Text { text, .. })) => ReductionInputRef::Text(text),
            _ => return Err(RuntimeSourceViewError::MissingArgument.into()),
        };
        Ok((wrappers, value))
    }

    pub fn retained_heap_weight(&self) -> usize {
        let mut heap = RetainedHeap::new();
        heap.add_source(self);
        heap.finish()
    }

    pub(crate) fn detach(&mut self, pending: &mut Vec<MixedOwned>) {
        if let Some(root) = self.0.take() {
            pending.push(MixedOwned::Source(root));
        }
    }
}

pub(crate) enum HeapValue<'a> {
    Dynamic(&'a DynamicValue),
    Source(&'a RuntimeSource),
    Predicate(&'a BehavioralPred),
}

pub(crate) struct RetainedHeap<'a> {
    pending: Vec<HeapValue<'a>>,
    visited: HashSet<*const RuntimeSourceNode>,
    payloads: HashSet<*const ()>,
    weight: usize,
}

impl<'a> RetainedHeap<'a> {
    pub(crate) fn new() -> Self {
        Self {
            pending: Vec::new(),
            visited: HashSet::new(),
            payloads: HashSet::new(),
            weight: 0,
        }
    }

    pub(crate) fn add_dynamic(&mut self, value: &'a DynamicValue) {
        self.pending.push(HeapValue::Dynamic(value));
    }

    pub(crate) fn add_source(&mut self, value: &'a RuntimeSource) {
        self.pending.push(HeapValue::Source(value));
    }

    pub(crate) fn finish(mut self) -> usize {
        while let Some(value) = self.pending.pop() {
            match value {
                HeapValue::Dynamic(value) => self.dynamic(value),
                HeapValue::Source(source) => self.source(source),
                HeapValue::Predicate(predicate) => self.predicate(predicate),
            }
        }
        self.weight
    }

    fn dynamic(&mut self, value: &'a DynamicValue) {
        match value {
            DynamicValue::Source { source, .. } => self.pending.push(HeapValue::Source(source)),
            DynamicValue::Term(term) => {
                self.weight = self
                    .weight
                    .saturating_add(std::mem::size_of::<DynamicTerm>())
                    .saturating_add(
                        term.fields
                            .capacity()
                            .saturating_mul(std::mem::size_of::<DynamicValue>()),
                    );
                self.pending
                    .extend(term.fields.iter().map(HeapValue::Dynamic));
            },
            DynamicValue::Sequence(values) => {
                self.weight = self.weight.saturating_add(
                    values
                        .capacity()
                        .saturating_mul(std::mem::size_of::<DynamicValue>()),
                );
                self.pending.extend(values.iter().map(HeapValue::Dynamic));
            },
            DynamicValue::Collection { entries, .. } => {
                self.weight = self.weight.saturating_add(
                    entries
                        .capacity()
                        .saturating_mul(std::mem::size_of::<DynamicValue>()),
                );
                self.pending.extend(entries.iter().map(HeapValue::Dynamic));
            },
            DynamicValue::Text(text) => self.weight = self.weight.saturating_add(text.capacity()),
            DynamicValue::NativeVariable { variable, .. } => {
                if let Some(name) = &variable.pretty_name {
                    self.weight = self.weight.saturating_add(name.capacity());
                }
            },
            DynamicValue::Bytes(bytes) => {
                self.weight = self.weight.saturating_add(bytes.capacity())
            },
            DynamicValue::BigInt(bytes) => {
                self.weight = self.weight.saturating_add(bytes.capacity())
            },
            DynamicValue::BigRat { numerator, denominator } => {
                self.weight = self
                    .weight
                    .saturating_add(numerator.capacity())
                    .saturating_add(denominator.capacity());
            },
            DynamicValue::FixedPoint { unscaled, .. } => {
                self.weight = self.weight.saturating_add(unscaled.capacity())
            },
            DynamicValue::TemplateHole { .. }
            | DynamicValue::Integer(_)
            | DynamicValue::Boolean(_)
            | DynamicValue::Unit => {},
        }
    }

    fn arguments_weight(arguments: &Vec<crate::PredArg>) -> usize {
        arguments.iter().fold(
            arguments
                .capacity()
                .saturating_mul(std::mem::size_of::<crate::PredArg>()),
            |weight, argument| weight.saturating_add(Self::argument_weight(argument)),
        )
    }

    fn argument_weight(argument: &crate::PredArg) -> usize {
        match argument {
            crate::PredArg::Var(text) | crate::PredArg::StringLit(text) => text.capacity(),
            crate::PredArg::IntLit(_) => 0,
        }
    }

    fn predicate(&mut self, predicate: &'a BehavioralPred) {
        self.weight = self
            .weight
            .saturating_add(std::mem::size_of::<BehavioralPred>());
        let payload = match predicate {
            BehavioralPred::Top => 0,
            BehavioralPred::RelationQuery { relation_name, args, .. } => relation_name
                .capacity()
                .saturating_add(Self::arguments_weight(args)),
            BehavioralPred::Quantified { var, domain, body, .. } => {
                self.pending.push(HeapValue::Predicate(body));
                var.capacity().saturating_add(match domain {
                    Some(crate::QuantifiedDomain::Named(name)) => name.capacity(),
                    Some(crate::QuantifiedDomain::Enumerated(args)) => Self::arguments_weight(args),
                    Some(crate::QuantifiedDomain::Bounded(_)) | None => 0,
                })
            },
            BehavioralPred::AcMatch { bag, elements, rest } => Self::argument_weight(bag)
                .saturating_add(Self::arguments_weight(elements))
                .saturating_add(rest.as_ref().map_or(0, String::capacity)),
            BehavioralPred::And(left, right)
            | BehavioralPred::Or(left, right)
            | BehavioralPred::Implies(left, right) => {
                self.pending.push(HeapValue::Predicate(right));
                self.pending.push(HeapValue::Predicate(left));
                0
            },
            BehavioralPred::Not(body) => {
                self.pending.push(HeapValue::Predicate(body));
                0
            },
        };
        self.weight = self.weight.saturating_add(payload);
    }

    fn source(&mut self, source: &'a RuntimeSource) {
        let root = source.0.as_ref().expect("live source handle");
        if !self.visited.insert(Arc::as_ptr(root)) {
            return;
        }
        self.weight = self
            .weight
            .saturating_add(std::mem::size_of::<RuntimeSourceNode>())
            .saturating_add(2 * std::mem::size_of::<usize>());
        match &root.kind {
            RuntimeSourceKind::GuestBody { capture, selector, .. } => {
                self.weight = self
                    .weight
                    .saturating_add(selector.pretty_name.as_ref().map_or(0, String::capacity));
                if self.payloads.insert(Arc::as_ptr(capture).cast()) {
                    let mut bytes = std::mem::size_of::<GuestBodyData>()
                        .saturating_add(2 * std::mem::size_of::<usize>());
                    for text in [
                        &capture.selector_name,
                        &capture.category,
                        &capture.open_src,
                        &capture.body_src,
                        &capture.close_src,
                    ] {
                        bytes = bytes.saturating_add(text.capacity());
                    }
                    bytes = bytes
                        .saturating_add(
                            capture
                                .holes
                                .capacity()
                                .saturating_mul(std::mem::size_of::<crate::GuestBodyHole>()),
                        )
                        .saturating_add(
                            capture
                                .pieces
                                .capacity()
                                .saturating_mul(std::mem::size_of::<GuestBodyPiece>()),
                        );
                    for hole in &capture.holes {
                        bytes = bytes
                            .saturating_add(hole.name.capacity())
                            .saturating_add(hole.category.as_ref().map_or(0, String::capacity));
                    }
                    for piece in &capture.pieces {
                        if let GuestBodyPiece::Text { text, .. } = piece {
                            bytes = bytes.saturating_add(text.capacity());
                        }
                    }
                    self.weight = self.weight.saturating_add(bytes);
                }
            },
            RuntimeSourceKind::Predicate(predicate) => {
                if self.payloads.insert(Arc::as_ptr(predicate).cast()) {
                    self.weight = self.weight.saturating_add(2 * std::mem::size_of::<usize>());
                    self.pending.push(HeapValue::Predicate(predicate));
                }
            },
            RuntimeSourceKind::Leaf { syntax, value } => {
                self.pending.push(HeapValue::Dynamic(syntax));
                self.pending.push(HeapValue::Dynamic(value));
            },
            RuntimeSourceKind::Collection { items, syntax_order, value_order, .. } => {
                self.weight = self.weight.saturating_add(
                    items
                        .capacity()
                        .saturating_mul(std::mem::size_of::<RuntimeSource>()),
                );
                self.weight = self.weight.saturating_add(
                    syntax_order
                        .capacity()
                        .saturating_add(value_order.capacity())
                        .saturating_mul(std::mem::size_of::<usize>()),
                );
                self.pending.extend(items.iter().map(HeapValue::Source));
            },
            RuntimeSourceKind::Action {
                arguments,
                fields,
                native_value,
                reduction,
                ..
            } => {
                self.weight = self
                    .weight
                    .saturating_add(
                        arguments
                            .capacity()
                            .saturating_mul(std::mem::size_of::<RuntimeSourceArgument>()),
                    )
                    .saturating_add(
                        fields
                            .capacity()
                            .saturating_mul(std::mem::size_of::<RuntimeSourceField>()),
                    );
                if let Some(value) = native_value {
                    self.pending.push(HeapValue::Dynamic(value));
                }
                if let Some(plan) = reduction {
                    self.weight = self
                        .weight
                        .saturating_add(
                            plan.fields
                                .capacity()
                                .saturating_mul(std::mem::size_of::<FieldSource>()),
                        )
                        .saturating_add(
                            plan.input_paths
                                .capacity()
                                .saturating_mul(std::mem::size_of::<Vec<usize>>()),
                        )
                        .saturating_add(
                            plan.capture_paths
                                .capacity()
                                .saturating_mul(std::mem::size_of::<Vec<usize>>()),
                        );
                    for path in plan.input_paths.iter().chain(&plan.capture_paths) {
                        self.weight = self.weight.saturating_add(
                            path.capacity().saturating_mul(std::mem::size_of::<usize>()),
                        );
                    }
                }
                for field in fields {
                    let paths = match field {
                        RuntimeSourceField::Value { path } => path.capacity(),
                        RuntimeSourceField::Scope { binder, body, .. } => {
                            binder.capacity().saturating_add(body.capacity())
                        },
                        RuntimeSourceField::Text { value, .. } => {
                            self.weight = self.weight.saturating_add(value.capacity());
                            0
                        },
                        RuntimeSourceField::EmptySequence | RuntimeSourceField::Unit => 0,
                    };
                    self.weight = self
                        .weight
                        .saturating_add(paths.saturating_mul(std::mem::size_of::<usize>()));
                }
                for argument in arguments {
                    self.weight = self.weight.saturating_add(
                        argument
                            .path
                            .capacity()
                            .saturating_mul(std::mem::size_of::<usize>()),
                    );
                    match &argument.payload {
                        RuntimeSourcePayload::Term(child) => {
                            self.pending.push(HeapValue::Source(child))
                        },
                        RuntimeSourcePayload::Binder { names, variables, raw, .. } => {
                            if let Some(raw) = raw {
                                self.pending.push(HeapValue::Dynamic(raw));
                            }
                            self.weight = self
                                .weight
                                .saturating_add(
                                    names
                                        .capacity()
                                        .saturating_mul(std::mem::size_of::<String>()),
                                )
                                .saturating_add(
                                    variables
                                        .capacity()
                                        .saturating_mul(std::mem::size_of::<FreeVar<String>>()),
                                );
                            for name in names {
                                self.weight = self.weight.saturating_add(name.capacity());
                            }
                            for variable in variables {
                                if let Some(name) = &variable.pretty_name {
                                    self.weight = self.weight.saturating_add(name.capacity());
                                }
                            }
                        },
                        RuntimeSourcePayload::Text { text, .. } => {
                            self.weight = self.weight.saturating_add(text.capacity());
                        },
                        RuntimeSourcePayload::Optional { .. } => {},
                    }
                }
            },
        }
    }
}

pub(crate) enum MixedOwned {
    Dynamic(DynamicValue),
    Source(Arc<RuntimeSourceNode>),
}

pub(crate) fn drop_mixed(mut pending: Vec<MixedOwned>) {
    while let Some(value) = pending.pop() {
        match value {
            MixedOwned::Dynamic(mut value) => value.detach_children(&mut pending),
            MixedOwned::Source(root) => {
                let Some(mut node) = Arc::into_inner(root) else {
                    continue;
                };
                match &mut node.kind {
                    RuntimeSourceKind::GuestBody { .. } | RuntimeSourceKind::Predicate(_) => {},
                    RuntimeSourceKind::Leaf { syntax, value } => {
                        syntax.detach_children(&mut pending);
                        value.detach_children(&mut pending);
                    },
                    RuntimeSourceKind::Action { arguments, native_value, .. } => {
                        if let Some(value) = native_value {
                            value.detach_children(&mut pending);
                        }
                        for argument in arguments {
                            match &mut argument.payload {
                                RuntimeSourcePayload::Term(child) => child.detach(&mut pending),
                                RuntimeSourcePayload::Binder { raw: Some(raw), .. } => {
                                    raw.detach_children(&mut pending);
                                },
                                _ => {},
                            }
                        }
                    },
                    RuntimeSourceKind::Collection { items, .. } => {
                        for child in items {
                            child.detach(&mut pending);
                        }
                    },
                }
            },
        }
    }
}

impl Clone for RuntimeSource {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl fmt::Debug for RuntimeSource {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("RuntimeSource")
            .field("origin", &self.node().origin)
            .finish_non_exhaustive()
    }
}

impl Drop for RuntimeSource {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        self.detach(&mut pending);
        drop_mixed(pending);
    }
}

impl PartialEq for RuntimeSource {
    fn eq(&self, other: &Self) -> bool {
        enum Pair<'a> {
            Source(&'a RuntimeSource, &'a RuntimeSource),
            Dynamic(&'a DynamicValue, &'a DynamicValue),
        }
        let mut pending = vec![Pair::Source(self, other)];
        let mut visited = HashSet::new();
        while let Some(pair) = pending.pop() {
            let (left, right) = match pair {
                Pair::Source(left, right) => (left, right),
                Pair::Dynamic(left, right) => {
                    match (left, right) {
                        (
                            DynamicValue::Source { source: left, projection: lp },
                            DynamicValue::Source { source: right, projection: rp },
                        ) if lp == rp => pending.push(Pair::Source(left, right)),
                        (DynamicValue::Term(left), DynamicValue::Term(right))
                            if left.category == right.category
                                && left.constructor == right.constructor
                                && left.span == right.span
                                && left.fields.len() == right.fields.len() =>
                        {
                            pending.extend(
                                left.fields
                                    .iter()
                                    .zip(&right.fields)
                                    .map(|(l, r)| Pair::Dynamic(l, r)),
                            )
                        },
                        (DynamicValue::Sequence(left), DynamicValue::Sequence(right))
                            if left.len() == right.len() =>
                        {
                            pending.extend(left.iter().zip(right).map(|(l, r)| Pair::Dynamic(l, r)))
                        },
                        (
                            DynamicValue::Collection { kind: lk, entries: left },
                            DynamicValue::Collection { kind: rk, entries: right },
                        ) if lk == rk && left.len() == right.len() => {
                            pending.extend(left.iter().zip(right).map(|(l, r)| Pair::Dynamic(l, r)))
                        },
                        (
                            DynamicValue::Source { .. }
                            | DynamicValue::Term(_)
                            | DynamicValue::Sequence(_)
                            | DynamicValue::Collection { .. },
                            _,
                        )
                        | (
                            _,
                            DynamicValue::Source { .. }
                            | DynamicValue::Term(_)
                            | DynamicValue::Sequence(_)
                            | DynamicValue::Collection { .. },
                        ) => return false,
                        _ if left == right => {},
                        _ => return false,
                    }
                    continue;
                },
            };
            let left_root = left.0.as_ref().expect("live source handle");
            let right_root = right.0.as_ref().expect("live source handle");
            if Arc::ptr_eq(left_root, right_root)
                || !visited.insert((Arc::as_ptr(left_root), Arc::as_ptr(right_root)))
            {
                continue;
            }
            let left = left_root.as_ref();
            let right = right_root.as_ref();
            if left.origin != right.origin {
                return false;
            }
            match (&left.kind, &right.kind) {
                (
                    RuntimeSourceKind::GuestBody { capture: lc, selector: ls, bounds: lb },
                    RuntimeSourceKind::GuestBody { capture: rc, selector: rs, bounds: rb },
                ) if lc == rc && ls == rs && lb == rb => {},
                (RuntimeSourceKind::Predicate(left), RuntimeSourceKind::Predicate(right))
                    if left == right => {},
                (
                    RuntimeSourceKind::Leaf { syntax: ls, value: lv },
                    RuntimeSourceKind::Leaf { syntax: rs, value: rv },
                ) => {
                    pending.push(Pair::Dynamic(ls, rs));
                    pending.push(Pair::Dynamic(lv, rv));
                },
                (
                    RuntimeSourceKind::Collection {
                        kind: lk,
                        items: li,
                        syntax_order: ls,
                        value_order: lv,
                    },
                    RuntimeSourceKind::Collection {
                        kind: rk,
                        items: ri,
                        syntax_order: rs,
                        value_order: rv,
                    },
                ) if lk == rk && ls == rs && lv == rv && li.len() == ri.len() => {
                    pending.extend(li.iter().zip(ri).map(|(l, r)| Pair::Source(l, r)))
                },
                (
                    RuntimeSourceKind::Action {
                        head: lh,
                        arguments: la,
                        fields: lf,
                        native_value: ln,
                        reduction: lr,
                    },
                    RuntimeSourceKind::Action {
                        head: rh,
                        arguments: ra,
                        fields: rf,
                        native_value: rn,
                        reduction: rr,
                    },
                ) if lh == rh && lf == rf && lr == rr && la.len() == ra.len() => {
                    match (ln, rn) {
                        (Some(left), Some(right)) => pending.push(Pair::Dynamic(left, right)),
                        (None, None) => {},
                        _ => return false,
                    }
                    for (left, right) in la.iter().zip(ra) {
                        if left.path != right.path {
                            return false;
                        }
                        match (&left.payload, &right.payload) {
                            (RuntimeSourcePayload::Term(l), RuntimeSourcePayload::Term(r)) => {
                                pending.push(Pair::Source(l, r));
                            },
                            (
                                RuntimeSourcePayload::Binder {
                                    names: ln,
                                    variables: lv,
                                    depth: ld,
                                    raw: lr,
                                },
                                RuntimeSourcePayload::Binder {
                                    names: rn,
                                    variables: rv,
                                    depth: rd,
                                    raw: rr,
                                },
                            ) if ln == rn && lv == rv && ld == rd => match (lr, rr) {
                                (Some(left), Some(right)) => {
                                    pending.push(Pair::Dynamic(left, right))
                                },
                                (None, None) => {},
                                _ => return false,
                            },
                            (
                                RuntimeSourcePayload::Text {
                                    text: lt,
                                    identifier: li,
                                    position: lp,
                                    occurrence: lo,
                                },
                                RuntimeSourcePayload::Text {
                                    text: rt,
                                    identifier: ri,
                                    position: rp,
                                    occurrence: ro,
                                },
                            ) if lt == rt && li == ri && lp == rp && lo == ro => {},
                            (
                                RuntimeSourcePayload::Optional { present: l },
                                RuntimeSourcePayload::Optional { present: r },
                            ) if l == r => {},
                            _ => return false,
                        }
                    }
                },
                _ => return false,
            }
        }
        true
    }
}

impl Eq for RuntimeSource {}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn origin(owner: u8) -> RuntimeSourceOrigin {
        RuntimeSourceOrigin {
            grammar_fingerprint: [owner; 32],
            category: CategoryId(0),
            engine_category: 0,
            engine_rule: Some(1),
            production: Some(ProductionId(1)),
            authored: Some(AuthoredRuleId(1)),
            span: SourceSpan::default(),
        }
    }

    fn chain(depth: usize, owner: u8, value: i128) -> RuntimeSource {
        let mut source = RuntimeSource::new(RuntimeSourceNode {
            origin: origin(owner),
            kind: RuntimeSourceKind::Leaf {
                syntax: DynamicValue::Integer(value),
                value: DynamicValue::Integer(value),
            },
        });
        for _ in 0..depth {
            source = RuntimeSource::new(RuntimeSourceNode {
                origin: origin(owner),
                kind: RuntimeSourceKind::Action {
                    head: RuntimeSourceHead::Constructor(ConstructorId(0)),
                    arguments: vec![RuntimeSourceArgument {
                        path: vec![0],
                        payload: RuntimeSourcePayload::Term(source),
                    }],
                    fields: vec![RuntimeSourceField::Value { path: vec![0] }],
                    reduction: None,
                    native_value: None,
                },
            });
        }
        source
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]
        #[test]
        fn generated_owned_source_owner_and_result_equality(depth in 0usize..80, value in any::<i64>(), owner in any::<u8>()) {
            let source = chain(depth, owner, i128::from(value));
            prop_assert_eq!(&source, &source.clone());
            prop_assert_eq!(&source, &chain(depth, owner, i128::from(value)));
            prop_assert_ne!(&source, &chain(depth, owner.wrapping_add(1), i128::from(value)));
            prop_assert_ne!(&source, &chain(depth, owner, i128::from(value) + 1));
        }
    }

    #[test]
    fn owned_source_optional_queries_preserve_exact_selected_paths() {
        for present in [false, true] {
            let mut arguments = vec![RuntimeSourceArgument {
                path: vec![0],
                payload: RuntimeSourcePayload::Optional { present },
            }];
            if present {
                arguments.push(RuntimeSourceArgument {
                    path: vec![0, 0],
                    payload: RuntimeSourcePayload::Binder {
                        names: vec!["x".into()],
                        variables: vec![crate::native_variable::get_or_create_var("x")],
                        depth: 3,
                        raw: None,
                    },
                });
                arguments.push(RuntimeSourceArgument {
                    path: vec![0, 1],
                    payload: RuntimeSourcePayload::Term(chain(0, 7, 42)),
                });
            }
            let source = RuntimeSource::new(RuntimeSourceNode {
                origin: origin(7),
                kind: RuntimeSourceKind::Action {
                    head: RuntimeSourceHead::Constructor(ConstructorId(0)),
                    arguments,
                    fields: vec![RuntimeSourceField::Scope {
                        binder: vec![0, 0],
                        body: vec![0, 1],
                        multiple: false,
                        optional: true,
                    }],
                    reduction: None,
                    native_value: None,
                },
            });
            assert!(matches!(source.argument(&[0]),
                Some(Some(RuntimeSourcePayload::Optional { present: actual })) if *actual == present));
            assert_eq!(source.argument(&[0, 0]).unwrap().is_some(), present);
            assert_eq!(source.argument(&[0, 1]).unwrap().is_some(), present);
            assert!(source.argument(&[1]).is_none());
        }
    }

    #[test]
    fn owned_source_deep_chain_weight_is_linear() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                let leaf = chain(0, 7, 42).retained_heap_weight();
                let step = chain(1, 7, 42).retained_heap_weight() - leaf;
                for depth in [2, 32, 6000] {
                    let source = chain(depth, 7, 42);
                    assert_eq!(source.retained_heap_weight(), leaf + depth * step);
                    assert_eq!(source, chain(depth, 7, 42));
                    let shared = source.clone();
                    drop(source);
                    assert_eq!(shared.retained_heap_weight(), leaf + depth * step);
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }
}

#[cfg(test)]
mod carrier_tests;
