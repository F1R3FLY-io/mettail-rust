pub(crate) mod comparison;
pub use comparison::{RuntimeSourceComparisonError, RuntimeSourceComparisonSite};

use crate::{
    is_canonical_big_rational, is_canonical_signed_big_endian, CategoryId, CollectionKind,
    ConstructorId, EvaluationMode, NativeEvaluation, RuntimeSource, RuntimeSourceHead,
    RuntimeSourceProjection, RuntimeSourceView, RuntimeSourceViewError, RuntimeSourceViewEvent,
    RuntimeSourceViewValue, TierDirective,
};
use serde::{de::Error as _, ser::Error as _, Deserialize, Deserializer, Serialize, Serializer};
use std::fmt;
use std::hash::{Hash, Hasher};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SourceSpan {
    pub start: u32,
    pub end: u32,
}

pub enum DynamicValue {
    Source {
        source: RuntimeSource,
        projection: RuntimeSourceProjection,
    },
    Term(Box<DynamicTerm>),
    /// Actual native free-variable identity. This ephemeral leaf is not a
    /// template hole and has no canonical semantic-image/wire projection yet.
    NativeVariable {
        category: CategoryId,
        variable: moniker::FreeVar<String>,
    },
    /// A structural FLT metavariable admitted directly at a grammar category.
    ///
    /// This value is produced only by template parsing. It is never decoded
    /// from guest text, so rendered hole contents cannot become guest syntax.
    TemplateHole {
        id: u32,
        category: CategoryId,
    },
    Sequence(Vec<DynamicValue>),
    Collection {
        kind: CollectionKind,
        entries: Vec<DynamicValue>,
    },
    Text(String),
    Integer(i128),
    Boolean(bool),
    Bytes(Vec<u8>),
    Unit,
    /// Minimal signed big-endian two's-complement bytes.
    BigInt(Vec<u8>),
    /// Reduced numerator and positive denominator in minimal signed BE.
    BigRat {
        numerator: Vec<u8>,
        denominator: Vec<u8>,
    },
    /// Minimal signed BE unscaled integer and an exact decimal scale.
    FixedPoint {
        unscaled: Vec<u8>,
        scale: u32,
    },
}

#[derive(Debug)]
pub enum DynamicValueEncodingError {
    Source,
    SourceView(RuntimeSourceViewError),
    NativeVariable,
    InvalidNativeLiteral,
    Encode(postcard::Error),
}

impl fmt::Display for DynamicValueEncodingError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Source => formatter.write_str("source value has no portable projection"),
            Self::SourceView(error) => write!(formatter, "invalid source view: {error:?}"),
            Self::NativeVariable => {
                formatter.write_str("native variable has no portable identity projection")
            },
            Self::InvalidNativeLiteral => formatter.write_str("noncanonical exact native literal"),
            Self::Encode(error) => error.fmt(formatter),
        }
    }
}

impl std::error::Error for DynamicValueEncodingError {}

#[derive(Debug)]
pub enum DynamicCollectionError {
    Source,
    SourceView(RuntimeSourceViewError),
    Encode(postcard::Error),
    NativeVariable,
    InvalidNativeLiteral,
    InvalidMapEntry,
    DuplicateMapKey,
    KindMismatch,
}

impl From<DynamicValueEncodingError> for DynamicCollectionError {
    fn from(error: DynamicValueEncodingError) -> Self {
        match error {
            DynamicValueEncodingError::Source => Self::Source,
            DynamicValueEncodingError::SourceView(error) => Self::SourceView(error),
            DynamicValueEncodingError::NativeVariable => Self::NativeVariable,
            DynamicValueEncodingError::InvalidNativeLiteral => Self::InvalidNativeLiteral,
            DynamicValueEncodingError::Encode(error) => Self::Encode(error),
        }
    }
}

impl DynamicValue {
    pub fn view(&self) -> RuntimeSourceView<'_> {
        RuntimeSourceView::dynamic(self)
    }
    /// Retained heap weight used by bounded symbolic-template memoization.
    /// Traversal is iterative, and every owned buffer is charged by capacity
    /// rather than length so spare allocation cannot evade the cache budget.
    pub(crate) fn retained_heap_weight(&self) -> usize {
        let mut heap = crate::runtime_source::RetainedHeap::new();
        heap.add_dynamic(self);
        heap.finish()
    }

    pub fn semantic_key(&self) -> Result<Vec<u8>, DynamicValueEncodingError> {
        postcard::to_allocvec(&SemanticFlatValueV1::from_value(self)?)
            .map_err(DynamicValueEncodingError::Encode)
    }

    pub fn collection(
        kind: CollectionKind,
        entries: Vec<DynamicValue>,
    ) -> Result<Self, DynamicCollectionError> {
        Self::collection_projection::<false>(kind, entries).map(|(value, _)| value)
    }

    pub fn collection_with_order(
        kind: CollectionKind,
        entries: Vec<DynamicValue>,
    ) -> Result<(Self, Vec<usize>), DynamicCollectionError> {
        Self::collection_projection::<true>(kind, entries)
    }

    fn collection_projection<const RETAIN: bool>(
        kind: CollectionKind,
        mut entries: Vec<DynamicValue>,
    ) -> Result<(Self, Vec<usize>), DynamicCollectionError> {
        let mut order = Vec::new();
        match kind {
            CollectionKind::List => {
                for entry in &entries {
                    for event in entry.view() {
                        event.map_err(DynamicCollectionError::SourceView)?;
                    }
                }
                if RETAIN {
                    order.extend(0..entries.len());
                }
            },
            CollectionKind::Bag | CollectionKind::Set => {
                let mut keyed = entries
                    .into_iter()
                    .enumerate()
                    .map(|(index, value)| {
                        value
                            .semantic_key()
                            .map(|key| (key, value, index))
                            .map_err(DynamicCollectionError::from)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                keyed.sort_by(|left, right| left.0.cmp(&right.0));
                if kind == CollectionKind::Set {
                    keyed.dedup_by(|left, right| left.0 == right.0);
                }
                entries = keyed
                    .into_iter()
                    .map(|(_, value, index)| {
                        if RETAIN {
                            order.push(index);
                        }
                        value
                    })
                    .collect();
            },
            CollectionKind::Map | CollectionKind::PathMap => {
                let mut keyed = entries
                    .into_iter()
                    .enumerate()
                    .map(|(index, entry)| {
                        let mut view = entry.view();
                        match view.next() {
                            Some(Ok(RuntimeSourceViewEvent::Value(
                                RuntimeSourceViewValue::Sequence(2),
                            ))) => {},
                            Some(Err(error)) => {
                                return Err(DynamicCollectionError::SourceView(error))
                            },
                            _ => return Err(DynamicCollectionError::InvalidMapEntry),
                        }
                        let key = SemanticFlatValueV1::from_events(&mut view, true)
                            .map_err(DynamicCollectionError::from)?;
                        for event in view {
                            event.map_err(DynamicCollectionError::SourceView)?;
                        }
                        let key =
                            postcard::to_allocvec(&key).map_err(DynamicCollectionError::Encode)?;
                        Ok((key, entry, index))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                keyed.sort_by(|left, right| left.0.cmp(&right.0));
                if keyed.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                    return Err(DynamicCollectionError::DuplicateMapKey);
                }
                entries = keyed
                    .into_iter()
                    .map(|(_, value, index)| {
                        if RETAIN {
                            order.push(index);
                        }
                        value
                    })
                    .collect();
            },
        }
        Ok((Self::Collection { kind, entries }, order))
    }

    pub fn append_collection(
        expected_kind: CollectionKind,
        mut prefix: DynamicValue,
        last: DynamicValue,
    ) -> Result<Self, DynamicCollectionError> {
        match &mut prefix {
            DynamicValue::Collection { kind, entries } if *kind == expected_kind => {
                entries.push(last);
            },
            _ => return Err(DynamicCollectionError::KindMismatch),
        }
        Ok(prefix)
    }

    pub(crate) fn into_collection_parts(
        mut self,
    ) -> Result<(CollectionKind, Vec<DynamicValue>), DynamicCollectionError> {
        match &mut self {
            DynamicValue::Collection { kind, entries } => Ok((*kind, std::mem::take(entries))),
            _ => Err(DynamicCollectionError::KindMismatch),
        }
    }

    pub(crate) fn detach_children(&mut self, pending: &mut Vec<crate::runtime_source::MixedOwned>) {
        use crate::runtime_source::MixedOwned;
        match self {
            Self::Source { source, .. } => source.detach(pending),
            Self::Term(term) => pending.extend(term.fields.drain(..).map(MixedOwned::Dynamic)),
            Self::Sequence(values) => pending.extend(values.drain(..).map(MixedOwned::Dynamic)),
            Self::Collection { entries, .. } => {
                pending.extend(entries.drain(..).map(MixedOwned::Dynamic))
            },
            _ => {},
        }
    }
}

impl Drop for DynamicValue {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        self.detach_children(&mut pending);
        crate::runtime_source::drop_mixed(pending);
    }
}

impl Clone for DynamicValue {
    fn clone(&self) -> Self {
        self.clone_for_native(false)
            .expect("shared clone has no fallible source traversal")
    }
}

impl DynamicValue {
    pub(crate) fn clone_for_native(&self, restore: bool) -> Result<Self, RuntimeSourceViewError> {
        use crate::runtime_source::{ReductionFieldRef, ReductionInputRef, RuntimeSourceKind};
        enum Task<'a> {
            Visit(&'a DynamicValue),
            Source(&'a RuntimeSource, RuntimeSourceProjection),
            RawField(&'a RuntimeSource, usize, RuntimeSourceProjection),
            Term {
                category: CategoryId,
                constructor: ConstructorId,
                span: SourceSpan,
                children: usize,
            },
            Sequence(usize),
            Collection(CollectionKind, usize),
        }

        let mut tasks = vec![Task::Visit(self)];
        let mut values = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit(value) => match value {
                    Self::Source { source, projection } => {
                        if restore && projection.is_reduction() {
                            tasks.push(Task::Source(source, *projection));
                        } else {
                            values.push(Self::Source {
                                source: source.clone(),
                                projection: *projection,
                            });
                        }
                    },
                    Self::Term(term) => {
                        tasks.push(Task::Term {
                            category: term.category,
                            constructor: term.constructor,
                            span: term.span,
                            children: term.fields.len(),
                        });
                        tasks.extend(term.fields.iter().rev().map(Task::Visit));
                    },
                    Self::TemplateHole { id, category } => {
                        values.push(Self::TemplateHole { id: *id, category: *category });
                    },
                    Self::NativeVariable { category, variable } => {
                        values.push(Self::NativeVariable {
                            category: *category,
                            variable: variable.clone(),
                        });
                    },
                    Self::Sequence(children) => {
                        tasks.push(Task::Sequence(children.len()));
                        tasks.extend(children.iter().rev().map(Task::Visit));
                    },
                    Self::Collection { kind, entries } => {
                        tasks.push(Task::Collection(*kind, entries.len()));
                        tasks.extend(entries.iter().rev().map(Task::Visit));
                    },
                    Self::Text(value) => values.push(Self::Text(value.clone())),
                    Self::Integer(value) => values.push(Self::Integer(*value)),
                    Self::Boolean(value) => values.push(Self::Boolean(*value)),
                    Self::Bytes(value) => values.push(Self::Bytes(value.clone())),
                    Self::BigInt(value) => values.push(Self::BigInt(value.clone())),
                    Self::BigRat { numerator, denominator } => values.push(Self::BigRat {
                        numerator: numerator.clone(),
                        denominator: denominator.clone(),
                    }),
                    Self::FixedPoint { unscaled, scale } => values.push(Self::FixedPoint {
                        unscaled: unscaled.clone(),
                        scale: *scale,
                    }),
                    Self::Unit => values.push(Self::Unit),
                },
                Task::Source(source, projection) => {
                    let node = source.node();
                    match &node.kind {
                        RuntimeSourceKind::Leaf { syntax, value } => {
                            tasks.push(Task::Visit(if projection.is_value() {
                                value
                            } else {
                                syntax
                            }));
                        },
                        RuntimeSourceKind::Action {
                            head: RuntimeSourceHead::Constructor(constructor),
                            native_value,
                            ..
                        } => {
                            let width = source.reduction_width()?;
                            if projection.is_value() {
                                if let Some(value) = native_value {
                                    for index in 0..width {
                                        if let ReductionFieldRef::Input(path) =
                                            source.reduction_field(index)?
                                        {
                                            source.reduction_input(path)?;
                                        }
                                    }
                                    tasks.push(Task::Visit(value));
                                    continue;
                                }
                            }
                            tasks.push(Task::Term {
                                category: node.origin.category,
                                constructor: *constructor,
                                span: node.origin.span,
                                children: width,
                            });
                            tasks.extend(
                                (0..width)
                                    .rev()
                                    .map(|index| Task::RawField(source, index, projection)),
                            );
                        },
                        RuntimeSourceKind::Action { .. }
                        | RuntimeSourceKind::GuestBody { .. }
                        | RuntimeSourceKind::Predicate(_) => {
                            values.push(Self::Source { source: source.clone(), projection });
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
                            tasks.push(Task::Collection(*kind, order.len()));
                            tasks.extend(
                                order
                                    .iter()
                                    .rev()
                                    .map(|&index| Task::Source(&items[index], projection)),
                            );
                        },
                    }
                },
                Task::RawField(source, index, projection) => {
                    match source.reduction_field(index)? {
                        ReductionFieldRef::Input(path) => {
                            let (wrappers, input) = source.reduction_input(path)?;
                            tasks.extend((0..wrappers).map(|_| Task::Sequence(1)));
                            match input {
                                ReductionInputRef::Source(child) => {
                                    tasks.push(Task::Source(child, projection))
                                },
                                ReductionInputRef::Dynamic(value) => tasks.push(Task::Visit(value)),
                                ReductionInputRef::Text(text) => {
                                    values.push(Self::Text(text.to_owned()))
                                },
                                ReductionInputRef::Absent => {
                                    values.push(Self::Sequence(Vec::new()))
                                },
                            }
                        },
                        ReductionFieldRef::Text(text) => values.push(Self::Text(text.to_owned())),
                        ReductionFieldRef::EmptySequence => values.push(Self::Sequence(Vec::new())),
                        ReductionFieldRef::Unit => values.push(Self::Unit),
                    }
                },
                Task::Term { category, constructor, span, children } => {
                    let first = values
                        .len()
                        .checked_sub(children)
                        .expect("dynamic-value clone lost a term child");
                    let fields = values.split_off(first);
                    values.push(Self::Term(Box::new(DynamicTerm {
                        category,
                        constructor,
                        fields,
                        span,
                    })));
                },
                Task::Sequence(children) => {
                    let first = values
                        .len()
                        .checked_sub(children)
                        .expect("dynamic-value clone lost a sequence child");
                    let children = values.split_off(first);
                    values.push(Self::Sequence(children));
                },
                Task::Collection(kind, children) => {
                    let first = values
                        .len()
                        .checked_sub(children)
                        .expect("dynamic-value clone lost a collection child");
                    let entries = values.split_off(first);
                    values.push(Self::Collection { kind, entries });
                },
            }
        }
        debug_assert_eq!(values.len(), 1);
        Ok(values
            .pop()
            .expect("a dynamic value always clones to one root"))
    }
}

#[derive(PartialEq, Eq, Hash)]
enum ExactViewEvent<'a> {
    GuestBody(
        &'a crate::GuestBodyData,
        crate::RuntimeSourceSelector<'a>,
        crate::FltTemplateBounds,
    ),
    Predicate(&'a crate::BehavioralPred),
    Term(CategoryId, RuntimeSourceHead, SourceSpan, usize),
    Sequence(usize),
    Collection(CollectionKind, usize),
    Scope(&'a [moniker::FreeVar<String>], bool),
    Optional(bool),
    FreeVariable(CategoryId, &'a moniker::FreeVar<String>),
    BoundVariable(CategoryId, moniker::BoundVar<String>),
    TemplateHole(u32, CategoryId),
    Text(&'a str),
    Integer(i128),
    Boolean(bool),
    Bytes(&'a [u8]),
    Unit,
    BigInt(&'a [u8]),
    BigRat(&'a [u8], &'a [u8]),
    FixedPoint(&'a [u8], u32),
    End,
    Error(RuntimeSourceViewError),
}

fn exact_event(
    event: Result<RuntimeSourceViewEvent<'_>, RuntimeSourceViewError>,
) -> ExactViewEvent<'_> {
    use RuntimeSourceViewValue as V;
    match event {
        Err(error) => ExactViewEvent::Error(error),
        Ok(RuntimeSourceViewEvent::End) => ExactViewEvent::End,
        Ok(RuntimeSourceViewEvent::Value(value)) => match value {
            V::GuestBody { capture, selector, bounds } => {
                ExactViewEvent::GuestBody(capture, selector, bounds)
            },
            V::Predicate(predicate) => ExactViewEvent::Predicate(predicate),
            V::Term { category, head, span, fields, .. } => {
                ExactViewEvent::Term(category, head, span, fields)
            },
            V::Sequence(length) => ExactViewEvent::Sequence(length),
            V::Collection { kind, length } => ExactViewEvent::Collection(kind, length),
            V::Scope { variables, multiple } => ExactViewEvent::Scope(variables, multiple),
            V::Optional(present) => ExactViewEvent::Optional(present),
            V::FreeVariable { category, variable } => {
                ExactViewEvent::FreeVariable(category, variable)
            },
            V::BoundVariable { category, variable } => {
                ExactViewEvent::BoundVariable(category, variable)
            },
            V::Text(text) => ExactViewEvent::Text(text),
            V::Unit => ExactViewEvent::Unit,
            V::Scalar(value) => match value {
                DynamicValue::TemplateHole { id, category } => {
                    ExactViewEvent::TemplateHole(*id, *category)
                },
                DynamicValue::Integer(value) => ExactViewEvent::Integer(*value),
                DynamicValue::Boolean(value) => ExactViewEvent::Boolean(*value),
                DynamicValue::Bytes(value) => ExactViewEvent::Bytes(value),
                DynamicValue::BigInt(value) => ExactViewEvent::BigInt(value),
                DynamicValue::BigRat { numerator, denominator } => {
                    ExactViewEvent::BigRat(numerator, denominator)
                },
                DynamicValue::FixedPoint { unscaled, scale } => {
                    ExactViewEvent::FixedPoint(unscaled, *scale)
                },
                _ => unreachable!("the closed view emits only scalar dynamic leaves"),
            },
        },
    }
}

impl PartialEq for DynamicValue {
    fn eq(&self, other: &Self) -> bool {
        self.view()
            .map(exact_event)
            .eq(other.view().map(exact_event))
    }
}

impl Eq for DynamicValue {}

impl Hash for DynamicValue {
    fn hash<H: Hasher>(&self, state: &mut H) {
        for event in self.view() {
            exact_event(event).hash(state);
        }
    }
}

impl fmt::Debug for DynamicValue {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        enum Task<'a> {
            Value(&'a DynamicValue),
            Text(&'static str),
        }

        let mut tasks = vec![Task::Value(self)];
        while let Some(task) = tasks.pop() {
            match task {
                Task::Text(text) => formatter.write_str(text)?,
                Task::Value(value) => match value {
                    Self::Source { source, projection } => {
                        write!(formatter, "Source({source:?}, {projection:?})")?
                    },
                    Self::Term(term) => {
                        write!(
                            formatter,
                            "Term({:?}, {:?}, {:?}, [",
                            term.category, term.constructor, term.span
                        )?;
                        tasks.push(Task::Text("])"));
                        for (index, child) in term.fields.iter().enumerate().rev() {
                            tasks.push(Task::Value(child));
                            if index != 0 {
                                tasks.push(Task::Text(", "));
                            }
                        }
                    },
                    Self::TemplateHole { id, category } => {
                        write!(formatter, "TemplateHole({id}, {category:?})")?;
                    },
                    Self::NativeVariable { category, variable } => {
                        write!(formatter, "NativeVariable({category:?}, {variable:?})")?;
                    },
                    Self::Sequence(values) => {
                        formatter.write_str("Sequence([")?;
                        tasks.push(Task::Text("])"));
                        for (index, child) in values.iter().enumerate().rev() {
                            tasks.push(Task::Value(child));
                            if index != 0 {
                                tasks.push(Task::Text(", "));
                            }
                        }
                    },
                    Self::Collection { kind, entries } => {
                        write!(formatter, "Collection({kind:?}, [")?;
                        tasks.push(Task::Text("])"));
                        for (index, child) in entries.iter().enumerate().rev() {
                            tasks.push(Task::Value(child));
                            if index != 0 {
                                tasks.push(Task::Text(", "));
                            }
                        }
                    },
                    Self::Text(value) => write!(formatter, "Text({value:?})")?,
                    Self::Integer(value) => write!(formatter, "Integer({value:?})")?,
                    Self::Boolean(value) => write!(formatter, "Boolean({value:?})")?,
                    Self::Bytes(value) => write!(formatter, "Bytes({value:?})")?,
                    Self::BigInt(value) => write!(formatter, "BigInt({value:?})")?,
                    Self::BigRat { numerator, denominator } => {
                        write!(formatter, "BigRat({numerator:?}, {denominator:?})")?
                    },
                    Self::FixedPoint { unscaled, scale } => {
                        write!(formatter, "FixedPoint({unscaled:?}, {scale})")?
                    },
                    Self::Unit => formatter.write_str("Unit")?,
                },
            }
        }
        Ok(())
    }
}

const FLAT_DYNAMIC_VALUE_VERSION: u8 = 1;

#[derive(Serialize, Deserialize)]
struct FlatDynamicValueV1 {
    version: u8,
    nodes: Vec<FlatDynamicNodeV1>,
}

#[derive(Serialize, Deserialize)]
enum FlatDynamicNodeV1 {
    Term {
        category: CategoryId,
        constructor: ConstructorId,
        span: SourceSpan,
        children: u32,
    },
    TemplateHole {
        id: u32,
        category: CategoryId,
    },
    Sequence(u32),
    Collection {
        kind: CollectionKind,
        children: u32,
    },
    Text(String),
    Integer(i128),
    Boolean(bool),
    Bytes(Vec<u8>),
    Unit,
    BigInt(Vec<u8>),
    BigRat {
        numerator: Vec<u8>,
        denominator: Vec<u8>,
    },
    FixedPoint {
        unscaled: Vec<u8>,
        scale: u32,
    },
}

impl FlatDynamicValueV1 {
    fn from_value(value: &DynamicValue) -> Result<Self, DynamicValueEncodingError> {
        let mut nodes = Vec::new();
        let mut pending = vec![value];
        while let Some(value) = pending.pop() {
            nodes.push(match value {
                DynamicValue::Source { .. } => return Err(DynamicValueEncodingError::Source),
                DynamicValue::Term(term) => {
                    pending.extend(term.fields.iter().rev());
                    FlatDynamicNodeV1::Term {
                        category: term.category,
                        constructor: term.constructor,
                        span: term.span,
                        children: u32::try_from(term.fields.len()).unwrap_or(u32::MAX),
                    }
                },
                DynamicValue::TemplateHole { id, category } => {
                    FlatDynamicNodeV1::TemplateHole { id: *id, category: *category }
                },
                DynamicValue::Sequence(values) => {
                    pending.extend(values.iter().rev());
                    FlatDynamicNodeV1::Sequence(u32::try_from(values.len()).unwrap_or(u32::MAX))
                },
                DynamicValue::Collection { kind, entries } => {
                    pending.extend(entries.iter().rev());
                    FlatDynamicNodeV1::Collection {
                        kind: *kind,
                        children: u32::try_from(entries.len()).unwrap_or(u32::MAX),
                    }
                },
                DynamicValue::Text(value) => FlatDynamicNodeV1::Text(value.clone()),
                DynamicValue::Integer(value) => FlatDynamicNodeV1::Integer(*value),
                DynamicValue::Boolean(value) => FlatDynamicNodeV1::Boolean(*value),
                DynamicValue::Bytes(value) => FlatDynamicNodeV1::Bytes(value.clone()),
                DynamicValue::Unit => FlatDynamicNodeV1::Unit,
                DynamicValue::BigInt(value) => {
                    if !is_canonical_signed_big_endian(value) {
                        return Err(DynamicValueEncodingError::InvalidNativeLiteral);
                    }
                    FlatDynamicNodeV1::BigInt(value.clone())
                },
                DynamicValue::BigRat { numerator, denominator } => {
                    if !is_canonical_big_rational(numerator, denominator) {
                        return Err(DynamicValueEncodingError::InvalidNativeLiteral);
                    }
                    FlatDynamicNodeV1::BigRat {
                        numerator: numerator.clone(),
                        denominator: denominator.clone(),
                    }
                },
                DynamicValue::FixedPoint { unscaled, scale } => {
                    if !is_canonical_signed_big_endian(unscaled) {
                        return Err(DynamicValueEncodingError::InvalidNativeLiteral);
                    }
                    FlatDynamicNodeV1::FixedPoint {
                        unscaled: unscaled.clone(),
                        scale: *scale,
                    }
                },
                DynamicValue::NativeVariable { .. } => {
                    return Err(DynamicValueEncodingError::NativeVariable)
                },
            });
        }
        Ok(Self {
            version: FLAT_DYNAMIC_VALUE_VERSION,
            nodes,
        })
    }

    fn into_value(self) -> Result<DynamicValue, &'static str> {
        if self.version != FLAT_DYNAMIC_VALUE_VERSION {
            return Err("unsupported dynamic-value encoding version");
        }
        let mut values = Vec::new();
        for node in self.nodes.into_iter().rev() {
            let value = match node {
                FlatDynamicNodeV1::Term { category, constructor, span, children } => {
                    let mut fields = take_reverse_children(&mut values, children)?;
                    fields.reverse();
                    DynamicValue::Term(Box::new(DynamicTerm {
                        category,
                        constructor,
                        fields,
                        span,
                    }))
                },
                FlatDynamicNodeV1::TemplateHole { id, category } => {
                    DynamicValue::TemplateHole { id, category }
                },
                FlatDynamicNodeV1::Sequence(children) => {
                    let mut children = take_reverse_children(&mut values, children)?;
                    children.reverse();
                    DynamicValue::Sequence(children)
                },
                FlatDynamicNodeV1::Collection { kind, children } => {
                    let mut entries = take_reverse_children(&mut values, children)?;
                    entries.reverse();
                    DynamicValue::Collection { kind, entries }
                },
                FlatDynamicNodeV1::Text(value) => DynamicValue::Text(value),
                FlatDynamicNodeV1::Integer(value) => DynamicValue::Integer(value),
                FlatDynamicNodeV1::Boolean(value) => DynamicValue::Boolean(value),
                FlatDynamicNodeV1::Bytes(value) => DynamicValue::Bytes(value),
                FlatDynamicNodeV1::Unit => DynamicValue::Unit,
                FlatDynamicNodeV1::BigInt(value) => {
                    if !is_canonical_signed_big_endian(&value) {
                        return Err("noncanonical exact native literal");
                    }
                    DynamicValue::BigInt(value)
                },
                FlatDynamicNodeV1::BigRat { numerator, denominator } => {
                    if !is_canonical_big_rational(&numerator, &denominator) {
                        return Err("noncanonical exact native literal");
                    }
                    DynamicValue::BigRat { numerator, denominator }
                },
                FlatDynamicNodeV1::FixedPoint { unscaled, scale } => {
                    if !is_canonical_signed_big_endian(&unscaled) {
                        return Err("noncanonical exact native literal");
                    }
                    DynamicValue::FixedPoint { unscaled, scale }
                },
            };
            values.push(value);
        }
        if values.len() != 1 {
            return Err("dynamic-value encoding must contain exactly one tree");
        }
        Ok(values.pop().expect("one validated dynamic-value root"))
    }
}

fn take_reverse_children(
    values: &mut Vec<DynamicValue>,
    children: u32,
) -> Result<Vec<DynamicValue>, &'static str> {
    let children = usize::try_from(children).map_err(|_| "dynamic-value child count overflow")?;
    let first = values
        .len()
        .checked_sub(children)
        .ok_or("dynamic-value encoding has a missing child")?;
    Ok(values.split_off(first))
}

impl Serialize for DynamicValue {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        FlatDynamicValueV1::from_value(self)
            .map_err(S::Error::custom)?
            .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for DynamicValue {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        FlatDynamicValueV1::deserialize(deserializer)?
            .into_value()
            .map_err(D::Error::custom)
    }
}

#[derive(Serialize)]
struct SemanticFlatValueV1 {
    version: u8,
    nodes: Vec<SemanticFlatNodeV1>,
}

#[derive(Serialize)]
enum SemanticFlatNodeV1 {
    Term {
        category: CategoryId,
        constructor: ConstructorId,
        children: u32,
    },
    TemplateHole {
        id: u32,
        category: CategoryId,
    },
    Sequence(u32),
    Collection {
        kind: CollectionKind,
        children: u32,
    },
    Text(String),
    Integer(i128),
    Boolean(bool),
    Bytes(Vec<u8>),
    Unit,
    BigInt(Vec<u8>),
    BigRat {
        numerator: Vec<u8>,
        denominator: Vec<u8>,
    },
    FixedPoint {
        unscaled: Vec<u8>,
        scale: u32,
    },
    Synthetic {
        category: CategoryId,
        role: u8,
        domain: CategoryId,
        children: u32,
    },
    Scope {
        arity: usize,
        multiple: bool,
    },
    Optional(bool),
    FreeVariable {
        category: CategoryId,
        name: Option<String>,
    },
    BoundVariable {
        category: CategoryId,
        scope: u32,
        binder: u32,
    },
    GuestBody(Vec<u8>),
    Predicate(Vec<u8>),
    CollectionLiteral {
        category: CategoryId,
        kind: CollectionKind,
        children: u32,
    },
}

impl SemanticFlatValueV1 {
    fn from_value(value: &DynamicValue) -> Result<Self, DynamicValueEncodingError> {
        Self::from_events(&mut value.view(), false)
    }

    fn from_events<'a>(
        events: &mut impl Iterator<Item = Result<RuntimeSourceViewEvent<'a>, RuntimeSourceViewError>>,
        one: bool,
    ) -> Result<Self, DynamicValueEncodingError> {
        let mut nodes = Vec::new();
        let mut depth = 0usize;
        for event in events {
            let event = event.map_err(DynamicValueEncodingError::SourceView)?;
            match event {
                RuntimeSourceViewEvent::End => {
                    depth -= 1;
                    if one && depth == 0 {
                        break;
                    }
                },
                RuntimeSourceViewEvent::Value(value) => {
                    depth += 1;
                    nodes.push(Self::node(value)?);
                },
            }
        }
        Ok(Self {
            version: FLAT_DYNAMIC_VALUE_VERSION,
            nodes,
        })
    }

    fn node(
        value: RuntimeSourceViewValue<'_>,
    ) -> Result<SemanticFlatNodeV1, DynamicValueEncodingError> {
        use RuntimeSourceViewValue as V;
        Ok(match value {
            V::GuestBody { capture, selector, bounds } => {
                let mut key = mettail_semantic_key::FramedSemanticKeyHasher::default();
                crate::hash_flt_structural(
                    capture,
                    &selector.as_var(),
                    bounds,
                    capture.position,
                    &mut key,
                );
                SemanticFlatNodeV1::GuestBody(key.into_key())
            },
            V::Predicate(predicate) => {
                let mut key = mettail_semantic_key::FramedSemanticKeyHasher::default();
                predicate.hash(&mut key);
                SemanticFlatNodeV1::Predicate(key.into_key())
            },
            V::Term {
                category,
                head: RuntimeSourceHead::Constructor(constructor),
                fields,
                ..
            } => SemanticFlatNodeV1::Term {
                category,
                constructor,
                children: u32::try_from(fields).unwrap_or(u32::MAX),
            },
            V::Term {
                category,
                head: RuntimeSourceHead::Collection { kind },
                fields,
                ..
            } => SemanticFlatNodeV1::CollectionLiteral {
                category,
                kind,
                children: u32::try_from(fields).unwrap_or(u32::MAX),
            },
            V::Term { category, head, fields, .. } => {
                let (role, domain) = match head {
                    RuntimeSourceHead::Apply { domain } => (0, domain),
                    RuntimeSourceHead::MApply { domain } => (1, domain),
                    RuntimeSourceHead::Lam { domain } => (2, domain),
                    RuntimeSourceHead::MLam { domain } => (3, domain),
                    RuntimeSourceHead::Constructor(_) | RuntimeSourceHead::Collection { .. } => {
                        unreachable!()
                    },
                };
                SemanticFlatNodeV1::Synthetic {
                    category,
                    role,
                    domain,
                    children: u32::try_from(fields).unwrap_or(u32::MAX),
                }
            },
            V::Sequence(length) => {
                SemanticFlatNodeV1::Sequence(u32::try_from(length).unwrap_or(u32::MAX))
            },
            V::Collection { kind, length } => SemanticFlatNodeV1::Collection {
                kind,
                children: u32::try_from(length).unwrap_or(u32::MAX),
            },
            V::Scope { variables, multiple } => {
                SemanticFlatNodeV1::Scope { arity: variables.len(), multiple }
            },
            V::Optional(present) => SemanticFlatNodeV1::Optional(present),
            V::FreeVariable { category, variable } => SemanticFlatNodeV1::FreeVariable {
                category,
                name: variable.pretty_name.clone(),
            },
            V::BoundVariable { category, variable } => SemanticFlatNodeV1::BoundVariable {
                category,
                scope: variable.scope.0,
                binder: variable.binder.0,
            },
            V::Text(value) => SemanticFlatNodeV1::Text(value.to_owned()),
            V::Unit => SemanticFlatNodeV1::Unit,
            V::Scalar(value) => match value {
                DynamicValue::TemplateHole { id, category } => {
                    SemanticFlatNodeV1::TemplateHole { id: *id, category: *category }
                },
                DynamicValue::Integer(value) => SemanticFlatNodeV1::Integer(*value),
                DynamicValue::Boolean(value) => SemanticFlatNodeV1::Boolean(*value),
                DynamicValue::Bytes(value) => SemanticFlatNodeV1::Bytes(value.clone()),
                DynamicValue::BigInt(value) => {
                    if !is_canonical_signed_big_endian(value) {
                        return Err(DynamicValueEncodingError::InvalidNativeLiteral);
                    }
                    SemanticFlatNodeV1::BigInt(value.clone())
                },
                DynamicValue::BigRat { numerator, denominator } => {
                    if !is_canonical_big_rational(numerator, denominator) {
                        return Err(DynamicValueEncodingError::InvalidNativeLiteral);
                    }
                    SemanticFlatNodeV1::BigRat {
                        numerator: numerator.clone(),
                        denominator: denominator.clone(),
                    }
                },
                DynamicValue::FixedPoint { unscaled, scale } => {
                    if !is_canonical_signed_big_endian(unscaled) {
                        return Err(DynamicValueEncodingError::InvalidNativeLiteral);
                    }
                    SemanticFlatNodeV1::FixedPoint {
                        unscaled: unscaled.clone(),
                        scale: *scale,
                    }
                },
                _ => unreachable!("the closed view emits only scalar dynamic leaves"),
            },
        })
    }
}

/// Language-independent result of a runtime reduction.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct DynamicTerm {
    pub category: CategoryId,
    pub constructor: ConstructorId,
    pub fields: Vec<DynamicValue>,
    pub span: SourceSpan,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum FieldSource {
    Input(u16),
    Text(u16),
    EmptySequence,
    Unit,
}

/// Declarative semantic action. Runtime grammar values cannot carry Rust code.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReductionPlan {
    pub output_category: CategoryId,
    pub constructor: ConstructorId,
    pub input_arity: u16,
    pub fields: Vec<FieldSource>,
    pub evaluation: Option<NativeEvaluation>,
    pub evaluation_mode: Option<EvaluationMode>,
    pub tier: Option<TierDirective>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReductionError {
    Arity { expected: usize, actual: usize },
    MissingInput(u16),
    MissingText(u16),
}

impl ReductionPlan {
    pub fn apply(
        &self,
        inputs: &[DynamicValue],
        captures: &[String],
        span: SourceSpan,
    ) -> Result<DynamicTerm, ReductionError> {
        if inputs.len() != usize::from(self.input_arity) {
            return Err(ReductionError::Arity {
                expected: usize::from(self.input_arity),
                actual: inputs.len(),
            });
        }
        let mut fields = Vec::with_capacity(self.fields.len());
        for source in &self.fields {
            fields.push(match *source {
                FieldSource::Input(index) => inputs
                    .get(usize::from(index))
                    .cloned()
                    .ok_or(ReductionError::MissingInput(index))?,
                FieldSource::Text(index) => DynamicValue::Text(
                    captures
                        .get(usize::from(index))
                        .cloned()
                        .ok_or(ReductionError::MissingText(index))?,
                ),
                FieldSource::EmptySequence => DynamicValue::Sequence(Vec::new()),
                FieldSource::Unit => DynamicValue::Unit,
            });
        }
        Ok(DynamicTerm {
            category: self.output_category,
            constructor: self.constructor,
            fields,
            span,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::hash_map::DefaultHasher;

    #[test]
    fn native_variable_retains_identity_and_refuses_portable_publication() {
        let variable = moniker::FreeVar::fresh_named("x".to_string());
        let value = DynamicValue::NativeVariable {
            category: CategoryId(0),
            variable: variable.clone(),
        };
        assert_eq!(value, value.clone());
        let different = DynamicValue::NativeVariable {
            category: CategoryId(0),
            variable: moniker::FreeVar::fresh_named("x".to_string()),
        };
        assert_ne!(value, different, "pretty names cannot replace native identity");
        assert_ne!(value, DynamicValue::NativeVariable { category: CategoryId(1), variable });
        let mut first = DefaultHasher::new();
        let mut second = DefaultHasher::new();
        value.hash(&mut first);
        value.clone().hash(&mut second);
        assert_eq!(first.finish(), second.finish());
        let nested = DynamicValue::Sequence(vec![value.clone()]);
        assert!(nested.semantic_key().is_ok());
        assert!(postcard::to_allocvec(&nested).is_err());
        assert!(matches!(
            FlatDynamicValueV1::from_value(&nested),
            Err(DynamicValueEncodingError::NativeVariable)
        ));
        let list = DynamicValue::collection(CollectionKind::List, vec![value.clone()]).unwrap();
        assert_eq!(list, list.clone());
        for kind in [CollectionKind::Bag, CollectionKind::Set] {
            assert!(DynamicValue::collection(kind, vec![value.clone()]).is_ok());
        }
        for kind in [CollectionKind::Map, CollectionKind::PathMap] {
            assert!(DynamicValue::collection(
                kind,
                vec![DynamicValue::Sequence(vec![value.clone(), DynamicValue::Unit])]
            )
            .is_ok());
        }
    }

    #[test]
    fn adding_native_leaf_preserves_all_existing_wire_tags() {
        let span = SourceSpan { start: 2, end: 5 };
        let values = DynamicValue::Sequence(vec![
            DynamicValue::Term(Box::new(DynamicTerm {
                category: CategoryId(2),
                constructor: ConstructorId(3),
                fields: vec![DynamicValue::Unit],
                span,
            })),
            DynamicValue::TemplateHole { id: 4, category: CategoryId(2) },
            DynamicValue::Sequence(vec![]),
            DynamicValue::Collection {
                kind: CollectionKind::List,
                entries: vec![],
            },
            DynamicValue::Text("x".into()),
            DynamicValue::Integer(-9),
            DynamicValue::Boolean(true),
            DynamicValue::Bytes(vec![1, 2]),
            DynamicValue::Unit,
        ]);
        let original_wire = FlatDynamicValueV1 {
            version: 1,
            nodes: vec![
                FlatDynamicNodeV1::Sequence(9),
                FlatDynamicNodeV1::Term {
                    category: CategoryId(2),
                    constructor: ConstructorId(3),
                    span,
                    children: 1,
                },
                FlatDynamicNodeV1::Unit,
                FlatDynamicNodeV1::TemplateHole { id: 4, category: CategoryId(2) },
                FlatDynamicNodeV1::Sequence(0),
                FlatDynamicNodeV1::Collection { kind: CollectionKind::List, children: 0 },
                FlatDynamicNodeV1::Text("x".into()),
                FlatDynamicNodeV1::Integer(-9),
                FlatDynamicNodeV1::Boolean(true),
                FlatDynamicNodeV1::Bytes(vec![1, 2]),
                FlatDynamicNodeV1::Unit,
            ],
        };
        let bytes = postcard::to_allocvec(&values).unwrap();
        assert_eq!(bytes, postcard::to_allocvec(&original_wire).unwrap());
        assert_eq!(postcard::from_bytes::<DynamicValue>(&bytes).unwrap(), values);
        assert_eq!(postcard::to_allocvec(&DynamicValue::Unit).unwrap(), vec![1, 1, 8]);
    }

    fn term(value: i128, span: SourceSpan) -> DynamicValue {
        DynamicValue::Term(Box::new(DynamicTerm {
            category: CategoryId(0),
            constructor: ConstructorId(0),
            fields: vec![DynamicValue::Integer(value)],
            span,
        }))
    }

    #[test]
    fn semantic_keys_erase_source_spans_recursively() {
        let left = DynamicValue::Sequence(vec![term(7, SourceSpan { start: 0, end: 1 })]);
        let right = DynamicValue::Sequence(vec![term(7, SourceSpan { start: 40, end: 90 })]);
        assert_ne!(left, right);
        assert_eq!(left.semantic_key().unwrap(), right.semantic_key().unwrap());
    }

    #[test]
    fn map_keys_are_unique_by_semantics_not_provenance() {
        let entries = vec![
            DynamicValue::Sequence(vec![
                term(1, SourceSpan { start: 0, end: 1 }),
                term(2, SourceSpan { start: 2, end: 3 }),
            ]),
            DynamicValue::Sequence(vec![
                term(1, SourceSpan { start: 4, end: 5 }),
                term(3, SourceSpan { start: 6, end: 7 }),
            ]),
        ];
        assert!(matches!(
            DynamicValue::collection(CollectionKind::Map, entries),
            Err(DynamicCollectionError::DuplicateMapKey)
        ));
    }

    #[test]
    fn set_deduplicates_semantically_equal_values_with_distinct_spans() {
        let set = DynamicValue::collection(
            CollectionKind::Set,
            vec![
                term(1, SourceSpan { start: 0, end: 1 }),
                term(1, SourceSpan { start: 2, end: 3 }),
            ],
        )
        .unwrap();
        let DynamicValue::Collection { ref entries, .. } = set else {
            panic!("collection")
        };
        assert_eq!(entries.len(), 1);
    }

    #[test]
    fn every_owned_value_operation_is_stack_safe_at_extreme_depth() {
        std::thread::Builder::new()
            .name("dynamic-value-small-stack".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut value = DynamicValue::Unit;
                for depth in 0..20_000u32 {
                    value = DynamicValue::Term(Box::new(DynamicTerm {
                        category: CategoryId(0),
                        constructor: ConstructorId(0),
                        fields: vec![value],
                        span: SourceSpan { start: depth, end: depth + 1 },
                    }));
                }

                let clone = value.clone();
                assert_eq!(value, clone);

                let mut value_hash = DefaultHasher::new();
                value.hash(&mut value_hash);
                let mut clone_hash = DefaultHasher::new();
                clone.hash(&mut clone_hash);
                assert_eq!(value_hash.finish(), clone_hash.finish());

                let semantic_key = value.semantic_key().expect("flat semantic encoding");
                assert!(!semantic_key.is_empty());

                let encoded = postcard::to_allocvec(&value).expect("flat value encoding");
                let decoded: DynamicValue =
                    postcard::from_bytes(&encoded).expect("flat value decoding");
                assert_eq!(value, decoded);

                let rendered = format!("{value:?}");
                assert!(rendered.starts_with("Term("));
                assert!(rendered.ends_with("])"));

                drop(decoded);
                drop(clone);
                drop(value);
            })
            .expect("spawn small-stack thread")
            .join()
            .expect("all deep value operations must stay within 256 KiB");
    }

    #[test]
    fn flat_decoder_rejects_a_forest_or_missing_children() {
        let forest = FlatDynamicValueV1 {
            version: FLAT_DYNAMIC_VALUE_VERSION,
            nodes: vec![FlatDynamicNodeV1::Unit, FlatDynamicNodeV1::Unit],
        };
        let bytes = postcard::to_allocvec(&forest).expect("encode malformed forest");
        assert!(postcard::from_bytes::<DynamicValue>(&bytes).is_err());

        let missing_child = FlatDynamicValueV1 {
            version: FLAT_DYNAMIC_VALUE_VERSION,
            nodes: vec![FlatDynamicNodeV1::Sequence(1)],
        };
        let bytes = postcard::to_allocvec(&missing_child).expect("encode missing child");
        assert!(postcard::from_bytes::<DynamicValue>(&bytes).is_err());
    }
}
