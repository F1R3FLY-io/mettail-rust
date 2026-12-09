//! Stack-safe reflection of run-time GrammarCore syntax witnesses.
//!
//! Dynamic and compile-time grammars meet at the same `GroundTerm`/Rho image
//! boundary. GrammarCore constructor identifiers are resolved through the
//! installed core, while native leaves use reserved, injective labels. Template
//! holes remain structural `^free(name)` leaves for the existing FLT pattern and
//! construction reflectors; no hole content is ever reparsed as guest text.

use crate::rho_net_lower::{GroundTerm, BYTES_REFLECT_LABEL, FREE_VAR_REFLECT_LABEL};
use crate::ReflectedCodecBudget;
use mettail_ast::types::CollectionType;
use mettail_grammar_core::{
    is_canonical_big_rational, is_canonical_signed_big_endian, CollectionKind, DynamicValue,
    GrammarCoreV1, RuntimeSource, RuntimeSourceHead, RuntimeSourceProjection,
    RuntimeSourceViewAdmissionError, RuntimeSourceViewEvent, RuntimeSourceViewSite,
    RuntimeSourceViewValue,
};
use std::collections::BTreeMap;
use std::fmt::Write as _;

pub(crate) const TEXT_LABEL: &str = "^dynamic-text:";
pub(crate) const INTEGER_LABEL: &str = "^dynamic-integer:";
pub(crate) const BOOLEAN_LABEL: &str = "^dynamic-boolean:";
pub(crate) const BIGINT_LABEL: &str = "^dynamic-bigint:";
pub(crate) const BIGRAT_LABEL: &str = "^dynamic-bigrat:";
pub(crate) const FIXED_POINT_LABEL: &str = "^dynamic-fixed-point:";
pub(crate) const UNIT_LABEL: &str = "^dynamic-unit";
pub(crate) const SEQUENCE_LABEL: &str = "^dynamic-sequence";
pub(crate) const LIST_LABEL: &str = "^dynamic-list";
pub(crate) const BAG_LABEL: &str = "^dynamic-bag";
pub(crate) const SET_LABEL: &str = "^dynamic-set";
pub(crate) const MAP_LABEL: &str = "^dynamic-map";
pub(crate) const PATHMAP_LABEL: &str = "^dynamic-pathmap";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DynamicReflectionError {
    SourceValuePublication,
    NativeVariablePublication,
    InvalidNativeLiteral,
    UnknownConstructor(u32),
    ConflictingConstructorLabel {
        constructor: u32,
        first: String,
        second: String,
    },
    UnknownHole(u32),
    InvalidHoleId(u32),
    HoleCategoryConflict(u32),
    MissingHole(u32),
    InvalidMapEntry,
    WorkLimit,
    PayloadByteLimit,
    Cancelled,
    AllocationFailed,
    InvalidFingerprint,
}

impl std::fmt::Display for DynamicReflectionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::SourceValuePublication => {
                formatter.write_str("source value has no portable projection")
            },
            Self::NativeVariablePublication => {
                formatter.write_str("native variable has no portable identity projection")
            },
            Self::InvalidNativeLiteral => formatter.write_str("noncanonical exact native literal"),
            Self::UnknownConstructor(id) => {
                write!(formatter, "recognition witness names unknown constructor {id}")
            },
            Self::ConflictingConstructorLabel { constructor, first, second } => write!(
                formatter,
                "constructor {constructor} has conflicting labels `{first}` and `{second}`",
            ),
            Self::UnknownHole(id) => {
                write!(formatter, "recognition witness names unknown hole {id}")
            },
            Self::InvalidHoleId(id) => {
                write!(formatter, "recognition witness has out-of-range hole id {id}")
            },
            Self::HoleCategoryConflict(id) => {
                write!(formatter, "recognition witness infers conflicting categories for hole {id}")
            },
            Self::MissingHole(id) => {
                write!(formatter, "recognition witness does not contain declared hole {id}")
            },
            Self::InvalidMapEntry => {
                formatter.write_str("dynamic map entry is not a two-element key/value sequence")
            },
            Self::WorkLimit => formatter.write_str("reflected codec work limit exhausted"),
            Self::PayloadByteLimit => {
                formatter.write_str("reflected codec payload-byte limit exhausted")
            },
            Self::Cancelled => formatter.write_str("reflected codec operation cancelled"),
            Self::AllocationFailed => formatter.write_str("reflected codec allocation failed"),
            Self::InvalidFingerprint => {
                formatter.write_str("reflected fingerprint must be nonempty and dot-free")
            },
        }
    }
}

impl std::error::Error for DynamicReflectionError {}

/// Borrow the native values supported by the existing dynamic reflection ABI.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DynamicNativeRef<'a> {
    Text(&'a str),
    Integer(i128),
    Boolean(bool),
    BigInt(&'a [u8]),
    BigRat {
        numerator: &'a [u8],
        denominator: &'a [u8],
    },
    FixedPoint {
        unscaled: &'a [u8],
        scale: u32,
    },
}

/// Recover the category inferred for every structural template-hole id.
///
/// The parser checks each recognition alternative independently.  Callers must
/// additionally compare these vectors across alternatives because reflection
/// intentionally erases a hole's category from its `^free(name)` wire image.
/// This explicit walk keeps that cross-alternative check stack-safe.
pub fn dynamic_template_hole_categories(
    value: &DynamicValue,
    hole_count: usize,
) -> Result<Vec<mettail_grammar_core::CategoryId>, DynamicReflectionError> {
    dynamic_template_hole_categories_in::<fn() -> bool>(value, hole_count, None)
}

pub fn dynamic_template_hole_categories_with_budget<C: FnMut() -> bool>(
    value: &DynamicValue,
    hole_count: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Vec<mettail_grammar_core::CategoryId>, DynamicReflectionError> {
    dynamic_template_hole_categories_in(value, hole_count, Some(budget))
}

fn dynamic_template_hole_categories_in<C: FnMut() -> bool>(
    value: &DynamicValue,
    hole_count: usize,
    mut budget: Option<&mut ReflectedCodecBudget<'_, C>>,
) -> Result<Vec<mettail_grammar_core::CategoryId>, DynamicReflectionError> {
    charge_slots(&mut budget, hole_count, 5)?;
    let mut categories = vec![None; hole_count];
    charge_slots(&mut budget, 1, 4)?;
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        charge(&mut budget, 1, 0)?;
        match value {
            DynamicValue::Term(term) => {
                charge_slots(&mut budget, term.fields.len(), 4)?;
                pending.extend(term.fields.iter());
            },
            DynamicValue::Sequence(values) => {
                charge_slots(&mut budget, values.len(), 4)?;
                pending.extend(values.iter());
            },
            DynamicValue::Collection { entries, .. } => {
                charge_slots(&mut budget, entries.len(), 4)?;
                pending.extend(entries.iter());
            },
            DynamicValue::Source { source, projection } => {
                let budget = budget
                    .as_deref_mut()
                    .ok_or(DynamicReflectionError::SourceValuePublication)?;
                raw_projection(*projection)?;
                let mut view = source
                    .try_view(*projection, &mut |site| admit_source(site, budget))
                    .map_err(source_error)?;
                while let Some(event) = view
                    .try_next_raw(&mut |site| admit_source(site, budget))
                    .map_err(source_error)?
                {
                    match event {
                        RuntimeSourceViewEvent::End => {},
                        RuntimeSourceViewEvent::Value(value) => match value {
                            RuntimeSourceViewValue::Scalar(value) => {
                                charge_native_inspection(value, &mut Some(&mut *budget))?;
                                inspect_hole_leaf(value, &mut categories)?;
                            },
                            RuntimeSourceViewValue::Term {
                                head: RuntimeSourceHead::Constructor(_),
                                ..
                            }
                            | RuntimeSourceViewValue::Sequence(_)
                            | RuntimeSourceViewValue::Collection { .. }
                            | RuntimeSourceViewValue::Text(_)
                            | RuntimeSourceViewValue::Unit => {},
                            RuntimeSourceViewValue::FreeVariable { .. }
                            | RuntimeSourceViewValue::BoundVariable { .. } => {
                                return Err(DynamicReflectionError::NativeVariablePublication);
                            },
                            _ => return Err(DynamicReflectionError::SourceValuePublication),
                        },
                    }
                }
            },
            value => {
                charge_native_inspection(value, &mut budget)?;
                inspect_hole_leaf(value, &mut categories)?;
            },
        }
    }
    charge_slots(&mut budget, categories.len(), 4)?;
    categories
        .into_iter()
        .enumerate()
        .map(|(id, category)| {
            category
                .ok_or(DynamicReflectionError::MissingHole(u32::try_from(id).unwrap_or(u32::MAX)))
        })
        .collect()
}

fn inspect_hole_leaf(
    value: &DynamicValue,
    categories: &mut [Option<mettail_grammar_core::CategoryId>],
) -> Result<(), DynamicReflectionError> {
    match value {
        DynamicValue::TemplateHole { id, category } => {
            let slot = categories
                .get_mut(*id as usize)
                .ok_or(DynamicReflectionError::InvalidHoleId(*id))?;
            match slot {
                Some(previous) if previous != category => {
                    return Err(DynamicReflectionError::HoleCategoryConflict(*id));
                },
                Some(_) => {},
                None => *slot = Some(*category),
            }
        },
        DynamicValue::NativeVariable { .. } => {
            return Err(DynamicReflectionError::NativeVariablePublication);
        },
        DynamicValue::BigInt(bytes) if !is_canonical_signed_big_endian(bytes) => {
            return Err(DynamicReflectionError::InvalidNativeLiteral);
        },
        DynamicValue::BigRat { numerator, denominator }
            if !is_canonical_big_rational(numerator, denominator) =>
        {
            return Err(DynamicReflectionError::InvalidNativeLiteral);
        },
        DynamicValue::FixedPoint { unscaled, .. } if !is_canonical_signed_big_endian(unscaled) => {
            return Err(DynamicReflectionError::InvalidNativeLiteral);
        },
        _ => {},
    }
    Ok(())
}

/// Convert one GrammarCore recognition witness into the common structural
/// reflection algebra. The traversal is an explicit post-order PDA: native
/// stack consumption is independent of guest-term depth.
pub fn dynamic_syntax_to_ground_term(
    value: &DynamicValue,
    core: &GrammarCoreV1,
    hole_names: &BTreeMap<u32, String>,
) -> Result<GroundTerm, DynamicReflectionError> {
    dynamic_syntax_to_ground_term_in::<fn() -> bool>(value, core, hole_names, None)
}

pub fn dynamic_syntax_to_ground_term_with_budget<C: FnMut() -> bool>(
    value: &DynamicValue,
    core: &GrammarCoreV1,
    hole_names: &BTreeMap<u32, String>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<GroundTerm, DynamicReflectionError> {
    dynamic_syntax_to_ground_term_in(value, core, hole_names, Some(budget))
}

enum Assembly {
    Term { constructor: u32, children: usize },
    Sequence { children: usize },
    Collection { kind: CollectionKind, children: usize },
}

impl Assembly {
    fn children(&self) -> usize {
        match self {
            Self::Term { children, .. }
            | Self::Sequence { children }
            | Self::Collection { children, .. } => *children,
        }
    }
}

fn dynamic_syntax_to_ground_term_in<C: FnMut() -> bool>(
    value: &DynamicValue,
    core: &GrammarCoreV1,
    hole_names: &BTreeMap<u32, String>,
    mut budget: Option<&mut ReflectedCodecBudget<'_, C>>,
) -> Result<GroundTerm, DynamicReflectionError> {
    charge_slots(&mut budget, core.productions.len(), 5)?;
    let mut constructor_labels: Vec<Option<String>> = vec![None; core.productions.len()];
    for production in &core.productions {
        charge(&mut budget, 1, 0)?;
        let index = production.constructor.0 as usize;
        if index >= constructor_labels.len() {
            let length = index
                .checked_add(1)
                .ok_or(DynamicReflectionError::PayloadByteLimit)?;
            charge_slots(&mut budget, length - constructor_labels.len(), 5)?;
            constructor_labels.resize(length, None);
        }
        if let Some(first) = &constructor_labels[index] {
            let work = first
                .len()
                .checked_add(production.label.len())
                .ok_or(DynamicReflectionError::WorkLimit)?;
            charge(&mut budget, work, 0)?;
        }
        match &constructor_labels[index] {
            Some(first) if first != &production.label => {
                let bytes = first
                    .len()
                    .checked_add(production.label.len())
                    .ok_or(DynamicReflectionError::PayloadByteLimit)?;
                charge(&mut budget, bytes, bytes)?;
                return Err(DynamicReflectionError::ConflictingConstructorLabel {
                    constructor: production.constructor.0,
                    first: first.clone(),
                    second: production.label.clone(),
                });
            },
            Some(_) => {},
            None => {
                charge(&mut budget, production.label.len(), production.label.len())?;
                constructor_labels[index] = Some(production.label.clone());
            },
        }
    }

    enum Task<'a> {
        Visit(&'a DynamicValue),
        Assemble(Assembly),
    }

    charge_slots(&mut budget, 1, 10)?;
    let mut tasks = vec![Task::Visit(value)];
    let mut values = Vec::new();
    while let Some(task) = tasks.pop() {
        charge(&mut budget, 1, 0)?;
        match task {
            Task::Visit(value) => match value {
                DynamicValue::Source { source, projection } => {
                    let budget = budget
                        .as_deref_mut()
                        .ok_or(DynamicReflectionError::SourceValuePublication)?;
                    raw_projection(*projection)?;
                    let term = reflect_raw_source(
                        source,
                        *projection,
                        &constructor_labels,
                        hole_names,
                        budget,
                    )?;
                    budget.charge(1, 4)?;
                    values.push(term);
                },
                DynamicValue::Term(term) => {
                    charge_slots(
                        &mut budget,
                        term.fields
                            .len()
                            .checked_add(1)
                            .ok_or(DynamicReflectionError::PayloadByteLimit)?,
                        10,
                    )?;
                    tasks.push(Task::Assemble(Assembly::Term {
                        constructor: term.constructor.0,
                        children: term.fields.len(),
                    }));
                    tasks.extend(term.fields.iter().rev().map(Task::Visit));
                },
                DynamicValue::Sequence(children) => {
                    charge_slots(
                        &mut budget,
                        children
                            .len()
                            .checked_add(1)
                            .ok_or(DynamicReflectionError::PayloadByteLimit)?,
                        10,
                    )?;
                    tasks.push(Task::Assemble(Assembly::Sequence { children: children.len() }));
                    tasks.extend(children.iter().rev().map(Task::Visit));
                },
                DynamicValue::Collection { kind, entries } => {
                    charge_slots(
                        &mut budget,
                        entries
                            .len()
                            .checked_add(1)
                            .ok_or(DynamicReflectionError::PayloadByteLimit)?,
                        10,
                    )?;
                    tasks.push(Task::Assemble(Assembly::Collection {
                        kind: *kind,
                        children: entries.len(),
                    }));
                    tasks.extend(entries.iter().rev().map(Task::Visit));
                },
                value => {
                    let term = reflect_leaf(value, hole_names, &mut budget)?;
                    charge_slots(&mut budget, 1, 4)?;
                    values.push(term);
                },
            },
            Task::Assemble(assembly) => {
                let term = assemble(assembly, &mut values, &constructor_labels, &mut budget)?;
                charge_slots(&mut budget, 1, 4)?;
                values.push(term);
            },
        }
    }
    debug_assert_eq!(values.len(), 1);
    values
        .pop()
        .ok_or(DynamicReflectionError::UnknownConstructor(u32::MAX))
}

fn assemble<C: FnMut() -> bool>(
    assembly: Assembly,
    values: &mut Vec<GroundTerm>,
    constructor_labels: &[Option<String>],
    budget: &mut Option<&mut ReflectedCodecBudget<'_, C>>,
) -> Result<GroundTerm, DynamicReflectionError> {
    charge_slots(budget, assembly.children(), 4)?;
    match assembly {
        Assembly::Term { constructor, children } => {
            let fields = take_children(values, children);
            let label = constructor_labels
                .get(constructor as usize)
                .and_then(Option::as_ref)
                .ok_or(DynamicReflectionError::UnknownConstructor(constructor))?;
            charge(budget, label.len(), label.len())?;
            Ok(GroundTerm::new(label.clone(), fields))
        },
        Assembly::Sequence { children } => {
            let fields = take_children(values, children);
            charge(budget, SEQUENCE_LABEL.len(), SEQUENCE_LABEL.len())?;
            Ok(GroundTerm::new(SEQUENCE_LABEL, fields))
        },
        Assembly::Collection { kind, children } => {
            let entries = take_children(values, children);
            let label = match kind {
                CollectionKind::List => LIST_LABEL,
                CollectionKind::Bag => BAG_LABEL,
                CollectionKind::Set => SET_LABEL,
                CollectionKind::Map => MAP_LABEL,
                CollectionKind::PathMap => PATHMAP_LABEL,
            };
            charge(budget, label.len(), label.len())?;
            Ok(match kind {
                CollectionKind::List => GroundTerm::new(LIST_LABEL, entries),
                CollectionKind::Bag => {
                    GroundTerm::collection(CollectionType::HashBag, BAG_LABEL, entries)
                },
                CollectionKind::Set => {
                    GroundTerm::collection(CollectionType::HashSet, SET_LABEL, entries)
                },
                CollectionKind::Map => GroundTerm::collection(
                    CollectionType::HashMap,
                    MAP_LABEL,
                    map_entries(entries, budget)?,
                ),
                CollectionKind::PathMap => GroundTerm::new(PATHMAP_LABEL, entries),
            })
        },
    }
}

fn reflect_leaf<C: FnMut() -> bool>(
    value: &DynamicValue,
    hole_names: &BTreeMap<u32, String>,
    budget: &mut Option<&mut ReflectedCodecBudget<'_, C>>,
) -> Result<GroundTerm, DynamicReflectionError> {
    charge_native_inspection(value, budget)?;
    let native = match value {
        DynamicValue::TemplateHole { id, .. } => {
            let name = hole_names
                .get(id)
                .ok_or(DynamicReflectionError::UnknownHole(*id))?;
            let bytes = name
                .len()
                .checked_add(FREE_VAR_REFLECT_LABEL.len())
                .and_then(|bytes| bytes.checked_add(4))
                .ok_or(DynamicReflectionError::PayloadByteLimit)?;
            charge(budget, bytes, bytes)?;
            return Ok(GroundTerm::new(
                FREE_VAR_REFLECT_LABEL,
                vec![GroundTerm::nullary(name.clone())],
            ));
        },
        DynamicValue::NativeVariable { .. } => {
            return Err(DynamicReflectionError::NativeVariablePublication);
        },
        DynamicValue::Text(text) => DynamicNativeRef::Text(text),
        DynamicValue::Integer(value) => DynamicNativeRef::Integer(*value),
        DynamicValue::Boolean(value) => DynamicNativeRef::Boolean(*value),
        DynamicValue::BigInt(bytes) => {
            if !is_canonical_signed_big_endian(bytes) {
                return Err(DynamicReflectionError::InvalidNativeLiteral);
            }
            DynamicNativeRef::BigInt(bytes)
        },
        DynamicValue::BigRat { numerator, denominator } => {
            if !is_canonical_big_rational(numerator, denominator) {
                return Err(DynamicReflectionError::InvalidNativeLiteral);
            }
            DynamicNativeRef::BigRat { numerator, denominator }
        },
        DynamicValue::FixedPoint { unscaled, scale } => {
            if !is_canonical_signed_big_endian(unscaled) {
                return Err(DynamicReflectionError::InvalidNativeLiteral);
            }
            DynamicNativeRef::FixedPoint { unscaled, scale: *scale }
        },
        DynamicValue::Bytes(bytes) => {
            let length = bytes
                .len()
                .checked_mul(2)
                .and_then(|length| length.checked_add(BYTES_REFLECT_LABEL.len()))
                .ok_or(DynamicReflectionError::PayloadByteLimit)?;
            charge(budget, length, length)?;
            return Ok(GroundTerm::bytes(bytes));
        },
        DynamicValue::Unit => {
            charge(budget, UNIT_LABEL.len(), UNIT_LABEL.len())?;
            return Ok(GroundTerm::nullary(UNIT_LABEL));
        },
        _ => return Err(DynamicReflectionError::SourceValuePublication),
    };
    let label = match budget.as_deref_mut() {
        Some(budget) => crate::encode_dynamic_native_label(native, budget)?,
        None => native_label(native),
    };
    Ok(GroundTerm::nullary(label))
}

fn reflect_raw_source<C: FnMut() -> bool>(
    source: &RuntimeSource,
    projection: RuntimeSourceProjection,
    constructor_labels: &[Option<String>],
    hole_names: &BTreeMap<u32, String>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<GroundTerm, DynamicReflectionError> {
    let mut view = source
        .try_view(projection, &mut |site| admit_source(site, budget))
        .map_err(source_error)?;
    let mut frames: Vec<(Option<Assembly>, usize)> = Vec::new();
    let mut values = Vec::new();
    while let Some(event) = view
        .try_next_raw(&mut |site| admit_source(site, budget))
        .map_err(source_error)?
    {
        match event {
            RuntimeSourceViewEvent::Value(value) => {
                budget.charge(1, 14)?;
                frames
                    .try_reserve(1)
                    .map_err(|_| DynamicReflectionError::AllocationFailed)?;
                let base = values.len();
                let assembly = match value {
                    RuntimeSourceViewValue::Term {
                        head: RuntimeSourceHead::Constructor(constructor),
                        fields,
                        ..
                    } => Some(Assembly::Term {
                        constructor: constructor.0,
                        children: fields,
                    }),
                    RuntimeSourceViewValue::Sequence(children) => {
                        Some(Assembly::Sequence { children })
                    },
                    RuntimeSourceViewValue::Collection { kind, length } => {
                        Some(Assembly::Collection { kind, children: length })
                    },
                    RuntimeSourceViewValue::Scalar(value) => {
                        let term = reflect_leaf(value, hole_names, &mut Some(&mut *budget))?;
                        budget.charge(1, 4)?;
                        values
                            .try_reserve(1)
                            .map_err(|_| DynamicReflectionError::AllocationFailed)?;
                        values.push(term);
                        None
                    },
                    RuntimeSourceViewValue::Text(text) => {
                        let label = crate::encode_dynamic_native_label(
                            DynamicNativeRef::Text(text),
                            budget,
                        )?;
                        budget.charge(1, 4)?;
                        values
                            .try_reserve(1)
                            .map_err(|_| DynamicReflectionError::AllocationFailed)?;
                        values.push(GroundTerm::nullary(label));
                        None
                    },
                    RuntimeSourceViewValue::Unit => {
                        budget.charge(UNIT_LABEL.len() + 1, UNIT_LABEL.len() + 4)?;
                        values
                            .try_reserve(1)
                            .map_err(|_| DynamicReflectionError::AllocationFailed)?;
                        values.push(GroundTerm::nullary(UNIT_LABEL));
                        None
                    },
                    RuntimeSourceViewValue::FreeVariable { .. }
                    | RuntimeSourceViewValue::BoundVariable { .. } => {
                        return Err(DynamicReflectionError::NativeVariablePublication);
                    },
                    _ => return Err(DynamicReflectionError::SourceValuePublication),
                };
                frames.push((assembly, base));
            },
            RuntimeSourceViewEvent::End => {
                let (assembly, base) = frames
                    .pop()
                    .ok_or(DynamicReflectionError::SourceValuePublication)?;
                let expected = assembly.as_ref().map_or(1, Assembly::children);
                if values.len().checked_sub(base) != Some(expected) {
                    return Err(DynamicReflectionError::SourceValuePublication);
                }
                if let Some(assembly) = assembly {
                    let term = assemble(
                        assembly,
                        &mut values,
                        constructor_labels,
                        &mut Some(&mut *budget),
                    )?;
                    budget.charge(1, 4)?;
                    values
                        .try_reserve(1)
                        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
                    values.push(term);
                }
            },
        }
    }
    if !frames.is_empty() || values.len() != 1 {
        return Err(DynamicReflectionError::SourceValuePublication);
    }
    Ok(values.pop().expect("one complete raw source result"))
}

fn raw_projection(projection: RuntimeSourceProjection) -> Result<(), DynamicReflectionError> {
    if matches!(
        projection,
        RuntimeSourceProjection::ReductionSyntax | RuntimeSourceProjection::ReductionValue
    ) {
        Ok(())
    } else {
        Err(DynamicReflectionError::SourceValuePublication)
    }
}

fn source_error(
    error: RuntimeSourceViewAdmissionError<DynamicReflectionError>,
) -> DynamicReflectionError {
    match error {
        RuntimeSourceViewAdmissionError::Admission(error) => error,
        RuntimeSourceViewAdmissionError::Allocation => DynamicReflectionError::AllocationFailed,
        RuntimeSourceViewAdmissionError::View(_) => DynamicReflectionError::SourceValuePublication,
    }
}

fn admit_source<C: FnMut() -> bool>(
    site: RuntimeSourceViewSite,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    use RuntimeSourceViewSite as S;
    let (work, slots, bytes) = match site {
        S::ReserveTasks(count) => (count, count.checked_mul(34), 0),
        S::ReserveFrames(count) | S::ReserveBinders(count) => (count, count.checked_mul(17), 0),
        S::CopyBinder { name_bytes } => (name_bytes, Some(0), name_bytes),
        S::ComparePath { candidate_len, requested_len } => (
            candidate_len
                .checked_add(requested_len)
                .ok_or(DynamicReflectionError::WorkLimit)?,
            Some(0),
            0,
        ),
        S::CloseVariable { binder_count, source_name_bytes } => (
            binder_count
                .checked_add(source_name_bytes)
                .ok_or(DynamicReflectionError::WorkLimit)?,
            Some(0),
            source_name_bytes,
        ),
        S::ReadSource
        | S::ReadDynamic
        | S::ReadField
        | S::ReadArgument
        | S::ReadFrame
        | S::ReadName
        | S::PushTask
        | S::PopTask
        | S::PushFrame
        | S::EmitEvent => (1, Some(0), 0),
    };
    let bytes = slots
        .and_then(|slots| slots.checked_add(bytes))
        .ok_or(DynamicReflectionError::PayloadByteLimit)?;
    budget.charge(work, bytes)
}

fn charge<C: FnMut() -> bool>(
    budget: &mut Option<&mut ReflectedCodecBudget<'_, C>>,
    work: usize,
    bytes: usize,
) -> Result<(), DynamicReflectionError> {
    if let Some(budget) = budget.as_deref_mut() {
        budget.charge(work, bytes)?;
    }
    Ok(())
}

fn charge_slots<C: FnMut() -> bool>(
    budget: &mut Option<&mut ReflectedCodecBudget<'_, C>>,
    count: usize,
    width: usize,
) -> Result<(), DynamicReflectionError> {
    let bytes = count
        .checked_mul(width)
        .ok_or(DynamicReflectionError::PayloadByteLimit)?;
    charge(budget, count, bytes)
}

fn charge_native_inspection<C: FnMut() -> bool>(
    value: &DynamicValue,
    budget: &mut Option<&mut ReflectedCodecBudget<'_, C>>,
) -> Result<(), DynamicReflectionError> {
    let length = match value {
        DynamicValue::BigInt(bytes) => bytes.len(),
        DynamicValue::BigRat { numerator, denominator } => numerator
            .len()
            .checked_add(denominator.len())
            .ok_or(DynamicReflectionError::WorkLimit)?,
        DynamicValue::FixedPoint { unscaled, .. } => unscaled.len(),
        _ => 0,
    };
    charge(budget, length, 0)
}

fn take_children(values: &mut Vec<GroundTerm>, children: usize) -> Vec<GroundTerm> {
    let first = values
        .len()
        .checked_sub(children)
        .expect("dynamic reflection PDA lost a child result");
    values.split_off(first)
}

fn map_entries<C: FnMut() -> bool>(
    entries: Vec<GroundTerm>,
    budget: &mut Option<&mut ReflectedCodecBudget<'_, C>>,
) -> Result<Vec<GroundTerm>, DynamicReflectionError> {
    charge_slots(budget, entries.len(), 4)?;
    entries
        .into_iter()
        .map(|mut entry| {
            charge(budget, 1, 0)?;
            if entry.constructor != SEQUENCE_LABEL || entry.children.len() != 2 {
                return Err(DynamicReflectionError::InvalidMapEntry);
            }
            charge(budget, 3 + 2, 3 + 2 * 4)?;
            let mut fields = std::mem::take(&mut entry.children).into_iter();
            let key = fields.next().expect("checked pair arity");
            let value = fields.next().expect("checked pair arity");
            Ok(GroundTerm::map_entry(key, value))
        })
        .collect()
}

fn atom_label(prefix: &str, bytes: &[u8]) -> String {
    let mut label = String::with_capacity(prefix.len() + bytes.len() * 2);
    write_atom_label(&mut label, prefix, bytes);
    label
}

fn write_atom_label(label: &mut String, prefix: &str, bytes: &[u8]) {
    label.push_str(prefix);
    for byte in bytes {
        write!(label, "{byte:02x}").expect("String writes are infallible");
    }
}

fn native_label(value: DynamicNativeRef<'_>) -> String {
    let mut label = String::new();
    write_dynamic_native_label(&mut label, value);
    label
}

/// Shared scalar writer. The checked adapter reserves its buffer before this
/// call; ordinary reflection retains its existing infallible writer contract.
pub(crate) fn write_dynamic_native_label(label: &mut String, value: DynamicNativeRef<'_>) {
    match value {
        DynamicNativeRef::Text(text) => write_atom_label(label, TEXT_LABEL, text.as_bytes()),
        DynamicNativeRef::Integer(value) => {
            write!(label, "{INTEGER_LABEL}{value}").expect("String writes are infallible")
        },
        DynamicNativeRef::Boolean(value) => {
            write!(label, "{BOOLEAN_LABEL}{value}").expect("String writes are infallible")
        },
        DynamicNativeRef::BigInt(bytes) => write_atom_label(label, BIGINT_LABEL, bytes),
        DynamicNativeRef::BigRat { numerator, denominator } => {
            write_atom_label(label, BIGRAT_LABEL, numerator);
            label.push(':');
            write_atom_label(label, "", denominator);
        },
        DynamicNativeRef::FixedPoint { unscaled, scale } => {
            write!(label, "{FIXED_POINT_LABEL}{scale:08x}:").expect("String writes are infallible");
            write_atom_label(label, "", unscaled);
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use mettail_grammar_core::{
        CategoryId, ConstructorId, DynamicTerm, Production, ProductionId, SourceSpan,
    };

    mod source_tests;

    #[test]
    fn native_variables_are_not_reflected_as_holes_or_scalar_bytes() {
        let value = DynamicValue::Sequence(vec![DynamicValue::NativeVariable {
            category: CategoryId(0),
            variable: mettail_grammar_core::native_variable::get_or_create_var("native-not-hole"),
        }]);
        assert_eq!(
            dynamic_template_hole_categories(&value, 0),
            Err(DynamicReflectionError::NativeVariablePublication)
        );
        assert_eq!(
            dynamic_syntax_to_ground_term(&value, &GrammarCoreV1::new("Native"), &BTreeMap::new()),
            Err(DynamicReflectionError::NativeVariablePublication),
        );
    }

    #[test]
    fn deep_dynamic_syntax_reflects_on_a_small_native_stack() {
        let mut core = GrammarCoreV1::new("Deep");
        core.productions.push(Production {
            authored: None,
            id: ProductionId(0),
            constructor: ConstructorId(0),
            label: "Node".into(),
            result: CategoryId(0),
            syntax: Vec::new(),
            precedence: Default::default(),
            classification: Default::default(),
            reduction: 0,
            provenance: None,
        });

        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || {
                let mut value = DynamicValue::Unit;
                for _ in 0..20_000 {
                    value = DynamicValue::Term(Box::new(DynamicTerm {
                        category: CategoryId(0),
                        constructor: ConstructorId(0),
                        fields: vec![value],
                        span: SourceSpan::default(),
                    }));
                }
                let reflected = dynamic_syntax_to_ground_term(&value, &core, &BTreeMap::new())
                    .expect("deep syntax reflects");
                assert_eq!(reflected.constructor, "Node");
            })
            .expect("spawn constrained-stack reflection")
            .join()
            .expect("dynamic reflection is stack-safe");
    }

    #[test]
    fn holes_remain_structural_free_leaves() {
        let value = DynamicValue::TemplateHole { id: 0, category: CategoryId(7) };
        let reflected = dynamic_syntax_to_ground_term(
            &value,
            &GrammarCoreV1::new("Hole"),
            &BTreeMap::from([(0, "x".into())]),
        )
        .expect("hole reflects");
        assert_eq!(reflected.constructor, FREE_VAR_REFLECT_LABEL);
        assert_eq!(reflected.children[0].constructor, "x");
    }
}
