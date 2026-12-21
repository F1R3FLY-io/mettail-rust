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
    RuntimeSourceViewValue, SourceSpan,
};
use mettail_runtime::FreeVar;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub(crate) const TEXT_LABEL: &str = "^dynamic-text:";
pub(crate) const INTEGER_LABEL: &str = "^dynamic-integer:";
pub(crate) const BOOLEAN_LABEL: &str = "^dynamic-boolean:";
pub(crate) const BIGINT_LABEL: &str = "^dynamic-bigint:";
pub(crate) const BIGRAT_LABEL: &str = "^dynamic-bigrat:";
pub(crate) const FIXED_POINT_LABEL: &str = "^dynamic-fixed-point:";
pub(crate) const UNIT_LABEL: &str = "^dynamic-unit";
pub(crate) const SEQUENCE_LABEL: &str = "^dynamic-sequence";
/// The stored leaf that stands where a binder's name was written.
pub const BINDER_LABEL: &str = "^dynamic-binder";
/// The stored leaf for a bound variable; the de Bruijn index follows in decimal.
pub const BOUND_VARIABLE_LABEL: &str = "^dynamic-bound:";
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
    /// A variable that no enclosing binder binds. `span` is the span of the
    /// smallest term that holds the variable; a variable carries no span.
    FreeVariable {
        name: String,
        span: SourceSpan,
    },
    /// A template hole inside the body of a binder.
    HoleUnderBinder(u32),
    /// A binder field that binds several names at once.
    MultipleBinder(u32),
    /// A production with a binder whose fields this conversion cannot place.
    UnsupportedBinderShape(String),
    /// A binder scope names a constructor or a slot the grammar does not have.
    UnknownBinderScope {
        constructor: String,
        slot: String,
    },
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
            Self::FreeVariable { name, span } => write!(
                formatter,
                "free variable `{name}` in the term at {}..{}",
                span.start, span.end,
            ),
            Self::HoleUnderBinder(id) => write!(formatter, "hole {id} is under a binder"),
            Self::MultipleBinder(constructor) => {
                write!(formatter, "constructor {constructor} binds several names in one field")
            },
            Self::UnsupportedBinderShape(label) => {
                write!(formatter, "the binder fields of `{label}` cannot be placed")
            },
            Self::UnknownBinderScope { constructor, slot } => {
                write!(formatter, "binder scope names unknown slot `{slot}` of `{constructor}`")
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
    dynamic_syntax_to_ground_term_in::<fn() -> bool>(value, core, hole_names, None, None, None)
}

pub fn dynamic_syntax_to_ground_term_with_budget<C: FnMut() -> bool>(
    value: &DynamicValue,
    core: &GrammarCoreV1,
    hole_names: &BTreeMap<u32, String>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<GroundTerm, DynamicReflectionError> {
    dynamic_syntax_to_ground_term_in(value, core, hole_names, None, None, Some(budget))
}

/// One binder of one constructor: the slot that holds the bound name and the
/// slot whose term it binds in, as the Theory declares them (`^x.p`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinderScope {
    pub constructor: String,
    pub binder: String,
    pub body: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct BinderFields {
    /// For each field: is it a binder.
    binder: Vec<bool>,
    /// For each field: the binder fields that bind in it, in field order.
    scope: Vec<Vec<usize>>,
}

/// Where the binders of a grammar are, by constructor. Built once for a
/// language; a conversion that is given none refuses every variable.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BinderTable {
    constructors: BTreeMap<u32, Result<BinderFields, String>>,
}

impl BinderTable {
    pub fn new(
        core: &GrammarCoreV1,
        scopes: &[BinderScope],
    ) -> Result<Self, DynamicReflectionError> {
        use mettail_grammar_core::{FieldSource, SyntaxItem};

        let mut constructors = BTreeMap::new();
        let mut used = vec![false; scopes.len()];
        for production in &core.productions {
            let has_binder = production
                .syntax
                .iter()
                .any(|item| matches!(item, SyntaxItem::Binder { .. }));
            let declared: Vec<usize> = scopes
                .iter()
                .enumerate()
                .filter(|(_, scope)| scope.constructor == production.label)
                .map(|(index, _)| index)
                .collect();
            if !has_binder && declared.is_empty() {
                continue;
            }
            let mut slots: Vec<(&str, bool)> = Vec::new();
            let mut plain = true;
            for item in &production.syntax {
                match item {
                    SyntaxItem::Token(_) => {},
                    SyntaxItem::Category { slot, .. }
                    | SyntaxItem::CaptureIdent { slot }
                    | SyntaxItem::CaptureToken { slot, .. }
                    | SyntaxItem::Collection { slot, .. } => slots.push((slot, false)),
                    SyntaxItem::Binder { slot, multiple, .. } => {
                        plain &= !*multiple;
                        slots.push((slot, true));
                    },
                    _ => plain = false,
                }
            }
            let positional = core
                .reductions
                .get(production.reduction as usize)
                .is_some_and(|plan| {
                    plan.fields.len() == slots.len()
                        && plan.fields.iter().enumerate().all(|(index, field)| {
                            matches!(field, FieldSource::Input(input) if *input as usize == index)
                        })
                });
            let mut fields = BinderFields {
                binder: slots.iter().map(|(_, binder)| *binder).collect(),
                scope: vec![Vec::new(); slots.len()],
            };
            let mut placed = plain && positional;
            for index in declared {
                let scope = &scopes[index];
                used[index] = true;
                let find = |name: &str| slots.iter().position(|(slot, _)| *slot == name);
                let unknown = |slot: &str| DynamicReflectionError::UnknownBinderScope {
                    constructor: scope.constructor.clone(),
                    slot: slot.to_string(),
                };
                let binder = find(&scope.binder).ok_or_else(|| unknown(&scope.binder))?;
                let body = find(&scope.body).ok_or_else(|| unknown(&scope.body))?;
                if !slots[binder].1 || slots[body].1 {
                    return Err(unknown(&scope.binder));
                }
                placed &= binder < body;
                fields.scope[body].push(binder);
            }
            for scope in &mut fields.scope {
                scope.sort_unstable();
                scope.dedup();
            }
            let every_binder_has_a_body = (0..slots.len())
                .filter(|index| slots[*index].1)
                .all(|binder| fields.scope.iter().any(|scope| scope.contains(&binder)));
            let entry = if placed && every_binder_has_a_body {
                Ok(fields)
            } else {
                Err(production.label.clone())
            };
            match constructors.get(&production.constructor.0) {
                Some(first) if *first != entry => {
                    constructors.insert(production.constructor.0, Err(production.label.clone()));
                },
                Some(_) => {},
                None => {
                    constructors.insert(production.constructor.0, entry);
                },
            }
        }
        if let Some(index) = used.iter().position(|used| !*used) {
            return Err(DynamicReflectionError::UnknownBinderScope {
                constructor: scopes[index].constructor.clone(),
                slot: scopes[index].binder.clone(),
            });
        }
        Ok(Self { constructors })
    }
}

/// [`dynamic_syntax_to_ground_term_with_budget`], and bound variables become
/// de Bruijn indices: a binder field is stored as [`BINDER_LABEL`] and a use of
/// a bound name as [`BOUND_VARIABLE_LABEL`] followed by the number of binders in
/// scope between the use and its binder. A term with no variable converts to
/// the same `GroundTerm`, at the same charge, as without the table.
pub fn dynamic_syntax_to_ground_term_with_binders<C: FnMut() -> bool>(
    value: &DynamicValue,
    core: &GrammarCoreV1,
    hole_names: &BTreeMap<u32, String>,
    binders: &BinderTable,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<GroundTerm, DynamicReflectionError> {
    dynamic_syntax_to_ground_term_in(value, core, hole_names, Some(binders), None, Some(budget))
}

/// [`dynamic_syntax_to_ground_term_with_binders`] for a term that holds
/// slots: holes that stand for ground scalars written in the template. A
/// slot is closed, so it may stand under a binder, where a hole is refused.
/// It is written as a hole is, under the name `hole_names` gives it.
pub fn dynamic_syntax_to_ground_term_with_slots<C: FnMut() -> bool>(
    value: &DynamicValue,
    core: &GrammarCoreV1,
    hole_names: &BTreeMap<u32, String>,
    binders: &BinderTable,
    slots: &BTreeSet<u32>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<GroundTerm, DynamicReflectionError> {
    dynamic_syntax_to_ground_term_in(
        value,
        core,
        hole_names,
        Some(binders),
        Some(slots),
        Some(budget),
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderCharge {
    Scope,
    Enter,
    Binder,
    Lookup { passed: usize },
    Bound { label: usize },
    FreeName { name: usize },
}

impl BinderCharge {
    pub fn amounts(self) -> (usize, usize) {
        match self {
            Self::Scope => (1, 24),
            Self::Enter => (1, 8),
            Self::Binder => (BINDER_LABEL.len() + 1, BINDER_LABEL.len() + 12),
            Self::Lookup { passed } => (passed, 0),
            Self::Bound { label } => (label + 1, label + 4),
            Self::FreeName { name } => (name, name),
        }
    }
}

fn charge_binder<C: FnMut() -> bool>(
    budget: &mut Option<&mut ReflectedCodecBudget<'_, C>>,
    event: BinderCharge,
) -> Result<(), DynamicReflectionError> {
    #[cfg(feature = "charge-trace")]
    crate::reflected_codec::charge_trace::binder(event);
    let (work, bytes) = event.amounts();
    charge(budget, work, bytes)
}

struct Scoped<'t> {
    constructor: u32,
    fields: &'t BinderFields,
    bound: Vec<(usize, FreeVar<String>)>,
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
    binders: Option<&BinderTable>,
    slots: Option<&BTreeSet<u32>>,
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
        VisitField(usize, &'a DynamicValue),
        LeaveField,
        Assemble(Assembly),
        AssembleScoped(Assembly),
    }

    charge_slots(&mut budget, 1, 10)?;
    let mut tasks = vec![Task::Visit(value)];
    let mut values = Vec::new();
    let mut scoped: Vec<Scoped<'_>> = Vec::new();
    let mut in_scope: Vec<FreeVar<String>> = Vec::new();
    let mut entered: Vec<usize> = Vec::new();
    let mut spans: Vec<SourceSpan> = Vec::new();
    while let Some(task) = tasks.pop() {
        let (value, field) = match task {
            Task::LeaveField => {
                let count = entered.pop().unwrap_or(0);
                in_scope.truncate(in_scope.len() - count);
                continue;
            },
            Task::Assemble(assembly) => {
                charge(&mut budget, 1, 0)?;
                if binders.is_some() && matches!(assembly, Assembly::Term { .. }) {
                    spans.pop();
                }
                let term = assemble(assembly, &mut values, &constructor_labels, &mut budget)?;
                charge_slots(&mut budget, 1, 4)?;
                values.push(term);
                continue;
            },
            Task::AssembleScoped(assembly) => {
                charge(&mut budget, 1, 0)?;
                scoped.pop();
                spans.pop();
                let term = assemble(assembly, &mut values, &constructor_labels, &mut budget)?;
                charge_slots(&mut budget, 1, 4)?;
                values.push(term);
                continue;
            },
            Task::Visit(value) => (value, None),
            Task::VisitField(field, value) => (value, Some(field)),
        };
        charge(&mut budget, 1, 0)?;
        let mut binder_field = false;
        if let Some(field) = field {
            let parent = scoped
                .last()
                .ok_or(DynamicReflectionError::SourceValuePublication)?;
            binder_field = parent.fields.binder.get(field).copied().unwrap_or(false);
            let before = in_scope.len();
            for binder in parent.fields.scope.get(field).into_iter().flatten() {
                if let Some((_, id)) = parent.bound.iter().find(|(bound, _)| bound == binder) {
                    charge_binder(&mut budget, BinderCharge::Enter)?;
                    in_scope.push(id.clone());
                }
            }
            entered.push(in_scope.len() - before);
            tasks.push(Task::LeaveField);
        }
        match value {
            DynamicValue::NativeVariable { variable, .. } if binder_field => {
                let field = field.ok_or(DynamicReflectionError::SourceValuePublication)?;
                charge_binder(&mut budget, BinderCharge::Binder)?;
                scoped
                    .last_mut()
                    .ok_or(DynamicReflectionError::SourceValuePublication)?
                    .bound
                    .push((field, variable.clone()));
                values.push(GroundTerm::nullary(BINDER_LABEL));
            },
            DynamicValue::Sequence(_) if binder_field => {
                return Err(DynamicReflectionError::MultipleBinder(
                    scoped.last().map_or(u32::MAX, |parent| parent.constructor),
                ));
            },
            _ if binder_field => return Err(DynamicReflectionError::SourceValuePublication),
            DynamicValue::NativeVariable { variable, .. } if binders.is_some() => {
                let found = in_scope
                    .iter()
                    .rev()
                    .position(|bound| bound.unique_id == variable.unique_id);
                charge_binder(
                    &mut budget,
                    BinderCharge::Lookup {
                        passed: found.map_or(in_scope.len(), |index| index + 1),
                    },
                )?;
                let Some(index) = found else {
                    let name = variable
                        .pretty_name
                        .clone()
                        .unwrap_or_else(|| format!("{}", variable.unique_id));
                    charge_binder(&mut budget, BinderCharge::FreeName { name: name.len() })?;
                    let span = spans
                        .last()
                        .copied()
                        .unwrap_or(SourceSpan { start: 0, end: 0 });
                    return Err(DynamicReflectionError::FreeVariable { name, span });
                };
                let label = format!("{BOUND_VARIABLE_LABEL}{index}");
                charge_binder(&mut budget, BinderCharge::Bound { label: label.len() })?;
                values.push(GroundTerm::nullary(label));
            },
            DynamicValue::TemplateHole { id, .. }
                if !in_scope.is_empty() && !slots.is_some_and(|slots| slots.contains(id)) =>
            {
                return Err(DynamicReflectionError::HoleUnderBinder(*id));
            },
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
                    binders,
                    budget,
                )?;
                budget.charge(1, 4)?;
                values.push(term);
            },
            DynamicValue::Term(term) => {
                let binder_fields = match binders
                    .and_then(|table| table.constructors.get(&term.constructor.0))
                {
                    Some(Ok(fields)) => Some(fields),
                    Some(Err(label)) => {
                        return Err(DynamicReflectionError::UnsupportedBinderShape(label.clone()));
                    },
                    None => None,
                };
                if let Some(fields) = binder_fields {
                    charge_binder(&mut budget, BinderCharge::Scope)?;
                    scoped.push(Scoped {
                        constructor: term.constructor.0,
                        fields,
                        bound: Vec::new(),
                    });
                }
                if binders.is_some() {
                    spans.push(term.span);
                }
                charge_slots(
                    &mut budget,
                    term.fields
                        .len()
                        .checked_add(1)
                        .ok_or(DynamicReflectionError::PayloadByteLimit)?,
                    10,
                )?;
                let assembly = Assembly::Term {
                    constructor: term.constructor.0,
                    children: term.fields.len(),
                };
                if binder_fields.is_some() {
                    tasks.push(Task::AssembleScoped(assembly));
                    tasks.extend(
                        term.fields
                            .iter()
                            .enumerate()
                            .rev()
                            .map(|(index, field)| Task::VisitField(index, field)),
                    );
                } else {
                    tasks.push(Task::Assemble(assembly));
                    tasks.extend(term.fields.iter().rev().map(Task::Visit));
                }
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
    binders: Option<&BinderTable>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<GroundTerm, DynamicReflectionError> {
    let mut scoped: Vec<(usize, Scoped<'_>)> = Vec::new();
    let mut in_scope: Vec<FreeVar<String>> = Vec::new();
    let mut entered: Vec<(usize, usize)> = Vec::new();
    let mut spans: Vec<(usize, SourceSpan)> = Vec::new();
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
                let depth = frames.len();
                let mut binder_field = false;
                if let Some((owner, parent)) = scoped.last() {
                    if *owner + 1 == depth {
                        let field = base - frames[*owner].1;
                        binder_field = parent.fields.binder.get(field).copied().unwrap_or(false);
                        let before = in_scope.len();
                        for binder in parent.fields.scope.get(field).into_iter().flatten() {
                            if let Some((_, id)) =
                                parent.bound.iter().find(|(bound, _)| bound == binder)
                            {
                                charge_binder(&mut Some(&mut *budget), BinderCharge::Enter)?;
                                in_scope.push(id.clone());
                            }
                        }
                        if in_scope.len() > before {
                            entered.push((depth, in_scope.len() - before));
                        }
                    }
                }
                let assembly = match value {
                    RuntimeSourceViewValue::FreeVariable { variable, .. } if binder_field => {
                        let (_, parent) = scoped.last_mut().expect("a binder field has an owner");
                        let field = base - frames[depth - 1].1;
                        charge_binder(&mut Some(&mut *budget), BinderCharge::Binder)?;
                        parent.bound.push((field, variable.clone()));
                        values
                            .try_reserve(1)
                            .map_err(|_| DynamicReflectionError::AllocationFailed)?;
                        values.push(GroundTerm::nullary(BINDER_LABEL));
                        None
                    },
                    RuntimeSourceViewValue::Sequence(_) if binder_field => {
                        let constructor = match &frames[depth - 1].0 {
                            Some(Assembly::Term { constructor, .. }) => *constructor,
                            _ => u32::MAX,
                        };
                        return Err(DynamicReflectionError::MultipleBinder(constructor));
                    },
                    _ if binder_field => {
                        return Err(DynamicReflectionError::SourceValuePublication);
                    },
                    RuntimeSourceViewValue::FreeVariable { variable, .. } if binders.is_some() => {
                        let found = in_scope
                            .iter()
                            .rev()
                            .position(|bound| bound.unique_id == variable.unique_id);
                        charge_binder(
                            &mut Some(&mut *budget),
                            BinderCharge::Lookup {
                                passed: found.map_or(in_scope.len(), |index| index + 1),
                            },
                        )?;
                        let Some(index) = found else {
                            let name = variable
                                .pretty_name
                                .clone()
                                .unwrap_or_else(|| format!("{}", variable.unique_id));
                            charge_binder(
                                &mut Some(&mut *budget),
                                BinderCharge::FreeName { name: name.len() },
                            )?;
                            let span = spans
                                .last()
                                .map(|(_, span)| *span)
                                .unwrap_or(SourceSpan { start: 0, end: 0 });
                            return Err(DynamicReflectionError::FreeVariable { name, span });
                        };
                        let label = format!("{BOUND_VARIABLE_LABEL}{index}");
                        charge_binder(
                            &mut Some(&mut *budget),
                            BinderCharge::Bound { label: label.len() },
                        )?;
                        values
                            .try_reserve(1)
                            .map_err(|_| DynamicReflectionError::AllocationFailed)?;
                        values.push(GroundTerm::nullary(label));
                        None
                    },
                    RuntimeSourceViewValue::Scalar(DynamicValue::TemplateHole { id, .. })
                        if !in_scope.is_empty() =>
                    {
                        return Err(DynamicReflectionError::HoleUnderBinder(*id));
                    },
                    RuntimeSourceViewValue::Term {
                        head: RuntimeSourceHead::Constructor(constructor),
                        fields,
                        span,
                        ..
                    } => {
                        if let Some(table) = binders {
                            match table.constructors.get(&constructor.0) {
                                Some(Ok(binder_fields)) => {
                                    charge_binder(&mut Some(&mut *budget), BinderCharge::Scope)?;
                                    scoped.push((
                                        depth,
                                        Scoped {
                                            constructor: constructor.0,
                                            fields: binder_fields,
                                            bound: Vec::new(),
                                        },
                                    ));
                                },
                                Some(Err(label)) => {
                                    return Err(DynamicReflectionError::UnsupportedBinderShape(
                                        label.clone(),
                                    ));
                                },
                                None => {},
                            }
                            spans.push((depth, span));
                        }
                        Some(Assembly::Term {
                            constructor: constructor.0,
                            children: fields,
                        })
                    },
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
                let depth = frames.len();
                if scoped.last().is_some_and(|(owner, _)| *owner == depth) {
                    scoped.pop();
                }
                if spans.last().is_some_and(|(owner, _)| *owner == depth) {
                    spans.pop();
                }
                if entered.last().is_some_and(|(owner, _)| *owner == depth) {
                    let (_, count) = entered.pop().expect("checked");
                    in_scope.truncate(in_scope.len() - count);
                }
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
