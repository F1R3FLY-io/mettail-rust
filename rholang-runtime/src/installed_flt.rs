//! Structural conversion support for one immutable installed language/image pair.
//!
//! The binding index is operation-scoped and borrows admitted declarations. It
//! does not select a language, grant authority, or evaluate semantic rules.

use std::collections::hash_map::Entry;
use std::collections::HashMap;
use std::hash::Hash;

use dovetail::egraph::{EClassId, EGraph, EGraphConfig, ENode};
use dovetail::key::FramedSemanticOperator;
use mettail_ast::validation::is_reserved_reflect_label;
use mettail_dovetail_runtime::{
    encode_stored_scalar, stored_field_value_obligation, stored_scalar_matches,
    stored_scalar_node_payload_bytes, stored_scalar_view, theory_positional_native_view,
    validate_ground_term_accounted, ProvenSemanticProjections, ProvenSemanticRelationNormalForms,
    ProvenSemanticRewriteSteps, ProvenSemanticTransitions, RuntimeLiteralRef,
    SemanticInputDecision, SemanticInputLimits, SemanticMatchRefutation, SemanticMatchUndetermined,
    SemanticTransitionInput, StoredFieldHead, StoredFieldObligation,
    TheoryPositionalNativeEncoding, TheoryPositionalNativeView,
};
use mettail_grammar_core::{
    Category, CategoryId, CollectionKind, ConstructorId, DynamicValue, InstalledLanguage,
    PathMapModeV1, Production, SourceSemanticFieldKind, StoredLayoutOrigin, StoredPayloadAtom,
    StoredPayloadRole, StoredPayloadTag, TheoryConstructorId, TheoryConstructorImageV1,
    TheoryImageOperatorV1, TheoryLiteralCarrierV1, TheoryLiteralV1, TheorySemanticImageV1,
    TheorySortId, TheorySortKindImageV1,
};
use mettail_rholang_codegen::{
    decode_dynamic_native_label, encode_dynamic_native_label, DynamicNativeRef,
    DynamicReflectionError, ReflectedCodecBudget, ReflectedPositionalContext, ReflectedStoredField,
};
use models::rhoapi::Par;

mod argument_plan;
mod argument_types;
mod source_publication;
pub(crate) use source_publication::SourcePublicationError;

/// Logical payload schedule over 32-bit declaration coordinates, independent
/// of host pointer size. This is not a wire encoding or physical allocation
/// bound; hash-table control storage and allocator overhead are excluded.
#[derive(Clone, Copy)]
enum IndexSlotKind {
    OptionalCoordinate,
    CoordinatePair,
    ForwardBinding,
}

impl IndexSlotKind {
    fn bytes(self) -> usize {
        match self {
            Self::OptionalCoordinate => 5,
            Self::CoordinatePair => 8,
            Self::ForwardBinding => 12,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum InstalledFltBindingError {
    MissingSemanticImage,
    InconsistentBinding(&'static str),
    ConflictingGrammarLabel(ConstructorId),
    ReservedConstructorLabel(TheoryConstructorId),
    Resource(DynamicReflectionError),
}

impl From<DynamicReflectionError> for InstalledFltBindingError {
    fn from(error: DynamicReflectionError) -> Self {
        Self::Resource(error)
    }
}

/// Both directions retain this exact image signature, including its grammar
/// pair and ordered domain. Labels borrow the canonical source declaration.
#[derive(Clone, Copy, Debug)]
pub(crate) struct InstalledFltConstructor<'a> {
    pub signature: &'a TheoryConstructorImageV1,
    pub label: &'a str,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum InstalledFltSort<'a> {
    Syntax {
        category: &'a Category,
        literal: Option<&'a TheoryLiteralCarrierV1>,
    },
    /// A rewrite-graph sort. Its values are the derivation constructors of the graph's member
    /// rules. These constructors have no grammar production; the adapter converts and reflects
    /// them by label (ruling A3: no new concrete syntax for derivation values).
    Derivation,
    /// The sort exists, but is outside the positional/native boundary. This is
    /// distinct from a syntax sort with no literal carrier or an invalid ID.
    Unsupported(&'a TheorySortKindImageV1),
}

pub(crate) struct InstalledFltBindings<'a> {
    image: &'a TheorySemanticImageV1,
    category_to_sort: Vec<Option<TheorySortId>>,
    sort_to_category: Vec<Option<&'a Category>>,
    constructors: Vec<InstalledFltConstructor<'a>>,
    forward: HashMap<(TheorySortId, &'a str), TheoryConstructorId>,
    argument_plans: std::sync::Arc<InstalledArgumentPlans>,
}

type InstalledArgumentPlans = Vec<Option<argument_plan::InstalledArgumentPlan>>;

/// The artifact that this module derives once from an installed language and retains with it.
struct InstalledFltPreparation {
    argument_plans: Result<std::sync::Arc<InstalledArgumentPlans>, InstalledFltBindingError>,
}

/// Returns the argument plans of the installed language. The first use builds them.
///
/// The plans are a function of the immutable installed language. Their construction observes
/// each authored action of the grammar. Backend preparation admitted that observation once,
/// as the action observation tariff, so the construction has no limit of its own. An operation
/// borrows the result and pays no part of the construction. The charges and the cancellation
/// polls of an operation are therefore equal for the first use and for each later use.
fn prepared_argument_plans(
    installed: &InstalledLanguage,
    constructors: &[InstalledFltConstructor<'_>],
) -> Result<std::sync::Arc<InstalledArgumentPlans>, InstalledFltBindingError> {
    if let Some(preparation) = installed.derived_artifact::<InstalledFltPreparation>() {
        return preparation.argument_plans.clone();
    }
    let mut work = 0;
    let mut never_cancelled = || false;
    let mut budget =
        ReflectedCodecBudget::new(&mut work, u64::MAX, usize::MAX, &mut never_cancelled);
    match argument_plan::build_plans(installed, constructors, &mut budget) {
        // A resource refusal is a condition of one attempt, not a property of the language.
        // The installed language does not retain it, and the next use builds again.
        Err(InstalledFltBindingError::Resource(error)) => {
            Err(InstalledFltBindingError::Resource(error))
        },
        argument_plans => installed
            .retain_derived_artifact(std::sync::Arc::new(InstalledFltPreparation {
                argument_plans: argument_plans.map(std::sync::Arc::new),
            }))
            .argument_plans
            .clone(),
    }
}

fn check_stored_field_shape<C: FnMut() -> bool>(
    grammar: &mettail_grammar_core::GrammarCoreV1,
    field: &mettail_grammar_core::StoredLayoutField<TheorySortId>,
    index: usize,
    shape: &mettail_prattail::wpda_rule_analysis::binder_action_fields::FieldShape,
    scope_multiple: Option<bool>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledFltBindingError> {
    use mettail_ast::types::CollectionType;
    use mettail_prattail::wpda_rule_analysis::binder_action_fields::FieldShapeTag;
    let invalid = || InstalledFltBindingError::InconsistentBinding("stored selected source layout");
    if field.slot as usize != index || field.shape.optional != shape.optional {
        return Err(invalid());
    }
    let category_matches = |category: CategoryId,
                            name: &str,
                            budget: &mut ReflectedCodecBudget<'_, C>|
     -> Result<bool, InstalledFltBindingError> {
        budget.charge(name.len(), 0)?;
        Ok(grammar
            .categories
            .get(category.0 as usize)
            .is_some_and(|source| source.id == category && source.name == name))
    };
    let shape_matches = match (field.shape.kind, &shape.tag) {
        (SourceSemanticFieldKind::Text, FieldShapeTag::TokenText | FieldShapeTag::IdentText)
        | (SourceSemanticFieldKind::GuestBody, FieldShapeTag::GuestBody)
        | (SourceSemanticFieldKind::Predicate, FieldShapeTag::Predicate) => true,
        (SourceSemanticFieldKind::Term(category), FieldShapeTag::Term(name)) => {
            category_matches(category, name, budget)?
        },
        (
            SourceSemanticFieldKind::Collection { category, kind },
            FieldShapeTag::Collection(name, source_kind),
        ) => {
            let expected = match source_kind {
                CollectionType::Vec => CollectionKind::List,
                CollectionType::HashBag => CollectionKind::Bag,
                CollectionType::HashSet => CollectionKind::Set,
                CollectionType::HashMap => CollectionKind::Map,
                CollectionType::PathMap => CollectionKind::PathMap,
            };
            kind == expected && category_matches(category, name, budget)?
        },
        (SourceSemanticFieldKind::Scope { multiple, .. }, FieldShapeTag::Scope) => {
            scope_multiple == Some(multiple)
        },
        _ => false,
    };
    if !shape_matches {
        return Err(invalid());
    }
    Ok(())
}

fn check_stored_layout_bindings<C: FnMut() -> bool>(
    installed: &InstalledLanguage,
    image: &TheorySemanticImageV1,
    plans: &[Option<argument_plan::InstalledArgumentPlan>],
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledFltBindingError> {
    use argument_plan::SelectedArgumentComponents as Components;
    let invalid = || InstalledFltBindingError::InconsistentBinding("stored selected source layout");
    let grammar = &installed.language_core().grammar;
    for row in &image.stored_layouts {
        budget.charge(1, 0)?;
        let StoredLayoutOrigin::Authored {
            constructor,
            occurrence,
            production,
            rule,
        } = row.origin
        else {
            continue;
        };
        if argument_plan::legacy_layout_origin(installed, row, budget)?.is_some() {
            continue;
        }
        let alternatives = plans
            .get(constructor.0 as usize)
            .and_then(Option::as_ref)
            .ok_or_else(invalid)?;
        let mut selected = None;
        for alternative in &alternatives.alternatives {
            budget.charge(1, 0)?;
            if alternative.production == production.0 as usize
                && alternative.roster == Some(occurrence as usize)
                && alternative.rule == Some(rule)
                && alternative.engine
                    == row
                        .engine
                        .map(|(category, rule)| (usize::from(category), usize::from(rule)))
            {
                if selected.replace(alternative).is_some() {
                    return Err(invalid());
                }
            }
        }
        let selected = selected.ok_or_else(invalid)?;
        if selected.selected.len() != row.fields.len() {
            return Err(invalid());
        }
        for (index, (field, source)) in row.fields.iter().zip(&selected.selected).enumerate() {
            budget.charge(1, 0)?;
            if field.slot as usize != index
                || source.slot != index
                || field.shape.optional != source.shape.optional
            {
                return Err(invalid());
            }
            check_stored_field_shape(
                grammar,
                field,
                index,
                &source.shape,
                match source.components {
                    Components::Scope { multiple, .. } => Some(multiple),
                    Components::Value(_) => None,
                },
                budget,
            )?;
            let component = |coordinate: (usize, usize)| {
                selected
                    .inputs
                    .get(coordinate.0)
                    .and_then(|group| group.get(coordinate.1))
            };
            let argument = match source.components {
                Components::Value(coordinate) => {
                    component(coordinate).ok_or_else(invalid)?.argument
                },
                Components::Scope { binder, body, .. } => {
                    let binder = component(binder).ok_or_else(invalid)?;
                    let body = component(body).ok_or_else(invalid)?;
                    if binder.argument != body.argument {
                        return Err(invalid());
                    }
                    body.argument
                },
            };
            if let Some(ordinal) = field.argument_ordinal {
                if argument != field.nominal_sort.map(|sort| (ordinal as usize, sort)) {
                    return Err(invalid());
                }
            } else if field.nominal_sort.is_none() && argument.is_some() {
                return Err(invalid());
            }
        }
    }
    Ok(())
}

impl<'a> InstalledFltBindings<'a> {
    pub(crate) fn new<C: FnMut() -> bool>(
        installed: &'a InstalledLanguage,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Self, InstalledFltBindingError> {
        budget.charge(1, 0)?;
        let image = installed
            .semantic_image()
            .ok_or(InstalledFltBindingError::MissingSemanticImage)?;
        let language = installed.language_core();
        let grammar = &language.grammar;
        // Installation already validated this exact immutable pair. These
        // inexpensive shape guards protect indexed assembly, not a second
        // whole-image validation or a reconstructed semantic signature.
        // The shared projected compiler appends checked host signature entries
        // after the untouched guest prefix. The FLT adapter still binds only
        // that original guest prefix; host results use the kernel's typed
        // native view, never a fabricated guest grammar category.
        let roster_matches = if installed.projected_image().is_some() {
            image.sorts.len() >= language.theory.sorts.len()
                && image.constructors.len() >= language.theory.constructors.len()
        } else {
            image.sorts.len() == language.theory.sorts.len()
                && image.constructors.len() == language.theory.constructors.len()
        };
        if !roster_matches {
            return Err(InstalledFltBindingError::InconsistentBinding("source roster length"));
        }
        let mut category_to_sort =
            reserve_vector(grammar.categories.len(), IndexSlotKind::OptionalCoordinate, budget)?;
        category_to_sort.resize(grammar.categories.len(), None);
        let mut sort_to_category =
            reserve_vector(image.sorts.len(), IndexSlotKind::OptionalCoordinate, budget)?;
        sort_to_category.resize(image.sorts.len(), None);
        let mut names: HashMap<&str, &Category> =
            reserve_map(grammar.categories.len(), IndexSlotKind::CoordinatePair, budget)?;
        for category in &grammar.categories {
            budget.charge(category.name.len(), 0)?;
            match names.entry(category.name.as_str()) {
                Entry::Vacant(slot) => {
                    slot.insert(category);
                },
                Entry::Occupied(_) => {
                    return Err(InstalledFltBindingError::InconsistentBinding("category name"));
                },
            }
        }
        for (index, (sort, source)) in image.sorts.iter().zip(&language.theory.sorts).enumerate() {
            budget.charge(1, 0)?;
            if sort.id.0 as usize != index {
                return Err(InstalledFltBindingError::InconsistentBinding("sort coordinate"));
            }
            if let TheorySortKindImageV1::Syntax { .. } = &sort.kind {
                budget.charge(source.name.len(), 0)?;
                let category = names
                    .get(source.name.as_str())
                    .copied()
                    .ok_or(InstalledFltBindingError::InconsistentBinding("named syntax sort"))?;
                let slot = category_to_sort
                    .get_mut(category.id.0 as usize)
                    .ok_or(InstalledFltBindingError::InconsistentBinding("category coordinate"))?;
                if slot.is_some() {
                    return Err(InstalledFltBindingError::InconsistentBinding("category sort"));
                }
                *slot = Some(sort.id);
                sort_to_category[index] = Some(category);
            }
        }
        // Mirror the existing reflector's global ConstructorId -> label rule.
        // Production alternatives may repeat an identical binding. Do not size
        // an array from the maximum grammar constructor ID; the reservation is
        // made directly from the admitted production roster cardinality.
        let mut grammar_labels: HashMap<ConstructorId, &Production> =
            reserve_map(grammar.productions.len(), IndexSlotKind::CoordinatePair, budget)?;
        for production in &grammar.productions {
            budget.charge(1, 0)?;
            budget.charge(production.label.len(), 0)?;
            match grammar_labels.entry(production.constructor) {
                Entry::Vacant(slot) => {
                    slot.insert(production);
                },
                Entry::Occupied(slot) if slot.get().label != production.label => {
                    return Err(InstalledFltBindingError::ConflictingGrammarLabel(
                        production.constructor,
                    ));
                },
                Entry::Occupied(_) => {},
            }
        }
        let mut constructors =
            reserve_vector(image.constructors.len(), IndexSlotKind::CoordinatePair, budget)?;
        let mut forward =
            reserve_map(image.constructors.len(), IndexSlotKind::ForwardBinding, budget)?;
        // Exactly one entry per semantic constructor, never per production.
        // Source order supplies dense reverse coordinates; map iteration is
        // never used to assign IDs or to order any output.
        for (index, (signature, source)) in image
            .constructors
            .iter()
            .zip(&language.theory.constructors)
            .enumerate()
        {
            budget.charge(1, 0)?;
            budget.charge(source.name.len(), 0)?;
            if signature.id.0 as usize != index {
                return Err(InstalledFltBindingError::InconsistentBinding(
                    "constructor coordinate",
                ));
            }
            if let Some(binding) = signature.grammar {
                if is_reserved_reflect_label(&source.name) {
                    return Err(InstalledFltBindingError::ReservedConstructorLabel(signature.id));
                }
                let production = grammar_labels
                    .get(&binding.constructor)
                    .ok_or(InstalledFltBindingError::InconsistentBinding("grammar constructor"))?;
                if production.label != source.name || production.result != binding.category {
                    return Err(InstalledFltBindingError::InconsistentBinding(
                        "grammar label or category",
                    ));
                }
                if category_to_sort.get(binding.category.0 as usize)
                    != Some(&Some(signature.codomain))
                {
                    return Err(InstalledFltBindingError::InconsistentBinding(
                        "constructor result sort",
                    ));
                }
                match forward.entry((signature.codomain, source.name.as_str())) {
                    Entry::Vacant(slot) => {
                        slot.insert(signature.id);
                    },
                    Entry::Occupied(_) => {
                        return Err(InstalledFltBindingError::InconsistentBinding(
                            "reflected constructor key",
                        ));
                    },
                }
            } else if is_rewrite_graph_sort(image, signature.codomain) {
                // A derivation constructor of a rewrite graph has no grammar production. Its
                // values are reflected by label at the graph sort (ruling A3).
                if is_reserved_reflect_label(&source.name) {
                    return Err(InstalledFltBindingError::ReservedConstructorLabel(signature.id));
                }
                match forward.entry((signature.codomain, source.name.as_str())) {
                    Entry::Vacant(slot) => {
                        slot.insert(signature.id);
                    },
                    Entry::Occupied(_) => {
                        return Err(InstalledFltBindingError::InconsistentBinding(
                            "reflected derivation key",
                        ));
                    },
                }
            }
            constructors.push(InstalledFltConstructor { signature, label: &source.name });
        }
        // Changed on 2026-12-09 (F1R3Lang M1 gate G1, cluster A). The installed language retains
        // its argument plans, and each operation borrows them. Before this change each operation
        // built the plans and paid the whole action observation tariff from its own budget.
        let argument_plans = prepared_argument_plans(installed, &constructors)?;
        check_stored_layout_bindings(installed, image, &argument_plans, budget)?;
        Ok(Self {
            image,
            category_to_sort,
            sort_to_category,
            constructors,
            forward,
            argument_plans,
        })
    }

    fn selected_layouts(
        &self,
        constructor: TheoryConstructorId,
    ) -> Option<&[argument_plan::ArgumentAlternative]> {
        self.argument_plans
            .get(constructor.0 as usize)?
            .as_ref()
            .map(|plan| plan.alternatives.as_slice())
    }

    pub(crate) fn image(&self) -> &'a TheorySemanticImageV1 {
        self.image
    }

    pub(crate) fn sort_for_category<C: FnMut() -> bool>(
        &self,
        category: CategoryId,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Option<TheorySortId>, InstalledFltBindingError> {
        budget.charge(1, 0)?;
        Ok(self
            .category_to_sort
            .get(category.0 as usize)
            .copied()
            .flatten())
    }

    pub(crate) fn sort<C: FnMut() -> bool>(
        &self,
        expected: TheorySortId,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Option<InstalledFltSort<'a>>, InstalledFltBindingError> {
        budget.charge(1, 0)?;
        let Some(sort) = self
            .image
            .sorts
            .get(expected.0 as usize)
            .filter(|sort| sort.id == expected)
        else {
            return Ok(None);
        };
        Ok(Some(match &sort.kind {
            TheorySortKindImageV1::Syntax { literal } => {
                let category = self
                    .sort_to_category
                    .get(expected.0 as usize)
                    .copied()
                    .flatten()
                    .ok_or(InstalledFltBindingError::InconsistentBinding("syntax category"))?;
                InstalledFltSort::Syntax { category, literal: literal.as_ref() }
            },
            TheorySortKindImageV1::RewriteGraph { .. } => InstalledFltSort::Derivation,
            shape => InstalledFltSort::Unsupported(shape),
        }))
    }

    pub(crate) fn constructor<C: FnMut() -> bool>(
        &self,
        expected: TheorySortId,
        label: &str,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Option<InstalledFltConstructor<'a>>, InstalledFltBindingError> {
        budget.charge(1, 0)?;
        budget.charge(label.len(), 0)?;
        let Some(id) = self.forward.get(&(expected, label)) else {
            return Ok(None);
        };
        self.constructor_by_id(*id, budget)
    }

    pub(crate) fn constructor_by_id<C: FnMut() -> bool>(
        &self,
        id: TheoryConstructorId,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Option<InstalledFltConstructor<'a>>, InstalledFltBindingError> {
        budget.charge(1, 0)?;
        Ok(self
            .constructors
            .get(id.0 as usize)
            .filter(|entry| entry.signature.id == id)
            .copied())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum InstalledFltError {
    Binding(InstalledFltBindingError),
    Resource(DynamicReflectionError),
    Kernel(SemanticMatchUndetermined),
    Refuted(SemanticMatchRefutation),
    UnsupportedOrMalformed(&'static str),
}

impl From<InstalledFltBindingError> for InstalledFltError {
    fn from(error: InstalledFltBindingError) -> Self {
        Self::Binding(error)
    }
}

impl From<DynamicReflectionError> for InstalledFltError {
    fn from(error: DynamicReflectionError) -> Self {
        Self::Resource(error)
    }
}

impl From<SemanticMatchUndetermined> for InstalledFltError {
    fn from(error: SemanticMatchUndetermined) -> Self {
        Self::Kernel(error)
    }
}

/// One operation-scoped adapter for the exact immutable installed pair. This
/// object grants no rights: the service must authorize the installed handle
/// before constructing it, and validate transition receipts before publication.
pub(crate) struct InstalledFltAdapter<'a> {
    bindings: InstalledFltBindings<'a>,
    fingerprint: String,
}

/// The two borrowed traversals instantiate the same occurrence machine. A
/// child cursor schedules one occurrence at a time, without collecting an
/// intermediate instruction program or cloning any reflected subtree.
enum OccurrenceTask<'a, R> {
    Visit(&'a R, TheorySortId),
    Physical(&'a R, StoredFieldObligation),
    PhysicalChildren(&'a [R], StoredChildren<'a>),
    StoredMarker(StoredFieldHead, bool, usize),
    Children(&'a [R], &'a [TheorySortId]),
    MappedChildren(&'a [R], &'a argument_plan::WholeArguments, usize),
    Assemble(InstalledFltConstructor<'a>, usize),
    CompleteMarker(bool, usize),
    AssembleStored(StoredFieldHead, usize),
}

const TASK_SLOT_BYTES: usize = 34;
const REFLECTED_VALUE_SLOT_BYTES: usize = 9;
const CLASS_SLOT_BYTES: usize = 4;

#[derive(Clone, Copy)]
enum StoredChildren<'a> {
    Fields {
        layout: u32,
        slot: u32,
        value: bool,
    },
    Payload {
        tag: StoredPayloadTag,
        role: StoredPayloadRole,
        index: u32,
    },
    Nominal(TheorySortId),
    Sorts(&'a [TheorySortId]),
    Payloads(&'a [StoredPayloadRole]),
    PathMap {
        sort: TheorySortId,
        entry: TheorySortId,
        first: bool,
    },
}

impl<'a> StoredChildren<'a> {
    fn next(self) -> Result<(StoredFieldObligation, Self), InstalledFltError> {
        Ok(match self {
            Self::Fields { layout, slot, value } => (
                StoredFieldObligation::Field { layout, slot, value },
                Self::Fields {
                    layout,
                    slot: slot
                        .checked_add(1)
                        .ok_or(DynamicReflectionError::PayloadByteLimit)?,
                    value,
                },
            ),
            Self::Payload { tag, role, index } => (
                StoredFieldObligation::Payload(
                    tag.child_role(role, index as usize)
                        .ok_or(InstalledFltError::UnsupportedOrMalformed("payload field role"))?,
                ),
                Self::Payload {
                    tag,
                    role,
                    index: index
                        .checked_add(1)
                        .ok_or(DynamicReflectionError::PayloadByteLimit)?,
                },
            ),
            Self::Nominal(sort) => (StoredFieldObligation::Nominal(sort), self),
            Self::Sorts(sorts) => {
                let (sort, rest) = sorts
                    .split_first()
                    .ok_or(InstalledFltError::UnsupportedOrMalformed("stored child sorts"))?;
                (StoredFieldObligation::Nominal(*sort), Self::Sorts(rest))
            },
            Self::Payloads(roles) => {
                let (role, rest) = roles
                    .split_first()
                    .ok_or(InstalledFltError::UnsupportedOrMalformed("stored child roles"))?;
                (StoredFieldObligation::Payload(*role), Self::Payloads(rest))
            },
            Self::PathMap { sort, entry, first } => (
                StoredFieldObligation::Nominal(if first { sort } else { entry }),
                Self::PathMap { sort, entry, first: false },
            ),
        })
    }
}

fn push_stored_children<'a, R, C: FnMut() -> bool>(
    tasks: &mut OccurrenceBuffer<OccurrenceTask<'a, R>>,
    children: &'a [R],
    roles: StoredChildren<'a>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledFltError> {
    if let Some((child, rest)) = children.split_first() {
        let (role, later) = roles.next()?;
        push_occurrence(
            tasks,
            OccurrenceTask::PhysicalChildren(rest, later),
            TASK_SLOT_BYTES,
            budget,
        )?;
        push_occurrence(tasks, OccurrenceTask::Physical(child, role), TASK_SLOT_BYTES, budget)?;
    }
    Ok(())
}

fn reflected_stored_head(head: StoredFieldHead) -> Result<ReflectedStoredField, InstalledFltError> {
    Ok(match head {
        StoredFieldHead::Scope { multiple, arity, .. } => {
            ReflectedStoredField::Scope { multiple, arity }
        },
        StoredFieldHead::Bound { depth, slot, .. } => ReflectedStoredField::Bound { depth, slot },
        StoredFieldHead::Free { sort } => ReflectedStoredField::Free { sort },
        StoredFieldHead::Outer { layout, .. } => ReflectedStoredField::Outer { layout },
        StoredFieldHead::Optional { present } => ReflectedStoredField::Optional { present },
        StoredFieldHead::Payload(tag) => ReflectedStoredField::Payload(tag),
        StoredFieldHead::Collection { kind, .. } => ReflectedStoredField::Collection(kind),
        StoredFieldHead::Product { .. } => ReflectedStoredField::Product,
        StoredFieldHead::PathMapMode { mode, .. } => ReflectedStoredField::PathMapMode(mode),
    })
}

fn schedule_stored_input<'a, C: FnMut() -> bool>(
    tasks: &mut OccurrenceBuffer<OccurrenceTask<'a, Par>>,
    head: &mettail_rholang_codegen::ReflectedPositionalHead<'a>,
    stored: StoredFieldHead,
    roles: StoredChildren<'a>,
    base: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledFltError> {
    push_occurrence(tasks, OccurrenceTask::AssembleStored(stored, base), TASK_SLOT_BYTES, budget)?;
    push_occurrence(
        tasks,
        OccurrenceTask::StoredMarker(stored, head.ground(), base),
        TASK_SLOT_BYTES,
        budget,
    )?;
    push_occurrence(
        tasks,
        OccurrenceTask::PhysicalChildren(head.children(), roles),
        TASK_SLOT_BYTES,
        budget,
    )?;
    Ok(())
}

fn push_mapped_child<'a, R, C: FnMut() -> bool>(
    tasks: &mut OccurrenceBuffer<OccurrenceTask<'a, R>>,
    children: &'a [R],
    plan: &'a argument_plan::WholeArguments,
    cursor: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledFltError> {
    budget.charge(3, 0)?;
    if plan.sorts.len() != plan.ordinals.len() || cursor > plan.sorts.len() {
        return Err(InstalledFltError::UnsupportedOrMalformed("mapped child roster"));
    }
    if cursor == plan.sorts.len() {
        return Ok(());
    }
    budget.charge(3, 0)?;
    let sort = plan.sorts[cursor];
    let child = children
        .get(plan.ordinals[cursor])
        .ok_or(InstalledFltError::UnsupportedOrMalformed("mapped child ordinal"))?;
    push_occurrence(
        tasks,
        OccurrenceTask::MappedChildren(children, plan, cursor + 1),
        TASK_SLOT_BYTES,
        budget,
    )?;
    push_occurrence(tasks, OccurrenceTask::Visit(child, sort), TASK_SLOT_BYTES, budget)
}

impl<'a> InstalledFltAdapter<'a> {
    pub(crate) fn new<C: FnMut() -> bool>(
        installed: &'a InstalledLanguage,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Self, InstalledFltError> {
        let bindings = InstalledFltBindings::new(installed, budget)?;
        let owner_bytes = "mettail-grammar-core-v1:".len() + 64;
        budget.charge(owner_bytes, owner_bytes)?;
        let fingerprint = crate::language_install::grammar_fingerprint_label(
            installed.commitment().language_fingerprint,
        );
        Ok(Self { bindings, fingerprint })
    }

    /// Resolve the action's expected theory sort through the already checked
    /// named binding. Equal numeric sort/category coordinates are not assumed.
    pub(crate) fn input_category<C: FnMut() -> bool>(
        &self,
        sort: TheorySortId,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<CategoryId, InstalledFltError> {
        match self.bindings.sort(sort, budget)? {
            Some(InstalledFltSort::Syntax { category, .. }) => Ok(category.id),
            _ => Err(InstalledFltError::UnsupportedOrMalformed(
                "action input is not a bound syntax sort",
            )),
        }
    }

    /// Select an installed guest syntax category by its declared name. The
    /// returned sort is the checked semantic-image binding, not a numeric
    /// assumption about grammar and theory coordinate equality.
    pub(crate) fn select_category<C: FnMut() -> bool>(
        &self,
        name: &str,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<(CategoryId, TheorySortId), InstalledFltError> {
        let mut selected = None;
        for (index, category) in self.bindings.sort_to_category.iter().enumerate() {
            budget.charge(1, 0)?;
            if let Some(category) = category {
                if category.name == name {
                    let sort = TheorySortId(u32::try_from(index).map_err(|_| {
                        InstalledFltError::UnsupportedOrMalformed("category sort coordinate")
                    })?);
                    if selected.replace((category.id, sort)).is_some() {
                        return Err(InstalledFltError::UnsupportedOrMalformed(
                            "ambiguous display category",
                        ));
                    }
                }
            }
        }
        selected.ok_or(InstalledFltError::UnsupportedOrMalformed("unknown display category"))
    }

    /// The category and the sort of the constructor at the root of `par`, a
    /// reflected term of this language. An unclaimed top-level FLT of a v4
    /// lookahead request takes this category (record 14837, owner answer
    /// OQ1). The result is `None` unless exactly one syntax sort has a
    /// constructor with the root label. A root with a stored-field or native
    /// label, or a label that two syntax sorts share, needs an explicit claim.
    pub(crate) fn root_category<C: FnMut() -> bool>(
        &self,
        par: &Par,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Option<(CategoryId, TheorySortId)>, InstalledFltError> {
        let context = ReflectedPositionalContext::new(&self.fingerprint, budget)?;
        let Some(head) = context.head(par, budget)? else {
            return Ok(None);
        };
        budget.charge(head.label().len(), 0)?;
        let mut selected = None;
        for (index, category) in self.bindings.sort_to_category.iter().enumerate() {
            budget.charge(1, 0)?;
            let Some(category) = category else {
                continue;
            };
            let sort = TheorySortId(u32::try_from(index).map_err(|_| {
                InstalledFltError::UnsupportedOrMalformed("category sort coordinate")
            })?);
            if self
                .bindings
                .constructor(sort, head.label(), budget)?
                .is_some()
                && selected.replace((category.id, sort)).is_some()
            {
                return Ok(None);
            }
        }
        Ok(selected)
    }

    pub(crate) fn to_kernel<C: FnMut() -> bool>(
        &self,
        par: &Par,
        category: CategoryId,
        limits: SemanticInputLimits,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<SemanticTransitionInput, InstalledFltError> {
        let sort = self
            .bindings
            .sort_for_category(category, budget)?
            .ok_or(InstalledFltError::UnsupportedOrMalformed("unbound input category"))?;
        self.to_kernel_at_sort(par, sort, limits, budget)
    }

    pub(crate) fn to_kernel_at_sort<C: FnMut() -> bool>(
        &self,
        par: &Par,
        sort: TheorySortId,
        limits: SemanticInputLimits,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<SemanticTransitionInput, InstalledFltError> {
        let context = ReflectedPositionalContext::new(&self.fingerprint, budget)?;
        // Fresh add-only coordinates must not overflow UnionFind's u32 IDs.
        let mut graph = EGraph::with_config(EGraphConfig {
            max_nodes: limits.nodes.min(u32::MAX as usize),
        });
        let mut tasks = OccurrenceBuffer::new();
        let mut values = OccurrenceBuffer::new();
        let mut markers = OccurrenceBuffer::new();
        push_occurrence(&mut tasks, OccurrenceTask::Visit(par, sort), TASK_SLOT_BYTES, budget)?;
        while let Some(task) = tasks.pop() {
            budget.charge(1, 0)?;
            match task {
                OccurrenceTask::Visit(par, sort) => {
                    let head = context.head(par, budget)?.ok_or(
                        InstalledFltError::UnsupportedOrMalformed("noncanonical closed FLT head"),
                    )?;
                    budget.charge(head.label().len(), 0)?;
                    if let Some(field) = ReflectedStoredField::decode(head.label()) {
                        if field
                            .child_count()
                            .is_some_and(|count| count != head.children().len())
                        {
                            return Err(InstalledFltError::UnsupportedOrMalformed(
                                "stored field arity",
                            ));
                        }
                        match field {
                            ReflectedStoredField::Free { sort: actual } => {
                                if actual != sort {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored free sort",
                                    ));
                                }
                                schedule_stored_input(
                                    &mut tasks,
                                    &head,
                                    StoredFieldHead::Free { sort },
                                    StoredChildren::Payloads(&[
                                        StoredPayloadRole::Value(StoredPayloadAtom::U64),
                                        StoredPayloadRole::Optional(StoredPayloadAtom::Text),
                                    ]),
                                    values.len(),
                                    budget,
                                )?;
                            },
                            ReflectedStoredField::Scope { multiple, arity } => {
                                let Some(InstalledFltSort::Unsupported(
                                    TheorySortKindImageV1::Function {
                                        codomain,
                                        multiple: declared_multiple,
                                        ..
                                    },
                                )) = self.bindings.sort(sort, budget)?
                                else {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored scope sort",
                                    ));
                                };
                                if multiple != *declared_multiple || (!multiple && arity != 1) {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored scope shape",
                                    ));
                                }
                                let body_sort = *codomain;
                                let base = values.len();
                                push_occurrence(
                                    &mut tasks,
                                    OccurrenceTask::AssembleStored(
                                        StoredFieldHead::Scope { sort, multiple, arity },
                                        base,
                                    ),
                                    TASK_SLOT_BYTES,
                                    budget,
                                )?;
                                push_occurrence(
                                    &mut tasks,
                                    OccurrenceTask::CompleteMarker(head.ground(), base),
                                    TASK_SLOT_BYTES,
                                    budget,
                                )?;
                                push_occurrence(
                                    &mut tasks,
                                    OccurrenceTask::Visit(&head.children()[0], body_sort),
                                    TASK_SLOT_BYTES,
                                    budget,
                                )?;
                            },
                            ReflectedStoredField::Outer { layout } => {
                                budget.charge(1, 0)?;
                                let row = self
                                    .bindings
                                    .image
                                    .stored_layouts
                                    .get(layout as usize)
                                    .filter(|row| {
                                        row.result_sort == sort
                                            && row.fields.len() == head.children().len()
                                    })
                                    .ok_or(InstalledFltError::UnsupportedOrMalformed(
                                        "stored layout row",
                                    ))?;
                                budget.charge(row.fields.len(), 0)?;
                                schedule_stored_input(
                                    &mut tasks,
                                    &head,
                                    StoredFieldHead::Outer { sort, layout },
                                    StoredChildren::Fields { layout, slot: 0, value: false },
                                    values.len(),
                                    budget,
                                )?;
                            },
                            ReflectedStoredField::Payload(tag) => {
                                budget.charge(1, 0)?;
                                if !matches!(self.bindings.image.sorts.get(sort.0 as usize).map(|sort| &sort.kind),
                                    Some(TheorySortKindImageV1::Opaque { abi }) if abi == "mettail:guard-value/1")
                                {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored predicate sort",
                                    ));
                                }
                                let role = StoredPayloadRole::Value(StoredPayloadAtom::Predicate);
                                if !tag.accepts(role, head.children().len()) {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored predicate record",
                                    ));
                                }
                                schedule_stored_input(
                                    &mut tasks,
                                    &head,
                                    StoredFieldHead::Payload(tag),
                                    StoredChildren::Payload { tag, role, index: 0 },
                                    values.len(),
                                    budget,
                                )?;
                            },
                            ReflectedStoredField::Collection(kind) => {
                                budget.charge(1, 0)?;
                                let Some(TheorySortKindImageV1::Collection {
                                    kind: expected,
                                    key,
                                    element,
                                }) = self
                                    .bindings
                                    .image
                                    .sorts
                                    .get(sort.0 as usize)
                                    .map(|sort| &sort.kind)
                                else {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored collection sort",
                                    ));
                                };
                                if kind != *expected {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored collection kind",
                                    ));
                                }
                                let roles = if kind == CollectionKind::PathMap {
                                    let marker = head.children().first().ok_or(
                                        InstalledFltError::UnsupportedOrMalformed(
                                            "pathmap mode missing",
                                        ),
                                    )?;
                                    let marker = context.head(marker, budget)?.ok_or(
                                        InstalledFltError::UnsupportedOrMalformed(
                                            "pathmap mode head",
                                        ),
                                    )?;
                                    budget.charge(marker.label().len(), 0)?;
                                    let Some(ReflectedStoredField::PathMapMode(mode)) =
                                        ReflectedStoredField::decode(marker.label())
                                    else {
                                        return Err(InstalledFltError::UnsupportedOrMalformed(
                                            "pathmap mode",
                                        ));
                                    };
                                    let entry = if mode == PathMapModeV1::Set {
                                        key.ok_or(InstalledFltError::UnsupportedOrMalformed(
                                            "pathmap key sort",
                                        ))?
                                    } else {
                                        *element
                                    };
                                    StoredChildren::PathMap { sort, entry, first: true }
                                } else {
                                    StoredChildren::Nominal(*element)
                                };
                                schedule_stored_input(
                                    &mut tasks,
                                    &head,
                                    StoredFieldHead::Collection { sort, element: *element, kind },
                                    roles,
                                    values.len(),
                                    budget,
                                )?;
                            },
                            ReflectedStoredField::Product => {
                                budget.charge(1, 0)?;
                                let Some(TheorySortKindImageV1::Product { factors }) = self
                                    .bindings
                                    .image
                                    .sorts
                                    .get(sort.0 as usize)
                                    .map(|sort| &sort.kind)
                                else {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored product sort",
                                    ));
                                };
                                if factors.len() != head.children().len() {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored product width",
                                    ));
                                }
                                schedule_stored_input(
                                    &mut tasks,
                                    &head,
                                    StoredFieldHead::Product { sort },
                                    StoredChildren::Sorts(factors),
                                    values.len(),
                                    budget,
                                )?;
                            },
                            ReflectedStoredField::PathMapMode(mode) => {
                                budget.charge(1, 0)?;
                                if !matches!(
                                    self.bindings
                                        .image
                                        .sorts
                                        .get(sort.0 as usize)
                                        .map(|sort| &sort.kind),
                                    Some(TheorySortKindImageV1::Collection {
                                        kind: CollectionKind::PathMap,
                                        ..
                                    })
                                ) {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "pathmap mode sort",
                                    ));
                                }
                                schedule_stored_input(
                                    &mut tasks,
                                    &head,
                                    StoredFieldHead::PathMapMode { sort, mode },
                                    StoredChildren::Nominal(sort),
                                    values.len(),
                                    budget,
                                )?;
                            },
                            ReflectedStoredField::Optional { .. } => {
                                return Err(InstalledFltError::UnsupportedOrMalformed(
                                    "optional without field",
                                ))
                            },
                            ReflectedStoredField::Bound { depth, slot } => {
                                if head.stored_field(&[]) != Some(field) {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored bound marker",
                                    ));
                                }
                                let stored = StoredFieldHead::Bound { sort, depth, slot };
                                let root = insert_encoded_kernel_node(
                                    &mut graph,
                                    stored.fresh_node_payload_bytes(0)?,
                                    || stored.encode(),
                                    &mut values,
                                    0,
                                    None,
                                    budget,
                                )?;
                                push_occurrence(&mut values, root, CLASS_SLOT_BYTES, budget)?;
                                push_occurrence(&mut markers, false, 1, budget)?;
                            },
                        }
                        continue;
                    }
                    let literal = self.node_literal(sort, budget)?;
                    match self.bindings.constructor(sort, head.label(), budget)? {
                        Some(binding) => {
                            budget.charge(1, 0)?;
                            let plan = self
                                .bindings
                                .argument_plans
                                .get(binding.signature.id.0 as usize)
                                .and_then(Option::as_ref);
                            let sorts = match plan {
                                Some(plan) => {
                                    &plan
                                        .whole
                                        .as_ref()
                                        .ok_or(InstalledFltError::UnsupportedOrMalformed(
                                            "authored field carrier",
                                        ))?
                                        .sorts
                                },
                                None => &binding.signature.domain,
                            };
                            if sorts.len() != head.children().len() {
                                return Err(InstalledFltError::UnsupportedOrMalformed(
                                    "constructor arity",
                                ));
                            }
                            push_occurrence(
                                &mut tasks,
                                OccurrenceTask::Assemble(binding, values.len()),
                                TASK_SLOT_BYTES,
                                budget,
                            )?;
                            push_occurrence(
                                &mut tasks,
                                OccurrenceTask::CompleteMarker(head.ground(), values.len()),
                                TASK_SLOT_BYTES,
                                budget,
                            )?;
                            push_occurrence(
                                &mut tasks,
                                OccurrenceTask::Children(head.children(), sorts),
                                TASK_SLOT_BYTES,
                                budget,
                            )?;
                        },
                        None => {
                            if !head.children().is_empty() {
                                return Err(InstalledFltError::UnsupportedOrMalformed(
                                    "native arity",
                                ));
                            }
                            let mut decoded = decode_dynamic_native_label(head.label(), budget)?;
                            let value = match (literal, decoded.as_mut()) {
                                (
                                    Some(TheoryLiteralCarrierV1::String),
                                    Some(DynamicValue::Text(text)),
                                ) => TheoryLiteralV1::String(std::mem::take(text)),
                                (
                                    Some(TheoryLiteralCarrierV1::Integer),
                                    Some(DynamicValue::Integer(value)),
                                ) => TheoryLiteralV1::Integer(*value),
                                (
                                    Some(TheoryLiteralCarrierV1::Boolean),
                                    Some(DynamicValue::Boolean(value)),
                                ) => TheoryLiteralV1::Boolean(*value),
                                _ => {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "native literal carrier",
                                    ))
                                },
                            };
                            let root = insert_kernel_node(
                                &mut graph,
                                &TheoryImageOperatorV1::Literal { sort, value },
                                &mut values,
                                0,
                                None,
                                budget,
                            )?;
                            push_occurrence(&mut values, root, CLASS_SLOT_BYTES, budget)?;
                            push_occurrence(&mut markers, true, 1, budget)?;
                        },
                    }
                },
                OccurrenceTask::Physical(par, obligation) => {
                    budget.charge(1, 0)?;
                    match obligation {
                        StoredFieldObligation::Nominal(sort) => {
                            push_occurrence(
                                &mut tasks,
                                OccurrenceTask::Visit(par, sort),
                                TASK_SLOT_BYTES,
                                budget,
                            )?;
                        },
                        StoredFieldObligation::Field { layout, slot, value } => {
                            let field = self
                                .bindings
                                .image
                                .stored_layouts
                                .get(layout as usize)
                                .and_then(|row| row.fields.get(slot as usize))
                                .filter(|field| field.slot == slot)
                                .ok_or(InstalledFltError::UnsupportedOrMalformed(
                                    "stored field coordinate",
                                ))?;
                            if field.shape.optional && !value {
                                let head = context.head(par, budget)?.ok_or(
                                    InstalledFltError::UnsupportedOrMalformed(
                                        "stored optional head",
                                    ),
                                )?;
                                budget.charge(head.label().len(), 0)?;
                                let Some(ReflectedStoredField::Optional { present }) =
                                    ReflectedStoredField::decode(head.label())
                                else {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored optional presence",
                                    ));
                                };
                                if head.children().len() != usize::from(present) {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored optional width",
                                    ));
                                }
                                let stored = StoredFieldHead::Optional { present };
                                push_occurrence(
                                    &mut tasks,
                                    OccurrenceTask::AssembleStored(stored, values.len()),
                                    TASK_SLOT_BYTES,
                                    budget,
                                )?;
                                push_occurrence(
                                    &mut tasks,
                                    OccurrenceTask::StoredMarker(
                                        stored,
                                        head.ground(),
                                        values.len(),
                                    ),
                                    TASK_SLOT_BYTES,
                                    budget,
                                )?;
                                if present {
                                    push_occurrence(
                                        &mut tasks,
                                        OccurrenceTask::Physical(
                                            &head.children()[0],
                                            StoredFieldObligation::Field {
                                                layout,
                                                slot,
                                                value: true,
                                            },
                                        ),
                                        TASK_SLOT_BYTES,
                                        budget,
                                    )?;
                                }
                            } else {
                                let next = stored_field_value_obligation(
                                    self.bindings.image,
                                    layout,
                                    slot,
                                )?;
                                push_occurrence(
                                    &mut tasks,
                                    OccurrenceTask::Physical(par, next),
                                    TASK_SLOT_BYTES,
                                    budget,
                                )?;
                            }
                        },
                        StoredFieldObligation::Scope(sort) => {
                            let head = context.head(par, budget)?.ok_or(
                                InstalledFltError::UnsupportedOrMalformed("stored scope head"),
                            )?;
                            budget.charge(head.label().len(), 0)?;
                            if !matches!(
                                ReflectedStoredField::decode(head.label()),
                                Some(ReflectedStoredField::Scope { .. })
                            ) {
                                return Err(InstalledFltError::UnsupportedOrMalformed(
                                    "stored scope field kind",
                                ));
                            }
                            push_occurrence(
                                &mut tasks,
                                OccurrenceTask::Visit(par, sort),
                                TASK_SLOT_BYTES,
                                budget,
                            )?;
                        },
                        StoredFieldObligation::Collection(sort, kind) => {
                            let head = context.head(par, budget)?.ok_or(
                                InstalledFltError::UnsupportedOrMalformed(
                                    "stored collection field head",
                                ),
                            )?;
                            budget.charge(head.label().len(), 0)?;
                            if ReflectedStoredField::decode(head.label())
                                != Some(ReflectedStoredField::Collection(kind))
                            {
                                return Err(InstalledFltError::UnsupportedOrMalformed(
                                    "stored collection field kind",
                                ));
                            }
                            push_occurrence(
                                &mut tasks,
                                OccurrenceTask::Visit(par, sort),
                                TASK_SLOT_BYTES,
                                budget,
                            )?;
                        },
                        StoredFieldObligation::Payload(role) => {
                            let head = context
                                .head(par, budget)?
                                .ok_or(InstalledFltError::UnsupportedOrMalformed("payload head"))?;
                            budget.charge(head.label().len(), 0)?;
                            if let Some(ReflectedStoredField::Payload(tag)) =
                                ReflectedStoredField::decode(head.label())
                            {
                                if !tag.accepts(role, head.children().len()) {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "payload record width or role",
                                    ));
                                }
                                schedule_stored_input(
                                    &mut tasks,
                                    &head,
                                    StoredFieldHead::Payload(tag),
                                    StoredChildren::Payload { tag, role, index: 0 },
                                    values.len(),
                                    budget,
                                )?;
                            } else {
                                if !head.children().is_empty() || !head.ground() {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "payload scalar shape",
                                    ));
                                }
                                let mut decoded =
                                    decode_dynamic_native_label(head.label(), budget)?;
                                let value = match decoded.as_mut() {
                                    Some(DynamicValue::Text(text)) => {
                                        TheoryLiteralV1::String(std::mem::take(text))
                                    },
                                    Some(DynamicValue::Integer(value)) => {
                                        TheoryLiteralV1::Integer(*value)
                                    },
                                    Some(DynamicValue::Boolean(value)) => {
                                        TheoryLiteralV1::Boolean(*value)
                                    },
                                    _ => {
                                        return Err(InstalledFltError::UnsupportedOrMalformed(
                                            "payload scalar carrier",
                                        ))
                                    },
                                };
                                let borrowed = match &value {
                                    TheoryLiteralV1::String(text) => {
                                        RuntimeLiteralRef::String(text)
                                    },
                                    TheoryLiteralV1::Integer(value) => {
                                        RuntimeLiteralRef::Integer(*value)
                                    },
                                    TheoryLiteralV1::Boolean(value) => {
                                        RuntimeLiteralRef::Boolean(*value)
                                    },
                                    _ => unreachable!(),
                                };
                                if !stored_scalar_matches(role, borrowed) {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "payload scalar role",
                                    ));
                                }
                                let root = insert_encoded_kernel_node(
                                    &mut graph,
                                    stored_scalar_node_payload_bytes(&value)?,
                                    || encode_stored_scalar(&value),
                                    &mut values,
                                    0,
                                    None,
                                    budget,
                                )?;
                                push_occurrence(&mut values, root, CLASS_SLOT_BYTES, budget)?;
                                push_occurrence(&mut markers, true, 1, budget)?;
                            }
                        },
                    }
                },
                OccurrenceTask::PhysicalChildren(children, roles) => {
                    push_stored_children(&mut tasks, children, roles, budget)?;
                },
                OccurrenceTask::StoredMarker(stored, expected, base) => {
                    if markers.len() != values.len() || base > markers.len() {
                        return Err(InstalledFltError::UnsupportedOrMalformed(
                            "stored marker frame",
                        ));
                    }
                    let mut actual = true;
                    for marker in &markers.as_slice()[base..] {
                        budget.charge(1, 0)?;
                        actual &= *marker;
                    }
                    if matches!(
                        stored,
                        StoredFieldHead::Bound { .. }
                            | StoredFieldHead::Payload(StoredPayloadTag::SelectorBound)
                    ) {
                        actual = false;
                    }
                    if actual != expected {
                        return Err(InstalledFltError::UnsupportedOrMalformed(
                            "stored hereditary marker",
                        ));
                    }
                    drop(markers.drain(base..));
                    push_occurrence(&mut markers, actual, 1, budget)?;
                },
                OccurrenceTask::CompleteMarker(expected, base) => {
                    if markers.len() != values.len() || base > markers.len() {
                        return Err(InstalledFltError::UnsupportedOrMalformed(
                            "input marker frame",
                        ));
                    }
                    let mut ground = true;
                    for marker in &markers.as_slice()[base..] {
                        budget.charge(1, 0)?;
                        ground &= *marker;
                    }
                    if ground != expected {
                        return Err(InstalledFltError::UnsupportedOrMalformed(
                            "input hereditary marker",
                        ));
                    }
                    drop(markers.drain(base..));
                    push_occurrence(&mut markers, ground, 1, budget)?;
                },
                OccurrenceTask::AssembleStored(stored, base) => {
                    let degree = values.len().checked_sub(base).ok_or(
                        InstalledFltError::UnsupportedOrMalformed("stored assembly frame"),
                    )?;
                    if reflected_stored_head(stored)?
                        .child_count()
                        .is_some_and(|width| width != degree)
                    {
                        return Err(InstalledFltError::UnsupportedOrMalformed(
                            "stored assembly width",
                        ));
                    }
                    let root = insert_encoded_kernel_node(
                        &mut graph,
                        stored.fresh_node_payload_bytes(degree)?,
                        || stored.encode(),
                        &mut values,
                        degree,
                        None,
                        budget,
                    )?;
                    push_occurrence(&mut values, root, CLASS_SLOT_BYTES, budget)?;
                },
                OccurrenceTask::Children(children, sorts) => {
                    match (children.split_first(), sorts.split_first()) {
                        (None, None) => {},
                        (Some((child, rest)), Some((sort, later))) => {
                            push_occurrence(
                                &mut tasks,
                                OccurrenceTask::Children(rest, later),
                                TASK_SLOT_BYTES,
                                budget,
                            )?;
                            push_occurrence(
                                &mut tasks,
                                OccurrenceTask::Visit(child, *sort),
                                TASK_SLOT_BYTES,
                                budget,
                            )?;
                        },
                        _ => {
                            return Err(InstalledFltError::UnsupportedOrMalformed(
                                "child sort roster",
                            ))
                        },
                    }
                },
                OccurrenceTask::MappedChildren(children, plan, cursor) => {
                    push_mapped_child(&mut tasks, children, plan, cursor, budget)?;
                },
                OccurrenceTask::Assemble(binding, base) => {
                    budget.charge(1, 0)?;
                    let plan = self
                        .bindings
                        .argument_plans
                        .get(binding.signature.id.0 as usize)
                        .and_then(Option::as_ref);
                    let whole = match plan {
                        Some(plan) => Some(plan.whole.as_ref().ok_or(
                            InstalledFltError::UnsupportedOrMalformed("authored field carrier"),
                        )?),
                        None => None,
                    };
                    let arity =
                        whole.map_or(binding.signature.domain.len(), |plan| plan.sorts.len());
                    if values.len().checked_sub(base) != Some(arity) {
                        return Err(InstalledFltError::UnsupportedOrMalformed(
                            "input assembly frame",
                        ));
                    }
                    let root = insert_kernel_node(
                        &mut graph,
                        &TheoryImageOperatorV1::Constructor(binding.signature.id),
                        &mut values,
                        arity,
                        whole
                            .map(|plan| (plan.ordinals.as_slice(), binding.signature.domain.len())),
                        budget,
                    )?;
                    push_occurrence(&mut values, root, CLASS_SLOT_BYTES, budget)?;
                },
            }
        }
        let [root] = values.as_slice() else {
            return Err(InstalledFltError::UnsupportedOrMalformed("input root cardinality"));
        };
        if markers.len() != 1 {
            return Err(InstalledFltError::UnsupportedOrMalformed("input marker cardinality"));
        }
        let decision = budget.run_accounted_stage(|remaining, cancel| {
            SemanticTransitionInput::admit_accounted(
                graph,
                *root,
                SemanticInputLimits {
                    work: limits.work.min(remaining),
                    ..limits
                },
                cancel,
            )
        })?;
        let input = match decision {
            SemanticInputDecision::Proven(input) => input,
            SemanticInputDecision::Refuted(reason) => {
                return Err(InstalledFltError::Refuted(reason))
            },
            SemanticInputDecision::Undetermined { reason, .. } => return Err(reason.into()),
        };
        let typed_work = limits
            .work
            .checked_sub(input.admission_work())
            .ok_or(DynamicReflectionError::WorkLimit)?;
        budget.run_accounted_stage(|remaining, cancel| {
            validate_ground_term_accounted(
                self.bindings.image(),
                input.egraph(),
                input.root(),
                sort,
                SemanticInputLimits {
                    work: typed_work.min(remaining),
                    ..limits
                },
                0,
                cancel,
            )
        })??;
        Ok(input)
    }

    /// Select the exact native String carrier for an admitted ground String
    /// leaf; otherwise use the derived one-way structural presentation. These
    /// are disjoint checked cases, not a blanket conversion of a private name.
    pub(crate) fn project_admitted_display<C: FnMut() -> bool>(
        &self,
        input: &SemanticTransitionInput,
        expected_sort: TheorySortId,
        output_limit: usize,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<String, InstalledFltError> {
        if self.syntax_literal(expected_sort, budget)? == Some(&TheoryLiteralCarrierV1::String) {
            let view = budget.run_accounted_stage(|remaining, cancel| {
                let mut used = 0;
                let result = theory_positional_native_view(
                    self.bindings.image(),
                    input.egraph(),
                    input.root(),
                    expected_sort,
                    &mut used,
                    remaining,
                    cancel,
                );
                (result, used)
            })??;
            if let Some(TheoryPositionalNativeView::Literal {
                value: RuntimeLiteralRef::String(text),
                ..
            }) = view
            {
                if text.len() > output_limit {
                    return Err(InstalledFltError::Kernel(
                        SemanticMatchUndetermined::OutputLimitExceeded,
                    ));
                }
                budget.charge(text.len(), text.len())?;
                let mut output = String::new();
                output
                    .try_reserve_exact(text.len())
                    .map_err(|_| DynamicReflectionError::AllocationFailed)?;
                output.push_str(text);
                return Ok(output);
            }
        }
        self.render_admitted_sexpr(input, expected_sort, output_limit, budget)
    }

    /// Render one already admitted FLT occurrence as a canonical structural
    /// S-expression. The root is owned by `SemanticTransitionInput`; callers
    /// cannot pass an unadmitted e-graph or an arbitrary reflected private name.
    /// This is a one-way display projection, never a guest String coercion.
    pub(crate) fn render_admitted_sexpr<C: FnMut() -> bool>(
        &self,
        input: &SemanticTransitionInput,
        expected_sort: TheorySortId,
        output_limit: usize,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<String, InstalledFltError> {
        let mut rendered = String::new();
        let mut tasks = OccurrenceBuffer::new();
        push_occurrence(
            &mut tasks,
            SExprTask::Visit(input.root(), expected_sort),
            TASK_SLOT_BYTES,
            budget,
        )?;
        while let Some(task) = tasks.pop() {
            budget.charge(1, 0)?;
            match task {
                SExprTask::Static(text) => append_sexpr(&mut rendered, text, output_limit, budget)?,
                SExprTask::Visit(class, sort) => {
                    self.syntax_literal(sort, budget)?;
                    let view = budget
                        .run_accounted_stage(|remaining, cancel| {
                            let mut used = 0;
                            let result = theory_positional_native_view(
                                self.bindings.image(),
                                input.egraph(),
                                class,
                                sort,
                                &mut used,
                                remaining,
                                cancel,
                            );
                            (result, used)
                        })??
                        .ok_or(InstalledFltError::UnsupportedOrMalformed(
                            "checked display term has no positional/native view",
                        ))?;
                    match view {
                        TheoryPositionalNativeView::Constructor { signature, children } => {
                            if children.len() != signature.domain.len() {
                                return Err(InstalledFltError::UnsupportedOrMalformed(
                                    "checked display constructor arity",
                                ));
                            }
                            let binding = self
                                .bindings
                                .constructor_by_id(signature.id, budget)?
                                .filter(|binding| binding.signature.grammar.is_some())
                                .ok_or(InstalledFltError::UnsupportedOrMalformed(
                                    "checked display constructor has no label",
                                ))?;
                            append_sexpr(&mut rendered, "(", output_limit, budget)?;
                            append_sexpr_symbol(
                                &mut rendered,
                                binding.label,
                                output_limit,
                                budget,
                            )?;
                            push_occurrence(
                                &mut tasks,
                                SExprTask::Static(")"),
                                TASK_SLOT_BYTES,
                                budget,
                            )?;
                            for (child, child_sort) in children.iter().zip(&signature.domain).rev()
                            {
                                push_occurrence(
                                    &mut tasks,
                                    SExprTask::Visit(*child, *child_sort),
                                    TASK_SLOT_BYTES,
                                    budget,
                                )?;
                                push_occurrence(
                                    &mut tasks,
                                    SExprTask::Static(" "),
                                    TASK_SLOT_BYTES,
                                    budget,
                                )?;
                            }
                        },
                        TheoryPositionalNativeView::Literal { value, .. } => match value {
                            RuntimeLiteralRef::String(text) => {
                                append_sexpr_quoted(&mut rendered, text, output_limit, budget)?;
                            },
                            RuntimeLiteralRef::Integer(value) => {
                                append_sexpr(
                                    &mut rendered,
                                    &value.to_string(),
                                    output_limit,
                                    budget,
                                )?;
                            },
                            RuntimeLiteralRef::Boolean(value) => {
                                append_sexpr(
                                    &mut rendered,
                                    if value { "true" } else { "false" },
                                    output_limit,
                                    budget,
                                )?;
                            },
                            RuntimeLiteralRef::BigInt(bytes) => {
                                append_sexpr(&mut rendered, "(BigInt ", output_limit, budget)?;
                                append_sexpr_hex(&mut rendered, bytes, output_limit, budget)?;
                                append_sexpr(&mut rendered, ")", output_limit, budget)?;
                            },
                            RuntimeLiteralRef::BigRat { numerator, denominator } => {
                                append_sexpr(&mut rendered, "(BigRat ", output_limit, budget)?;
                                append_sexpr_hex(&mut rendered, numerator, output_limit, budget)?;
                                append_sexpr(&mut rendered, " ", output_limit, budget)?;
                                append_sexpr_hex(&mut rendered, denominator, output_limit, budget)?;
                                append_sexpr(&mut rendered, ")", output_limit, budget)?;
                            },
                            RuntimeLiteralRef::FixedPoint { unscaled, scale } => {
                                append_sexpr(&mut rendered, "(FixedPoint ", output_limit, budget)?;
                                append_sexpr_hex(&mut rendered, unscaled, output_limit, budget)?;
                                append_sexpr(&mut rendered, " ", output_limit, budget)?;
                                append_sexpr(
                                    &mut rendered,
                                    &scale.to_string(),
                                    output_limit,
                                    budget,
                                )?;
                                append_sexpr(&mut rendered, ")", output_limit, budget)?;
                            },
                            // The S-expression display has no form for these
                            // literals; they keep the refusal that they had
                            // when the view did not decode them.
                            RuntimeLiteralRef::Bytes(_)
                            | RuntimeLiteralRef::FloatBits(_)
                            | RuntimeLiteralRef::Unit => {
                                return Err(InstalledFltError::UnsupportedOrMalformed(
                                    "checked display term has no positional/native view",
                                ));
                            },
                        },
                        // The S-expression display has no form for these views;
                        // they keep the refusal that they had when the view did
                        // not decode them.
                        TheoryPositionalNativeView::Collection { .. }
                        | TheoryPositionalNativeView::Product { .. } => {
                            return Err(InstalledFltError::UnsupportedOrMalformed(
                                "checked display term has no positional/native view",
                            ));
                        },
                    }
                },
            }
        }
        Ok(rendered)
    }

    /// Reconstruct all original kernel results under one allowance. No sorting,
    /// filtering, deduplication, or new admission pass occurs here. The private
    /// bundle graph supplies the admitted acyclic projection; each output sort
    /// and each repeated child occurrence is still checked explicitly.
    pub(crate) fn reflect_transitions<C: FnMut() -> bool>(
        &self,
        bundle: &ProvenSemanticTransitions,
        expected_sort: TheorySortId,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Vec<Par>, InstalledFltError> {
        self.reflect_roots(
            bundle.egraph(),
            bundle
                .transitions
                .iter()
                .map(|transition| (transition.output, transition.output_sort)),
            bundle.transitions.len(),
            expected_sort,
            budget,
        )
    }

    /// Reflect every complete one-step proof occurrence, including duplicate
    /// target terms, through the established positional reconstruction path.
    /// No guest-specific renderer or re-parser is introduced for lookahead.
    pub(crate) fn reflect_rewrite_steps<C: FnMut() -> bool>(
        &self,
        bundle: &ProvenSemanticRewriteSteps,
        expected_sort: TheorySortId,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Vec<Par>, InstalledFltError> {
        self.reflect_roots(
            bundle.egraph(),
            bundle
                .occurrences
                .iter()
                .map(|occurrence| (occurrence.output, occurrence.output_sort)),
            bundle.occurrences.len(),
            expected_sort,
            budget,
        )
    }

    /// Reflect only terminal-admitted relation occurrences, in their
    /// original kernel order. The selection is checked before any result is
    /// exposed; no first-result or top-k choice is made here.
    pub(crate) fn reflect_relation_selected<C: FnMut() -> bool>(
        &self,
        bundle: &ProvenSemanticRelationNormalForms,
        indices: &[usize],
        expected_sort: TheorySortId,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Vec<Par>, InstalledFltError> {
        let forms = bundle.normal_forms();
        let mut last = None;
        for &index in indices {
            budget.charge(1, 0)?;
            if index >= forms.len() || last.is_some_and(|previous| previous >= index) {
                return Err(InstalledFltError::UnsupportedOrMalformed(
                    "relation selection is not an ordered subroster",
                ));
            }
            last = Some(index);
        }
        self.reflect_roots(
            bundle.egraph(),
            indices.iter().map(|&index| {
                let form = &forms[index];
                (form.output, form.output_sort)
            }),
            indices.len(),
            expected_sort,
            budget,
        )
    }

    pub(crate) fn reflect_projections<C: FnMut() -> bool>(
        &self,
        bundle: &ProvenSemanticProjections,
        expected_sort: TheorySortId,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Vec<Par>, InstalledFltError> {
        self.reflect_roots(
            bundle.egraph(),
            bundle
                .values
                .iter()
                .map(|value| (value.output, value.output_sort)),
            bundle.values.len(),
            expected_sort,
            budget,
        )
    }

    fn reflect_roots<C: FnMut() -> bool>(
        &self,
        graph: &EGraph<FramedSemanticOperator>,
        roots: impl Iterator<Item = (EClassId, TheorySortId)>,
        root_count: usize,
        expected_sort: TheorySortId,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Vec<Par>, InstalledFltError> {
        let context = ReflectedPositionalContext::new(&self.fingerprint, budget)?;
        let mut outputs = reserve_occurrences(root_count, 8, budget)?;
        for (root, output_sort) in roots {
            budget.charge(1, 0)?;
            if output_sort != expected_sort {
                return Err(InstalledFltError::UnsupportedOrMalformed("transition output sort"));
            }
            let mut stored_validation_done = false;
            let mut tasks = OccurrenceBuffer::new();
            let mut values = OccurrenceBuffer::new();
            push_occurrence(
                &mut tasks,
                OccurrenceTask::Visit(&root, expected_sort),
                TASK_SLOT_BYTES,
                budget,
            )?;
            while let Some(task) = tasks.pop() {
                budget.charge(1, 0)?;
                match task {
                    OccurrenceTask::Visit(class, sort) => {
                        budget.charge(1, 0)?;
                        let [node] = graph.nodes(graph.find(*class)) else {
                            return Err(InstalledFltError::UnsupportedOrMalformed(
                                "kernel output representative",
                            ));
                        };
                        if StoredFieldHead::decode(&node.op, node.children.len()).is_some() {
                            push_occurrence(
                                &mut tasks,
                                OccurrenceTask::Physical(
                                    class,
                                    StoredFieldObligation::Nominal(sort),
                                ),
                                TASK_SLOT_BYTES,
                                budget,
                            )?;
                            continue;
                        }
                        self.node_literal(sort, budget)?;
                        let view = budget
                            .run_accounted_stage(|remaining, cancel| {
                                let mut used = 0;
                                let result = theory_positional_native_view(
                                    self.bindings.image(),
                                    graph,
                                    *class,
                                    sort,
                                    &mut used,
                                    remaining,
                                    cancel,
                                );
                                (result, used)
                            })??
                            .ok_or(InstalledFltError::UnsupportedOrMalformed(
                                "kernel node shape",
                            ))?;
                        match view {
                            TheoryPositionalNativeView::Constructor { signature, children } => {
                                let binding = self
                                    .bindings
                                    .constructor_by_id(signature.id, budget)?
                                    .filter(|binding| {
                                        binding.signature.grammar.is_some()
                                            || is_rewrite_graph_sort(
                                                self.bindings.image,
                                                binding.signature.codomain,
                                            )
                                    })
                                    .ok_or(InstalledFltError::UnsupportedOrMalformed(
                                        "kernel constructor binding",
                                    ))?;
                                budget.charge(1, 0)?;
                                let plan = self
                                    .bindings
                                    .argument_plans
                                    .get(signature.id.0 as usize)
                                    .and_then(Option::as_ref);
                                // Batch MS3: a constructor with a binder field has no
                                // whole argument carrier, because its source fields
                                // split binder and body. The kernel builds it from its
                                // arguments when a rule rebuilds a binder; its published
                                // form is its authored stored layout, as for a template.
                                if plan.is_some_and(|plan| plan.whole.is_none()) {
                                    let layout = self.positional_layout(
                                        signature.id,
                                        sort,
                                        children.len(),
                                        budget,
                                    )?;
                                    push_occurrence(
                                        &mut tasks,
                                        OccurrenceTask::AssembleStored(
                                            StoredFieldHead::Outer { sort, layout },
                                            values.len(),
                                        ),
                                        TASK_SLOT_BYTES,
                                        budget,
                                    )?;
                                    push_occurrence(
                                        &mut tasks,
                                        OccurrenceTask::PhysicalChildren(
                                            children,
                                            StoredChildren::Fields {
                                                layout,
                                                slot: 0,
                                                value: false,
                                            },
                                        ),
                                        TASK_SLOT_BYTES,
                                        budget,
                                    )?;
                                    continue;
                                }
                                push_occurrence(
                                    &mut tasks,
                                    OccurrenceTask::Assemble(binding, values.len()),
                                    TASK_SLOT_BYTES,
                                    budget,
                                )?;
                                let task = match plan {
                                    Some(plan) => OccurrenceTask::MappedChildren(
                                        children,
                                        plan.whole.as_ref().ok_or(
                                            InstalledFltError::UnsupportedOrMalformed(
                                                "authored field carrier",
                                            ),
                                        )?,
                                        0,
                                    ),
                                    None => OccurrenceTask::Children(children, &signature.domain),
                                };
                                push_occurrence(&mut tasks, task, TASK_SLOT_BYTES, budget)?;
                            },
                            TheoryPositionalNativeView::Literal { value, .. } => {
                                let native = match value {
                                    RuntimeLiteralRef::String(text) => DynamicNativeRef::Text(text),
                                    RuntimeLiteralRef::Integer(value) => {
                                        DynamicNativeRef::Integer(value)
                                    },
                                    RuntimeLiteralRef::Boolean(value) => {
                                        DynamicNativeRef::Boolean(value)
                                    },
                                    RuntimeLiteralRef::BigInt(bytes) => {
                                        DynamicNativeRef::BigInt(bytes)
                                    },
                                    RuntimeLiteralRef::BigRat { numerator, denominator } => {
                                        DynamicNativeRef::BigRat { numerator, denominator }
                                    },
                                    RuntimeLiteralRef::FixedPoint { unscaled, scale } => {
                                        DynamicNativeRef::FixedPoint { unscaled, scale }
                                    },
                                    // A reflected native value has no form for
                                    // these literals; they keep the refusal that
                                    // they had when the view did not decode them.
                                    RuntimeLiteralRef::Bytes(_)
                                    | RuntimeLiteralRef::FloatBits(_)
                                    | RuntimeLiteralRef::Unit => {
                                        return Err(InstalledFltError::UnsupportedOrMalformed(
                                            "kernel node shape",
                                        ));
                                    },
                                };
                                let label = encode_dynamic_native_label(native, budget)?;
                                let value = context.assemble(&label, Vec::new(), budget)?;
                                push_occurrence(
                                    &mut values,
                                    value,
                                    REFLECTED_VALUE_SLOT_BYTES,
                                    budget,
                                )?;
                            },
                            // A reflected value has no collection or product
                            // form; these views keep the refusal that they had
                            // when the view did not decode them.
                            TheoryPositionalNativeView::Collection { .. }
                            | TheoryPositionalNativeView::Product { .. } => {
                                return Err(InstalledFltError::UnsupportedOrMalformed(
                                    "kernel node shape",
                                ));
                            },
                        }
                    },
                    OccurrenceTask::Physical(class, obligation) => {
                        budget.charge(1, 0)?;
                        let [node] = graph.nodes(graph.find(*class)) else {
                            return Err(InstalledFltError::UnsupportedOrMalformed(
                                "stored output node",
                            ));
                        };
                        budget.charge(node.children.len(), 0)?;
                        let decoded = StoredFieldHead::decode(&node.op, node.children.len());
                        if !stored_validation_done
                            && matches!(
                                decoded,
                                Some(
                                    StoredFieldHead::Outer { .. }
                                        | StoredFieldHead::Free { .. }
                                        | StoredFieldHead::Payload(_)
                                        | StoredFieldHead::Collection { .. }
                                        | StoredFieldHead::Product { .. }
                                        | StoredFieldHead::PathMapMode { .. }
                                )
                            )
                        {
                            let payload_cap = budget.remaining_bytes();
                            budget.run_accounted_stage(|remaining, cancel| {
                                validate_ground_term_accounted(
                                    self.bindings.image(),
                                    graph,
                                    root,
                                    output_sort,
                                    SemanticInputLimits {
                                        work: remaining,
                                        nodes: graph.class_count(),
                                        bytes: payload_cap,
                                    },
                                    0,
                                    cancel,
                                )
                            })??;
                            stored_validation_done = true;
                        }
                        let (stored, roles) = match obligation {
                            StoredFieldObligation::Nominal(sort) => match decoded {
                                Some(stored @ StoredFieldHead::Free { sort: actual })
                                    if actual == sort =>
                                {
                                    (
                                        stored,
                                        StoredChildren::Payloads(&[
                                            StoredPayloadRole::Value(StoredPayloadAtom::U64),
                                            StoredPayloadRole::Optional(StoredPayloadAtom::Text),
                                        ]),
                                    )
                                },
                                Some(
                                    stored @ StoredFieldHead::Scope {
                                        sort: actual,
                                        multiple,
                                        arity,
                                    },
                                ) => {
                                    budget.charge(1, 0)?;
                                    let Some(TheorySortKindImageV1::Function {
                                        codomain,
                                        multiple: declared,
                                        ..
                                    }) = self
                                        .bindings
                                        .image
                                        .sorts
                                        .get(sort.0 as usize)
                                        .map(|sort| &sort.kind)
                                    else {
                                        return Err(InstalledFltError::UnsupportedOrMalformed(
                                            "stored output scope sort",
                                        ));
                                    };
                                    if actual != sort
                                        || multiple != *declared
                                        || (!multiple && arity != 1)
                                    {
                                        return Err(InstalledFltError::UnsupportedOrMalformed(
                                            "stored output scope shape",
                                        ));
                                    }
                                    (stored, StoredChildren::Nominal(*codomain))
                                },
                                Some(stored @ StoredFieldHead::Bound { sort: actual, .. })
                                    if actual == sort =>
                                {
                                    (stored, StoredChildren::Nominal(sort))
                                },
                                Some(stored @ StoredFieldHead::Outer { sort: actual, layout }) => {
                                    budget.charge(1, 0)?;
                                    self.bindings
                                        .image
                                        .stored_layouts
                                        .get(layout as usize)
                                        .filter(|row| {
                                            actual == sort
                                                && row.result_sort == sort
                                                && row.fields.len() == node.children.len()
                                        })
                                        .ok_or(InstalledFltError::UnsupportedOrMalformed(
                                            "stored output layout",
                                        ))?;
                                    (
                                        stored,
                                        StoredChildren::Fields { layout, slot: 0, value: false },
                                    )
                                },
                                Some(stored @ StoredFieldHead::Payload(tag)) => {
                                    budget.charge(1, 0)?;
                                    let role =
                                        StoredPayloadRole::Value(StoredPayloadAtom::Predicate);
                                    if !tag.accepts(role, node.children.len())
                                        || !matches!(self.bindings.image.sorts.get(sort.0 as usize).map(|sort| &sort.kind), Some(TheorySortKindImageV1::Opaque { abi }) if abi == "mettail:guard-value/1")
                                    {
                                        return Err(InstalledFltError::UnsupportedOrMalformed(
                                            "stored output predicate sort",
                                        ));
                                    }
                                    (stored, StoredChildren::Payload { tag, role, index: 0 })
                                },
                                Some(
                                    stored @ StoredFieldHead::Collection {
                                        sort: actual,
                                        element,
                                        kind,
                                    },
                                ) => {
                                    budget.charge(1, 0)?;
                                    let Some(TheorySortKindImageV1::Collection {
                                        kind: expected,
                                        key,
                                        element: expected_element,
                                    }) = self
                                        .bindings
                                        .image
                                        .sorts
                                        .get(sort.0 as usize)
                                        .map(|sort| &sort.kind)
                                    else {
                                        return Err(InstalledFltError::UnsupportedOrMalformed(
                                            "stored output collection sort",
                                        ));
                                    };
                                    if actual != sort
                                        || kind != *expected
                                        || element != *expected_element
                                    {
                                        return Err(InstalledFltError::UnsupportedOrMalformed(
                                            "stored output collection signature",
                                        ));
                                    }
                                    let roles = if kind == CollectionKind::PathMap {
                                        let marker = node.children.first().ok_or(
                                            InstalledFltError::UnsupportedOrMalformed(
                                                "stored output pathmap mode missing",
                                            ),
                                        )?;
                                        let [marker] = graph.nodes(graph.find(*marker)) else {
                                            return Err(InstalledFltError::UnsupportedOrMalformed(
                                                "stored output pathmap mode node",
                                            ));
                                        };
                                        let Some(StoredFieldHead::PathMapMode {
                                            sort: mode_sort,
                                            mode,
                                        }) = StoredFieldHead::decode(
                                            &marker.op,
                                            marker.children.len(),
                                        )
                                        else {
                                            return Err(InstalledFltError::UnsupportedOrMalformed(
                                                "stored output pathmap mode",
                                            ));
                                        };
                                        if mode_sort != sort {
                                            return Err(InstalledFltError::UnsupportedOrMalformed(
                                                "stored output pathmap mode sort",
                                            ));
                                        }
                                        let entry = if mode == PathMapModeV1::Set {
                                            key.ok_or(InstalledFltError::UnsupportedOrMalformed(
                                                "stored output pathmap key sort",
                                            ))?
                                        } else {
                                            element
                                        };
                                        StoredChildren::PathMap { sort, entry, first: true }
                                    } else {
                                        StoredChildren::Nominal(element)
                                    };
                                    (stored, roles)
                                },
                                Some(stored @ StoredFieldHead::Product { sort: actual }) => {
                                    budget.charge(1, 0)?;
                                    let Some(TheorySortKindImageV1::Product { factors }) = self
                                        .bindings
                                        .image
                                        .sorts
                                        .get(sort.0 as usize)
                                        .map(|sort| &sort.kind)
                                    else {
                                        return Err(InstalledFltError::UnsupportedOrMalformed(
                                            "stored output product sort",
                                        ));
                                    };
                                    if actual != sort || factors.len() != node.children.len() {
                                        return Err(InstalledFltError::UnsupportedOrMalformed(
                                            "stored output product signature",
                                        ));
                                    }
                                    (stored, StoredChildren::Sorts(factors))
                                },
                                Some(
                                    stored @ StoredFieldHead::PathMapMode { sort: actual, .. },
                                ) if actual == sort => (stored, StoredChildren::Nominal(sort)),
                                None => {
                                    push_occurrence(
                                        &mut tasks,
                                        OccurrenceTask::Visit(class, sort),
                                        TASK_SLOT_BYTES,
                                        budget,
                                    )?;
                                    continue;
                                },
                                _ => {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored output nominal head",
                                    ))
                                },
                            },
                            StoredFieldObligation::Field { layout, slot, value } => {
                                budget.charge(1, 0)?;
                                let field = self
                                    .bindings
                                    .image
                                    .stored_layouts
                                    .get(layout as usize)
                                    .and_then(|row| row.fields.get(slot as usize))
                                    .filter(|field| field.slot == slot)
                                    .ok_or(InstalledFltError::UnsupportedOrMalformed(
                                        "stored output field",
                                    ))?;
                                if field.shape.optional && !value {
                                    let Some(stored @ StoredFieldHead::Optional { .. }) = decoded
                                    else {
                                        return Err(InstalledFltError::UnsupportedOrMalformed(
                                            "stored output optional",
                                        ));
                                    };
                                    (stored, StoredChildren::Fields { layout, slot, value: true })
                                } else {
                                    let next = stored_field_value_obligation(
                                        self.bindings.image,
                                        layout,
                                        slot,
                                    )?;
                                    push_occurrence(
                                        &mut tasks,
                                        OccurrenceTask::Physical(class, next),
                                        TASK_SLOT_BYTES,
                                        budget,
                                    )?;
                                    continue;
                                }
                            },
                            StoredFieldObligation::Scope(sort)
                            | StoredFieldObligation::Collection(sort, _) => {
                                let kind_matches = match (obligation, decoded) {
                                    (
                                        StoredFieldObligation::Scope(_),
                                        Some(StoredFieldHead::Scope { .. }),
                                    ) => true,
                                    (
                                        StoredFieldObligation::Collection(_, expected),
                                        Some(StoredFieldHead::Collection { kind, .. }),
                                    ) => expected == kind,
                                    _ => false,
                                };
                                if !kind_matches {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored output physical field kind",
                                    ));
                                }
                                push_occurrence(
                                    &mut tasks,
                                    OccurrenceTask::Physical(
                                        class,
                                        StoredFieldObligation::Nominal(sort),
                                    ),
                                    TASK_SLOT_BYTES,
                                    budget,
                                )?;
                                continue;
                            },
                            StoredFieldObligation::Payload(role) => match decoded {
                                None if node.children.is_empty() => {
                                    let value = budget
                                        .run_accounted_stage(|remaining, cancel| {
                                            let mut work = 0;
                                            let value = stored_scalar_view(
                                                &node.op, &mut work, remaining, cancel,
                                            );
                                            (value, work)
                                        })??
                                        .ok_or(InstalledFltError::UnsupportedOrMalformed(
                                            "stored output scalar",
                                        ))?;
                                    if !stored_scalar_matches(role, value) {
                                        return Err(InstalledFltError::UnsupportedOrMalformed(
                                            "stored output scalar role",
                                        ));
                                    }
                                    let native = match value {
                                        RuntimeLiteralRef::String(text) => {
                                            DynamicNativeRef::Text(text)
                                        },
                                        RuntimeLiteralRef::Integer(value) => {
                                            DynamicNativeRef::Integer(value)
                                        },
                                        RuntimeLiteralRef::Boolean(value) => {
                                            DynamicNativeRef::Boolean(value)
                                        },
                                        _ => {
                                            return Err(InstalledFltError::UnsupportedOrMalformed(
                                                "stored output scalar kind",
                                            ))
                                        },
                                    };
                                    let label = encode_dynamic_native_label(native, budget)?;
                                    let value = context.assemble(&label, Vec::new(), budget)?;
                                    push_occurrence(
                                        &mut values,
                                        value,
                                        REFLECTED_VALUE_SLOT_BYTES,
                                        budget,
                                    )?;
                                    continue;
                                },
                                Some(stored @ StoredFieldHead::Payload(tag))
                                    if tag.accepts(role, node.children.len()) =>
                                {
                                    (stored, StoredChildren::Payload { tag, role, index: 0 })
                                },
                                _ => {
                                    return Err(InstalledFltError::UnsupportedOrMalformed(
                                        "stored output payload role",
                                    ))
                                },
                            },
                        };
                        push_occurrence(
                            &mut tasks,
                            OccurrenceTask::AssembleStored(stored, values.len()),
                            TASK_SLOT_BYTES,
                            budget,
                        )?;
                        push_occurrence(
                            &mut tasks,
                            OccurrenceTask::PhysicalChildren(&node.children, roles),
                            TASK_SLOT_BYTES,
                            budget,
                        )?;
                    },
                    OccurrenceTask::PhysicalChildren(children, roles) => {
                        push_stored_children(&mut tasks, children, roles, budget)?;
                    },
                    OccurrenceTask::AssembleStored(stored, base) => {
                        let degree = values.len().checked_sub(base).ok_or(
                            InstalledFltError::UnsupportedOrMalformed("stored output assembly"),
                        )?;
                        let field = reflected_stored_head(stored)?;
                        if field.child_count().is_some_and(|width| width != degree) {
                            return Err(InstalledFltError::UnsupportedOrMalformed(
                                "stored output assembly width",
                            ));
                        }
                        let mut children =
                            reserve_occurrences(degree, REFLECTED_VALUE_SLOT_BYTES, budget)?;
                        children.extend(values.drain(base..));
                        let label = field.encode(budget)?;
                        let value = context.assemble(&label, children, budget)?;
                        push_occurrence(&mut values, value, REFLECTED_VALUE_SLOT_BYTES, budget)?;
                    },
                    OccurrenceTask::Children(children, sorts) => {
                        match (children.split_first(), sorts.split_first()) {
                            (None, None) => {},
                            (Some((child, rest)), Some((sort, later))) => {
                                push_occurrence(
                                    &mut tasks,
                                    OccurrenceTask::Children(rest, later),
                                    TASK_SLOT_BYTES,
                                    budget,
                                )?;
                                push_occurrence(
                                    &mut tasks,
                                    OccurrenceTask::Visit(child, *sort),
                                    TASK_SLOT_BYTES,
                                    budget,
                                )?;
                            },
                            _ => {
                                return Err(InstalledFltError::UnsupportedOrMalformed(
                                    "kernel child sort roster",
                                ))
                            },
                        }
                    },
                    OccurrenceTask::MappedChildren(children, plan, cursor) => {
                        push_mapped_child(&mut tasks, children, plan, cursor, budget)?;
                    },
                    OccurrenceTask::CompleteMarker(_, _)
                    | OccurrenceTask::StoredMarker(_, _, _) => {
                        return Err(InstalledFltError::UnsupportedOrMalformed(
                            "input-only occurrence task",
                        ));
                    },
                    OccurrenceTask::Assemble(binding, base) => {
                        budget.charge(1, 0)?;
                        let plan = self
                            .bindings
                            .argument_plans
                            .get(binding.signature.id.0 as usize)
                            .and_then(Option::as_ref);
                        let arity = match plan {
                            Some(plan) => plan
                                .whole
                                .as_ref()
                                .ok_or(InstalledFltError::UnsupportedOrMalformed(
                                    "authored field carrier",
                                ))?
                                .sorts
                                .len(),
                            None => binding.signature.domain.len(),
                        };
                        if values.len().checked_sub(base) != Some(arity) {
                            return Err(InstalledFltError::UnsupportedOrMalformed(
                                "output assembly frame",
                            ));
                        }
                        let mut children =
                            reserve_occurrences(arity, REFLECTED_VALUE_SLOT_BYTES, budget)?;
                        children.extend(values.drain(base..));
                        let value = context.assemble(binding.label, children, budget)?;
                        push_occurrence(&mut values, value, REFLECTED_VALUE_SLOT_BYTES, budget)?;
                    },
                }
            }
            if values.len() != 1 {
                return Err(InstalledFltError::UnsupportedOrMalformed("output root cardinality"));
            }
            let (par, _) = values.pop().expect("checked unique root");
            outputs.push(par);
        }
        Ok(outputs)
    }

    fn syntax_literal<C: FnMut() -> bool>(
        &self,
        sort: TheorySortId,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Option<&'a TheoryLiteralCarrierV1>, InstalledFltError> {
        match self.bindings.sort(sort, budget)? {
            Some(InstalledFltSort::Syntax { literal, .. }) => Ok(literal),
            _ => Err(InstalledFltError::UnsupportedOrMalformed("non-syntax or unknown sort")),
        }
    }

    /// The literal carrier of a sort whose values the adapter converts and reflects node by
    /// node. A rewrite-graph sort has derivation constructors and no literal carrier.
    /// The authored stored layout of `constructor` whose fields are exactly its
    /// arguments in order (batch MS3): the published form of a kernel-built
    /// constructor that has no whole argument carrier.
    fn positional_layout<C: FnMut() -> bool>(
        &self,
        constructor: TheoryConstructorId,
        sort: TheorySortId,
        arity: usize,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<u32, InstalledFltError> {
        for (index, row) in self.bindings.image.stored_layouts.iter().enumerate() {
            budget.charge(1, 0)?;
            let StoredLayoutOrigin::Authored { constructor: owner, .. } = &row.origin else {
                continue;
            };
            if *owner != constructor || row.result_sort != sort || row.fields.len() != arity {
                continue;
            }
            budget.charge(row.fields.len(), 0)?;
            let positional = row.fields.iter().enumerate().all(|(slot, field)| {
                !field.shape.optional
                    && field.slot as usize == slot
                    && field.argument_ordinal.map(|ordinal| ordinal as usize) == Some(slot)
            });
            if positional {
                return u32::try_from(index).map_err(|_| {
                    InstalledFltError::UnsupportedOrMalformed("stored layout coordinate")
                });
            }
        }
        Err(InstalledFltError::UnsupportedOrMalformed("authored field carrier"))
    }

    fn node_literal<C: FnMut() -> bool>(
        &self,
        sort: TheorySortId,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Option<&'a TheoryLiteralCarrierV1>, InstalledFltError> {
        match self.bindings.sort(sort, budget)? {
            Some(InstalledFltSort::Syntax { literal, .. }) => Ok(literal),
            Some(InstalledFltSort::Derivation) => Ok(None),
            _ => Err(InstalledFltError::UnsupportedOrMalformed("non-syntax or unknown sort")),
        }
    }
}

/// True when `sort` is a rewrite-graph sort of `image`. The derivation constructors of the
/// graph's member rules have this codomain.
fn is_rewrite_graph_sort(image: &TheorySemanticImageV1, sort: TheorySortId) -> bool {
    match image.sorts.get(sort.0 as usize) {
        Some(row) if row.id == sort => {
            matches!(row.kind, TheorySortKindImageV1::RewriteGraph { .. })
        },
        _ => false,
    }
}

fn reserve_occurrences<T, C: FnMut() -> bool>(
    count: usize,
    slot_bytes: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Vec<T>, InstalledFltError> {
    let bytes = count
        .checked_mul(slot_bytes)
        .ok_or(DynamicReflectionError::PayloadByteLimit)?;
    budget.charge(count, bytes)?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    Ok(values)
}

/// Logical reservation must not depend on allocator-specific spare capacity.
/// The Vec owns stack-safe values; this wrapper changes neither their order nor
/// their destructor, and has no recursively owned frame chain.
struct OccurrenceBuffer<T> {
    values: Vec<T>,
    logical_capacity: usize,
}

#[derive(Clone, Copy)]
enum SExprTask {
    Visit(EClassId, TheorySortId),
    Static(&'static str),
}

fn append_sexpr<C: FnMut() -> bool>(
    output: &mut String,
    fragment: &str,
    output_limit: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledFltError> {
    if output
        .len()
        .checked_add(fragment.len())
        .is_none_or(|length| length > output_limit)
    {
        return Err(InstalledFltError::Kernel(SemanticMatchUndetermined::OutputLimitExceeded));
    }
    budget.charge(fragment.len(), fragment.len())?;
    output
        .try_reserve(fragment.len())
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    output.push_str(fragment);
    Ok(())
}

/// The display form uses the exact canonical signed-byte carrier, not a
/// narrowing integer conversion or a guest-language string coercion.
fn append_sexpr_hex<C: FnMut() -> bool>(
    output: &mut String,
    bytes: &[u8],
    output_limit: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledFltError> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    append_sexpr(output, "0x", output_limit, budget)?;
    for byte in bytes {
        let digits = [HEX[(byte >> 4) as usize], HEX[(byte & 0x0f) as usize]];
        let pair = std::str::from_utf8(&digits).expect("hex digits are ASCII");
        append_sexpr(output, pair, output_limit, budget)?;
    }
    Ok(())
}

fn append_sexpr_char<C: FnMut() -> bool>(
    output: &mut String,
    character: char,
    output_limit: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledFltError> {
    let mut bytes = [0; 4];
    append_sexpr(output, character.encode_utf8(&mut bytes), output_limit, budget)
}

fn append_sexpr_quoted<C: FnMut() -> bool>(
    output: &mut String,
    literal: &str,
    output_limit: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledFltError> {
    append_sexpr(output, "\"", output_limit, budget)?;
    for character in literal.chars() {
        for escaped in character.escape_debug() {
            append_sexpr_char(output, escaped, output_limit, budget)?;
        }
    }
    append_sexpr(output, "\"", output_limit, budget)
}

fn append_sexpr_symbol<C: FnMut() -> bool>(
    output: &mut String,
    label: &str,
    output_limit: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledFltError> {
    let mut characters = label.chars();
    let simple = characters
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
        && characters.all(|character| character.is_ascii_alphanumeric() || character == '_');
    if simple {
        return append_sexpr(output, label, output_limit, budget);
    }
    append_sexpr(output, "|", output_limit, budget)?;
    for character in label.chars() {
        match character {
            '|' => append_sexpr(output, "\\|", output_limit, budget)?,
            '\\' => append_sexpr(output, "\\\\", output_limit, budget)?,
            _ => {
                for escaped in character.escape_debug() {
                    append_sexpr_char(output, escaped, output_limit, budget)?;
                }
            },
        }
    }
    append_sexpr(output, "|", output_limit, budget)
}

impl<T> OccurrenceBuffer<T> {
    fn new() -> Self {
        Self { values: Vec::new(), logical_capacity: 0 }
    }

    fn len(&self) -> usize {
        self.values.len()
    }

    fn as_slice(&self) -> &[T] {
        &self.values
    }

    fn pop(&mut self) -> Option<T> {
        self.values.pop()
    }

    fn drain(&mut self, range: std::ops::RangeFrom<usize>) -> std::vec::Drain<'_, T> {
        self.values.drain(range)
    }
}

fn push_occurrence<T, C: FnMut() -> bool>(
    values: &mut OccurrenceBuffer<T>,
    value: T,
    slot_bytes: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledFltError> {
    budget.charge(1, 0)?;
    if values.len() == values.logical_capacity {
        let extra = values.logical_capacity.max(1);
        let next = values
            .logical_capacity
            .checked_add(extra)
            .ok_or(DynamicReflectionError::PayloadByteLimit)?;
        let bytes = extra
            .checked_mul(slot_bytes)
            .ok_or(DynamicReflectionError::PayloadByteLimit)?;
        budget.charge(extra, bytes)?;
        values
            .values
            .try_reserve_exact(extra)
            .map_err(|_| DynamicReflectionError::AllocationFailed)?;
        values.logical_capacity = next;
    }
    values.values.push(value);
    Ok(())
}

fn insert_kernel_node<C: FnMut() -> bool>(
    graph: &mut EGraph<FramedSemanticOperator>,
    operator: &TheoryImageOperatorV1,
    values: &mut OccurrenceBuffer<EClassId>,
    arity: usize,
    mapping: Option<(&[usize], usize)>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<EClassId, InstalledFltError> {
    let encoding = TheoryPositionalNativeEncoding::new(operator)?
        .ok_or(InstalledFltError::UnsupportedOrMalformed("kernel operator encoding"))?;
    let semantic_arity = mapping.map_or(arity, |(_, count)| count);
    let bytes = encoding.fresh_node_payload_bytes(semantic_arity)?;
    insert_encoded_kernel_node(graph, bytes, || encoding.encode(), values, arity, mapping, budget)
}

fn insert_encoded_kernel_node<C: FnMut() -> bool>(
    graph: &mut EGraph<FramedSemanticOperator>,
    bytes: usize,
    encode: impl FnOnce() -> Result<FramedSemanticOperator, SemanticMatchUndetermined>,
    values: &mut OccurrenceBuffer<EClassId>,
    arity: usize,
    mapping: Option<(&[usize], usize)>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<EClassId, InstalledFltError> {
    let base = values
        .len()
        .checked_sub(arity)
        .ok_or(InstalledFltError::UnsupportedOrMalformed("kernel assembly arity"))?;
    let semantic_arity = mapping.map_or(arity, |(_, count)| count);
    budget.charge(bytes, bytes)?;
    let mut children = reserve_occurrences(semantic_arity, CLASS_SLOT_BYTES, budget)?;
    for child in &values.as_slice()[base..] {
        budget.charge(1, 0)?;
        if graph.try_find(*child) != Some(*child) {
            return Err(InstalledFltError::UnsupportedOrMalformed("fresh child coordinate"));
        }
    }
    if let Some((ordinals, count)) = mapping {
        if ordinals.len() != arity {
            return Err(InstalledFltError::UnsupportedOrMalformed("argument mapping width"));
        }
        let mut ordered = reserve_occurrences(count, CLASS_SLOT_BYTES + 1, budget)?;
        ordered.resize(count, None);
        for (ordinal, value) in ordinals.iter().zip(&values.as_slice()[base..]) {
            budget.charge(1, 0)?;
            let slot = ordered
                .get_mut(*ordinal)
                .ok_or(InstalledFltError::UnsupportedOrMalformed("argument mapping coordinate"))?;
            match slot {
                Some(previous) if previous != value => {
                    return Err(InstalledFltError::UnsupportedOrMalformed(
                        "inconsistent repeated argument",
                    ));
                },
                Some(_) => {},
                None => *slot = Some(*value),
            }
        }
        for value in ordered {
            budget.charge(1, 0)?;
            children.push(
                value.ok_or(InstalledFltError::UnsupportedOrMalformed(
                    "missing semantic argument",
                ))?,
            );
        }
        drop(values.drain(base..));
    } else {
        children.extend(values.drain(base..));
    }
    graph
        .try_add_with_budget(ENode::new(encode()?, children))
        .ok_or_else(|| SemanticMatchUndetermined::InputLimitExceeded.into())
}

fn reserve_slots<C: FnMut() -> bool>(
    count: usize,
    kind: IndexSlotKind,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledFltBindingError> {
    let bytes = count
        .checked_mul(kind.bytes())
        .ok_or(DynamicReflectionError::PayloadByteLimit)?;
    // Logical slot payload, not allocator capacity, table control bytes or RSS.
    budget.charge(count, bytes)?;
    Ok(())
}

fn reserve_vector<T, C: FnMut() -> bool>(
    count: usize,
    kind: IndexSlotKind,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Vec<T>, InstalledFltBindingError> {
    reserve_slots(count, kind, budget)?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    Ok(values)
}

fn reserve_map<K: Eq + Hash, V, C: FnMut() -> bool>(
    count: usize,
    kind: IndexSlotKind,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<HashMap<K, V>, InstalledFltBindingError> {
    reserve_slots(count, kind, budget)?;
    let mut values = HashMap::new();
    values
        .try_reserve(count)
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    Ok(values)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn structural_display_escapes_literals_and_constructor_symbols() {
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000, 1_000, &mut cancel);
        let mut output = String::new();
        append_sexpr(&mut output, "(", 1_000, &mut budget).unwrap();
        append_sexpr_symbol(&mut output, "PStar", 1_000, &mut budget).unwrap();
        append_sexpr(&mut output, " (", 1_000, &mut budget).unwrap();
        append_sexpr_symbol(&mut output, "odd|name\\part", 1_000, &mut budget).unwrap();
        append_sexpr(&mut output, " ", 1_000, &mut budget).unwrap();
        append_sexpr_quoted(&mut output, "a\nλ\"", 1_000, &mut budget).unwrap();
        append_sexpr(&mut output, "))", 1_000, &mut budget).unwrap();
        assert_eq!(output, "(PStar (|odd\\|name\\\\part| \"a\\nλ\\\"\"))");
    }

    #[test]
    fn structural_display_refuses_output_over_budget_and_cancellation() {
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000, 3, &mut cancel);
        let mut output = String::new();
        assert!(matches!(
            append_sexpr_quoted(&mut output, "abcdef", 1_000, &mut budget),
            Err(InstalledFltError::Resource(DynamicReflectionError::PayloadByteLimit))
        ));
        assert!(output.len() <= 3);

        let mut work = 0;
        let mut cancel = || true;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000, 1_000, &mut cancel);
        let mut output = String::new();
        assert!(matches!(
            append_sexpr(&mut output, "secret", 1_000, &mut budget),
            Err(InstalledFltError::Resource(DynamicReflectionError::Cancelled))
        ));
        assert!(output.is_empty());

        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000, 1_000, &mut cancel);
        let mut output = String::new();
        assert!(matches!(
            append_sexpr(&mut output, "too long", 3, &mut budget),
            Err(InstalledFltError::Kernel(SemanticMatchUndetermined::OutputLimitExceeded))
        ));
        assert!(output.is_empty());
    }

    #[test]
    fn installed_flt_occurrence_reservations_ignore_physical_spare_capacity() {
        for physical in [0, 1, 100] {
            let mut values = OccurrenceBuffer {
                values: Vec::with_capacity(physical),
                logical_capacity: 0,
            };
            let mut work = 0;
            let mut cancel = || false;
            let mut budget = ReflectedCodecBudget::new(&mut work, 100, 100, &mut cancel);
            for value in 0..5 {
                push_occurrence(&mut values, value, CLASS_SLOT_BYTES, &mut budget)
                    .expect("logical growth");
            }
            assert_eq!(values.as_slice(), &[0, 1, 2, 3, 4]);
            assert_eq!(values.logical_capacity, 8);
            assert_eq!((budget.work_used(), budget.remaining_bytes()), (13, 68));
            for expected in (0..5).rev() {
                assert_eq!(values.pop(), Some(expected));
            }
            push_occurrence(&mut values, 9, CLASS_SLOT_BYTES, &mut budget)
                .expect("reuse reservation");
            assert_eq!((budget.work_used(), budget.remaining_bytes()), (14, 68));
        }
    }

    #[test]
    fn installed_flt_bindings_slot_overflow_is_refused_before_allocation_or_charge() {
        let mut work = 7;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, u64::MAX, usize::MAX, &mut cancelled);
        for kind in [
            IndexSlotKind::OptionalCoordinate,
            IndexSlotKind::CoordinatePair,
            IndexSlotKind::ForwardBinding,
        ] {
            assert!(matches!(
                reserve_vector::<u8, _>(usize::MAX, kind, &mut budget),
                Err(InstalledFltBindingError::Resource(DynamicReflectionError::PayloadByteLimit))
            ));
            assert_eq!((budget.work_used(), budget.remaining_bytes()), (7, usize::MAX));
        }
    }
}

#[cfg(test)]
mod optional_grammar_tests;

#[cfg(test)]
mod argument_plan_tests;

#[cfg(test)]
pub(crate) mod stored_field_tests;

#[cfg(test)]
pub(crate) mod complete_stored_tests;
