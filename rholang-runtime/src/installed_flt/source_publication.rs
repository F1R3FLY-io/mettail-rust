use super::*;
use mettail_grammar_core::{
    RuntimeSource, RuntimeSourceComparisonError, RuntimeSourceComparisonSite, RuntimeSourceHead,
    RuntimeSourceOrigin, RuntimeSourceProjection, RuntimeSourceViewAdmissionError,
    RuntimeSourceViewEvent, RuntimeSourceViewSite, RuntimeSourceViewValue, StoredLayoutRole,
};
use mettail_rholang_codegen::{DynamicSyntaxAdmission, FltPatternReflection};
use models::rust::utils::new_freevar_par;
use std::collections::BTreeMap;

pub(crate) struct PublishedSource {
    pub value: Par,
    pub sort: TheorySortId,
    pub hole_categories: Vec<CategoryId>,
}

/// The pattern mode of a selected source publication. `reflection.pattern` has the form that
/// `reflect_flt_pattern` gives a template: a pattern variable at each hole occurrence and a
/// `Wildcard` marker on each node above one. Each hole-free subterm is the value that
/// `publish_source` publishes for it.
pub(crate) struct PublishedSourcePattern {
    pub reflection: FltPatternReflection,
    pub sort: TheorySortId,
    pub hole_categories: Vec<CategoryId>,
}

#[derive(Debug)]
pub(crate) enum SourcePublicationError {
    Conversion(InstalledFltError),
    FillCategory { hole: u32, category: CategoryId },
}

impl From<InstalledFltError> for SourcePublicationError {
    fn from(error: InstalledFltError) -> Self {
        Self::Conversion(error)
    }
}

impl From<DynamicReflectionError> for SourcePublicationError {
    fn from(error: DynamicReflectionError) -> Self {
        Self::Conversion(error.into())
    }
}

impl From<InstalledFltBindingError> for SourcePublicationError {
    fn from(error: InstalledFltBindingError) -> Self {
        Self::Conversion(error.into())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SourceCategoryMode {
    Inherited,
    NativeMap,
    ProductFactors,
}

struct SourceFrame<'a> {
    label: String,
    children: StoredChildren<'a>,
    category: Option<CategoryId>,
    category_mode: SourceCategoryMode,
    width: usize,
    started: usize,
    base: usize,
    prefix: usize,
    ready: Option<(Par, bool)>,
}

/// How the selected-source walk publishes a template hole occurrence.
enum SourceHoles<'f> {
    /// `construct`: the occurrence is the checked fill of its hole.
    Fill {
        fills: &'f BTreeMap<String, Par>,
        admission: &'f DynamicSyntaxAdmission,
        limits: SemanticInputLimits,
    },
    /// A receive pattern: the occurrence binds the next pattern variable.
    Bind(SourceBinders),
}

/// The pattern variables of the pattern mode, in the order of `reflect_flt_pattern`: levels
/// follow first appearance in the pre-order event stream, a repeated hole binds a new variable,
/// and a `(first, repeat)` guard records each repetition for the linearity check.
struct SourceBinders {
    first: Vec<Option<i32>>,
    bindings: OccurrenceBuffer<(String, i32)>,
    guards: OccurrenceBuffer<(i32, i32)>,
}

impl SourceBinders {
    fn bind<C: FnMut() -> bool>(
        &mut self,
        id: u32,
        name: &str,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<(Par, bool), InstalledFltError> {
        let level = i32::try_from(self.bindings.len())
            .map_err(|_| invalid("selected pattern binder level"))?;
        let slot = self
            .first
            .get_mut(id as usize)
            .ok_or(DynamicReflectionError::InvalidHoleId(id))?;
        match *slot {
            Some(first) => push_occurrence(&mut self.guards, (first, level), 8, budget)?,
            None => *slot = Some(level),
        }
        budget.charge(name.len(), name.len())?;
        let mut owned = String::new();
        owned
            .try_reserve_exact(name.len())
            .map_err(|_| DynamicReflectionError::AllocationFailed)?;
        owned.push_str(name);
        push_occurrence(&mut self.bindings, (owned, level), 8, budget)?;
        // The variable, its expression and the enclosing message.
        budget.charge(1, 12)?;
        Ok((new_freevar_par(level, Vec::new()), false))
    }
}

fn invalid(reason: &'static str) -> InstalledFltError {
    InstalledFltError::UnsupportedOrMalformed(reason)
}

fn source_error(
    error: RuntimeSourceViewAdmissionError<DynamicReflectionError>,
) -> InstalledFltError {
    match error {
        RuntimeSourceViewAdmissionError::Admission(error) => error.into(),
        RuntimeSourceViewAdmissionError::Allocation => {
            DynamicReflectionError::AllocationFailed.into()
        },
        RuntimeSourceViewAdmissionError::View(_) => invalid("selected source observation"),
    }
}

fn admit_source<C: FnMut() -> bool>(
    site: RuntimeSourceViewSite,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    use RuntimeSourceViewSite as S;
    let (work, slots, bytes) = match site {
        S::ReserveTasks(count) => (count, count.checked_mul(34), 0),
        S::ReserveFrames(count) => (count, count.checked_mul(17), 0),
        S::ReserveBinders(count) => (count, count.checked_mul(17), 0),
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

fn comparison_error(
    error: RuntimeSourceComparisonError<DynamicReflectionError>,
) -> InstalledFltError {
    match error {
        RuntimeSourceComparisonError::UnsupportedProfile => {
            invalid("selected comparison native profile")
        },
        RuntimeSourceComparisonError::View(_) => invalid("selected comparison observation"),
        RuntimeSourceComparisonError::Admission(error) => error.into(),
        RuntimeSourceComparisonError::Allocation => DynamicReflectionError::AllocationFailed.into(),
        RuntimeSourceComparisonError::SizeOverflow => DynamicReflectionError::WorkLimit.into(),
    }
}

fn admit_comparison<C: FnMut() -> bool>(
    site: RuntimeSourceComparisonSite,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    use RuntimeSourceComparisonSite as S;
    match site {
        S::View(site) => admit_source(site, budget),
        S::NativeLeaf(work) => budget.charge(work, 0),
        S::ReservePairs(count) => budget.charge(
            count
                .checked_add(1)
                .ok_or(DynamicReflectionError::WorkLimit)?,
            count
                .checked_mul(16)
                .ok_or(DynamicReflectionError::PayloadByteLimit)?,
        ),
        S::InspectPair
        | S::InspectLeaf
        | S::InspectVectorPair
        | S::PushPair
        | S::PopPair
        | S::CompareEventTag
        | S::CompareStreamLength => budget.charge(1, 0),
    }
}

impl<'a> InstalledFltAdapter<'a> {
    pub(crate) fn same_selected_source<C: FnMut() -> bool>(
        &self,
        left: &RuntimeSource,
        right: &RuntimeSource,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<bool, InstalledFltError> {
        if !mettail_runtime::CHECKED_NATIVE_COMPARISON_PROFILE_AVAILABLE {
            return Err(invalid("selected comparison native profile"));
        }
        let mut left = left
            .try_view(RuntimeSourceProjection::Syntax, &mut |site| admit_source(site, budget))
            .map_err(source_error)?;
        let mut right = right
            .try_view(RuntimeSourceProjection::Syntax, &mut |site| admit_source(site, budget))
            .map_err(source_error)?;
        left.try_eq_with(&mut right, &mut |site| admit_comparison(site, budget))
            .map_err(comparison_error)
    }

    fn source_layout<C: FnMut() -> bool>(
        &self,
        origin: &RuntimeSourceOrigin,
        category: CategoryId,
        head: RuntimeSourceHead,
        width: usize,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<(u32, TheorySortId), InstalledFltError> {
        if origin.grammar_fingerprint != self.bindings.image.grammar_fingerprint
            || origin.category != category
        {
            return Err(invalid("selected source owner"));
        }
        let engine = origin
            .engine_rule
            .map(|rule| (origin.engine_category, rule));
        let mut selected = None;
        for (index, row) in self.bindings.image.stored_layouts.iter().enumerate() {
            budget.charge(1, 0)?;
            if row.category != category || row.engine != engine || row.fields.len() != width {
                continue;
            }
            let matches = match (&row.origin, head) {
                (
                    StoredLayoutOrigin::Authored { constructor, production, rule, .. },
                    RuntimeSourceHead::Constructor(actual),
                ) => {
                    let entry = self
                        .bindings
                        .constructor_by_id(*constructor, budget)?
                        .ok_or_else(|| invalid("selected source constructor"))?;
                    origin.production == Some(*production)
                        && origin.authored == Some(*rule)
                        && entry.signature.grammar.is_some_and(|binding| {
                            binding.category == category && binding.constructor == actual
                        })
                },
                (StoredLayoutOrigin::Generated { role, home, domain }, head) => {
                    let actual = match head {
                        RuntimeSourceHead::Collection { kind } => {
                            if !matches!(row.fields.as_slice(), [field] if !field.shape.optional
                                && matches!(field.shape.kind, mettail_grammar_core::SourceSemanticFieldKind::Collection { kind: actual, .. } if actual == kind))
                            {
                                continue;
                            }
                            Some((StoredLayoutRole::Literal, None))
                        },
                        RuntimeSourceHead::Apply { domain } => {
                            Some((StoredLayoutRole::Apply, Some(domain)))
                        },
                        RuntimeSourceHead::MApply { domain } => {
                            Some((StoredLayoutRole::MApply, Some(domain)))
                        },
                        RuntimeSourceHead::Lam { domain } => {
                            Some((StoredLayoutRole::Lam, Some(domain)))
                        },
                        RuntimeSourceHead::MLam { domain } => {
                            Some((StoredLayoutRole::MLam, Some(domain)))
                        },
                        RuntimeSourceHead::Constructor(_) => None,
                    };
                    origin.production.is_none()
                        && origin.authored.is_none()
                        && *home == category
                        && actual == Some((*role, *domain))
                },
                _ => false,
            };
            if matches {
                let index =
                    u32::try_from(index).map_err(|_| invalid("selected layout coordinate"))?;
                if selected.replace((index, row.result_sort)).is_some() {
                    return Err(invalid("ambiguous selected source layout"));
                }
            }
        }
        selected.ok_or_else(|| invalid("selected source layout is absent"))
    }

    /// Returns the ordinary constructor label when the selected authored row is exactly the
    /// positional carrier of its constructor.
    ///
    /// Kernel outputs, predicate role selection and the legacy admission use the ordinary
    /// constructor form. A row whose fields are the whole semantic arguments, in the mapping
    /// that `argument_plan` records for the constructor, holds no more information than that
    /// form. Every other row keeps its stored head: a row with an optional, scope, guest or
    /// predicate field, a row with another argument mapping, and each generated role.
    fn ordinary_label<C: FnMut() -> bool>(
        &self,
        layout: u32,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Option<&'a str>, InstalledFltError> {
        let Some(row) = self.bindings.image.stored_layouts.get(layout as usize) else {
            return Ok(None);
        };
        let StoredLayoutOrigin::Authored { constructor, .. } = &row.origin else {
            return Ok(None);
        };
        let Some(binding) = self.bindings.constructor_by_id(*constructor, budget)? else {
            return Ok(None);
        };
        let whole = match self
            .bindings
            .argument_plans
            .get(constructor.0 as usize)
            .and_then(Option::as_ref)
        {
            Some(plan) => match plan.whole.as_ref() {
                Some(whole) => Some(whole),
                None => return Ok(None),
            },
            None => None,
        };
        let sorts = whole.map_or(&binding.signature.domain, |whole| &whole.sorts);
        budget.charge(row.fields.len(), 0)?;
        if binding.signature.grammar.is_none()
            || binding.signature.codomain != row.result_sort
            || row.fields.len() != sorts.len()
        {
            return Ok(None);
        }
        for (index, (field, sort)) in row.fields.iter().zip(sorts).enumerate() {
            let ordinal = whole.map_or(Some(index), |whole| whole.ordinals.get(index).copied());
            if field.shape.optional
                || !matches!(
                    field.shape.kind,
                    mettail_grammar_core::SourceSemanticFieldKind::Term(_)
                        | mettail_grammar_core::SourceSemanticFieldKind::Collection { .. }
                        | mettail_grammar_core::SourceSemanticFieldKind::Text
                )
                || field.nominal_sort != Some(*sort)
                || field.argument_ordinal.map(|ordinal| ordinal as usize) != ordinal
            {
                return Ok(None);
            }
        }
        Ok(Some(binding.label))
    }

    fn selected_value_obligation<C: FnMut() -> bool>(
        &self,
        obligation: StoredFieldObligation,
        category: Option<CategoryId>,
        category_mode: SourceCategoryMode,
        optional: bool,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<(StoredFieldObligation, Option<CategoryId>, SourceCategoryMode), InstalledFltError>
    {
        if let StoredFieldObligation::Field { layout, slot, value } = obligation {
            budget.charge(1, 0)?;
            let row = self
                .bindings
                .image
                .stored_layouts
                .get(layout as usize)
                .ok_or_else(|| invalid("selected field coordinate"))?;
            let field = row
                .fields
                .get(slot as usize)
                .filter(|field| field.slot == slot)
                .ok_or_else(|| invalid("selected field coordinate"))?;
            let category_mode = if matches!(
                row.origin,
                StoredLayoutOrigin::Generated { role: StoredLayoutRole::Literal, .. }
            ) && matches!(
                field.shape.kind,
                SourceSemanticFieldKind::Collection {
                    kind: CollectionKind::Map | CollectionKind::PathMap,
                    ..
                }
            ) {
                SourceCategoryMode::NativeMap
            } else {
                SourceCategoryMode::Inherited
            };
            let category = match field.shape.kind {
                SourceSemanticFieldKind::Term(category)
                | SourceSemanticFieldKind::Collection { category, .. } => Some(category),
                SourceSemanticFieldKind::Scope { body, .. } => Some(body),
                SourceSemanticFieldKind::Text
                | SourceSemanticFieldKind::GuestBody
                | SourceSemanticFieldKind::Predicate => None,
            };
            if field.shape.optional && !value {
                if !optional {
                    return Err(invalid("selected Optional wrapper is absent"));
                }
                return Ok((obligation, category, category_mode));
            }
            if optional {
                return Err(invalid("unexpected selected Optional wrapper"));
            }
            return Ok((
                stored_field_value_obligation(self.bindings.image, layout, slot)?,
                category,
                category_mode,
            ));
        }
        if optional {
            return Err(invalid("unexpected selected Optional wrapper"));
        }
        Ok((obligation, category, category_mode))
    }

    pub(crate) fn publish_source<C: FnMut() -> bool>(
        &self,
        source: &RuntimeSource,
        category: CategoryId,
        hole_names: &BTreeMap<u32, String>,
        fills: &BTreeMap<String, Par>,
        admission: &DynamicSyntaxAdmission,
        limits: SemanticInputLimits,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<PublishedSource, SourcePublicationError> {
        let mut mode = SourceHoles::Fill { fills, admission, limits };
        self.publish_selected(source, category, hole_names, &mut mode, budget)
    }

    /// The pattern mode of `publish_source`, for an installed-language receive pattern.
    ///
    /// It runs the same walk over the same selected events, so each hole-free subterm is the
    /// value that `publish_source` publishes for it. A hole occurrence binds the next pattern
    /// variable, and a node above one is a pattern node with a `Wildcard` marker, as in
    /// `reflect_flt_pattern`. A pattern is not a kernel input, so the root is not converted;
    /// the matcher admits the subject and every capture.
    pub(crate) fn publish_source_pattern<C: FnMut() -> bool>(
        &self,
        source: &RuntimeSource,
        category: CategoryId,
        hole_names: &BTreeMap<u32, String>,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<PublishedSourcePattern, InstalledFltError> {
        let mut first = reserve_occurrences(hole_names.len(), 5, budget)?;
        first.resize(hole_names.len(), None);
        let mut mode = SourceHoles::Bind(SourceBinders {
            first,
            bindings: OccurrenceBuffer::new(),
            guards: OccurrenceBuffer::new(),
        });
        let published = self
            .publish_selected(source, category, hole_names, &mut mode, budget)
            .map_err(|error| match error {
                SourcePublicationError::Conversion(error) => error,
                SourcePublicationError::FillCategory { .. } => invalid("selected pattern fill"),
            })?;
        let SourceHoles::Bind(binders) = mode else {
            return Err(invalid("selected pattern mode"));
        };
        let free_count = i32::try_from(binders.bindings.len())
            .map_err(|_| invalid("selected pattern binder count"))?;
        Ok(PublishedSourcePattern {
            reflection: FltPatternReflection {
                pattern: published.value,
                free_count,
                hole_bindings: binders.bindings.values,
                linearity_guards: binders.guards.values,
            },
            sort: published.sort,
            hole_categories: published.hole_categories,
        })
    }

    fn publish_selected<C: FnMut() -> bool>(
        &self,
        source: &RuntimeSource,
        category: CategoryId,
        hole_names: &BTreeMap<u32, String>,
        mode: &mut SourceHoles<'_>,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<PublishedSource, SourcePublicationError> {
        if source.node().origin.grammar_fingerprint != self.bindings.image.grammar_fingerprint
            || source.node().origin.category != category
        {
            return Err(invalid("selected root owner or category").into());
        }
        let fallback = self
            .bindings
            .sort_for_category(category, budget)?
            .ok_or_else(|| invalid("selected root category"))?;
        let mut root_sort = None;
        let mut holes = reserve_occurrences(hole_names.len(), 5, budget)?;
        holes.resize(hole_names.len(), None);
        let context = ReflectedPositionalContext::new(&self.fingerprint, budget)?;
        let mut frames = OccurrenceBuffer::<SourceFrame<'a>>::new();
        let mut values = OccurrenceBuffer::<(Par, bool)>::new();
        let mut view = source
            .try_view(RuntimeSourceProjection::Syntax, &mut |site| admit_source(site, budget))
            .map_err(source_error)?;
        while let Some(event) = view
            .try_next(&mut |site| admit_source(site, budget))
            .map_err(source_error)?
        {
            budget.charge(1, 0)?;
            match event {
                RuntimeSourceViewEvent::End => {
                    let frame = frames
                        .pop()
                        .ok_or_else(|| invalid("selected End without frame"))?;
                    if frame.started != frame.width
                        || values.len().checked_sub(frame.base)
                            != frame.width.checked_add(frame.prefix)
                    {
                        return Err(invalid("selected child suffix width").into());
                    }
                    let value = if let Some(value) = frame.ready {
                        if frame.width != 0 {
                            return Err(invalid("selected prepared leaf width").into());
                        }
                        value
                    } else {
                        let mut children = reserve_occurrences(
                            frame
                                .width
                                .checked_add(frame.prefix)
                                .ok_or(DynamicReflectionError::PayloadByteLimit)?,
                            REFLECTED_VALUE_SLOT_BYTES,
                            budget,
                        )?;
                        children.extend(values.drain(frame.base..));
                        // Pattern mode: a node above a pattern variable is the pattern node of
                        // `reflect_flt_pattern`. Among published values only pattern variables
                        // and pattern nodes use a connective.
                        let bound = match *mode {
                            SourceHoles::Fill { .. } => false,
                            SourceHoles::Bind(_) => {
                                budget.charge(children.len(), 0)?;
                                children.iter().any(|(child, _)| child.connective_used)
                            },
                        };
                        if bound {
                            // As in `reflect_flt_pattern`, a hole inside a collection carrier
                            // has no flat positional image.
                            budget.charge(frame.label.len(), 0)?;
                            if matches!(
                                ReflectedStoredField::decode(&frame.label),
                                Some(ReflectedStoredField::Collection(_))
                            ) {
                                return Err(invalid("selected collection pattern hole").into());
                            }
                            context.assemble_pattern(&frame.label, children, budget)?
                        } else {
                            context.assemble(&frame.label, children, budget)?
                        }
                    };
                    push_occurrence(&mut values, value, REFLECTED_VALUE_SLOT_BYTES, budget)?;
                },
                RuntimeSourceViewEvent::Value(value) => {
                    let parent = frames.values.last_mut();
                    let (expected, expected_category, expected_category_mode) =
                        if let Some(parent) = parent {
                            if parent.started == parent.width {
                                return Err(invalid("selected extra child").into());
                            }
                            let (next, later) = parent.children.next()?;
                            parent.children = later;
                            parent.started += 1;
                            let (category, category_mode) =
                                if parent.category_mode == SourceCategoryMode::ProductFactors {
                                    let StoredFieldObligation::Nominal(sort) = next else {
                                        return Err(invalid("selected product factor sort").into());
                                    };
                                    (
                                        Some(self.input_category(sort, budget)?),
                                        SourceCategoryMode::Inherited,
                                    )
                                } else {
                                    (parent.category, parent.category_mode)
                                };
                            let (next, category, category_mode) = self.selected_value_obligation(
                                next,
                                category,
                                category_mode,
                                matches!(value, RuntimeSourceViewValue::Optional(_)),
                                budget,
                            )?;
                            (Some(next), category, category_mode)
                        } else {
                            if values.len() != 0 || root_sort.is_some() {
                                return Err(invalid("selected extra root").into());
                            }
                            (None, Some(category), SourceCategoryMode::Inherited)
                        };
                    let event_category = match &value {
                        RuntimeSourceViewValue::Term { category, .. }
                        | RuntimeSourceViewValue::FreeVariable { category, .. }
                        | RuntimeSourceViewValue::BoundVariable { category, .. }
                        | RuntimeSourceViewValue::Scalar(DynamicValue::TemplateHole {
                            category,
                            ..
                        }) => Some(*category),
                        _ => None,
                    };
                    if event_category.is_some() && event_category != expected_category {
                        return Err(invalid("selected physical category").into());
                    }
                    let nominal = match expected {
                        Some(
                            StoredFieldObligation::Nominal(sort)
                            | StoredFieldObligation::Scope(sort)
                            | StoredFieldObligation::Collection(sort, _),
                        ) => Some(sort),
                        _ => None,
                    };
                    let mut ready = None;
                    let mut prefix = None;
                    let mut category_mode = SourceCategoryMode::Inherited;
                    let base = values.len();
                    let (label, width, children, sort) = match value {
                        RuntimeSourceViewValue::Term { origin, category, head, fields, .. } => {
                            let origin = origin.ok_or_else(|| invalid("selected term origin"))?;
                            let (layout, sort) =
                                self.source_layout(origin, category, head, fields, budget)?;
                            if expected.is_some()
                                && !matches!(expected, Some(StoredFieldObligation::Nominal(actual)) if actual == sort)
                            {
                                return Err(invalid("selected term nominal sort").into());
                            }
                            // Changed on 2026-12-09 (F1R3Lang M1 gate G1, cluster B, repair S1).
                            // An exactly positional authored row is published under the ordinary
                            // constructor label. The earlier text published every authored row
                            // under its stored head.
                            let label = match self.ordinary_label(layout, budget)? {
                                Some(ordinary) => {
                                    budget.charge(ordinary.len(), ordinary.len())?;
                                    let mut label = String::new();
                                    label
                                        .try_reserve_exact(ordinary.len())
                                        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
                                    label.push_str(ordinary);
                                    label
                                },
                                None => ReflectedStoredField::Outer { layout }.encode(budget)?,
                            };
                            (
                                label,
                                fields,
                                StoredChildren::Fields { layout, slot: 0, value: false },
                                sort,
                            )
                        },
                        RuntimeSourceViewValue::Optional(present) => {
                            category_mode = expected_category_mode;
                            let Some(StoredFieldObligation::Field { layout, slot, value: false }) =
                                expected
                            else {
                                return Err(invalid("selected Optional field").into());
                            };
                            (
                                ReflectedStoredField::Optional { present }.encode(budget)?,
                                usize::from(present),
                                StoredChildren::Fields { layout, slot, value: true },
                                fallback,
                            )
                        },
                        RuntimeSourceViewValue::Scope { variables, multiple } => {
                            let sort = nominal.ok_or_else(|| invalid("selected Scope sort"))?;
                            let Some(TheorySortKindImageV1::Function {
                                codomain,
                                multiple: actual,
                                ..
                            }) = self
                                .bindings
                                .image
                                .sorts
                                .get(sort.0 as usize)
                                .map(|sort| &sort.kind)
                            else {
                                return Err(invalid("selected Scope descriptor").into());
                            };
                            if multiple != *actual || (!multiple && variables.len() != 1) {
                                return Err(invalid("selected Scope roster").into());
                            }
                            let arity = u32::try_from(variables.len())
                                .map_err(|_| invalid("selected Scope arity"))?;
                            (
                                ReflectedStoredField::Scope { multiple, arity }.encode(budget)?,
                                1,
                                StoredChildren::Nominal(*codomain),
                                sort,
                            )
                        },
                        RuntimeSourceViewValue::BoundVariable { variable, .. } => {
                            let sort = nominal.unwrap_or(fallback);
                            (
                                ReflectedStoredField::Bound {
                                    depth: variable.scope.0,
                                    slot: variable.binder.0,
                                }
                                .encode(budget)?,
                                0,
                                StoredChildren::Nominal(sort),
                                sort,
                            )
                        },
                        RuntimeSourceViewValue::FreeVariable { category, variable } => {
                            let sort = nominal.unwrap_or(
                                self.bindings
                                    .sort_for_category(category, budget)?
                                    .ok_or_else(|| invalid("selected Free category"))?,
                            );
                            ready = Some(payload::free(&context, variable, sort, budget)?);
                            (String::new(), 0, StoredChildren::Nominal(sort), sort)
                        },
                        RuntimeSourceViewValue::Collection { kind, length } => {
                            category_mode = expected_category_mode;
                            let sort = nominal.unwrap_or(fallback);
                            let Some(TheorySortKindImageV1::Collection {
                                kind: actual,
                                element,
                                ..
                            }) = self
                                .bindings
                                .image
                                .sorts
                                .get(sort.0 as usize)
                                .map(|sort| &sort.kind)
                            else {
                                return Err(invalid("selected collection sort").into());
                            };
                            if kind != *actual {
                                return Err(invalid("selected collection kind").into());
                            }
                            if kind == CollectionKind::PathMap {
                                let mode = if length == 0 {
                                    PathMapModeV1::NeutralEmpty
                                } else {
                                    PathMapModeV1::Map
                                };
                                let label =
                                    ReflectedStoredField::PathMapMode(mode).encode(budget)?;
                                prefix = Some(context.assemble(&label, Vec::new(), budget)?);
                            }
                            (
                                ReflectedStoredField::Collection(kind).encode(budget)?,
                                length,
                                StoredChildren::Nominal(*element),
                                sort,
                            )
                        },
                        RuntimeSourceViewValue::Sequence(length) => {
                            if expected_category_mode == SourceCategoryMode::NativeMap {
                                category_mode = SourceCategoryMode::ProductFactors;
                            }
                            let sort = nominal.ok_or_else(|| invalid("selected product sort"))?;
                            let Some(TheorySortKindImageV1::Product { factors }) = self
                                .bindings
                                .image
                                .sorts
                                .get(sort.0 as usize)
                                .map(|sort| &sort.kind)
                            else {
                                return Err(invalid("selected product descriptor").into());
                            };
                            if length != factors.len() {
                                return Err(invalid("selected product width").into());
                            }
                            (
                                ReflectedStoredField::Product.encode(budget)?,
                                length,
                                StoredChildren::Sorts(factors),
                                sort,
                            )
                        },
                        RuntimeSourceViewValue::Scalar(DynamicValue::TemplateHole {
                            id,
                            category,
                        }) => 'hole: {
                            let previous = holes
                                .get_mut(*id as usize)
                                .ok_or(DynamicReflectionError::InvalidHoleId(*id))?;
                            if previous.is_some_and(|previous| previous != *category) {
                                return Err(
                                    DynamicReflectionError::HoleCategoryConflict(*id).into()
                                );
                            }
                            *previous = Some(*category);
                            let name = hole_names
                                .get(id)
                                .ok_or(DynamicReflectionError::UnknownHole(*id))?;
                            let sort = nominal.unwrap_or(
                                self.bindings
                                    .sort_for_category(*category, budget)?
                                    .ok_or_else(|| invalid("selected hole category"))?,
                            );
                            let (fills, admission, limits) = match &mut *mode {
                                SourceHoles::Fill { fills, admission, limits } => {
                                    (*fills, *admission, *limits)
                                },
                                // Pattern mode: the occurrence binds a pattern variable. The
                                // matcher admits its capture at the hole category.
                                SourceHoles::Bind(binders) => {
                                    ready = Some(binders.bind(*id, name, budget)?);
                                    break 'hole (
                                        String::new(),
                                        0,
                                        StoredChildren::Nominal(sort),
                                        sort,
                                    );
                                },
                            };
                            let fill = fills
                                .get(name)
                                .ok_or(DynamicReflectionError::UnknownHole(*id))?;
                            let head = context.head(fill, budget)?.ok_or(
                                SourcePublicationError::FillCategory {
                                    hole: *id,
                                    category: *category,
                                },
                            )?;
                            budget.charge(head.label().len(), 0)?;
                            let category_matches = match ReflectedStoredField::decode(head.label())
                            {
                                Some(ReflectedStoredField::Outer { layout }) => {
                                    budget.charge(1, 0)?;
                                    self.bindings
                                        .image
                                        .stored_layouts
                                        .get(layout as usize)
                                        .is_some_and(|row| row.category == *category)
                                },
                                Some(
                                    ReflectedStoredField::Scope { .. }
                                    | ReflectedStoredField::Bound { .. }
                                    | ReflectedStoredField::Free { .. }
                                    | ReflectedStoredField::Collection(_)
                                    | ReflectedStoredField::Product,
                                ) => expected_category == Some(*category),
                                Some(
                                    ReflectedStoredField::Optional { .. }
                                    | ReflectedStoredField::Payload(_)
                                    | ReflectedStoredField::PathMapMode(_),
                                ) => false,
                                // An ordinary constructor head over published children is a
                                // value of this language since repair S1. The legacy admission
                                // knows no stored child, so the grammar category of the head
                                // constructor decides for such a fill. The typed admission below
                                // checks the whole fill.
                                None => {
                                    admission.admits_category(fill, &self.fingerprint, *category)
                                        || self
                                            .bindings
                                            .constructor(sort, head.label(), budget)?
                                            .is_some_and(|binding| {
                                                binding.signature.grammar.is_some_and(|grammar| {
                                                    grammar.category == *category
                                                })
                                            })
                                },
                            };
                            if !category_matches {
                                return Err(SourcePublicationError::FillCategory {
                                    hole: *id,
                                    category: *category,
                                });
                            }
                            self.to_kernel_at_sort(fill, sort, limits, budget)?;
                            let ground = head.ground();
                            let bytes = models::rust::rholang::protobuf_encoder::encoded_len(fill);
                            budget.charge(bytes, bytes)?;
                            ready = Some((fill.clone(), ground));
                            (String::new(), 0, StoredChildren::Nominal(sort), sort)
                        },
                        RuntimeSourceViewValue::Text(text) => (
                            encode_dynamic_native_label(DynamicNativeRef::Text(text), budget)?,
                            0,
                            StoredChildren::Nominal(nominal.unwrap_or(fallback)),
                            nominal.unwrap_or(fallback),
                        ),
                        RuntimeSourceViewValue::Scalar(value) => {
                            let native = match value {
                                DynamicValue::Integer(value) => DynamicNativeRef::Integer(*value),
                                DynamicValue::Boolean(value) => DynamicNativeRef::Boolean(*value),
                                DynamicValue::BigInt(bytes) => DynamicNativeRef::BigInt(bytes),
                                DynamicValue::BigRat { numerator, denominator } => {
                                    DynamicNativeRef::BigRat { numerator, denominator }
                                },
                                DynamicValue::FixedPoint { unscaled, scale } => {
                                    DynamicNativeRef::FixedPoint { unscaled, scale: *scale }
                                },
                                _ => return Err(invalid("selected scalar carrier").into()),
                            };
                            (
                                encode_dynamic_native_label(native, budget)?,
                                0,
                                StoredChildren::Nominal(nominal.unwrap_or(fallback)),
                                nominal.unwrap_or(fallback),
                            )
                        },
                        RuntimeSourceViewValue::Unit => {
                            ("^dynamic-unit".into(), 0, StoredChildren::Nominal(fallback), fallback)
                        },
                        RuntimeSourceViewValue::GuestBody { capture, selector, bounds } => {
                            if expected
                                != Some(StoredFieldObligation::Payload(StoredPayloadRole::Value(
                                    StoredPayloadAtom::Guest,
                                )))
                            {
                                return Err(invalid("selected guest field").into());
                            }
                            ready =
                                Some(payload::guest(&context, capture, selector, bounds, budget)?);
                            (String::new(), 0, StoredChildren::Nominal(fallback), fallback)
                        },
                        RuntimeSourceViewValue::Predicate(predicate) => {
                            if expected
                                != Some(StoredFieldObligation::Payload(StoredPayloadRole::Value(
                                    StoredPayloadAtom::Predicate,
                                )))
                            {
                                return Err(invalid("selected predicate field").into());
                            }
                            ready = Some(payload::predicate(&context, predicate, budget)?);
                            (String::new(), 0, StoredChildren::Nominal(fallback), fallback)
                        },
                    };
                    if frames.len() == 0 {
                        root_sort = Some(sort);
                    }
                    let prefix_count = usize::from(prefix.is_some());
                    if let Some(value) = prefix {
                        push_occurrence(&mut values, value, REFLECTED_VALUE_SLOT_BYTES, budget)?;
                    }
                    push_occurrence(
                        &mut frames,
                        SourceFrame {
                            label,
                            children,
                            category: expected_category,
                            category_mode,
                            width,
                            started: 0,
                            base,
                            prefix: prefix_count,
                            ready,
                        },
                        70,
                        budget,
                    )?;
                },
            }
        }
        if frames.len() != 0 || values.len() != 1 {
            return Err(invalid("selected incomplete root").into());
        }
        let (value, _) = values
            .pop()
            .ok_or_else(|| invalid("selected missing root"))?;
        let sort = root_sort.ok_or_else(|| invalid("selected missing root sort"))?;
        let mut hole_categories = reserve_occurrences(holes.len(), 4, budget)?;
        for (index, category) in holes.into_iter().enumerate() {
            budget.charge(1, 0)?;
            hole_categories
                .push(category.ok_or(DynamicReflectionError::MissingHole(index as u32))?);
        }
        // A pattern is not a kernel input. The matcher admits its subject and each capture.
        if let SourceHoles::Fill { limits, .. } = *mode {
            self.to_kernel_at_sort(&value, sort, limits, budget)?;
        }
        Ok(PublishedSource { value, sort, hole_categories })
    }
}

mod payload;
