//! Action-table consumer for the admitted owned-engine domain.

use super::{decode_token, reduce, term_category, OwnedTerm};
use crate::wpda_owned::token_bindings::{matches_prefix, OwnedTokenBindings};
use crate::wpda_owned::{engine::OwnedEngineActions, source::OwnedTokenSource};
use crate::wpda_rule_analysis::{
    atomic_prefix::UnifiedDescriptor,
    authored_action::{
        authored_action_categories_admitted, try_observe_authored_actions_admitted,
        AuthoredActionInput, AuthoredActionObservation, AuthoredActionShape,
    },
    authored_descriptors::OwnedWpdaDescriptors,
    authored_synthesis::AuthoredRuleOrigin,
    prefix_bucket::PrefixBuckets,
    prefix_pattern::NeutralPattern,
    synthetic::SyntheticRole,
};
use crate::wpda_runtime::{
    ActionArg, ActionContext, ActionInvocationError, ActionSignature, SemanticBuilder, ANY_CAT,
};
use mettail_grammar_core::{
    CategoryId, CollectionKind, DynamicValue, ProductionId, ReductionPlan, RuntimeError,
    RuntimeSource, RuntimeSourceArgument, RuntimeSourceField, RuntimeSourceKind, RuntimeSourceNode,
    RuntimeSourceOrigin, RuntimeSourcePayload, RuntimeSourceProjection, SourceSpan, SyntaxItem,
    TokenId,
};
use std::any::Any;
use std::collections::BTreeMap;

mod retained;

#[derive(Debug)]
pub enum OwnedActionBuildError {
    Source(String),
    Unsupported {
        category: u16,
        rule: u16,
        feature: &'static str,
    },
    MissingCategory(String),
    InvalidProduction(usize),
    InvalidReduction(usize),
    Arity {
        category: u16,
        rule: u16,
        expected: usize,
        actual: usize,
    },
}

struct Row<'grammar> {
    plan: Option<&'grammar ReductionPlan>,
    expected: Vec<u16>,
    ignore_keyword: bool,
    decode_literal: bool,
    variable_category: Option<CategoryId>,
    literal_category: Option<CategoryId>,
    literal_token: Option<TokenId>,
    literal_home_patterns: Vec<(NeutralPattern, Option<NeutralPattern>)>,
    inputs: Vec<Input>,
    production: Option<ProductionId>,
    category_children: Vec<usize>,
    selected_fields: Vec<RuntimeSourceField>,
    retained: Option<retained::RetainedAction>,
    synthetic: Option<SyntheticAction>,
}

enum SyntheticAction {
    Apply {
        domain: u16,
        core_domain: CategoryId,
    },
    MApply {
        domain: u16,
        core_domain: CategoryId,
    },
    Lam {
        binder: Vec<usize>,
        body: Vec<usize>,
    },
    MLam {
        binder: Vec<usize>,
        body: Vec<usize>,
    },
    Collection {
        key: u16,
        value: Option<u16>,
        kind: CollectionKind,
    },
}

enum Input {
    Term(u16),
    Collection { category: u16, kind: CollectionKind },
}

/// Retain only the original atomic home rows at this action's exact WPDA
/// coordinates. Core category IDs are a separate mapping, checked at decode.
fn literal_home_patterns(
    category: u16,
    rule: u16,
    buckets: &PrefixBuckets<NeutralPattern, NeutralPattern>,
) -> Vec<(NeutralPattern, Option<NeutralPattern>)> {
    buckets
        .1
        .iter()
        .filter_map(|key| buckets.0.get(key))
        .flat_map(|bucket| &bucket.descs)
        .filter_map(|descriptor| match descriptor {
            UnifiedDescriptor::Atomic(arm)
                if arm.category_src_idx == category && arm.rule_idx == rule =>
            {
                Some((arm.pattern.clone(), arm.extra_guard.clone()))
            },
            _ => None,
        })
        .collect()
}

/// Borrow the single collection slot already recognized by Core normalization.
/// The outer separator/nonempty semantics and reduction plan remain untouched;
/// this is not recursive wrapper normalization.
fn collection_action_slot(item: &SyntaxItem) -> Option<(&CategoryId, &CollectionKind)> {
    let source = match item {
        SyntaxItem::Separated { source, .. } => source.as_ref(),
        source => source,
    };
    match source {
        SyntaxItem::Collection { key: None, element, kind, .. } => Some((element, kind)),
        _ => None,
    }
}

pub enum OwnedActionPreparationEvent<'a, P> {
    Domain(&'a OwnedWpdaDescriptors<P>),
    Selection { slots: usize, bytes: usize },
}

pub struct OwnedActionProvider<'source, 'session, 'parser, 'input, 'grammar> {
    source: &'source OwnedTokenSource<'session, 'parser, 'input, 'grammar>,
    rows: Vec<Vec<Row<'grammar>>>,
    core_categories: Vec<CategoryId>,
    semantic_keys: Option<crate::wpda_owned::semantic_keys::OwnedSemanticKeys>,
}

impl<'source, 'session, 'parser, 'input, 'grammar>
    OwnedActionProvider<'source, 'session, 'parser, 'input, 'grammar>
{
    /// Admission prepays the complete classifier/action-row domain before
    /// source reads, classification, and allocation. No unsupported row is
    /// dropped. This callback is not a replacement for installed-grammar limits.
    pub fn new<P>(
        source: &'source OwnedTokenSource<'session, 'parser, 'input, 'grammar>,
        descriptors: &OwnedWpdaDescriptors<P>,
        admit: impl FnOnce(&OwnedWpdaDescriptors<P>) -> Result<(), OwnedActionBuildError>,
    ) -> Result<Self, OwnedActionBuildError> {
        let mut admit = Some(admit);
        Self::new_with_preparation(source, descriptors, |event| match event {
            OwnedActionPreparationEvent::Domain(descriptors) => {
                admit.take().expect("one action preparation domain")(descriptors)
            },
            OwnedActionPreparationEvent::Selection { .. } => Ok(()),
        })
    }

    pub fn new_with_preparation<P>(
        source: &'source OwnedTokenSource<'session, 'parser, 'input, 'grammar>,
        descriptors: &OwnedWpdaDescriptors<P>,
        mut admit: impl FnMut(OwnedActionPreparationEvent<'_, P>) -> Result<(), OwnedActionBuildError>,
    ) -> Result<Self, OwnedActionBuildError> {
        admit(OwnedActionPreparationEvent::Domain(descriptors))?;
        if !crate::wpda_owned::structural::category_domain_is_disjoint(
            descriptors.synthesis.categories.len(),
        ) {
            return Err(OwnedActionBuildError::Source(
                "reserved structural category collision".into(),
            ));
        }
        let admitted = source.session().admitted_grammar();
        let grammar = admitted.grammar();
        let core_categories = authored_action_categories_admitted(admitted, descriptors)
            .map_err(|error| OwnedActionBuildError::Source(format!("{error:?}")))?;
        let category_names: BTreeMap<_, _> = descriptors
            .synthesis
            .categories
            .iter()
            .map(String::as_str)
            .zip(core_categories.iter().copied())
            .collect();
        let shapes = try_observe_authored_actions_admitted(
            admitted, descriptors, |_, _| Ok::<_, OwnedActionBuildError>(()),
            |context, observation| {
                let synthetic = Self::prepare_synthetic(
                    &context, &observation, &descriptors.synthesis.store,
                    &category_names, &core_categories, grammar,
                )?;
                let retained = if synthetic.is_some() {
                    None
                } else if let AuthoredActionObservation::Binder(shape) = &observation {
                    if shape.action_args.iter().any(|kind| !matches!(
                        kind,
                        crate::wpda_rule_analysis::binder::ActionArgKind::Term(_)
                            | crate::wpda_rule_analysis::binder::ActionArgKind::CollectionDrain { .. }
                    )) {
                        let AuthoredRuleOrigin::User { production_index, .. } = context.selected_rule.origin else {
                            return Err(OwnedActionBuildError::Source("retained synthetic action".into()));
                        };
                        let production = grammar.productions.get(production_index)
                            .ok_or(OwnedActionBuildError::InvalidProduction(production_index))?;
                        Some(retained::prepare(
                            &context, shape, production, grammar, &descriptors.synthesis.categories, &core_categories,
                        )?)
                    } else {
                        None
                    }
                } else {
                    None
                };
                let selected_fields = if synthetic.is_some() || retained.is_some() {
                    Vec::new()
                } else {
                    match &observation {
                        AuthoredActionObservation::Binder(shape) => {
                            let AuthoredRuleOrigin::User { production_index, .. } = context.selected_rule.origin else {
                                return Err(OwnedActionBuildError::Source("flat selected synthetic action".into()));
                            };
                            let production = grammar.productions.get(production_index)
                                .ok_or(OwnedActionBuildError::InvalidProduction(production_index))?;
                            retained::selected_fields(&context, shape, production, &mut |slots, bytes| {
                                admit(OwnedActionPreparationEvent::Selection { slots, bytes })
                            })?
                        },
                        AuthoredActionObservation::Collection { inputs, .. }
                        | AuthoredActionObservation::Atomic { inputs, .. }
                        | AuthoredActionObservation::Infix { inputs, .. } => inputs.iter().map(|input| {
                            RuntimeSourceField::Value { path: vec![input.input_index] }
                        }).collect(),
                        AuthoredActionObservation::Unsupported(_) => Vec::new(),
                    }
                };
                Ok((observation.into_shape(), retained, synthetic, selected_fields))
            },
        ).map_err(|error| OwnedActionBuildError::Source(format!("{error:?}")))?;
        let mut rows = Vec::with_capacity(shapes.len());
        for (cat, shapes) in shapes.into_iter().enumerate() {
            let mut category_rows = Vec::with_capacity(shapes.len());
            for (rule, (shape, retained, synthetic, selected_fields)) in
                shapes.into_iter().enumerate()
            {
                let category = cat as u16;
                let local_rule = rule as u16;
                let unsupported = |feature| OwnedActionBuildError::Unsupported {
                    category,
                    rule: local_rule,
                    feature,
                };
                let origin = descriptors.synthesis.per_category[cat][rule].origin;
                if let Some(synthetic) = synthetic {
                    let expected = match &synthetic {
                        SyntheticAction::Apply { domain, .. } => vec![category, *domain],
                        SyntheticAction::MApply { .. } => vec![category, ANY_CAT],
                        SyntheticAction::Collection { .. } => vec![ANY_CAT],
                        SyntheticAction::Lam { .. } | SyntheticAction::MLam { .. } => {
                            vec![ANY_CAT, category]
                        },
                    };
                    category_rows.push(Row {
                        plan: None,
                        expected,
                        ignore_keyword: false,
                        decode_literal: false,
                        variable_category: None,
                        literal_category: None,
                        literal_token: None,
                        literal_home_patterns: Vec::new(),
                        inputs: Vec::new(),
                        production: None,
                        category_children: Vec::new(),
                        selected_fields: Vec::new(),
                        retained: None,
                        synthetic: Some(synthetic),
                    });
                    continue;
                }
                if origin == AuthoredRuleOrigin::Synthetic
                    && matches!(shape, AuthoredActionShape::Variable)
                {
                    let core_category = core_categories[cat];
                    if !grammar
                        .categories
                        .get(core_category.0 as usize)
                        .is_some_and(|category| category.admits_variables)
                    {
                        return Err(unsupported("declared category forbids variables"));
                    }
                    category_rows.push(Row {
                        plan: None,
                        expected: vec![ANY_CAT],
                        ignore_keyword: false,
                        decode_literal: false,
                        variable_category: Some(core_category),
                        literal_category: None,
                        literal_token: None,
                        literal_home_patterns: Vec::new(),
                        inputs: Vec::new(),
                        production: None,
                        category_children: Vec::new(),
                        selected_fields: Vec::new(),
                        retained: None,
                        synthetic: None,
                    });
                    continue;
                }
                if origin == AuthoredRuleOrigin::Synthetic
                    && matches!(shape, AuthoredActionShape::Literal)
                {
                    category_rows.push(Row {
                        plan: None,
                        expected: vec![ANY_CAT],
                        ignore_keyword: false,
                        decode_literal: true,
                        variable_category: None,
                        literal_category: Some(core_categories[cat]),
                        literal_token: None,
                        literal_home_patterns: literal_home_patterns(
                            category,
                            local_rule,
                            &descriptors.prefixes[cat],
                        ),
                        inputs: Vec::new(),
                        production: None,
                        category_children: Vec::new(),
                        selected_fields: Vec::new(),
                        retained: None,
                        synthetic: None,
                    });
                    continue;
                }
                let AuthoredRuleOrigin::User { production_index, .. } = origin else {
                    return Err(unsupported("synthetic semantic binding"));
                };
                let production = grammar
                    .productions
                    .get(production_index)
                    .ok_or(OwnedActionBuildError::InvalidProduction(production_index))?;
                let plan = grammar
                    .reductions
                    .get(production.reduction as usize)
                    .ok_or(OwnedActionBuildError::InvalidReduction(
                        production.reduction as usize,
                    ))?;
                let decode_literal = matches!(shape, AuthoredActionShape::Literal);
                let mut inputs = Vec::new();
                let mut literal_token = None;
                let lookup = |name: String| {
                    descriptors
                        .synthesis
                        .categories
                        .iter()
                        .position(|category| category == &name)
                        .map(|index| index as u16)
                        .ok_or(OwnedActionBuildError::MissingCategory(name))
                };
                let (expected, ignore_keyword) = if let Some(retained) = &retained {
                    (retained.expected.clone(), false)
                } else {
                    match shape {
                        AuthoredActionShape::Variable => {
                            return Err(unsupported("nonsynthetic variable action"))
                        },
                        AuthoredActionShape::Literal => {
                            let [SyntaxItem::CaptureToken { token, .. }] =
                                production.syntax.as_slice()
                            else {
                                return Err(unsupported("authored literal token binding"));
                            };
                            literal_token = Some(*token);
                            (vec![ANY_CAT], false)
                        },
                        AuthoredActionShape::Inputs(shapes) => {
                            let mut expected = Vec::with_capacity(shapes.len());
                            for (index, shape) in shapes.into_iter().enumerate() {
                                match shape {
                                    AuthoredActionInput::Term(name) => {
                                        let category = lookup(name)?;
                                        expected.push(category);
                                        inputs.push(Input::Term(category));
                                    },
                                    AuthoredActionInput::Collection { category: name, kind } => {
                                        if matches!(
                                            kind,
                                            CollectionKind::Map | CollectionKind::PathMap
                                        ) {
                                            return Err(unsupported("key/value collection action"));
                                        }
                                        let category = lookup(name)?;
                                        let Some((element, actual_kind)) = production
                                            .syntax
                                            .iter()
                                            .filter(|item| !matches!(item, SyntaxItem::Token(_)))
                                            .nth(index)
                                            .and_then(collection_action_slot)
                                        else {
                                            return Err(unsupported(
                                                "collection requires exact authored slot",
                                            ));
                                        };
                                        if *element != core_categories[usize::from(category)]
                                            || *actual_kind != kind
                                        {
                                            return Err(unsupported(
                                                "collection slot differs from original action",
                                            ));
                                        }
                                        expected.push(ANY_CAT);
                                        inputs.push(Input::Collection { category, kind });
                                    },
                                }
                            }
                            (expected, false)
                        },
                        AuthoredActionShape::Keyword => (vec![ANY_CAT], true),
                        AuthoredActionShape::Unsupported(feature) => {
                            return Err(unsupported(feature))
                        },
                    }
                };
                let actual = retained.as_ref().map_or_else(
                    || if ignore_keyword { 0 } else { expected.len() },
                    retained::RetainedAction::raw_arity,
                );
                if actual != usize::from(plan.input_arity) || expected.len() > usize::from(u8::MAX)
                {
                    return Err(OwnedActionBuildError::Arity {
                        category,
                        rule: local_rule,
                        expected: usize::from(plan.input_arity),
                        actual,
                    });
                }
                // Ranked rows use only the checked flat category-slot bridge.
                // Unranked rows retain the original worker's early return.
                let mut category_children = Vec::new();
                if production.precedence.binding_power.is_some() {
                    let mut index = 0;
                    for item in &production.syntax {
                        match item {
                            SyntaxItem::Token(_) => {},
                            SyntaxItem::Category { category: actual_category, .. } => {
                                let Some(Input::Term(category)) = inputs.get(index) else {
                                    return Err(unsupported(
                                        "ranked source/action category bridge",
                                    ));
                                };
                                if *actual_category != core_categories[usize::from(*category)] {
                                    return Err(unsupported(
                                        "ranked source/action category mismatch",
                                    ));
                                }
                                if *actual_category == production.result {
                                    category_children.push(index);
                                }
                                index += 1;
                            },
                            _ => return Err(unsupported("ranked nonflat action")),
                        }
                    }
                    if index != inputs.len() {
                        return Err(unsupported("ranked source/action arity bridge"));
                    }
                }
                category_rows.push(Row {
                    plan: Some(plan),
                    expected,
                    ignore_keyword,
                    decode_literal,
                    variable_category: None,
                    literal_category: None,
                    literal_token,
                    literal_home_patterns: Vec::new(),
                    inputs,
                    production: Some(production.id),
                    category_children,
                    selected_fields,
                    retained,
                    synthetic: None,
                });
            }
            rows.push(category_rows);
        }
        let semantic_keys =
            crate::wpda_owned::semantic_keys::OwnedSemanticKeys::new(source, descriptors);
        Ok(Self {
            source,
            rows,
            core_categories,
            semantic_keys,
        })
    }

    fn prepare_synthetic(
        context: &crate::wpda_rule_analysis::authored_action::AuthoredActionContext<'_, '_>,
        observation: &AuthoredActionObservation<'_>,
        store: &mettail_grammar_core::AuthoredRuleStore,
        categories: &BTreeMap<&str, CategoryId>,
        core_categories: &[CategoryId],
        grammar: &mettail_grammar_core::GrammarCoreV1,
    ) -> Result<Option<SyntheticAction>, OwnedActionBuildError> {
        use crate::wpda_owned::semantic_roster::{self, SourceSemanticFieldKind as F};
        use crate::wpda_rule_analysis::binder::rule::BinderRuleReader;
        use crate::wpda_rule_analysis::binder::ActionArgKind;
        use crate::wpda_rule_analysis::binder_action_fields::{self, SelectedActionField};
        let invalid =
            || OwnedActionBuildError::Source("synthetic source observation mismatch".into());
        let payload = context.selected_rule;
        if payload.origin != AuthoredRuleOrigin::Synthetic {
            if payload.synthetic_role.is_some() {
                return Err(invalid());
            }
            return Ok(None);
        }
        let role = payload.synthetic_role.ok_or_else(invalid)?;
        if !matches!(
            role,
            SyntheticRole::Variable
                | SyntheticRole::Apply
                | SyntheticRole::MApply
                | SyntheticRole::Lam
                | SyntheticRole::MLam
                | SyntheticRole::Collection
        ) {
            return Ok(None);
        }
        let home = *core_categories
            .get(context.category_index)
            .ok_or_else(invalid)?;
        let fields = semantic_roster::synthetic_action_fields(
            grammar,
            store,
            context.reader,
            payload,
            home,
            categories,
        )
        .ok_or_else(invalid)?;
        let lookup = |category| {
            core_categories
                .iter()
                .position(|value| *value == category)
                .and_then(|index| u16::try_from(index).ok())
                .ok_or_else(invalid)
        };
        match role {
            SyntheticRole::Collection => {
                let declaration = grammar
                    .categories
                    .get(home.0 as usize)
                    .filter(|declaration| declaration.id == home)
                    .ok_or_else(invalid)?;
                let mettail_grammar_core::Carrier::Collection(carrier) = &declaration.carrier
                else {
                    return Err(invalid());
                };
                let [field] = fields.as_slice() else {
                    return Err(invalid());
                };
                if field.optional
                    || !matches!(field.kind, F::Collection { kind, .. } if kind == carrier.kind)
                {
                    return Err(invalid());
                }
                let AuthoredActionObservation::Collection { shape, .. } = observation else {
                    return Err(invalid());
                };
                if shape.element_cat != carrier.key
                    || (carrier.kind == CollectionKind::Map
                        && shape.value_cat.as_deref() != carrier.value.as_deref())
                    || &shape.coll_kind
                        != crate::wpda_rule_analysis::authored::collection_kind(carrier.kind)
                {
                    return Err(invalid());
                }
                let key = lookup(*categories.get(carrier.key.as_str()).ok_or_else(invalid)?)?;
                let value = if matches!(carrier.kind, CollectionKind::Map | CollectionKind::PathMap)
                {
                    Some(lookup(
                        *categories
                            .get(carrier.value.as_deref().ok_or_else(invalid)?)
                            .ok_or_else(invalid)?,
                    )?)
                } else {
                    if carrier.value.is_some() {
                        return Err(invalid());
                    }
                    None
                };
                Ok(Some(SyntheticAction::Collection { key, value, kind: carrier.kind }))
            },
            SyntheticRole::Variable => {
                if !matches!(
                    observation,
                    AuthoredActionObservation::Atomic {
                        shape: crate::wpda_rule_analysis::atomic::AtomicDescriptor::VarRule { .. },
                        ..
                    }
                ) {
                    return Err(invalid());
                }
                Ok(None)
            },
            SyntheticRole::Apply | SyntheticRole::MApply => {
                let [first, second] = fields.as_slice() else {
                    return Err(invalid());
                };
                if first.optional || second.optional || first.kind != F::Term(home) {
                    return Err(invalid());
                }
                let (domain, multiple) = match (role, second.kind) {
                    (SyntheticRole::Apply, F::Term(domain)) => (domain, false),
                    (
                        SyntheticRole::MApply,
                        F::Collection { category, kind: CollectionKind::List },
                    ) => (category, true),
                    _ => return Err(invalid()),
                };
                let AuthoredActionObservation::Binder(shape) = observation else {
                    return Err(invalid());
                };
                let [ActionArgKind::Term(function), argument] = shape.action_args.as_slice() else {
                    return Err(invalid());
                };
                if categories.get(function.as_str()).copied() != Some(home)
                    || shape.action_arity != 2
                {
                    return Err(invalid());
                }
                match (multiple, argument) {
                    (false, ActionArgKind::Term(name))
                        if categories.get(name.as_str()).copied() == Some(domain) => {},
                    (true, ActionArgKind::CollectionDrain { elem_cat, coll_kind })
                        if categories.get(elem_cat.as_str()).copied() == Some(domain)
                            && *coll_kind == mettail_ast::types::CollectionType::Vec => {},
                    _ => return Err(invalid()),
                }
                let engine_domain = lookup(domain)?;
                Ok(Some(if multiple {
                    SyntheticAction::MApply {
                        domain: engine_domain,
                        core_domain: domain,
                    }
                } else {
                    SyntheticAction::Apply {
                        domain: engine_domain,
                        core_domain: domain,
                    }
                }))
            },
            SyntheticRole::Lam | SyntheticRole::MLam => {
                let multiple = role == SyntheticRole::MLam;
                let AuthoredActionObservation::Binder(shape) = observation else {
                    return Err(invalid());
                };
                let [binder_kind, ActionArgKind::Term(body_category)] =
                    shape.action_args.as_slice()
                else {
                    return Err(invalid());
                };
                if !matches!(
                    (multiple, binder_kind),
                    (false, ActionArgKind::BinderName) | (true, ActionArgKind::BinderList)
                ) || shape.action_arity != 2
                    || categories.get(body_category.as_str()).copied() != Some(home)
                {
                    return Err(invalid());
                }
                let parameters = context
                    .reader
                    .term_context(payload.rule)
                    .ok_or_else(invalid)?;
                let layout = crate::wpda_rule_analysis::field_layout::field_layout_in(
                    context.reader,
                    parameters,
                    context.reader.syntax_pattern(payload.rule),
                );
                let selected = binder_action_fields::select_fields_in(
                    context.reader,
                    payload.rule,
                    &layout,
                    shape,
                )
                .map_err(|_| invalid())?;
                let [SelectedActionField::Scope {
                    binder,
                    body,
                    multiple: selected_multiple,
                    optional: false,
                }] = selected.as_slice()
                else {
                    return Err(invalid());
                };
                if *selected_multiple != multiple
                    || binder.as_slice() != [0]
                    || body.as_slice() != [1]
                {
                    return Err(invalid());
                }
                Ok(Some(if multiple {
                    SyntheticAction::MLam {
                        binder: binder.clone(),
                        body: body.clone(),
                    }
                } else {
                    SyntheticAction::Lam {
                        binder: binder.clone(),
                        body: body.clone(),
                    }
                }))
            },
            _ => Err(invalid()),
        }
    }

    fn row(&self, category: u16, rule: u16) -> Option<&Row<'grammar>> {
        self.rows.get(usize::from(category))?.get(usize::from(rule))
    }

    fn source_origin(
        &self,
        category: u16,
        rule: Option<u16>,
        production: Option<ProductionId>,
        span: SourceSpan,
    ) -> Result<RuntimeSourceOrigin, ActionInvocationError> {
        let core_category = self
            .core_categories
            .get(usize::from(category))
            .copied()
            .ok_or(ActionInvocationError::InvalidActionContext)?;
        let authored = match production {
            Some(id) => {
                let definition = self
                    .source
                    .session()
                    .grammar()
                    .productions
                    .get(id.0 as usize)
                    .filter(|definition| definition.id == id)
                    .ok_or(ActionInvocationError::InvalidActionContext)?;
                if definition.result != core_category {
                    return Err(ActionInvocationError::InvalidActionContext);
                }
                definition.authored
            },
            None => None,
        };
        Ok(RuntimeSourceOrigin {
            grammar_fingerprint: self.source.session().image().core_fingerprint,
            category: core_category,
            engine_category: category,
            engine_rule: rule,
            production,
            authored,
            span,
        })
    }

    fn source_of(&self, term: &OwnedTerm) -> Result<RuntimeSource, ActionInvocationError> {
        if let Some(source) = &term.source {
            if source.node().origin.grammar_fingerprint
                != self.source.session().image().core_fingerprint
            {
                return Err(ActionInvocationError::InvalidActionContext);
            }
            return Ok(source.clone());
        }
        Ok(RuntimeSource::new(RuntimeSourceNode {
            origin: self.source_origin(term.category, None, term.production, term.span)?,
            kind: RuntimeSourceKind::Leaf {
                syntax: term.syntax.clone(),
                value: term.value.clone(),
            },
        }))
    }

    fn attach_leaf(
        &self,
        mut term: OwnedTerm,
        rule: Option<u16>,
    ) -> Result<OwnedTerm, ActionInvocationError> {
        term.source = Some(RuntimeSource::new(RuntimeSourceNode {
            origin: self.source_origin(term.category, rule, term.production, term.span)?,
            kind: RuntimeSourceKind::Leaf {
                syntax: term.syntax.clone(),
                value: term.value.clone(),
            },
        }));
        Ok(term)
    }

    fn span(&self, context: ActionContext) -> Result<SourceSpan, ActionInvocationError> {
        let (lo, hi) = context
            .source_positions
            .ok_or(ActionInvocationError::MissingActionContext)?;
        let start = self
            .source
            .position(lo as usize)
            .ok_or(ActionInvocationError::InvalidActionContext)?
            .offset;
        let end = self
            .source
            .position(hi as usize)
            .ok_or(ActionInvocationError::InvalidActionContext)?
            .offset;
        // Exact apply_rule projection: the logical EOF edge may end one past
        // input.end. Structural holes already have their original logical width.
        let end = end.min(self.source.session().input_end());
        if start > end {
            return Err(ActionInvocationError::InvalidActionContext);
        }
        Ok(SourceSpan {
            start: u32::try_from(start).map_err(|_| ActionInvocationError::InvalidActionContext)?,
            end: u32::try_from(end).map_err(|_| ActionInvocationError::InvalidActionContext)?,
        })
    }

    fn literal(
        &self,
        category: u16,
        arg: &ActionArg,
        span: SourceSpan,
        expected_category: Option<CategoryId>,
        expected_token: Option<TokenId>,
        home_patterns: &[(NeutralPattern, Option<NeutralPattern>)],
    ) -> Result<Option<OwnedTerm>, ActionInvocationError> {
        let ActionArg::Token { kind, text, pos, occurrence } = arg else {
            return Ok(None);
        };
        let occurrence = occurrence.ok_or(ActionInvocationError::MissingTokenOccurrence)?;
        let edge = self
            .source
            .token_occurrence(*pos, occurrence as usize)
            .ok_or(ActionInvocationError::InvalidTokenOccurrence)?;
        let start = self
            .source
            .position(*pos)
            .ok_or(ActionInvocationError::InvalidTokenOccurrence)?;
        let definition = self
            .source
            .session()
            .grammar()
            .tokens
            .get(edge.token.0 as usize)
            .ok_or(ActionInvocationError::InvalidTokenOccurrence)?;
        if expected_token.is_some_and(|token| token != edge.token) {
            return Err(ActionInvocationError::InvalidTokenOccurrence);
        }
        if self
            .source
            .session()
            .input_slice(start.offset, edge.end.offset)
            != Some(text.as_str())
        {
            return Err(ActionInvocationError::InvalidTokenOccurrence);
        }
        if let Some(category) = expected_category {
            // Synthetic native literals use the original retained token-kind
            // observation, never a decoder inferred from spelling. Macro Core
            // builtins may lack a category tag; only the original home literal
            // pattern/guard can authorize that absence. A contradictory tag is
            // still refused. Authored exact-token captures keep their old path.
            let actual_kind = OwnedTokenBindings::new(self.source.session().grammar())
                .and_then(|bindings| bindings.resolve(edge.token, text))
                .map_err(|_| ActionInvocationError::InvalidTokenOccurrence)?;
            let category_matches = match definition.category {
                Some(actual) => actual == category,
                None => home_patterns
                    .iter()
                    .any(|(pattern, guard)| matches_prefix(pattern, guard.as_ref(), kind)),
            };
            if actual_kind != *kind || !category_matches {
                return Err(ActionInvocationError::InvalidTokenOccurrence);
            }
        }
        let term = decode_token(self.source.session(), category, edge.token, text, span)?;
        self.attach_leaf(term, None).map(Some)
    }

    fn collection(
        &self,
        category: u16,
        value_category: Option<u16>,
        kind: CollectionKind,
        drained: Vec<ActionArg>,
        span: SourceSpan,
    ) -> Result<Option<OwnedTerm>, ActionInvocationError> {
        let items = match ActionArg::try_into_terms::<OwnedTerm>(drained) {
            Ok(items) => items,
            Err(_) => {
                crate::wpda_runtime::note_coll_action_downcast_abandon();
                return Ok(None);
            },
        };
        if (value_category.is_some() && items.len() % 2 != 0)
            || items.iter().enumerate().any(|(index, item)| {
                item.category
                    != if index % 2 == 1 {
                        value_category.unwrap_or(category)
                    } else {
                        category
                    }
            })
        {
            crate::wpda_runtime::note_coll_action_downcast_abandon();
            return Ok(None);
        }
        let project = |field: fn(&OwnedTerm) -> &DynamicValue| {
            if value_category.is_some() {
                items
                    .chunks_exact(2)
                    .map(|pair| {
                        DynamicValue::Sequence(vec![
                            field(&pair[0]).clone(),
                            field(&pair[1]).clone(),
                        ])
                    })
                    .collect()
            } else {
                items.iter().map(|item| field(item).clone()).collect()
            }
        };
        // Exact FinalizeCollection projection order: syntax, then values.
        let (syntax, syntax_order) =
            DynamicValue::collection_with_order(kind, project(|item| &item.syntax))
                .map_err(Self::collection_error)?;
        let (value, value_order) =
            DynamicValue::collection_with_order(kind, project(|item| &item.value))
                .map_err(Self::collection_error)?;
        let sources = items
            .iter()
            .map(|item| self.source_of(item))
            .collect::<Result<Vec<_>, _>>()?;
        let sources = if value_category.is_some() {
            let origin = self.source_origin(category, None, None, span)?;
            sources
                .chunks_exact(2)
                .map(|pair| {
                    let project = |projection| {
                        DynamicValue::Sequence(
                            pair.iter()
                                .map(|source| DynamicValue::Source {
                                    source: source.clone(),
                                    projection,
                                })
                                .collect(),
                        )
                    };
                    RuntimeSource::new(RuntimeSourceNode {
                        origin: origin.clone(),
                        kind: RuntimeSourceKind::Leaf {
                            syntax: project(RuntimeSourceProjection::Syntax),
                            value: project(RuntimeSourceProjection::Value),
                        },
                    })
                })
                .collect()
        } else {
            sources
        };
        let source = RuntimeSource::new(RuntimeSourceNode {
            origin: self.source_origin(category, None, None, span)?,
            kind: RuntimeSourceKind::Collection {
                kind,
                items: sources,
                syntax_order,
                value_order,
            },
        });
        Ok(Some(OwnedTerm {
            source: Some(source),
            category: ANY_CAT,
            production: None,
            syntax,
            value,
            span,
        }))
    }

    fn execute_synthetic(
        &self,
        category: u16,
        rule: u16,
        action: &SyntheticAction,
        builder: &mut SemanticBuilder,
        args: &[ActionArg],
        span: SourceSpan,
    ) -> Result<(), ActionInvocationError> {
        use mettail_grammar_core::{RuntimeSourceHead, RuntimeSourceProjection};
        let child = |index: usize, expected: u16| {
            let ActionArg::Term { value, .. } = args.get(index)? else {
                return None;
            };
            let term = value.downcast_ref::<OwnedTerm>()?;
            (term.category == expected).then_some(term)
        };
        let term_arg = |path, source| RuntimeSourceArgument {
            path,
            payload: RuntimeSourcePayload::Term(source),
        };
        let value_fields = || {
            vec![
                RuntimeSourceField::Value { path: vec![0] },
                RuntimeSourceField::Value { path: vec![1] },
            ]
        };
        let (head, arguments, fields) = match action {
            SyntheticAction::Collection { key, value, kind } => {
                let Some(id) = args.first().and_then(ActionArg::as_collection_id) else {
                    return Ok(());
                };
                let drained = builder.drain_collection(id);
                let Some(collection) = self.collection(*key, *value, *kind, drained, span)? else {
                    return Ok(());
                };
                (
                    RuntimeSourceHead::Collection { kind: *kind },
                    vec![term_arg(vec![0], self.source_of(&collection)?)],
                    vec![RuntimeSourceField::Value { path: vec![0] }],
                )
            },
            SyntheticAction::Apply { domain, core_domain } => {
                let (Some(function), Some(argument)) = (child(0, category), child(1, *domain))
                else {
                    return Ok(());
                };
                (
                    RuntimeSourceHead::Apply { domain: *core_domain },
                    vec![
                        term_arg(vec![0], self.source_of(function)?),
                        term_arg(vec![1], self.source_of(argument)?),
                    ],
                    value_fields(),
                )
            },
            SyntheticAction::MApply { domain, core_domain } => {
                let Some(function) = child(0, category) else {
                    return Ok(());
                };
                let Some(id) = args.get(1).and_then(ActionArg::as_collection_id) else {
                    return Ok(());
                };
                let function = self.source_of(function)?;
                let drained = builder.drain_collection(id);
                let Some(arguments) =
                    self.collection(*domain, None, CollectionKind::List, drained, span)?
                else {
                    return Ok(());
                };
                (
                    RuntimeSourceHead::MApply { domain: *core_domain },
                    vec![
                        term_arg(vec![0], function),
                        term_arg(vec![1], self.source_of(&arguments)?),
                    ],
                    value_fields(),
                )
            },
            SyntheticAction::Lam { binder, body } | SyntheticAction::MLam { binder, body } => {
                let multiple = matches!(action, SyntheticAction::MLam { .. });
                let Some(ActionArg::BinderScope(handle)) = args.first() else {
                    return Ok(());
                };
                let Some(body_term) = child(1, category) else {
                    return Ok(());
                };
                if !multiple && handle.names.len() != 1 {
                    return Ok(());
                }
                let body_source = self.source_of(body_term)?;
                let domain = self.core_categories[usize::from(category)];
                let Some((variables, _)) = retained::pattern(
                    &handle.names,
                    multiple,
                    retained::BinderProjection::Category(domain),
                    |name| mettail_grammar_core::native_variable::get_or_create_var(name),
                ) else {
                    return Ok(());
                };
                (
                    if multiple {
                        RuntimeSourceHead::MLam { domain }
                    } else {
                        RuntimeSourceHead::Lam { domain }
                    },
                    vec![
                        RuntimeSourceArgument {
                            path: binder.clone(),
                            payload: RuntimeSourcePayload::Binder {
                                names: handle.names.clone(),
                                variables,
                                depth: handle.depth,
                                raw: None,
                            },
                        },
                        term_arg(body.clone(), body_source),
                    ],
                    vec![RuntimeSourceField::Scope {
                        binder: binder.clone(),
                        body: body.clone(),
                        multiple,
                        optional: false,
                    }],
                )
            },
        };
        let source = RuntimeSource::new(RuntimeSourceNode {
            origin: self.source_origin(category, Some(rule), None, span)?,
            kind: RuntimeSourceKind::Action {
                head,
                arguments,
                fields,
                native_value: None,
                reduction: None,
            },
        });
        let syntax = DynamicValue::Source {
            source: source.clone(),
            projection: RuntimeSourceProjection::Syntax,
        };
        let value = DynamicValue::Source {
            source: source.clone(),
            projection: RuntimeSourceProjection::Value,
        };
        builder.push_term(OwnedTerm {
            source: Some(source),
            category,
            production: None,
            syntax,
            value,
            span,
        });
        Ok(())
    }

    fn collection_error(
        error: mettail_grammar_core::DynamicCollectionError,
    ) -> ActionInvocationError {
        ActionInvocationError::RuntimeSemantic(RuntimeError::from(error))
    }
}

impl OwnedEngineActions for OwnedActionProvider<'_, '_, '_, '_, '_> {
    fn supports_structural_holes(&self) -> bool {
        true
    }
    fn structural_hole_edge(&self, category: u16, pos: usize) -> Option<(usize, u32)> {
        let core_category = *self.core_categories.get(usize::from(category))?;
        let edge = self.source.structural_hole_edge(core_category, pos)?;
        let end = self
            .source
            .node_id(edge.end)
            .expect("source admission checked every structural endpoint");
        Some((end, crate::wpda_owned::structural::HOLE_ACTION))
    }
    fn grouping_boundary_rule(&self) -> Option<u32> {
        Some(crate::wpda_owned::structural::GROUPING_ACTION)
    }
    fn action_signature(&self, category: u16, rule: u16) -> Option<ActionSignature<'_>> {
        if (category, rule)
            == (
                crate::wpda_owned::structural::CATEGORY,
                crate::wpda_owned::structural::GROUPING_RULE,
            )
        {
            return Some(ActionSignature {
                arity: 1,
                expected_input_cats: &[ANY_CAT],
                output_cat: ANY_CAT,
            });
        }
        if (category, rule)
            == (
                crate::wpda_owned::structural::CATEGORY,
                crate::wpda_owned::structural::HOLE_RULE,
            )
        {
            return Some(ActionSignature {
                arity: 0,
                expected_input_cats: &[],
                output_cat: ANY_CAT,
            });
        }
        let row = self.row(category, rule)?;
        Some(ActionSignature {
            arity: row.expected.len() as u8,
            expected_input_cats: &row.expected,
            output_cat: category,
        })
    }

    fn execute_action(
        &self,
        _: u16,
        _: u16,
        _: &mut SemanticBuilder,
        _: Vec<ActionArg>,
    ) -> Result<(), ActionInvocationError> {
        Err(ActionInvocationError::MissingActionContext)
    }

    fn execute_action_with_context(
        &self,
        category: u16,
        rule: u16,
        builder: &mut SemanticBuilder,
        args: Vec<ActionArg>,
        context: ActionContext,
    ) -> Result<(), ActionInvocationError> {
        if (category, rule)
            == (
                crate::wpda_owned::structural::CATEGORY,
                crate::wpda_owned::structural::GROUPING_RULE,
            )
        {
            return super::grouping_boundary(builder, args);
        }
        if (category, rule)
            == (
                crate::wpda_owned::structural::CATEGORY,
                crate::wpda_owned::structural::HOLE_RULE,
            )
        {
            if !args.is_empty() {
                return Err(ActionInvocationError::Arity { expected: 0, actual: args.len() });
            }
            let category = context
                .result_category
                .ok_or(ActionInvocationError::MissingActionContext)?;
            let core_category = *self
                .core_categories
                .get(usize::from(category))
                .ok_or(ActionInvocationError::InvalidActionContext)?;
            let (lo, hi) = context
                .source_positions
                .ok_or(ActionInvocationError::MissingActionContext)?;
            let edge = self
                .source
                .structural_hole_edge(core_category, lo as usize)
                .ok_or(ActionInvocationError::InvalidActionContext)?;
            if self.source.position(lo as usize) != Some(edge.start)
                || self.source.position(hi as usize) != Some(edge.end)
            {
                return Err(ActionInvocationError::InvalidActionContext);
            }
            let span = self.span(context)?;
            let term = super::structural_hole(category, edge.id, edge.category, span);
            builder.push_term(self.attach_leaf(term, None)?);
            return Ok(());
        }
        let span = self.span(context)?;
        let row = self
            .row(category, rule)
            .ok_or(ActionInvocationError::MissingAction { category, rule })?;
        if args.len() != row.expected.len() {
            return Err(ActionInvocationError::Arity {
                expected: row.expected.len(),
                actual: args.len(),
            });
        }
        if let Some(synthetic) = &row.synthetic {
            return self.execute_synthetic(category, rule, synthetic, builder, &args, span);
        }
        if let Some(retained) = &row.retained {
            return self.execute_retained(category, rule, row, retained, builder, &args, span);
        }
        let mut inputs = Vec::new();
        if let Some(core_category) = row.variable_category {
            let term = super::native_variable(category, core_category, args, span);
            builder.push_term(self.attach_leaf(term, Some(rule))?);
            return Ok(());
        }
        if row.decode_literal {
            let Some(term) = self.literal(
                category,
                &args[0],
                span,
                row.literal_category,
                row.literal_token,
                &row.literal_home_patterns,
            )?
            else {
                return Ok(());
            };
            if row.plan.is_none() {
                // Original runtime TokenValue preserves the decoded scalar in
                // both projections; no constructor or synthetic plan is made.
                builder.push_term(term);
                return Ok(());
            }
            inputs.push(term);
        } else if !row.ignore_keyword {
            let mut values = vec![None; row.inputs.len()];
            let mut collections = Vec::new();
            // Original phase 1: source-order argument and ID extraction.
            for (index, (arg, input)) in args.iter().zip(&row.inputs).enumerate() {
                match input {
                    Input::Term(expected) => {
                        let ActionArg::Term { value, .. } = arg else {
                            return Ok(());
                        };
                        let Some(term) = value.downcast_ref::<OwnedTerm>() else {
                            return Ok(());
                        };
                        if term.category != *expected {
                            return Ok(());
                        }
                        values[index] = Some(term.clone());
                    },
                    Input::Collection { category, kind } => {
                        let Some(id) = arg.as_collection_id() else {
                            return Ok(());
                        };
                        collections.push((index, id, *category, *kind));
                    },
                }
            }
            // Original reverse-site loop: drain and immediately materialize.
            for (index, id, category, kind) in collections.into_iter().rev() {
                let drained = builder.drain_collection(id);
                let Some(value) = self.collection(category, None, kind, drained, span)? else {
                    return Ok(());
                };
                values[index] = Some(value);
            }
            inputs = values
                .into_iter()
                .map(|value| value.expect("every admitted action slot was materialized"))
                .collect();
        }
        let tops = inputs
            .iter()
            .map(|input| input.production)
            .collect::<Vec<_>>();
        if !mettail_grammar_core::production_precedence_valid(
            self.source.session().grammar(),
            row.production,
            &tops,
            |_| row.category_children.clone(),
        ) {
            return Ok(());
        }
        let plan = row
            .plan
            .expect("admitted non-TokenValue rows retain their exact production plan");
        let mut term = reduce(self.source.session(), category, plan, &inputs, &[], span)?;
        term.production = row.production;
        let arguments = inputs
            .iter()
            .enumerate()
            .map(|(index, input)| {
                Ok(RuntimeSourceArgument {
                    path: vec![index],
                    payload: RuntimeSourcePayload::Term(self.source_of(input)?),
                })
            })
            .collect::<Result<Vec<_>, ActionInvocationError>>()?;
        let source = RuntimeSource::new(RuntimeSourceNode {
            origin: self.source_origin(category, Some(rule), row.production, span)?,
            kind: RuntimeSourceKind::Action {
                head: mettail_grammar_core::RuntimeSourceHead::Constructor(plan.constructor),
                arguments,
                fields: row.selected_fields.clone(),
                native_value: plan.evaluation.as_ref().map(|_| term.value.clone()),
                reduction: Some(mettail_grammar_core::RuntimeSourceReduction {
                    input_paths: (0..inputs.len()).map(|index| vec![index]).collect(),
                    capture_paths: Vec::new(),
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

    fn term_category(&self, value: &(dyn Any + Send + Sync)) -> Option<u16> {
        term_category(value)
    }

    fn semantic_content_key(
        &self,
        term: &std::sync::Arc<dyn Any + Send + Sync>,
        cache: &mut mettail_semantic_key::ContentKeyCache,
    ) -> Result<Option<mettail_semantic_key::ContentKey>, mettail_semantic_key::ContentKeyCacheError>
    {
        match &self.semantic_keys {
            Some(keys) => keys.content_key(term, cache),
            None => Ok(None),
        }
    }
}

#[cfg(test)]
mod tests;
