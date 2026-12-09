use crate::wpda_rule_analysis::{
    authored::AuthoredRuleReader,
    authored_action::authored_synthesis_categories,
    authored_collection::derive_authored_collection,
    authored_descriptors::OwnedWpdaDescriptors,
    authored_synthesis::{AuthoredRuleOrigin, AuthoredRulePayload, AuthoredSynthesisOutput},
    binder::rule::BinderRuleReader,
    binder_action_fields::{declared_field_shapes_in, FieldShapeTag},
    field_layout::{field_layout_in, FieldSlotSource},
    synthetic::SyntheticRole,
};
use mettail_grammar_core::{
    term_param_walk::{try_declares_binder, TermParamLeafKind, TermParamLeaves},
    variant_roster::complete_category_variants,
    AuthoredLegacyItem, AuthoredNameId, AuthoredNode, AuthoredParam, AuthoredRule, AuthoredRuleId,
    AuthoredRuleStore, AuthoredSyntax, AuthoredType, AuthoredTypeId, CategoryId, CollectionKind,
    ConstructorId, FieldSource, GrammarCoreV1, NativeKind, NonTerminalKind, Production,
    SourceObservation, SyntaxItem,
};
use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SemanticFieldKind {
    Term,
    OrderedList,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SemanticField {
    pub category: CategoryId,
    pub kind: SemanticFieldKind,
}

#[derive(Debug)]
pub struct SemanticConstructor {
    pub local_tag: u8,
    pub transparent: bool,
    pub fields: Vec<SemanticField>,
}

#[derive(Debug)]
pub struct SemanticCategory {
    pub category: CategoryId,
    pub native: Option<NativeKind>,
    pub literal_tag: Option<u8>,
    pub variable: bool,
}

#[derive(Debug)]
pub struct OwnedSemanticRoster {
    /// Same order as the original WPDA category census, not Core ID order.
    pub categories: Vec<SemanticCategory>,
    pub constructors: BTreeMap<(CategoryId, ConstructorId), SemanticConstructor>,
    pub source_rules: BTreeMap<(u16, u16), SourceSemanticConstructor>,
    pub variants: Vec<Vec<SourceSemanticVariant>>,
}

pub use mettail_grammar_core::{SourceSemanticField, SourceSemanticFieldKind};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceSemanticConstructor {
    pub local_tag: u8,
    pub transparent: bool,
    pub fields: Vec<SourceSemanticField>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceSemanticVariant {
    Authored {
        occurrence: usize,
        role: Option<SyntheticRole>,
    },
    Var,
    Literal,
    Lam(CategoryId),
    MLam(CategoryId),
    Apply(CategoryId),
    MApply(CategoryId),
}

type Variant = SourceSemanticVariant;

fn name(store: &AuthoredRuleStore, id: AuthoredNameId) -> Option<&str> {
    match store.get(id.0)? {
        AuthoredNode::Name(name) => Some(&name.spelling),
        _ => None,
    }
}

fn collection_slot(item: &SyntaxItem) -> Option<(&str, CategoryId)> {
    let inner = match item {
        SyntaxItem::Separated { source, .. } => source.as_ref(),
        item => item,
    };
    match inner {
        SyntaxItem::Collection {
            slot,
            key: None,
            element,
            kind: CollectionKind::List,
            ..
        } => Some((slot, *element)),
        _ => None,
    }
}

/// A checked subset of the original field observer, not general normalization.
fn constructor_fields(
    store: &AuthoredRuleStore,
    rule: &AuthoredRule,
    production: &Production,
    categories: &BTreeMap<&str, CategoryId>,
) -> Option<(Vec<SemanticField>, bool)> {
    if rule.source_body_present != SourceObservation::Known(false)
        || rule.explicit_fold != SourceObservation::Known(false)
    {
        return None;
    }
    let AuthoredNode::Params(params) = store.get(rule.term_context?.0)? else {
        return None;
    };
    // Reject capture arms before observing context fields, as the original
    // rule_to_variant_kind checks capture_layout before the context arm.
    let AuthoredNode::Syntax(syntax) = store.get(rule.syntax_pattern?.0)? else {
        return None;
    };
    if syntax.iter().any(|item| {
        matches!(item, AuthoredSyntax::TokenKind { .. } | AuthoredSyntax::GuestBody { .. })
    }) {
        return None;
    }
    let slots: Vec<_> = production
        .syntax
        .iter()
        .filter(|item| !matches!(item, SyntaxItem::Token(_)))
        .collect();
    if slots.len() != params.len() {
        return None;
    }
    let mut fields = Vec::with_capacity(params.len());
    let mut sole_parameter = None;
    for (param, slot) in params.iter().zip(slots) {
        let AuthoredNode::Param(AuthoredParam::Simple { name: param_name, ty }) =
            store.get(param.0)?
        else {
            return None;
        };
        let param_name = name(store, *param_name)?;
        let (category_name, kind) = match store.get(ty.0)? {
            AuthoredNode::Type(AuthoredType::Base(category)) => {
                (name(store, *category)?, SemanticFieldKind::Term)
            },
            AuthoredNode::Type(AuthoredType::Collection {
                kind: CollectionKind::List,
                element,
            }) => {
                let AuthoredNode::Type(AuthoredType::Base(category)) = store.get(element.0)? else {
                    return None;
                };
                (name(store, *category)?, SemanticFieldKind::OrderedList)
            },
            _ => return None,
        };
        let category = *categories.get(category_name)?;
        match kind {
            SemanticFieldKind::Term => {
                if !matches!(slot, SyntaxItem::Category { category: actual, slot }
                    if *actual == category && slot == param_name)
                {
                    return None;
                }
            },
            SemanticFieldKind::OrderedList => {
                if collection_slot(slot)? != (param_name, category) {
                    return None;
                }
            },
        }
        fields.push(SemanticField { category, kind });
        sole_parameter = Some((param_name, category_name, kind));
    }
    let transparent = if let (
        [_],
        [AuthoredSyntax::Param(parameter)],
        Some((param, source, SemanticFieldKind::Term)),
    ) = (params.as_slice(), syntax.as_slice(), sole_parameter)
    {
        source != name(store, rule.category)? && name(store, *parameter)? == param
    } else {
        false
    };
    if transparent && production.precedence.binding_power.is_some() {
        return None;
    }
    Some((fields, transparent))
}

pub fn derive<P>(
    core: &GrammarCoreV1,
    descriptors: &OwnedWpdaDescriptors<P>,
) -> Option<OwnedSemanticRoster> {
    derive_from_synthesis(core, &descriptors.original_occurrences, &descriptors.synthesis)
}

pub fn derive_from_synthesis<P>(
    core: &GrammarCoreV1,
    occurrences: &[usize],
    synthesis: &AuthoredSynthesisOutput<P>,
) -> Option<OwnedSemanticRoster> {
    let categories = authored_synthesis_categories(core, synthesis).ok()?;
    derive_roster_in(
        core,
        occurrences,
        &categories,
        Some((&synthesis.store, &synthesis.per_category)),
    )
}

#[cfg(test)]
fn derive_roster(
    core: &GrammarCoreV1,
    occurrences: &[usize],
    categories: &[CategoryId],
) -> Option<OwnedSemanticRoster> {
    derive_roster_in(core, occurrences, categories, None)
}

fn special_role(rule: &AuthoredRule) -> Option<SyntheticRole> {
    match rule.items.as_slice() {
        [AuthoredLegacyItem::NonTerminal { kind: NonTerminalKind::Var, .. }] => {
            Some(SyntheticRole::Variable)
        },
        [AuthoredLegacyItem::NonTerminal { kind, .. }] if kind.is_literal() => {
            Some(SyntheticRole::Literal)
        },
        _ => None,
    }
}

fn terminal_category(
    store: &AuthoredRuleStore,
    mut ty: AuthoredTypeId,
    categories: &BTreeMap<&str, CategoryId>,
) -> Option<CategoryId> {
    loop {
        ty = match store.get(ty.0)? {
            AuthoredNode::Type(AuthoredType::Base(category)) => {
                return categories.get(name(store, *category)?).copied();
            },
            AuthoredNode::Type(AuthoredType::Arrow { codomain, .. }) => *codomain,
            AuthoredNode::Type(AuthoredType::Collection { element, .. }) => *element,
            AuthoredNode::Type(AuthoredType::Map { value, .. }) => *value,
            AuthoredNode::Type(AuthoredType::MultiBinder { inner }) => *inner,
            AuthoredNode::Type(AuthoredType::Refined { base, .. }) => *base,
            _ => return None,
        };
    }
}

fn source_fields(
    store: &AuthoredRuleStore,
    reader: &AuthoredRuleReader<'_>,
    rule: &AuthoredRule,
    categories: &BTreeMap<&str, CategoryId>,
) -> Option<Vec<SourceSemanticField>> {
    if special_role(rule).is_some() {
        return Some(Vec::new());
    }
    let Some(params) = rule.term_context else {
        let mut fields = Vec::new();
        for item in &rule.items {
            let kind = match item {
                AuthoredLegacyItem::Terminal(_) => continue,
                AuthoredLegacyItem::NonTerminal { ident, kind: NonTerminalKind::Category } => {
                    SourceSemanticFieldKind::Term(*categories.get(name(store, *ident)?)?)
                },
                AuthoredLegacyItem::Collection { kind, element, .. } => {
                    SourceSemanticFieldKind::Collection {
                        category: *categories.get(name(store, *element)?)?,
                        kind: *kind,
                    }
                },
                _ => return None,
            };
            fields.push(SourceSemanticField { kind, optional: false });
        }
        return Some(fields);
    };
    let layout = field_layout_in(reader, params, rule.syntax_pattern);
    let shapes = declared_field_shapes_in(reader, &layout);
    layout
        .slots
        .iter()
        .zip(shapes)
        .map(|(slot, shape)| {
            let kind = match shape.tag {
                FieldShapeTag::Term(category) => {
                    SourceSemanticFieldKind::Term(*categories.get(category.as_str())?)
                },
                FieldShapeTag::Collection(category, kind) => {
                    let kind = match kind {
                        mettail_ast::types::CollectionType::Vec => CollectionKind::List,
                        mettail_ast::types::CollectionType::HashBag => CollectionKind::Bag,
                        mettail_ast::types::CollectionType::HashSet => CollectionKind::Set,
                        mettail_ast::types::CollectionType::HashMap => CollectionKind::Map,
                        mettail_ast::types::CollectionType::PathMap => CollectionKind::PathMap,
                    };
                    SourceSemanticFieldKind::Collection {
                        category: *categories.get(category.as_str())?,
                        kind,
                    }
                },
                FieldShapeTag::TokenText | FieldShapeTag::IdentText => {
                    SourceSemanticFieldKind::Text
                },
                FieldShapeTag::GuestBody => SourceSemanticFieldKind::GuestBody,
                FieldShapeTag::Predicate => SourceSemanticFieldKind::Predicate,
                FieldShapeTag::Scope => {
                    let FieldSlotSource::Param(param) = slot.source else {
                        return None;
                    };
                    let (ty, multiple) = match store.get(param.0)? {
                        AuthoredNode::Param(AuthoredParam::Abstraction { ty, .. }) => (*ty, false),
                        AuthoredNode::Param(AuthoredParam::MultiAbstraction { ty, .. }) => {
                            (*ty, true)
                        },
                        _ => return None,
                    };
                    let AuthoredNode::Type(AuthoredType::Arrow { domain, codomain }) =
                        store.get(ty.0)?
                    else {
                        return None;
                    };
                    let body = reader.value_category(*codomain)?.to_string();
                    SourceSemanticFieldKind::Scope {
                        domain: terminal_category(store, *domain, categories)?,
                        body: *categories.get(body.as_str())?,
                        multiple,
                    }
                },
                FieldShapeTag::Unmodelled => return None,
            };
            Some(SourceSemanticField { kind, optional: shape.optional })
        })
        .collect()
}

fn hol_demand(
    store: &AuthoredRuleStore,
    reader: &AuthoredRuleReader<'_>,
    rules: &[mettail_grammar_core::AuthoredRuleId],
) -> Option<bool> {
    if try_declares_binder(reader, rules.iter().copied(), |_| Ok::<_, Infallible>(())).ok()? {
        return Some(true);
    }
    for rule in rules {
        let AuthoredNode::Rule(rule) = store.get(rule.0)? else {
            return None;
        };
        let Some(params) = rule.term_context else {
            continue;
        };
        for leaf in TermParamLeaves::new(reader, params, false) {
            let ty = match leaf.kind {
                TermParamLeafKind::Simple { ty, .. }
                | TermParamLeafKind::Abstraction { ty, .. }
                | TermParamLeafKind::MultiAbstraction { ty, .. } => ty,
                TermParamLeafKind::GuardBody { .. } => continue,
            };
            let mut work = vec![ty];
            while let Some(ty) = work.pop() {
                match store.get(ty.0)? {
                    AuthoredNode::Type(AuthoredType::Arrow { .. }) => return Some(true),
                    AuthoredNode::Type(AuthoredType::Base(_)) => {},
                    AuthoredNode::Type(AuthoredType::Collection { element, .. }) => {
                        work.push(*element)
                    },
                    AuthoredNode::Type(
                        AuthoredType::MultiBinder { inner } | AuthoredType::Multi { inner },
                    ) => work.push(*inner),
                    AuthoredNode::Type(AuthoredType::Refined { base, .. }) => work.push(*base),
                    AuthoredNode::Type(
                        AuthoredType::Map { key, value }
                        | AuthoredType::KeyedPathMap { key, value },
                    ) => {
                        work.push(*value);
                        work.push(*key);
                    },
                    _ => return None,
                }
            }
        }
    }
    Some(false)
}

fn flat_plan(
    core: &GrammarCoreV1,
    production: &Production,
    fields: &[SemanticField],
) -> Option<()> {
    let plan = core.reductions.get(production.reduction as usize)?;
    if plan.output_category != production.result || plan.constructor != production.constructor
        || usize::from(plan.input_arity) != fields.len() || plan.fields.len() != fields.len()
        || plan.evaluation.is_some()
        || plan.fields.iter().enumerate().any(|(index, field)| !matches!(field, FieldSource::Input(input) if usize::from(*input) == index))
    { return None; }
    Some(())
}

fn synthetic_variant(
    core: &GrammarCoreV1,
    store: &AuthoredRuleStore,
    reader: &AuthoredRuleReader<'_>,
    rule_id: AuthoredRuleId,
    role: SyntheticRole,
    home: CategoryId,
    categories: &BTreeMap<&str, CategoryId>,
) -> Option<(Variant, Vec<SourceSemanticField>)> {
    let AuthoredNode::Rule(rule) = store.get(rule_id.0)? else {
        return None;
    };
    if role == SyntheticRole::Collection {
        let source = core
            .categories
            .iter()
            .find(|category| category.id == home)?;
        let mettail_grammar_core::Carrier::Collection(carrier) = &source.carrier else {
            return None;
        };
        let source_index = core
            .authored_bindings
            .as_ref()?
            .categories
            .iter()
            .position(|category| *category == home)?;
        let original_store = core.authored.as_ref()?;
        let declaration = original_store
            .declarations()?
            .categories
            .get(source_index)?;
        let collection = declaration.collection.as_ref()?;
        let SourceObservation::Known(Some(element)) = declaration.element_observation else {
            return None;
        };
        if declaration.native.is_none()
            || categories
                .get(name(original_store, declaration.name)?)
                .copied()
                != Some(home)
            || collection.kind != carrier.kind
            || name(original_store, element)? != carrier.key
        {
            return None;
        }
        let shape = derive_authored_collection(reader, rule_id, |_, _, _| Ok::<_, Infallible>(()))
            .ok()??;
        if &shape.coll_kind != crate::wpda_rule_analysis::authored::collection_kind(collection.kind)
            || shape.element_cat != carrier.key
        {
            return None;
        }
        if collection.kind == CollectionKind::Map {
            let value = carrier.value.as_deref()?;
            if shape.value_cat.as_deref() != Some(value) || !categories.contains_key(value) {
                return None;
            }
        } else if shape.value_cat.is_some()
            || (collection.kind != CollectionKind::PathMap && carrier.value.is_some())
        {
            return None;
        }
        return Some((
            Variant::Literal,
            vec![SourceSemanticField {
                kind: SourceSemanticFieldKind::Collection {
                    category: *categories.get(carrier.key.as_str())?,
                    kind: collection.kind,
                },
                optional: false,
            }],
        ));
    }
    if role == SyntheticRole::Literal {
        let [AuthoredLegacyItem::NonTerminal { ident, kind: NonTerminalKind::Category }] =
            rule.items.as_slice()
        else {
            return None;
        };
        if rule.term_context.is_some()
            || rule.syntax_pattern.is_some()
            || categories.get(name(store, *ident)?).copied() != Some(home)
        {
            return None;
        }
        return Some((Variant::Literal, Vec::new()));
    }
    let fields = source_fields(store, reader, rule, categories)?;
    let term = |category| SourceSemanticField {
        kind: SourceSemanticFieldKind::Term(category),
        optional: false,
    };
    let variant = match role {
        SyntheticRole::Variable if fields.is_empty() && special_role(rule) == Some(role) => {
            Variant::Var
        },
        SyntheticRole::Apply => {
            let [first, SourceSemanticField {
                kind: SourceSemanticFieldKind::Term(domain),
                optional: false,
            }] = fields.as_slice()
            else {
                return None;
            };
            if *first != term(home) {
                return None;
            }
            Variant::Apply(*domain)
        },
        SyntheticRole::MApply => {
            let [first, SourceSemanticField {
                kind:
                    SourceSemanticFieldKind::Collection {
                        category: domain,
                        kind: CollectionKind::List,
                    },
                optional: false,
            }] = fields.as_slice()
            else {
                return None;
            };
            if *first != term(home) {
                return None;
            }
            Variant::MApply(*domain)
        },
        SyntheticRole::Lam | SyntheticRole::MLam => {
            let multiple = role == SyntheticRole::MLam;
            if fields.as_slice()
                != [SourceSemanticField {
                    kind: SourceSemanticFieldKind::Scope { domain: home, body: home, multiple },
                    optional: false,
                }]
            {
                return None;
            }
            if multiple {
                Variant::MLam(home)
            } else {
                Variant::Lam(home)
            }
        },
        _ => return None,
    };
    Some((variant, fields))
}

pub(super) fn synthetic_action_fields(
    core: &GrammarCoreV1,
    store: &AuthoredRuleStore,
    reader: &AuthoredRuleReader<'_>,
    payload: AuthoredRulePayload,
    home: CategoryId,
    categories: &BTreeMap<&str, CategoryId>,
) -> Option<Vec<SourceSemanticField>> {
    if payload.origin != AuthoredRuleOrigin::Synthetic {
        return None;
    }
    let AuthoredNode::Rule(rule) = store.get(payload.rule.0)? else {
        return None;
    };
    if categories.get(name(store, rule.category)?).copied() != Some(home) {
        return None;
    }
    synthetic_variant(core, store, reader, payload.rule, payload.synthetic_role?, home, categories)
        .map(|(_, fields)| fields)
}

fn derive_roster_in(
    core: &GrammarCoreV1,
    occurrences: &[usize],
    core_categories: &[CategoryId],
    selected: Option<(&AuthoredRuleStore, &[Vec<AuthoredRulePayload>])>,
) -> Option<OwnedSemanticRoster> {
    let store = core.authored.as_ref()?;
    let header = store.declarations()?;
    let bindings = core.authored_bindings.as_ref()?;
    if header.categories.len() != bindings.categories.len() {
        return None;
    }
    let reader = AuthoredRuleReader::new(store).ok()?;
    let rules = occurrences
        .iter()
        .map(|&index| core.productions.get(index)?.authored)
        .collect::<Option<Vec<_>>>()?;
    let mut label_categories = BTreeMap::new();
    for id in &rules {
        let AuthoredNode::Rule(rule) = store.get(id.0)? else {
            return None;
        };
        let category = name(store, rule.category)?;
        if label_categories
            .insert(name(store, rule.label)?, category)
            .is_some_and(|previous| previous != category)
        {
            return None;
        }
    }
    let hol = hol_demand(store, &reader, &rules)?;
    if hol && selected.is_none() {
        return None;
    }
    let categories = header
        .categories
        .iter()
        .zip(&bindings.categories)
        .map(|(source, &bound)| Some((name(store, source.name)?, bound)))
        .collect::<Option<BTreeMap<_, _>>>()?;
    let allows = |category| {
        let index = bindings
            .categories
            .iter()
            .position(|&bound| bound == category)?;
        let SourceObservation::Known(data) = header.categories[index].data_observation else {
            return None;
        };
        core.categories
            .iter()
            .find(|entry| entry.id == category)
            .map(|entry| !data && entry.admits_variables)
    };
    let domains = bindings
        .categories
        .iter()
        .copied()
        .filter(|&category| allows(category) == Some(true))
        .collect::<Vec<_>>();
    let selected_reader = selected
        .map(|(store, _)| AuthoredRuleReader::new(store))
        .transpose()
        .ok()?;
    if selected.is_some_and(|(_, rows)| rows.len() != core_categories.len()) {
        return None;
    }
    let mut output = OwnedSemanticRoster {
        categories: Vec::new(),
        constructors: BTreeMap::new(),
        source_rules: BTreeMap::new(),
        variants: Vec::new(),
    };
    let mut constructor_keys = BTreeSet::new();
    for (engine_category, &category) in core_categories.iter().enumerate() {
        let source_index = bindings
            .categories
            .iter()
            .position(|&bound| bound == category)?;
        let declaration = &header.categories[source_index];
        let SourceObservation::Known(data_role) = declaration.data_observation else {
            return None;
        };
        let mut authored = Vec::new();
        for (occurrence, (&index, &id)) in occurrences.iter().zip(&rules).enumerate() {
            let production = &core.productions[index];
            if production.result != category {
                continue;
            }
            let AuthoredNode::Rule(rule) = store.get(id.0)? else {
                return None;
            };
            if categories.get(name(store, rule.category)?).copied() != Some(category) {
                return None;
            }
            authored.push(Variant::Authored { occurrence, role: special_role(rule) });
        }
        let roster = complete_category_variants(
            authored,
            |entry| {
                matches!(
                    entry,
                    Variant::Authored { role: Some(SyntheticRole::Variable), .. } | Variant::Var
                )
            },
            || allows(category) == Some(true),
            || Variant::Var,
            |entries| {
                if declaration.native.is_some()
                    && !entries.iter().any(|entry| {
                        matches!(
                            entry,
                            Variant::Authored { role: Some(SyntheticRole::Literal), .. }
                                | Variant::Literal
                        )
                    })
                {
                    entries.push(Variant::Literal);
                }
            },
            |entries| {
                if hol && !data_role {
                    for &domain in &domains {
                        entries.extend([
                            Variant::Lam(domain),
                            Variant::MLam(domain),
                            Variant::Apply(domain),
                            Variant::MApply(domain),
                        ]);
                    }
                }
            },
        );
        if roster.len() > usize::from(u8::MAX) {
            return None;
        }
        let mut summary = SemanticCategory {
            category,
            native: declaration.native,
            literal_tag: None,
            variable: false,
        };
        let mut authored_rows = BTreeMap::new();
        for (tag, variant) in roster.iter().copied().enumerate() {
            let local_tag = u8::try_from(tag).ok()?;
            match variant {
                Variant::Var => summary.variable = true,
                Variant::Literal => summary.literal_tag = Some(local_tag),
                Variant::Authored { occurrence, role } => {
                    if role == Some(SyntheticRole::Variable) {
                        summary.variable = true;
                    }
                    if role == Some(SyntheticRole::Literal) {
                        summary.literal_tag = Some(local_tag);
                    }
                    let production = &core.productions[occurrences[occurrence]];
                    let AuthoredNode::Rule(rule) = store.get(rules[occurrence].0)? else {
                        return None;
                    };
                    let key = (category, production.constructor);
                    let first_occurrence = constructor_keys.insert(key);
                    if !first_occurrence {
                        if selected.is_none() {
                            return None;
                        }
                        output.constructors.remove(&key);
                    }
                    let flat = constructor_fields(store, rule, production, &categories).and_then(
                        |(fields, transparent)| {
                            flat_plan(core, production, &fields)?;
                            Some((fields, transparent))
                        },
                    );
                    let transparent = flat.as_ref().is_some_and(|(_, transparent)| *transparent);
                    if let Some((fields, transparent)) = flat {
                        if first_occurrence {
                            output.constructors.insert(
                                key,
                                SemanticConstructor { local_tag, transparent, fields },
                            );
                        }
                    } else if selected.is_none() {
                        return None;
                    }
                    authored_rows.insert(occurrence, (local_tag, transparent));
                },
                _ => {},
            }
        }
        if let Some((selected_store, selected_rows)) = selected {
            let selected_reader = selected_reader.as_ref()?;
            for (engine_rule, payload) in selected_rows[engine_category].iter().enumerate() {
                let AuthoredNode::Rule(rule) = selected_store.get(payload.rule.0)? else {
                    return None;
                };
                if categories
                    .get(name(selected_store, rule.category)?)
                    .copied()
                    != Some(category)
                {
                    return None;
                }
                let row = match payload.origin {
                    AuthoredRuleOrigin::User { roster_index, production_index } => {
                        if payload.synthetic_role.is_some()
                            || occurrences.get(roster_index) != Some(&production_index)
                        {
                            return None;
                        }
                        let (local_tag, transparent) = *authored_rows.get(&roster_index)?;
                        let AuthoredNode::Rule(original) = store.get(rules[roster_index].0)? else {
                            return None;
                        };
                        let fields = if original.term_context.is_some()
                            || special_role(original).is_some()
                        {
                            source_fields(store, &reader, original, &categories)?
                        } else {
                            source_fields(selected_store, selected_reader, rule, &categories)?
                        };
                        SourceSemanticConstructor { local_tag, transparent, fields }
                    },
                    AuthoredRuleOrigin::Synthetic => {
                        let role = payload.synthetic_role?;
                        let (variant, fields) = synthetic_variant(
                            core,
                            selected_store,
                            selected_reader,
                            payload.rule,
                            role,
                            category,
                            &categories,
                        )?;
                        if role == SyntheticRole::Literal
                            && (declaration.native.is_none() || declaration.collection.is_some())
                        {
                            return None;
                        }
                        let local_tag = u8::try_from(roster.iter().position(|entry| {
                            *entry == variant
                                || (variant == Variant::Literal
                                    && matches!(
                                        entry,
                                        Variant::Authored {
                                            role: Some(SyntheticRole::Literal),
                                            ..
                                        }
                                    ))
                        })?)
                        .ok()?;
                        SourceSemanticConstructor { local_tag, transparent: false, fields }
                    },
                };
                output.source_rules.insert(
                    (u16::try_from(engine_category).ok()?, u16::try_from(engine_rule).ok()?),
                    row,
                );
            }
        }
        output.variants.push(roster);
        output.categories.push(summary);
    }
    Some(output)
}

#[cfg(test)]
mod tests;
