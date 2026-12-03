use serde::{Deserialize, Serialize};

use crate::{AuthoredRuleId, CategoryId, CollectionKind, ProductionId};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SourceSemanticFieldKind {
    Term(CategoryId),
    Collection {
        category: CategoryId,
        kind: CollectionKind,
    },
    Text,
    GuestBody,
    Predicate,
    Scope {
        domain: CategoryId,
        body: CategoryId,
        multiple: bool,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceSemanticField {
    pub kind: SourceSemanticFieldKind,
    pub optional: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum StoredLayoutRole {
    Var,
    Literal,
    Lam,
    MLam,
    Apply,
    MApply,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum StoredLayoutOrigin<C> {
    Authored {
        constructor: C,
        occurrence: u32,
        production: ProductionId,
        rule: AuthoredRuleId,
    },
    Generated {
        role: StoredLayoutRole,
        home: CategoryId,
        domain: Option<CategoryId>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoredLayoutField<S> {
    pub slot: u32,
    pub shape: SourceSemanticField,
    pub nominal_sort: Option<S>,
    pub argument_ordinal: Option<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoredLayout<S, C> {
    pub category: CategoryId,
    pub local_tag: u8,
    pub origin: StoredLayoutOrigin<C>,
    pub engine: Option<(u16, u16)>,
    pub result_sort: S,
    pub fields: Vec<StoredLayoutField<S>>,
}

use crate::{
    AuthoredNode, GrammarCoreV1, SourceObservation, TheoryCoreV1, TheorySortKindV1,
    TheoryValidationError,
};
use std::collections::BTreeSet;

pub(crate) fn validate(
    theory: &TheoryCoreV1,
    grammar: &GrammarCoreV1,
) -> Vec<TheoryValidationError> {
    let mut errors = Vec::new();
    let mut coordinates = BTreeSet::new();
    let mut engines = BTreeSet::new();
    for (source, row) in theory.stored_layouts.iter().enumerate() {
        let result = if !coordinates.insert((row.category, row.local_tag, row.engine))
            || row.engine.is_some_and(|engine| !engines.insert(engine))
        {
            Err("duplicate stored layout coordinate")
        } else {
            validate_row(theory, grammar, row)
        };
        if let Err(reason) = result {
            errors
                .push(TheoryValidationError::InvalidStoredLayout { source, reason: reason.into() });
        }
    }
    errors
}

fn category_name(grammar: &GrammarCoreV1, id: CategoryId) -> Option<&str> {
    grammar
        .categories
        .get(id.0 as usize)
        .filter(|category| category.id == id)
        .map(|category| category.name.as_str())
}

fn kind<'a>(theory: &'a TheoryCoreV1, name: &str) -> Option<&'a TheorySortKindV1> {
    theory
        .sorts
        .iter()
        .find(|sort| sort.name == name)
        .map(|sort| &sort.kind)
}

fn terminal<'a>(theory: &'a TheoryCoreV1, mut name: &'a str) -> Option<&'a str> {
    for _ in 0..=theory.sorts.len() {
        match kind(theory, name)? {
            TheorySortKindV1::Syntax { .. } => return Some(name),
            TheorySortKindV1::Function { codomain, .. } => name = codomain,
            TheorySortKindV1::Collection { element, .. } => name = element,
            _ => return None,
        }
    }
    None
}

fn function(theory: &TheoryCoreV1, sort: &str, domain: &str, body: &str, multiple: bool) -> bool {
    matches!(kind(theory, sort), Some(TheorySortKindV1::Function { domain: actual_domain, codomain, multiple: actual_multiple })
        if actual_domain == domain && codomain == body && *actual_multiple == multiple)
}

fn collection_element<'a>(
    theory: &'a TheoryCoreV1,
    collection: CollectionKind,
    element: &'a str,
) -> Option<&'a str> {
    if matches!(collection, CollectionKind::Map | CollectionKind::PathMap) {
        let TheorySortKindV1::Product { factors } = kind(theory, element)? else {
            return None;
        };
        let [_, value] = factors.as_slice() else {
            return None;
        };
        terminal(theory, value)
    } else {
        terminal(theory, element)
    }
}

fn validate_shape(
    theory: &TheoryCoreV1,
    grammar: &GrammarCoreV1,
    field: &StoredLayoutField<String>,
    native_literal: bool,
) -> Result<(), &'static str> {
    use SourceSemanticFieldKind as K;
    let nominal = field.nominal_sort.as_deref();
    let valid = match field.shape.kind {
        K::Text => match (nominal, field.argument_ordinal) {
            (None, None) => true,
            (Some(name), Some(_)) => kind(theory, name).is_some(),
            _ => false,
        },
        K::GuestBody => nominal.is_none() && field.argument_ordinal.is_none(),
        K::Predicate => nominal.is_some_and(|name| matches!(kind(theory, name), Some(TheorySortKindV1::Opaque { abi }) if abi == "mettail:guard-value/1")),
        K::Term(category) => nominal.is_some_and(|name| category_name(grammar, category).is_some_and(|physical| terminal(theory, name) == Some(physical))),
        K::Collection { category, kind: expected } => nominal.is_some_and(|name| {
            matches!(kind(theory, name), Some(TheorySortKindV1::Collection { kind: actual, element, .. })
                if *actual == expected && category_name(grammar, category).is_some_and(|physical| {
                    if native_literal && matches!(expected, CollectionKind::Map | CollectionKind::PathMap) {
                        matches!(kind(theory, element), Some(TheorySortKindV1::Product { factors }) if matches!(factors.as_slice(), [key, _] if key == physical))
                    } else { collection_element(theory, expected, element) == Some(physical) }
                }))
        }),
        K::Scope { domain, body, multiple } => nominal.is_some_and(|name| {
            matches!(kind(theory, name), Some(TheorySortKindV1::Function { domain: bound, codomain, multiple: actual })
                if *actual == multiple && category_name(grammar, domain).is_some_and(|physical| terminal(theory, bound) == Some(physical))
                    && category_name(grammar, body).is_some_and(|physical| terminal(theory, codomain) == Some(physical)))
        }),
    };
    if valid {
        Ok(())
    } else {
        Err("stored field shape or nominal sort is invalid")
    }
}

fn validate_row(
    theory: &TheoryCoreV1,
    grammar: &GrammarCoreV1,
    row: &StoredLayout<String, String>,
) -> Result<(), &'static str> {
    category_name(grammar, row.category).ok_or("unknown stored layout category")?;
    kind(theory, &row.result_sort).ok_or("unknown stored layout result sort")?;
    for (position, field) in row.fields.iter().enumerate() {
        if usize::try_from(field.slot).ok() != Some(position) {
            return Err("stored field slots are not contiguous");
        }
        validate_shape(
            theory,
            grammar,
            field,
            matches!(
                row.origin,
                StoredLayoutOrigin::Generated { role: StoredLayoutRole::Literal, .. }
            ),
        )?;
    }
    match &row.origin {
        StoredLayoutOrigin::Authored {
            constructor,
            occurrence,
            production,
            rule,
        } => {
            let source = grammar
                .productions
                .get(production.0 as usize)
                .ok_or("unknown stored production")?;
            if source.id != *production
                || source.result != row.category
                || source.authored != Some(*rule)
                || source.label != *constructor
                || grammar
                    .wpda_original_occurrences
                    .as_ref()
                    .and_then(|rows| rows.get(*occurrence as usize))
                    != Some(production)
            {
                return Err("stored layout does not identify its original production");
            }
            let store = grammar.authored.as_ref().ok_or("missing authored source")?;
            let Some(AuthoredNode::Rule(original)) = store.get(rule.0) else {
                return Err("unknown original authored rule");
            };
            if !matches!(store.get(original.label.0), Some(AuthoredNode::Name(name)) if name.spelling == *constructor)
                || !matches!(store.get(original.category.0), Some(AuthoredNode::Name(name)) if Some(name.spelling.as_str()) == category_name(grammar, row.category))
            {
                return Err("stored source label or category differs from its production");
            }
            let declaration = theory
                .constructors
                .iter()
                .find(|value| value.name == *constructor)
                .ok_or("unknown stored constructor")?;
            if row.result_sort != declaration.codomain {
                return Err("stored result differs from its constructor codomain");
            }
            for field in &row.fields {
                if original.term_context.is_none() {
                    if field.argument_ordinal.is_some()
                        || field.shape.optional
                        || !legacy_shape(theory, grammar, store, original, field)
                    {
                        return Err("legacy stored field differs from its source type recipe");
                    }
                    continue;
                }
                match field.argument_ordinal {
                    Some(ordinal)
                        if declaration.domain.get(ordinal as usize)
                            == field.nominal_sort.as_ref() => {},
                    None if matches!(
                        field.shape.kind,
                        SourceSemanticFieldKind::Text | SourceSemanticFieldKind::GuestBody
                    ) => {},
                    _ => return Err("stored field differs from its declared argument"),
                }
            }
        },
        StoredLayoutOrigin::Generated { role, home, domain } => {
            validate_generated(theory, grammar, row, *role, *home, *domain)?
        },
    }
    Ok(())
}

fn exact_collection(
    theory: &TheoryCoreV1,
    sort: &str,
    expected: CollectionKind,
    key_name: &str,
    value: Option<&str>,
) -> bool {
    let Some(TheorySortKindV1::Collection { kind: actual, key, element }) = kind(theory, sort)
    else {
        return false;
    };
    if *actual != expected {
        return false;
    }
    match value {
        Some(value) => {
            key.as_deref() == Some(key_name)
                && matches!(kind(theory, element), Some(TheorySortKindV1::Product { factors }) if matches!(factors.as_slice(), [first, second] if first == key_name && second == value))
        },
        None => key.is_none() && element == key_name,
    }
}

fn legacy_shape(
    theory: &TheoryCoreV1,
    grammar: &GrammarCoreV1,
    store: &crate::AuthoredRuleStore,
    original: &crate::AuthoredRule,
    field: &StoredLayoutField<String>,
) -> bool {
    use SourceSemanticFieldKind as K;
    let Some(nominal) = field.nominal_sort.as_deref() else {
        return false;
    };
    match field.shape.kind {
        K::Term(category) => category_name(grammar, category) == Some(nominal) && original.items.iter().any(|item| matches!(item, crate::AuthoredLegacyItem::NonTerminal { ident, kind: crate::AuthoredNonTerminalKind::Category } if matches!(store.get(ident.0), Some(AuthoredNode::Name(name)) if name.spelling == nominal))),
        K::Collection { category, kind } => category_name(grammar, category).is_some_and(|name| {
            exact_collection(theory, nominal, kind, name, matches!(kind, CollectionKind::Map | CollectionKind::PathMap).then_some(name)) && original.items.iter().any(|item| matches!(item, crate::AuthoredLegacyItem::Collection { kind: actual, element, .. } if *actual == kind && matches!(store.get(element.0), Some(AuthoredNode::Name(element)) if element.spelling == name)))
        }),
        K::Scope { domain, body, multiple: false } => category_name(grammar, domain).zip(category_name(grammar, body)).is_some_and(|(domain, body)| function(theory, nominal, domain, body, false)),
        _ => false,
    }
}

fn validate_generated(
    theory: &TheoryCoreV1,
    grammar: &GrammarCoreV1,
    row: &StoredLayout<String, String>,
    role: StoredLayoutRole,
    home: CategoryId,
    domain: Option<CategoryId>,
) -> Result<(), &'static str> {
    use SourceSemanticFieldKind as K;
    use StoredLayoutRole as R;
    let home_name = category_name(grammar, home).ok_or("unknown generated home")?;
    if row.category != home
        || row
            .fields
            .iter()
            .any(|field| field.argument_ordinal.is_some() || field.shape.optional)
    {
        return Err("invalid generated field association");
    }
    let store = grammar
        .authored
        .as_ref()
        .ok_or("missing generated source declarations")?;
    let header = store
        .declarations()
        .ok_or("missing generated declaration header")?;
    let bindings = grammar
        .authored_bindings
        .as_ref()
        .ok_or("missing generated declaration bindings")?;
    let source_index = bindings
        .categories
        .iter()
        .position(|id| *id == home)
        .ok_or("unknown generated category binding")?;
    let declaration = header
        .categories
        .get(source_index)
        .ok_or("unknown generated category declaration")?;
    let exact = |field: &StoredLayoutField<String>, shape: K, nominal: &str| {
        field.shape.kind == shape && field.nominal_sort.as_deref() == Some(nominal)
    };
    match role {
        R::Var => {
            if domain.is_some()
                || row.result_sort != home_name
                || !row.fields.is_empty()
                || declaration.data_observation != SourceObservation::Known(false)
                || !grammar.categories[home.0 as usize].admits_variables
            {
                return Err("invalid generated variable layout");
            }
        },
        R::Literal => {
            if domain.is_some() || row.result_sort != home_name || declaration.native.is_none() {
                return Err("invalid generated literal layout");
            }
            match &declaration.collection {
                None if row.fields.is_empty() => {},
                Some(collection) => {
                    let SourceObservation::Known(Some(element)) = declaration.element_observation
                    else {
                        return Err("missing collection element source");
                    };
                    let Some(AuthoredNode::Name(element)) = store.get(element.0) else {
                        return Err("invalid collection element source");
                    };
                    let [field] = row.fields.as_slice() else {
                        return Err("invalid literal collection width");
                    };
                    let K::Collection { category, kind: actual } = field.shape.kind else {
                        return Err("invalid literal collection field");
                    };
                    let crate::Carrier::Collection(carrier) =
                        &grammar.categories[home.0 as usize].carrier
                    else {
                        return Err("literal collection source differs from its carrier");
                    };
                    if actual != collection.kind
                        || carrier.kind != collection.kind
                        || carrier.key != element.spelling
                        || !field.nominal_sort.as_deref().is_some_and(|sort| {
                            exact_collection(
                                theory,
                                sort,
                                carrier.kind,
                                &carrier.key,
                                carrier.value.as_deref(),
                            )
                        })
                        || category_name(grammar, category) != Some(element.spelling.as_str())
                    {
                        return Err("invalid literal collection element");
                    }
                },
                _ => return Err("invalid generated literal fields"),
            }
        },
        R::Lam | R::MLam | R::Apply | R::MApply => {
            let domain = domain.ok_or("missing generated domain")?;
            let domain_name = category_name(grammar, domain).ok_or("unknown generated domain")?;
            let domain_index = bindings
                .categories
                .iter()
                .position(|id| *id == domain)
                .ok_or("unknown generated domain binding")?;
            if header
                .categories
                .get(domain_index)
                .map(|source| source.data_observation)
                != Some(SourceObservation::Known(false))
                || !grammar.categories[domain.0 as usize].admits_variables
            {
                return Err("generated domain is not a variable category");
            }
            let multiple = matches!(role, R::MLam | R::MApply);
            if declaration.data_observation != SourceObservation::Known(false) {
                return Err("generated function home is not a term category");
            }
            match role {
                R::Lam | R::MLam => {
                    let [field] = row.fields.as_slice() else {
                        return Err("invalid generated scope width");
                    };
                    if !function(theory, &row.result_sort, domain_name, home_name, multiple)
                        || !exact(
                            field,
                            K::Scope { domain, body: home, multiple },
                            &row.result_sort,
                        )
                    {
                        return Err("invalid generated scope signature");
                    }
                },
                R::Apply | R::MApply => {
                    let [head, argument] = row.fields.as_slice() else {
                        return Err("invalid generated application width");
                    };
                    if row.result_sort != home_name
                        || head.shape.kind != K::Term(home)
                        || !head.nominal_sort.as_deref().is_some_and(|name| {
                            function(theory, name, domain_name, home_name, multiple)
                        })
                    {
                        return Err("invalid generated application function");
                    }
                    if multiple {
                        if argument.shape.kind != (K::Collection { category: domain, kind: CollectionKind::List })
                            || !argument.nominal_sort.as_deref().is_some_and(|name| matches!(kind(theory, name), Some(TheorySortKindV1::Collection { kind: CollectionKind::List, key: None, element }) if element == domain_name))
                        { return Err("invalid generated multiple application argument"); }
                    } else if !exact(argument, K::Term(domain), domain_name) {
                        return Err("invalid generated application argument");
                    }
                },
                _ => unreachable!(),
            }
        },
    }
    Ok(())
}
