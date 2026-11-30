use super::term_param::TermParamLeafKind;
use crate::wpda_rule_analysis::authored::AuthoredRuleReader;
use crate::wpda_rule_analysis::binder::rule::BinderRuleReader;
use mettail_grammar_core::{
    term_param_walk::{try_fold_term_param_leaves, BinderPresenceError, TermParamWalkEvent},
    AuthoredNode, AuthoredRuleId, AuthoredRuleStore, AuthoredType, AuthoredTypeId,
};
use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::convert::Infallible;
use std::ops::ControlFlow;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleScopeObservation<N = String> {
    pub category: N,
    pub references: Vec<N>,
    pub opens_scope: bool,
    pub domains: Vec<N>,
    pub codomains: Vec<N>,
}

#[derive(Debug)]
pub enum ScopeObservationError<E> {
    Source(String),
    Admission(E),
}

pub fn category_is_binder_scoped<N: Ord + Clone + Borrow<str>>(
    categories: &[String],
    observations: impl IntoIterator<Item = RuleScopeObservation<N>>,
) -> Vec<bool> {
    match try_category_is_binder_scoped(categories, observations, &mut |_| Ok::<_, Infallible>(()))
    {
        Ok(rows) => rows,
        Err(never) => match never {},
    }
}

pub fn try_category_is_binder_scoped<N: Ord + Clone + Borrow<str>, E>(
    categories: &[String],
    observations: impl IntoIterator<Item = RuleScopeObservation<N>>,
    admit: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<Vec<bool>, E> {
    let mut ref_graph: BTreeMap<N, BTreeSet<N>> = BTreeMap::new();
    let mut marked = BTreeSet::new();
    let mut seed = BTreeSet::new();
    for row in observations {
        admit(1)?;
        let entry = ref_graph.entry(row.category.clone()).or_default();
        for reference in row.references {
            admit(1)?;
            entry.insert(reference);
        }
        if row.opens_scope {
            admit(1)?;
            marked.insert(row.category);
            for domain in row.domains {
                admit(2)?;
                marked.insert(domain.clone());
                seed.insert(domain);
            }
            for codomain in row.codomains {
                admit(1)?;
                seed.insert(codomain);
            }
        }
    }
    admit(seed.len())?;
    let mut queue: VecDeque<N> = seed.iter().cloned().collect();
    let mut reached = seed;
    while !queue.is_empty() {
        admit(1)?;
        let current = queue.pop_front().expect("nonempty scope queue");
        admit(1)?;
        marked.insert(current.clone());
        if let Some(neighbors) = ref_graph.get::<N>(&current) {
            for neighbor in neighbors {
                admit(1)?;
                if reached.insert(neighbor.clone()) {
                    admit(1)?;
                    queue.push_back(neighbor.clone());
                }
            }
        }
    }
    admit(categories.len())?;
    Ok(categories
        .iter()
        .map(|name| marked.contains(name.as_str()))
        .collect())
}

fn infallible<T>(result: Result<T, ScopeObservationError<Infallible>>) -> Result<T, String> {
    result.map_err(|error| match error {
        ScopeObservationError::Source(message) => message,
        ScopeObservationError::Admission(never) => match never {},
    })
}

pub fn authored_type_base_categories(
    store: &AuthoredRuleStore,
    ty: AuthoredTypeId,
) -> Result<Vec<&str>, String> {
    infallible(try_authored_type_base_categories(store, ty, &mut |_| Ok::<_, Infallible>(())))
}

pub fn try_authored_type_base_categories<'store, E>(
    store: &'store AuthoredRuleStore,
    ty: AuthoredTypeId,
    admit: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<Vec<&'store str>, ScopeObservationError<E>> {
    use ScopeObservationError::{Admission, Source};
    admit(1).map_err(Admission)?;
    let mut pending = vec![ty];
    let mut names = Vec::new();
    while !pending.is_empty() {
        admit(1).map_err(Admission)?;
        let ty = pending.pop().expect("nonempty type worklist");
        match store.get(ty.0) {
            Some(AuthoredNode::Type(AuthoredType::Base(name))) => {
                admit(1).map_err(Admission)?;
                let Some(AuthoredNode::Name(name)) = store.get(name.0) else {
                    return Err(Source(format!("invalid authored name {}", name.0)));
                };
                admit(1).map_err(Admission)?;
                names.push(name.spelling.as_str());
            },
            Some(AuthoredNode::Type(AuthoredType::Arrow { domain, codomain })) => {
                admit(2).map_err(Admission)?;
                pending.push(*codomain);
                pending.push(*domain);
            },
            Some(AuthoredNode::Type(
                AuthoredType::Map { key, value } | AuthoredType::KeyedPathMap { key, value },
            )) => {
                admit(2).map_err(Admission)?;
                pending.push(*value);
                pending.push(*key);
            },
            Some(AuthoredNode::Type(AuthoredType::Collection { element, .. })) => {
                admit(1).map_err(Admission)?;
                pending.push(*element);
            },
            Some(AuthoredNode::Type(
                AuthoredType::MultiBinder { inner } | AuthoredType::Multi { inner },
            )) => {
                admit(1).map_err(Admission)?;
                pending.push(*inner);
            },
            Some(AuthoredNode::Type(AuthoredType::Refined { base, .. })) => {
                admit(1).map_err(Admission)?;
                pending.push(*base);
            },
            _ => return Err(Source(format!("unsupported authored scope type {}", ty.0))),
        }
    }
    Ok(names)
}

pub fn authored_rule_scope_observation<'store>(
    reader: &AuthoredRuleReader<'store>,
    store: &'store AuthoredRuleStore,
    rule: AuthoredRuleId,
) -> Result<Option<RuleScopeObservation<&'store str>>, String> {
    infallible(try_authored_rule_scope_observation(reader, store, rule, &mut |_| {
        Ok::<_, Infallible>(())
    }))
}

pub fn try_authored_rule_scope_observation<'store, E>(
    reader: &AuthoredRuleReader<'store>,
    store: &'store AuthoredRuleStore,
    rule: AuthoredRuleId,
    admit: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<Option<RuleScopeObservation<&'store str>>, ScopeObservationError<E>> {
    use ScopeObservationError::{Admission, Source};
    admit(1).map_err(Admission)?;
    let Some(params) = reader.term_context(rule) else {
        return Ok(None);
    };
    admit(1).map_err(Admission)?;
    let Some(AuthoredNode::Rule(source)) = store.get(rule.0) else {
        return Err(Source("invalid authored scope rule".into()));
    };
    admit(1).map_err(Admission)?;
    let Some(AuthoredNode::Name(category)) = store.get(source.category.0) else {
        return Err(Source("invalid authored scope category".into()));
    };
    let row = RuleScopeObservation {
        category: category.spelling.as_str(),
        references: Vec::new(),
        opens_scope: false,
        domains: Vec::new(),
        codomains: Vec::new(),
    };
    let row = try_fold_term_param_leaves(
        reader,
        params,
        false,
        row,
        admit,
        |admit, event| {
            admit(1).map_err(Admission)?;
            if let TermParamWalkEvent::ReserveFrames(count) = event {
                admit(count).map_err(Admission)?;
            }
            Ok(())
        },
        |admit, row, leaf| {
            let (ty, scope) = match leaf.kind {
                TermParamLeafKind::Simple { ty, .. } => (ty, false),
                TermParamLeafKind::Abstraction { ty, .. }
                | TermParamLeafKind::MultiAbstraction { ty, .. } => (ty, true),
                TermParamLeafKind::GuardBody { .. } => return Ok(ControlFlow::Continue(())),
            };
            observe_scope_type(store, ty, scope, row, admit)
                .map_err(BinderPresenceError::Admission)?;
            Ok(ControlFlow::Continue(()))
        },
    )
    .map_err(|error| match error {
        BinderPresenceError::Admission(error) => error,
        BinderPresenceError::Allocation => Source("scope parameter allocation failed".into()),
        BinderPresenceError::InvalidParameterIndex { index } => {
            Source(format!("invalid scope parameter {index}"))
        },
    })?;
    Ok(Some(row))
}

fn observe_scope_type<'store, E>(
    store: &'store AuthoredRuleStore,
    ty: AuthoredTypeId,
    scope: bool,
    row: &mut RuleScopeObservation<&'store str>,
    admit: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<(), ScopeObservationError<E>> {
    use ScopeObservationError::Admission;
    let references = try_authored_type_base_categories(store, ty, admit)?;
    admit(references.len()).map_err(Admission)?;
    row.references.extend(references);
    row.opens_scope |= scope;
    if scope {
        admit(1).map_err(Admission)?;
        if let Some(AuthoredNode::Type(AuthoredType::Arrow { domain, codomain })) = store.get(ty.0)
        {
            let domains = try_authored_type_base_categories(store, *domain, admit)?;
            admit(domains.len()).map_err(Admission)?;
            row.domains.extend(domains);
            let codomains = try_authored_type_base_categories(store, *codomain, admit)?;
            admit(codomains.len()).map_err(Admission)?;
            row.codomains.extend(codomains);
        }
    }
    Ok(())
}
