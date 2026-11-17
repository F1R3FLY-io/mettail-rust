use crate::rewrite_family::{BindingOrigin, NormalizedFamily, RewriteFamilyLocation};
use crate::{
    CanonicalValue, TheoryCoreV1, TheoryPremiseFormV1, TheoryPremiseId, TheorySortKindV1,
    TheoryValidationError, TheoryVariableId, TheoryVariableRoleV1,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryRewriteRegistrationV1 {
    pub constructor: u32,
    pub source: u32,
    pub graph: String,
    pub original_premise_count: u32,
    pub context: Vec<TheoryRewriteContextV1>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryRewriteContextV1<S = String, T = CanonicalValue> {
    pub context_index: u32,
    pub name: String,
    pub original_type: T,
    pub value_sort: Option<S>,
    pub call_index: Option<u32>,
    pub binding: TheoryRewriteBindingV1<S>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum TheoryRewriteBindingV1<S = String> {
    Ordinary {
        variable: TheoryVariableId,
        normalized_context_index: u32,
    },
    Family {
        source: TheoryVariableId,
        target: TheoryVariableId,
        premise_index: u32,
        premise: TheoryPremiseId,
        domains: Vec<S>,
        result: S,
        plan: NormalizedFamily<S>,
    },
}

pub(crate) fn validate(theory: &TheoryCoreV1) -> Vec<TheoryValidationError> {
    let mut errors = Vec::new();
    let mut expected = BTreeMap::new();
    for sort in &theory.sorts {
        if let TheorySortKindV1::RewriteGraph { rewrites, .. } = &sort.kind {
            for source in rewrites {
                expected.insert(*source, sort.name.as_str());
            }
        }
    }
    let mut constructors = BTreeSet::new();
    let mut sources = BTreeSet::new();
    let mut previous = None;
    for registration in &theory.rewrite_registrations {
        let reason = if expected.get(&registration.source).copied() != Some(&registration.graph)
            || !sources.insert(registration.source)
            || previous.is_some_and(|source| source >= registration.source)
            || !constructors.insert(registration.constructor)
        {
            Some("registration order, graph assignment, or constructor identity is invalid")
        } else {
            validate_row(theory, registration).err()
        };
        previous = Some(registration.source);
        if let Some(reason) = reason {
            errors.push(TheoryValidationError::InvalidRewriteRegistration {
                source: registration.source,
                reason: reason.into(),
            });
        }
    }
    for source in expected.keys() {
        if !sources.contains(source) {
            errors.push(TheoryValidationError::InvalidRewriteRegistration {
                source: *source,
                reason: "graph member has no derivation registration".into(),
            });
        }
    }
    errors
}

fn validate_row(
    theory: &TheoryCoreV1,
    row: &TheoryRewriteRegistrationV1,
) -> Result<(), &'static str> {
    let rule = theory
        .rewrites
        .get(row.source as usize)
        .ok_or("source rewrite is absent")?;
    let constructor = theory
        .constructors
        .get(row.constructor as usize)
        .ok_or("derivation constructor is absent")?;
    if constructor.name != rule.name || constructor.codomain != row.graph {
        return Err("derivation constructor does not select its exact source rule and graph");
    }
    if row.context.len() > theory.limits.max_rule_variables as usize {
        return Err("registration context exceeds the source variable limit");
    }
    let mut variables = BTreeSet::new();
    let mut names = BTreeSet::new();
    let mut call = 0usize;
    let mut ordinary = 0usize;
    let mut families = 0usize;
    let ordinary_count = row
        .context
        .iter()
        .filter(|entry| matches!(entry.binding, TheoryRewriteBindingV1::Ordinary { .. }))
        .count();
    let sorts: BTreeMap<_, _> = theory
        .sorts
        .iter()
        .map(|sort| (sort.name.as_str(), &sort.kind))
        .collect();
    for (index, entry) in row.context.iter().enumerate() {
        if entry.context_index as usize != index
            || entry.name.is_empty()
            || !names.insert(entry.name.as_str())
        {
            return Err("registration context is incomplete or reordered");
        }
        match &entry.value_sort {
            Some(sort) => {
                if entry.call_index.map(|i| i as usize) != Some(call)
                    || constructor.domain.get(call) != Some(sort)
                {
                    return Err(
                        "constructor arguments differ from the original value declaration order",
                    );
                }
                call += 1;
            },
            None if entry.call_index.is_none() => {},
            None => return Err("legacy family has an invented call slot"),
        }
        match &entry.binding {
            TheoryRewriteBindingV1::Ordinary { variable, normalized_context_index } => {
                let actual = rule
                    .arena
                    .variables
                    .get(variable.0 as usize)
                    .ok_or("ordinary variable is absent")?;
                if actual.id != *variable
                    || !variables.insert(*variable)
                    || *normalized_context_index as usize != ordinary
                    || actual.context_index != Some(*normalized_context_index)
                    || actual.name != entry.name
                    || Some(&actual.sort) != entry.value_sort.as_ref()
                {
                    return Err("ordinary declaration differs from its compiled variable");
                }
                ordinary += 1;
            },
            TheoryRewriteBindingV1::Family {
                source,
                target,
                premise_index,
                premise,
                domains,
                result,
                plan,
            } => {
                let from = rule
                    .arena
                    .variables
                    .get(source.0 as usize)
                    .ok_or("family source is absent")?;
                let to = rule
                    .arena
                    .variables
                    .get(target.0 as usize)
                    .ok_or("family target is absent")?;
                let ordinal = (row.original_premise_count as usize)
                    .checked_add(families)
                    .ok_or("premise index overflow")?;
                if from.id != *source
                    || to.id != *target
                    || source == target
                    || !variables.insert(*source)
                    || from.name != plan.source
                    || to.name != plan.target
                    || from.context_index.map(|i| i as usize)
                        != ordinary_count.checked_add(families)
                    || from.role != TheoryVariableRoleV1::Input
                    || to.role != TheoryVariableRoleV1::Derived
                    || to.context_index.is_some()
                    || &from.sort != result
                    || &to.sort != result
                    || plan.context_index != index
                    || domains.len() != plan.arguments.len()
                    || *premise_index as usize != ordinal
                    || rule.arena.premise_roots.get(ordinal) != Some(premise)
                    || rule
                        .arena
                        .premises
                        .get(premise.0 as usize)
                        .map(|node| &node.form)
                        != Some(&TheoryPremiseFormV1::Transition {
                            source: *source,
                            target: *target,
                        })
                {
                    return Err(
                        "family declaration differs from its compiled variables or ordered premise",
                    );
                }
                if domains
                    .iter()
                    .any(|sort| !sorts.contains_key(sort.as_str()))
                    || !sorts.contains_key(result.as_str())
                {
                    return Err("family contains an unknown sort");
                }
                match (&plan.graph, &entry.value_sort) {
                    (Some(graph), Some(value_sort)) => {
                        if !matches!(sorts.get(graph.as_str()), Some(TheorySortKindV1::RewriteGraph { endpoint, .. }) if endpoint == result)
                        {
                            return Err("family graph has a different endpoint");
                        }
                        let mut current = value_sort.as_str();
                        for domain in domains {
                            let Some(TheorySortKindV1::Function {
                                domain: actual, codomain, ..
                            }) = sorts.get(current)
                            else {
                                return Err("family call type omits an argument");
                            };
                            if actual != domain {
                                return Err("family call argument has a different sort");
                            }
                            current = codomain;
                        }
                        if current != graph {
                            return Err("family call type has a different graph result");
                        }
                    },
                    (None, None) => {},
                    _ => return Err("family graph and value type do not agree"),
                }
                let wire_coordinate = |position: usize| u32::try_from(position).is_ok();
                for location in [&plan.source_location, &plan.target_location] {
                    let valid = match location {
                        RewriteFamilyLocation::Pattern { occurrence, path, .. } => {
                            wire_coordinate(*occurrence)
                                && wire_coordinate(path.len())
                                && path.iter().all(|part| wire_coordinate(*part))
                        },
                        RewriteFamilyLocation::Context(position) => *position < row.context.len(),
                        RewriteFamilyLocation::External(position) => wire_coordinate(*position),
                    };
                    if !valid {
                        return Err("family source coordinates exceed wire bounds");
                    }
                }
                if !wire_coordinate(plan.scope.len()) || !wire_coordinate(plan.arguments.len()) {
                    return Err("family coordinate roster exceeds wire bounds");
                }
                for origin in plan.scope.iter().chain(&plan.arguments) {
                    let valid = match origin {
                        BindingOrigin::Context { context_index } => {
                            *context_index < row.context.len()
                        },
                        BindingOrigin::Binder {
                            left_occurrence,
                            right_occurrence,
                            binder_index,
                        } => {
                            wire_coordinate(*left_occurrence)
                                && wire_coordinate(*right_occurrence)
                                && wire_coordinate(*binder_index)
                        },
                    };
                    if !valid {
                        return Err("family binding coordinate is outside source bounds");
                    }
                }
                families += 1;
            },
        }
    }
    if call != constructor.domain.len()
        || (row.original_premise_count as usize).checked_add(families)
            != Some(rule.arena.premise_roots.len())
        || rule
            .arena
            .variables
            .iter()
            .filter(|variable| variable.context_index.is_some())
            .count()
            != variables.len()
    {
        return Err(
            "registration omits constructor arguments, context variables, or ordered premises",
        );
    }
    Ok(())
}

pub(crate) fn context_footprint<S, T>(
    entry: &TheoryRewriteContextV1<S, T>,
) -> Result<(usize, usize, usize), crate::TheoryImageError> {
    let add = |a: usize, b: usize| {
        a.checked_add(b)
            .ok_or(crate::TheoryImageError::LengthOverflow)
    };
    let mut names = entry.name.len();
    let mut sorts = usize::from(entry.value_sort.is_some());
    let mut coordinates = 1usize;
    if let TheoryRewriteBindingV1::Family { domains, plan, .. } = &entry.binding {
        names = add(add(names, plan.source.len())?, plan.target.len())?;
        sorts = add(sorts, add(domains.len(), 1 + usize::from(plan.graph.is_some()))?)?;
        coordinates = 4;
        for origin in plan.scope.iter().chain(&plan.arguments) {
            coordinates = add(
                coordinates,
                match origin {
                    BindingOrigin::Context { .. } => 1,
                    BindingOrigin::Binder { .. } => 3,
                },
            )?;
        }
        for location in [&plan.source_location, &plan.target_location] {
            coordinates = add(
                coordinates,
                match location {
                    RewriteFamilyLocation::Pattern { path, .. } => add(1, path.len())?,
                    _ => 1,
                },
            )?;
        }
    }
    Ok((names, sorts, coordinates))
}
