use super::*;
use mettail_grammar_core::rewrite_family::binding_roles::BindingRole;

#[derive(Debug)]
pub(super) struct SourceRegistration<'a> {
    pub owner: &'a core::TheoryCoreV1,
    pub compiled: &'a CompiledRewriteRule,
    pub graph: &'a core::TheorySortV1,
}

pub(super) fn source_position(
    base: usize,
    index: usize,
    path: &str,
) -> Result<u32, ValueDecodeError> {
    let position = base
        .checked_add(index)
        .ok_or_else(|| ValueDecodeError::new(path, "source rewrite index overflow"))?;
    u32::try_from(position)
        .map_err(|_| ValueDecodeError::new(path, "source rewrite index exceeds u32::MAX"))
}

pub(super) fn source_graph<'a>(
    value: &'a RhoValue,
    path: &str,
) -> Result<Option<&'a str>, ValueDecodeError> {
    expect_map(value, path)?
        .get("graph")
        .map(|value| expect_nonempty_string(value, &format!("{path}.graph")))
        .transpose()
}

fn graph<'a>(
    theory: &'a core::TheoryCoreV1,
    name: &str,
    path: &str,
) -> Result<(&'a core::TheorySortV1, &'a str), ValueDecodeError> {
    let mut matches = theory.sorts.iter().filter(|sort| sort.name == name);
    let sort = matches
        .next()
        .ok_or_else(|| ValueDecodeError::new(path, format!("unknown rewrite graph `{name}`")))?;
    if matches.next().is_some() {
        return error(path, format!("duplicate rewrite graph `{name}`"));
    }
    let core::TheorySortKindV1::RewriteGraph { endpoint, .. } = &sort.kind else {
        return error(path, format!("`{name}` is not a rewrite graph"));
    };
    Ok((sort, endpoint))
}

impl CompiledSurfaceRules {
    pub(super) fn source_registrations<'a>(
        &'a self,
        originals: &[RhoValue],
        owner: &'a core::TheoryCoreV1,
    ) -> Result<Vec<SourceRegistration<'a>>, ValueDecodeError> {
        if self.source_rewrite_start != owner.rewrites.len()
            || self.rewrites.len() != originals.len()
        {
            return error("$.rewrites", "source registration roster or prefix does not match");
        }
        for sort in &owner.sorts {
            if let core::TheorySortKindV1::RewriteGraph { rewrites, .. } = &sort.kind {
                if rewrites
                    .iter()
                    .any(|index| *index as usize >= self.source_rewrite_start)
                {
                    return error(
                        "$.rewrites",
                        "existing graph membership is outside the source prefix",
                    );
                }
            }
        }
        let mut registrations = Vec::new();
        for (index, (raw, compiled)) in originals.iter().zip(&self.rewrites).enumerate() {
            let path = format!("$.rewrites[{index}]");
            if compiled.source_index != index
                || compiled.source_rule_index
                    != source_position(self.source_rewrite_start, index, &path)?
            {
                return error(
                    &path,
                    "source registration position does not match the compiled rule",
                );
            }
            if compiled.graph.as_deref() != source_graph(raw, &path)? {
                return error(
                    &path,
                    "source registration graph differs from the authored selection",
                );
            }
            compiled.validate_source_associations(raw, owner, &path)?;
            if let Some(name) = &compiled.graph {
                let graph_path = format!("{path}.graph");
                let (graph, endpoint) = graph(owner, name, &graph_path)?;
                if [compiled.rule.left, compiled.rule.right].iter().any(|id| {
                    compiled
                        .rule
                        .arena
                        .terms
                        .get(id.0 as usize)
                        .map(|term| term.sort.as_str())
                        != Some(endpoint)
                }) {
                    return error(
                        &graph_path,
                        format!(
                            "both rewrite endpoints must have graph endpoint sort `{endpoint}`"
                        ),
                    );
                }
                registrations.try_reserve(1).map_err(|_| {
                    ValueDecodeError::new(&path, "source registration allocation failed")
                })?;
                registrations.push(SourceRegistration { owner, compiled, graph });
            }
        }
        Ok(registrations)
    }
}

impl CompiledRewriteRule {
    fn validate_source_associations(
        &self,
        raw: &RhoValue,
        owner: &core::TheoryCoreV1,
        path: &str,
    ) -> Result<(), ValueDecodeError> {
        let fields = expect_map(raw, path)?;
        let context = fields
            .get("context")
            .map(|v| expect_list(v, path))
            .transpose()?
            .unwrap_or(&[]);
        let prior = fields
            .get("premises")
            .map(|v| expect_list(v, path).map(<[RhoValue]>::len))
            .transpose()?
            .unwrap_or(0);
        let arena = &self.rule.arena;
        if required_string(fields, "name", path)? != self.rule.name
            || context.len() != self.bindings.len()
            || prior != self.original_premise_count
            || prior.checked_add(self.families.len()) != Some(arena.premise_roots.len())
            || self.families.len() != self.plan.families.len()
            || self.ordinary.len().checked_add(self.families.len()) != Some(self.bindings.len())
        {
            return error(
                path,
                "source registration does not retain the complete rule context and premises",
            );
        }
        if arena
            .premise_roots
            .iter()
            .any(|root| arena.premises.get(root.0 as usize).is_none())
        {
            return error(path, "source registration has an absent ordered premise root");
        }
        let mut ordinary_index = 0;
        let mut family_index = 0;
        for (index, (raw, binding)) in context.iter().zip(&self.bindings).enumerate() {
            let entry = expect_list(raw, path)?;
            require_len(entry, 3, path)?;
            let prepared = &binding.prepared;
            if expect_string(&entry[0], path)? != "typed"
                || prepared.binding.context_index != index
                || expect_string(&entry[1], path)? != prepared.binding.name
                || entry[2] != prepared.binding.original_type
            {
                return error(
                    path,
                    "source registration differs from the original context declaration",
                );
            }
            match &binding.role {
                BindingRole::OrdinaryValue => {
                    let association = self.ordinary.get(ordinary_index).ok_or_else(|| {
                        ValueDecodeError::new(path, "source registration omits an ordinary binding")
                    })?;
                    let variable = arena
                        .variables
                        .get(association.variable.0 as usize)
                        .ok_or_else(|| {
                            ValueDecodeError::new(
                                path,
                                "source registration ordinary variable is absent",
                            )
                        })?;
                    if association.context_index != index
                        || association.normalized_context_index as usize != ordinary_index
                        || variable.id != association.variable
                        || variable.context_index != Some(association.normalized_context_index)
                        || variable.name != prepared.binding.name
                        || Some(variable.sort.as_str()) != prepared.value_sort.as_deref()
                    {
                        return error(path, "source registration ordinary binding differs from its compiler association");
                    }
                    ordinary_index += 1;
                },
                BindingRole::EndpointFamily { graph: selected } => {
                    let family = self.families.get(family_index).ok_or_else(|| {
                        ValueDecodeError::new(path, "source registration omits a family binding")
                    })?;
                    let plan = &self.plan.families[family_index];
                    let source =
                        arena
                            .variables
                            .get(family.source.0 as usize)
                            .ok_or_else(|| {
                                ValueDecodeError::new(
                                    path,
                                    "source registration family source is absent",
                                )
                            })?;
                    let target =
                        arena
                            .variables
                            .get(family.target.0 as usize)
                            .ok_or_else(|| {
                                ValueDecodeError::new(
                                    path,
                                    "source registration family target is absent",
                                )
                            })?;
                    let ordinal = prior.checked_add(family_index).ok_or_else(|| {
                        ValueDecodeError::new(path, "source registration premise index overflow")
                    })?;
                    if family.context_index != index
                        || plan.context_index != index
                        || &plan.graph != selected
                        || source.id != family.source
                        || target.id != family.target
                        || source.name != plan.source
                        || target.name != plan.target
                        || source.context_index.map(|v| v as usize)
                            != self.ordinary.len().checked_add(family_index)
                        || source.role != core::TheoryVariableRoleV1::Input
                        || target.role != core::TheoryVariableRoleV1::Derived
                        || target.context_index.is_some()
                        || Some(source.sort.as_str()) != prepared.family_result.as_deref()
                        || target.sort != source.sort
                        || prepared.family_domains.len() != plan.arguments.len()
                        || family.premise_index != ordinal
                        || arena.premise_roots.get(ordinal) != Some(&family.premise)
                        || arena.premises.get(family.premise.0 as usize) != Some(&family.transition)
                        || family.transition.form
                            != (core::TheoryPremiseFormV1::Transition {
                                source: family.source,
                                target: family.target,
                            })
                    {
                        return error(path, "source registration family differs from its exact compiler and premise associations");
                    }
                    if let Some(name) = selected {
                        let (_, endpoint) = graph(owner, name, path)?;
                        if endpoint != source.sort || prepared.value_sort.is_none() {
                            return error(
                                path,
                                "source registration family differs from its declared graph",
                            );
                        }
                    } else if prepared.binding.value_type.is_some() || prepared.value_sort.is_some()
                    {
                        return error(path, "legacy family cannot supply an invented value type");
                    }
                    family_index += 1;
                },
            }
        }
        if ordinary_index != self.ordinary.len() || family_index != self.families.len() {
            return error(path, "source registration contains unrelated binding associations");
        }
        Ok(())
    }
}
