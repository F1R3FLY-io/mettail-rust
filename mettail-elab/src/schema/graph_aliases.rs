use super::{
    core, ensure_theory_sort, error, LanguageSchema, Param, RhoValue, TypeExpr, ValueDecodeError,
};
use core::rewrite_family::{RewriteGraphDeclaration, RewriteGraphRegistry};
use std::collections::BTreeMap;

pub(super) fn normalize_type(
    root: &TypeExpr,
    ordinary: &[&str],
    registry: &RewriteGraphRegistry<'_>,
    path: &str,
) -> Result<TypeExpr, ValueDecodeError> {
    enum Task<'a> {
        Visit(&'a TypeExpr),
        Alias,
        Arrow,
        Multi,
        Collection(core::CollectionKind, bool),
    }
    let mut tasks = vec![Task::Visit(root)];
    let mut output = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(TypeExpr::Base(name)) => {
                if !ordinary.contains(&name.as_str()) && registry.graph(name).is_none() {
                    return error(path, format!("unknown value type `{name}`"));
                }
                output.push(TypeExpr::Base(name.clone()));
            },
            Task::Visit(TypeExpr::RewriteAlias(endpoint)) => {
                tasks.push(Task::Alias);
                tasks.push(Task::Visit(endpoint));
            },
            Task::Visit(TypeExpr::Arrow(domain, codomain)) => {
                tasks.push(Task::Arrow);
                tasks.push(Task::Visit(codomain));
                tasks.push(Task::Visit(domain));
            },
            Task::Visit(TypeExpr::Multi(element)) => {
                tasks.push(Task::Multi);
                tasks.push(Task::Visit(element));
            },
            Task::Visit(TypeExpr::Collection(kind, key, value)) => {
                tasks.push(Task::Collection(*kind, value.is_some()));
                if let Some(value) = value {
                    tasks.push(Task::Visit(value));
                }
                tasks.push(Task::Visit(key));
            },
            Task::Alias => {
                let endpoint = output.pop().expect("alias operand is scheduled");
                let TypeExpr::Base(endpoint) = &endpoint else {
                    return error(path, "rewrite alias operand must resolve to a named type");
                };
                let name = registry.resolve_alias(endpoint).map_err(|cause| {
                    ValueDecodeError::new(
                        path,
                        format!("cannot resolve rewrite alias for `{endpoint}`: {cause:?}"),
                    )
                })?;
                output.push(TypeExpr::Base(name.into()));
            },
            Task::Arrow => {
                let codomain = output.pop().expect("arrow codomain is scheduled");
                let domain = output.pop().expect("arrow domain is scheduled");
                output.push(TypeExpr::Arrow(Box::new(domain), Box::new(codomain)));
            },
            Task::Multi => {
                let element = output.pop().expect("multi element is scheduled");
                output.push(TypeExpr::Multi(Box::new(element)));
            },
            Task::Collection(kind, keyed) => {
                let value = keyed.then(|| Box::new(output.pop().expect("map value is scheduled")));
                let key = output.pop().expect("collection element is scheduled");
                output.push(TypeExpr::Collection(kind, Box::new(key), value));
            },
        }
    }
    Ok(output.pop().expect("one normalized type is scheduled"))
}

impl LanguageSchema {
    pub(super) fn normalize_graph_value_types(&mut self) -> Result<(), ValueDecodeError> {
        if self.notation == "language/2" {
            return Ok(());
        }
        let ordinary: Vec<_> = self.types.iter().map(|decl| decl.name.as_str()).collect();
        let declarations: Vec<_> = self
            .rewrite_graphs
            .iter()
            .map(|decl| RewriteGraphDeclaration {
                name: &decl.name,
                endpoint: &decl.endpoint,
            })
            .collect();
        let registry = RewriteGraphRegistry::admit(&ordinary, &declarations).map_err(|cause| {
            ValueDecodeError::new(
                "$.rewrite_graphs",
                format!("invalid rewrite graph registry: {cause:?}"),
            )
        })?;
        for (index, term) in self.terms.iter_mut().enumerate() {
            let mut work: Vec<_> = term
                .context
                .iter_mut()
                .enumerate()
                .rev()
                .map(|(position, param)| (param, format!("$.terms[{index}].context[{position}]")))
                .collect();
            while let Some((param, path)) = work.pop() {
                match param {
                    Param::Plain { ty, .. } | Param::Binder { ty, .. } => {
                        *ty = normalize_type(ty, &ordinary, &registry, &path)?;
                    },
                    Param::Optional(params) => work.extend(
                        params
                            .iter_mut()
                            .enumerate()
                            .rev()
                            .map(|(position, param)| (param, format!("{path}[1][{position}]"))),
                    ),
                    Param::Guard(_) => {},
                }
            }
        }
        for (index, context) in self.equation_context_types.iter_mut().enumerate() {
            for (position, ty) in context.iter_mut().enumerate() {
                *ty = normalize_type(
                    ty,
                    &ordinary,
                    &registry,
                    &format!("$.equations[{index}].context[{position}][2]"),
                )?;
            }
        }
        Ok(())
    }

    pub(super) fn compile_equation_context_types(
        &self,
        theory: &mut core::TheoryCoreV1,
        indices: &mut BTreeMap<String, usize>,
    ) -> Result<Vec<RhoValue>, ValueDecodeError> {
        if self.equations.len() != self.equation_context_types.len() {
            return error("$.equations", "equation type roster length differs from source roster");
        }
        let mut equations = self.equations.clone();
        for (index, (equation, types)) in equations
            .iter_mut()
            .zip(&self.equation_context_types)
            .enumerate()
        {
            let path = format!("$.equations[{index}].context");
            let RhoValue::Map(record) = equation else {
                return error(&path, "expected an equation record");
            };
            let Some(context) = record.get_mut("context") else {
                if !types.is_empty() {
                    return error(&path, "equation type roster has no source context");
                }
                continue;
            };
            let RhoValue::List(context) = context else {
                return error(&path, "expected an equation context list");
            };
            if context.len() != types.len() {
                return error(&path, "equation type roster length differs from source context");
            }
            for (position, (entry, ty)) in context.iter_mut().zip(types).enumerate() {
                let entry_path = format!("{path}[{position}]");
                let RhoValue::List(entry) = entry else {
                    return error(&entry_path, "expected a typed context entry");
                };
                super::require_tagged_len(entry, "typed", 3, &entry_path)?;
                entry[2] = RhoValue::String(ensure_theory_sort(ty, theory, indices)?);
            }
        }
        Ok(equations)
    }
}

#[cfg(test)]
mod tests;
