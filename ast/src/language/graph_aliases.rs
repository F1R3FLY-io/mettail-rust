use super::{CategoryRole, LangType, LanguageDef, RuleContextType};
use crate::grammar::{convert_term_context_to_items, TermParam};
use crate::types::TypeExpr;
use mettail_grammar_core::rewrite_family::{RewriteGraphDeclaration, RewriteGraphRegistry};
use syn::{Ident, Result};

impl TypeExpr {
    pub fn normalize_rewrite_aliases(&self, registry: &RewriteGraphRegistry<'_>) -> Result<Self> {
        let mut result = self.clone();
        let mut work = vec![&mut result];
        while let Some(ty) = work.pop() {
            match ty {
                Self::RewriteAlias(_) => {
                    let mut endpoint = &*ty;
                    let mut depth = 0;
                    while let Self::RewriteAlias(inner) = endpoint {
                        depth += 1;
                        endpoint = inner;
                    }
                    let Self::Base(name) = endpoint else {
                        return Err(syn::Error::new(
                            proc_macro2::Span::call_site(),
                            "rewrite alias operand must resolve to a named type",
                        ));
                    };
                    let original = name.to_string();
                    let mut resolved = original.as_str();
                    for _ in 0..depth {
                        resolved = registry.resolve_alias(resolved).map_err(|cause| {
                            syn::Error::new(
                                name.span(),
                                format!("cannot resolve rewrite alias for `{resolved}`: {cause:?}"),
                            )
                        })?;
                    }
                    let mut resolved = syn::parse_str::<Ident>(resolved)?;
                    resolved.set_span(name.span());
                    *ty = Self::Base(resolved);
                },
                Self::Arrow { domain, codomain } => {
                    work.push(codomain);
                    work.push(domain);
                },
                Self::MultiBinder(inner)
                | Self::Collection { element: inner, .. }
                | Self::Refined { base: inner, .. } => work.push(inner),
                Self::Map { key, value } => {
                    work.push(value);
                    work.push(key);
                },
                Self::Base(_) => {},
            }
        }
        Ok(result)
    }
}

impl LanguageDef {
    pub fn normalize_rewrite_aliases(&mut self) -> Result<()> {
        let ordinary: Vec<_> = self.types.iter().map(|ty| ty.name.to_string()).collect();
        let ordinary_refs: Vec<_> = ordinary.iter().map(String::as_str).collect();
        let names: Vec<_> = self
            .rewrite_graphs
            .iter()
            .map(|graph| (graph.name.to_string(), graph.endpoint.to_string()))
            .collect();
        let declarations: Vec<_> = names
            .iter()
            .map(|(name, endpoint)| RewriteGraphDeclaration { name, endpoint })
            .collect();
        let registry =
            RewriteGraphRegistry::admit(&ordinary_refs, &declarations).map_err(|cause| {
                syn::Error::new(self.name.span(), format!("invalid rewrite graphs: {cause:?}"))
            })?;
        for rule in &mut self.terms {
            if let Some(context) = &mut rule.term_context {
                let mut changed = false;
                let mut work: Vec<_> = context.iter_mut().rev().collect();
                while let Some(param) = work.pop() {
                    match param {
                        TermParam::Simple { ty, .. }
                        | TermParam::Abstraction { ty, .. }
                        | TermParam::MultiAbstraction { ty, .. } => {
                            if ty.contains_rewrite_alias() {
                                *ty = ty.normalize_rewrite_aliases(&registry)?;
                                changed = true;
                            }
                        },
                        TermParam::Optional { params } => work.extend(params.iter_mut().rev()),
                        TermParam::GuardBody { .. } => {},
                    }
                }
                if changed {
                    (rule.items, rule.bindings) = convert_term_context_to_items(context);
                }
            }
        }
        for context in self
            .equations
            .iter_mut()
            .map(|rule| &mut rule.type_context)
            .chain(self.rewrites.iter_mut().map(|rule| &mut rule.type_context))
        {
            for param in context {
                if let RuleContextType::Ordinary(ty) = &mut param.ty {
                    if ty.contains_rewrite_alias() {
                        *ty = ty.normalize_rewrite_aliases(&registry)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Declares each rewrite graph that a term field stores as a generated carrier category.
    ///
    /// The generated carrier of a function field `f:[A -> B]` is the enum of its physical
    /// category `B`, with the HOL variants of the demanded pairs. A field `xform:[R -> R]` over
    /// the graph `R` therefore needs a generated enum `R`. This pass appends one object category
    /// for each graph that a term field names, in graph declaration order. The category admits
    /// variables, so `^r.r` binds a derivation variable, and it has no native or collection
    /// carrier.
    ///
    /// Run this pass after `validate_rewrite_graphs`, `normalize_rewrite_aliases` and
    /// `normalize_rewrite_families`. Those passes admit the graphs against the declared
    /// categories, and a graph name is not a declared category. A language whose term fields
    /// name no graph is unchanged.
    ///
    /// The pass declares no derivation constructor. A member rule has no concrete syntax
    /// (ruling A3), and every rule of the macro roster has concrete syntax.
    pub fn declare_graph_carrier_categories(&mut self) {
        let mut stored = Vec::with_capacity(self.rewrite_graphs.len());
        for graph in &self.rewrite_graphs {
            let named = self.terms.iter().any(|rule| {
                rule.term_context
                    .iter()
                    .flatten()
                    .any(|param| term_param_names_type(param, &graph.name))
            });
            if named {
                stored.push(graph.name.clone());
            }
        }
        self.types.reserve(stored.len());
        for name in stored {
            self.types.push(LangType {
                name,
                role: CategoryRole::Object,
                admits_variables: true,
                native_type: None,
                collection_kind: None,
            });
        }
    }
}

/// Whether a type of `param` names `name` as a base type at any depth.
fn term_param_names_type(param: &TermParam, name: &Ident) -> bool {
    let mut params = vec![param];
    let mut types: Vec<&TypeExpr> = Vec::new();
    while let Some(param) = params.pop() {
        match param {
            TermParam::Simple { ty, .. }
            | TermParam::Abstraction { ty, .. }
            | TermParam::MultiAbstraction { ty, .. } => types.push(ty),
            TermParam::Optional { params: nested } => params.extend(nested.iter()),
            TermParam::GuardBody { .. } => {},
        }
    }
    while let Some(ty) = types.pop() {
        match ty {
            TypeExpr::Base(base) => {
                if base == name {
                    return true;
                }
            },
            TypeExpr::Arrow { domain, codomain } => {
                types.push(codomain);
                types.push(domain);
            },
            TypeExpr::MultiBinder(inner)
            | TypeExpr::RewriteAlias(inner)
            | TypeExpr::Collection { element: inner, .. }
            | TypeExpr::Refined { base: inner, .. } => types.push(inner),
            TypeExpr::Map { key, value } => {
                types.push(value);
                types.push(key);
            },
        }
    }
    false
}
