use super::{LanguageDef, RuleContextType};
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
}
