use crate::gen::term_param_walk::{TermParamLeafKind, TermParamLeaves};
use mettail_ast::{grammar::GrammarRule, language::LanguageDef, types::TypeExpr};
use std::collections::BTreeSet;

pub(crate) fn without_refinement(mut ty: &TypeExpr) -> &TypeExpr {
    while let TypeExpr::Refined { base, .. } = ty {
        ty = base;
    }
    ty
}

pub(crate) fn physical_category(ty: &TypeExpr) -> syn::Result<(&TypeExpr, &syn::Ident)> {
    let original = ty;
    let mut current = ty;
    loop {
        match without_refinement(current) {
            TypeExpr::Base(category) => return Ok((original, category)),
            TypeExpr::Arrow { codomain, .. } => current = codomain,
            TypeExpr::RewriteAlias(_) => {
                return Err(syn::Error::new(
                    proc_macro2::Span::call_site(),
                    "rewrite aliases must be normalized before carrier selection",
                ));
            },
            _ => {
                return Err(syn::Error::new(
                    proc_macro2::Span::call_site(),
                    "a function carrier requires a category, not a structural container",
                ));
            },
        }
    }
}

fn validate_function_field_shape(ty: &TypeExpr) -> syn::Result<()> {
    if !crate::logic::common::contains_function(ty) {
        return Ok(());
    }
    match without_refinement(ty) {
        TypeExpr::Arrow { .. } => {
            physical_category(ty)?;
        },
        TypeExpr::Collection { coll_type, element } => {
            if !matches!(
                coll_type,
                mettail_ast::types::CollectionType::Vec
                    | mettail_ast::types::CollectionType::HashBag
                    | mettail_ast::types::CollectionType::HashSet
            ) {
                return Err(syn::Error::new(
                    proc_macro2::Span::call_site(),
                    "function fields require a supported flat collection carrier",
                ));
            }
            physical_category(element)?;
        },
        TypeExpr::Map { key, value } => {
            if physical_category(key)?.1 != physical_category(value)?.1 {
                return Err(syn::Error::new(
                    proc_macro2::Span::call_site(),
                    "function map fields require the same physical key and value category",
                ));
            }
        },
        _ => {
            return Err(syn::Error::new(
                proc_macro2::Span::call_site(),
                "function fields require a typed term or a supported flat collection carrier",
            ))
        },
    }
    Ok(())
}

fn check_rule_function_fields(
    rule: &GrammarRule,
    language: &LanguageDef,
    pairs: &mut Option<BTreeSet<(String, String)>>,
) -> syn::Result<()> {
    let mut pending = Vec::new();
    for leaf in TermParamLeaves::new(rule.term_context.as_deref().unwrap_or(&[]), false) {
        match leaf.kind {
            TermParamLeafKind::Simple { ty, .. } => {
                validate_function_field_shape(ty)?;
                pending.push(ty);
            },
            TermParamLeafKind::Abstraction { ty, .. }
            | TermParamLeafKind::MultiAbstraction { ty, .. } => {
                if let TypeExpr::Arrow { domain, codomain } = ty {
                    pending.push(domain.as_ref());
                    pending.push(codomain.as_ref());
                }
            },
            TermParamLeafKind::GuardBody { .. } => {},
        }
    }
    pending.reverse();
    while let Some(ty) = pending.pop() {
        match ty {
            TypeExpr::Base(_) => {},
            TypeExpr::Arrow { domain, codomain } => {
                let domain_type = match domain.as_ref() {
                    TypeExpr::MultiBinder(inner) => inner.as_ref(),
                    domain => domain,
                };
                let (_, domain_category) = physical_category(domain_type)?;
                let (_, result_category) = physical_category(codomain)?;
                let pairs = pairs.get_or_insert_with(|| {
                    crate::logic::common::compute_hol_domain_pairs(language)
                });
                if !pairs.contains(&(result_category.to_string(), domain_category.to_string())) {
                    return Err(syn::Error::new(
                        rule.label.span(),
                        format!(
                            "function field requires generated HOL pair ({result_category}, {domain_category})"
                        ),
                    ));
                }
                pending.push(codomain.as_ref());
                pending.push(domain.as_ref());
            },
            TypeExpr::RewriteAlias(_) => {
                return Err(syn::Error::new(
                    rule.label.span(),
                    "rewrite aliases must be normalized before function field validation",
                ));
            },
            TypeExpr::MultiBinder(inner) => pending.push(inner),
            TypeExpr::Collection { element, .. } => pending.push(element),
            TypeExpr::Refined { base, .. } => pending.push(base),
            TypeExpr::Map { key, value } => {
                pending.push(value);
                pending.push(key);
            },
        }
    }
    Ok(())
}

pub(crate) fn validate_rule_function_fields(
    rule: &GrammarRule,
    language: &LanguageDef,
) -> syn::Result<()> {
    check_rule_function_fields(rule, language, &mut None)
}

pub(crate) fn validate_function_fields(language: &LanguageDef) -> syn::Result<()> {
    let mut pairs = None;
    for rule in &language.terms {
        check_rule_function_fields(rule, language, &mut pairs)?;
    }
    Ok(())
}

/// Borrowed declaration-order traversal over every base category in a type
/// expression. Binary arms visit their left payload before their right payload,
/// matching the recursive source equation without consuming native stack in
/// type nesting depth.
pub(crate) struct TypeExprBaseIdents<'a> {
    work: Vec<&'a TypeExpr>,
}

impl<'a> TypeExprBaseIdents<'a> {
    pub(crate) fn new(ty: &'a TypeExpr) -> Self {
        Self { work: vec![ty] }
    }
}

impl<'a> Iterator for TypeExprBaseIdents<'a> {
    type Item = syn::Result<&'a syn::Ident>;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(ty) = self.work.pop() {
            match ty {
                TypeExpr::Base(ident) => return Some(Ok(ident)),
                TypeExpr::RewriteAlias(_) => {
                    self.work.clear();
                    return Some(Err(syn::Error::new(
                        proc_macro2::Span::call_site(),
                        "rewrite aliases must be normalized before category traversal",
                    )));
                },
                TypeExpr::Arrow { domain, codomain } => {
                    self.work.push(codomain);
                    self.work.push(domain);
                },
                TypeExpr::MultiBinder(inner) => self.work.push(inner),
                TypeExpr::Collection { element, .. } => self.work.push(element),
                TypeExpr::Refined { base, .. } => self.work.push(base),
                TypeExpr::Map { key, value } => {
                    self.work.push(value);
                    self.work.push(key);
                },
            }
        }
        None
    }
}

/// Return the terminal base category reached through the payload-bearing arm
/// of a type expression without consuming native stack in type nesting depth.
pub(crate) fn terminal_base(ty: &TypeExpr) -> syn::Result<&syn::Ident> {
    let mut current = ty;
    loop {
        current = match current {
            TypeExpr::Base(ident) => return Ok(ident),
            TypeExpr::RewriteAlias(_) => {
                return Err(syn::Error::new(
                    proc_macro2::Span::call_site(),
                    "rewrite aliases must be normalized before category selection",
                ))
            },
            TypeExpr::Collection { element, .. } => element,
            TypeExpr::Arrow { codomain, .. } => codomain,
            TypeExpr::MultiBinder(inner) => inner,
            TypeExpr::Refined { base, .. } => base,
            TypeExpr::Map { value, .. } => value,
        };
    }
}

#[cfg(test)]
#[path = "../../tests/support/type_expr_walk_recursive_oracle.rs"]
mod recursive_oracle;

#[cfg(test)]
#[path = "../../tests/support/function_carrier.rs"]
mod function_carrier;
