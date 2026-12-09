#![allow(clippy::cmp_owned)]

use mettail_ast::language::LanguageDef;
use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use std::collections::BTreeSet;

use crate::gen::capture::{field_layout, FieldSlotSource};
use crate::gen::term_ops::collection_walk::{for_each_subterm, SubtermPosition, WalkOrder};
use crate::gen::term_ops::subst::collect_category_variants;
use crate::gen::{category_has_var_variant, generate_var_label, is_var_rule};
use mettail_ast::{
    grammar::{GrammarItem, GrammarRule, TermParam},
    types::{CollectionType, TypeExpr},
};

/// Generate variable category inference methods for lambda type checking
///
/// For each category, generates methods that find what type a variable
/// is used as within that term. Used by the parser to select the correct
/// Lam{Domain} variant based on how the binder is used in the body.
///
/// Generates:
/// - `VarCategory` enum for base categories
/// - `InferredType` enum for full types including function types
/// - `infer_var_category` for backward compatibility (returns base category)
/// - `infer_var_type` for full type inference (returns function types)
pub fn generate_var_category_inference(language: &LanguageDef) -> TokenStream {
    // All categories (needed for Env and type inference even when native_type is set)
    let categories: Vec<_> = language.types.iter().collect();

    if categories.is_empty() {
        return quote! {};
    }

    // Categories that have binder rules (Abstraction/MultiAbstraction) - only these get Apply/Lam arms
    let _categories_with_binders: std::collections::HashSet<_> = language
        .terms
        .iter()
        .filter(|r| {
            r.term_context.as_ref().is_some_and(|ctx| {
                ctx.iter().any(|p| {
                    matches!(p, TermParam::Abstraction { .. } | TermParam::MultiAbstraction { .. })
                })
            })
        })
        .map(|r| r.category.to_string())
        .collect();

    // Generate an enum for the possible categories
    let cat_variants: Vec<TokenStream> = categories
        .iter()
        .map(|e| {
            let name = &e.name;
            quote! { #name }
        })
        .collect();

    let cat_names: Vec<_> = categories.iter().map(|e| &e.name).collect();

    let task_variants: Vec<TokenStream> = categories
        .iter()
        .map(|export| {
            let cat = &export.name;
            let variant = format_ident!("Infer{}", cat);
            quote! { #variant(*const #cat) }
        })
        .collect();

    let category_handlers: Vec<TokenStream> = categories
        .iter()
        .map(|export| generate_category_handler(&export.name, &cat_names, language))
        .collect();
    let type_handlers: Vec<TokenStream> = categories
        .iter()
        .map(|export| generate_type_handler(&export.name, &cat_names, language))
        .collect();

    let category_dispatch: Vec<TokenStream> = categories
        .iter()
        .map(|export| {
            let cat = &export.name;
            let variant = format_ident!("Infer{}", cat);
            let handler = format_ident!("infer_category_handle_{}", cat.to_string().to_lowercase());
            quote! { InferenceTask::#variant(ptr) => #handler(stack, ptr, var_name) }
        })
        .collect();
    let type_dispatch: Vec<TokenStream> = categories
        .iter()
        .map(|export| {
            let cat = &export.name;
            let variant = format_ident!("Infer{}", cat);
            let handler = format_ident!("infer_type_handle_{}", cat.to_string().to_lowercase());
            quote! { InferenceTask::#variant(ptr) => #handler(stack, ptr, var_name) }
        })
        .collect();

    let impls: Vec<TokenStream> = categories
        .iter()
        .map(|export| {
            let cat = &export.name;
            let task = format_ident!("Infer{}", cat);
            quote! {
                impl #cat {
                    /// Find the first use of `var_name` in recursive field order and return
                    /// its base category. Uses an explicit PDA worklist, so native stack
                    /// consumption is independent of term depth.
                    pub fn infer_var_category(&self, var_name: &str) -> Option<VarCategory> {
                        let mut stack = INFERENCE_TASK_POOL.with(|pool| pool.take());
                        stack.clear();
                        stack.push(InferenceTask::#task(self as *const _));
                        let result = infer_var_category_iterative(&mut stack, var_name);
                        stack.clear();
                        INFERENCE_TASK_POOL.with(|pool| pool.set(stack));
                        result
                    }

                    /// Find the first full type of `var_name` in recursive field order.
                    /// Application-position variables produce function types. Uses the same
                    /// pooled explicit PDA as base-category inference.
                    pub fn infer_var_type(&self, var_name: &str) -> Option<InferredType> {
                        let mut stack = INFERENCE_TASK_POOL.with(|pool| pool.take());
                        stack.clear();
                        stack.push(InferenceTask::#task(self as *const _));
                        let result = infer_var_type_iterative(&mut stack, var_name);
                        stack.clear();
                        INFERENCE_TASK_POOL.with(|pool| pool.set(stack));
                        result
                    }
                }
            }
        })
        .collect();

    quote! {
        /// Enum representing possible variable categories for type inference
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum VarCategory {
            #(#cat_variants),*
        }

        /// Inferred type for a variable, including function types
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub enum InferredType {
            /// Base category (Name, Proc, etc.)
            Base(VarCategory),
            /// Function type [Domain -> Codomain]
            Arrow(Box<InferredType>, Box<InferredType>),
            /// Multi-argument function type [Domain* -> Codomain]
            MultiArrow(Box<InferredType>, Box<InferredType>),
        }

        impl InferredType {
            /// Get the base representation type (what category stores this type)
            ///
            /// For function types, returns the codomain's base type since
            /// `[A -> B]` is represented as a `B` value (specifically a `LamA` variant).
            pub fn base_type(&self) -> VarCategory {
                match self {
                    InferredType::Base(cat) => *cat,
                    InferredType::Arrow(_, codomain) => codomain.base_type(),
                    InferredType::MultiArrow(_, codomain) => codomain.base_type(),
                }
            }
        }

        impl std::fmt::Display for InferredType {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                match self {
                    InferredType::Base(cat) => write!(f, "{:?}", cat),
                    InferredType::Arrow(domain, codomain) => write!(f, "[{} -> {}]", domain, codomain),
                    InferredType::MultiArrow(domain, codomain) => write!(f, "[{}* -> {}]", domain, codomain),
                }
            }
        }

        /// A node awaiting the ordered depth-first variable-inference visit.
        #[allow(dead_code)]
        enum InferenceTask {
            #(#task_variants),*
        }

        // SAFETY: every pointer is derived from a live public-method `&self`,
        // consumed on that same thread before the method returns, and never
        // retained in the pool.
        unsafe impl Send for InferenceTask {}
        unsafe impl Sync for InferenceTask {}

        thread_local! {
            static INFERENCE_TASK_POOL: std::cell::Cell<Vec<InferenceTask>> =
                std::cell::Cell::new(Vec::new());
        }

        #(#category_handlers)*
        #(#type_handlers)*

        fn infer_var_category_iterative(
            stack: &mut Vec<InferenceTask>,
            var_name: &str,
        ) -> Option<VarCategory> {
            while let Some(task) = stack.pop() {
                let result = match task {
                    #(#category_dispatch),*
                };
                if result.is_some() {
                    return result;
                }
            }
            None
        }

        fn infer_var_type_iterative(
            stack: &mut Vec<InferenceTask>,
            var_name: &str,
        ) -> Option<InferredType> {
            while let Some(task) = stack.pop() {
                let result = match task {
                    #(#type_dispatch),*
                };
                if result.is_some() {
                    return result;
                }
            }
            None
        }

        #(#impls)*
    }
}

fn generate_category_handler(
    cat_name: &syn::Ident,
    cat_names: &[&syn::Ident],
    language: &LanguageDef,
) -> TokenStream {
    let rules: Vec<_> = language
        .terms
        .iter()
        .filter(|rule| rule.category == *cat_name)
        .collect();
    let mut coverage = GeneratedPatternCoverage::default();
    let mut arms: Vec<TokenStream> = rules
        .iter()
        .filter_map(|rule| {
            generate_var_inference_arm(rule, cat_names, language).inspect(|_| {
                coverage.mark_total(&rule.label);
            })
        })
        .collect();
    if category_has_var_variant(cat_name, language) {
        let var_label = generate_var_label(cat_name);
        coverage.mark_partial(&var_label);
        arms.push(quote! {
            #cat_name::#var_label(mettail_runtime::OrdVar(mettail_runtime::Var::Free(ref fv))) => {
                (fv.pretty_name.as_deref() == Some(var_name))
                    .then_some(VarCategory::#cat_name)
            }
        });
    }
    if generated_category_has_uncovered_pattern(cat_name, language, &coverage) {
        arms.push(quote! { _ => None });
    }
    let handler = format_ident!("infer_category_handle_{}", cat_name.to_string().to_lowercase());
    quote! {
        #[inline(never)]
        #[allow(dead_code, unused_variables, non_snake_case)]
        fn #handler(
            stack: &mut Vec<InferenceTask>,
            ptr: *const #cat_name,
            var_name: &str,
        ) -> Option<VarCategory> {
            let value = unsafe { &*ptr };
            match value { #(#arms),* }
        }
    }
}

fn generate_type_handler(
    cat_name: &syn::Ident,
    cat_names: &[&syn::Ident],
    language: &LanguageDef,
) -> TokenStream {
    let rules: Vec<_> = language
        .terms
        .iter()
        .filter(|rule| rule.category == *cat_name)
        .collect();
    let mut coverage = GeneratedPatternCoverage::default();
    let mut arms: Vec<TokenStream> = rules
        .iter()
        .filter_map(|rule| {
            generate_var_type_inference_arm(rule, cat_names).inspect(|_| {
                coverage.mark_total(&rule.label);
            })
        })
        .collect();
    let var_label = generate_var_label(cat_name);
    if category_has_var_variant(cat_name, language) {
        coverage.mark_partial(&var_label);
        arms.push(quote! {
            #cat_name::#var_label(mettail_runtime::OrdVar(mettail_runtime::Var::Free(ref fv))) => {
                (fv.pretty_name.as_deref() == Some(var_name))
                    .then_some(InferredType::Base(VarCategory::#cat_name))
            }
        });
    }

    let hol_pairs = crate::logic::common::compute_hol_domain_pairs(language);
    let cat_string = cat_name.to_string();
    for domain in cat_names
        .iter()
        .filter(|domain| hol_pairs.contains(&(cat_string.clone(), domain.to_string())))
    {
        let apply = format_ident!("Apply{}", domain);
        let multi_apply = format_ident!("MApply{}", domain);
        let lambda = format_ident!("Lam{}", domain);
        let multi_lambda = format_ident!("MLam{}", domain);
        for label in [&apply, &multi_apply, &lambda, &multi_lambda] {
            coverage.mark_total(label);
        }
        let task = format_ident!("Infer{}", cat_name);
        let argument_task = format_ident!("Infer{}", domain);
        // An HOL application still traverses a `noadmit` category, but its
        // head cannot be the category's nonexistent synthetic CVar variant.
        // Only variable-admitting categories may infer an arrow from that
        // direct variable-head witness.
        let unary_variable_head = category_has_var_variant(cat_name, language).then(|| {
            quote! {
                if let #cat_name::#var_label(
                    mettail_runtime::OrdVar(mettail_runtime::Var::Free(ref fv))
                ) = **lam {
                    if fv.pretty_name.as_deref() == Some(var_name) {
                        return Some(InferredType::Arrow(
                            Box::new(InferredType::Base(VarCategory::#domain)),
                            Box::new(InferredType::Base(VarCategory::#cat_name)),
                        ));
                    }
                }
            }
        });
        let multi_variable_head = category_has_var_variant(cat_name, language).then(|| {
            quote! {
                if let #cat_name::#var_label(
                    mettail_runtime::OrdVar(mettail_runtime::Var::Free(ref fv))
                ) = **lam {
                    if fv.pretty_name.as_deref() == Some(var_name) {
                        return Some(InferredType::MultiArrow(
                            Box::new(InferredType::Base(VarCategory::#domain)),
                            Box::new(InferredType::Base(VarCategory::#cat_name)),
                        ));
                    }
                }
            }
        });
        arms.push(quote! {
            #cat_name::#apply(ref lam, ref arg) => {
                #unary_variable_head
                // LIFO reverse of the recursive order: lambda, then argument.
                stack.push(InferenceTask::#argument_task(&**arg as *const _));
                stack.push(InferenceTask::#task(&**lam as *const _));
                None
            }
        });
        arms.push(quote! {
            #cat_name::#multi_apply(ref lam, ref args) => {
                #multi_variable_head
                for arg in args.iter().rev() {
                    stack.push(InferenceTask::#argument_task(arg as *const _));
                }
                stack.push(InferenceTask::#task(&**lam as *const _));
                None
            }
        });
        for lambda_variant in [lambda, multi_lambda] {
            arms.push(quote! {
                #cat_name::#lambda_variant(ref scope) => {
                    stack.push(InferenceTask::#task(&**scope.unsafe_body() as *const _));
                    None
                }
            });
        }
    }
    if generated_category_has_uncovered_pattern(cat_name, language, &coverage) {
        arms.push(quote! { _ => None });
    }

    let handler = format_ident!("infer_type_handle_{}", cat_name.to_string().to_lowercase());
    quote! {
        #[inline(never)]
        #[allow(dead_code, unused_variables, non_snake_case)]
        fn #handler(
            stack: &mut Vec<InferenceTask>,
            ptr: *const #cat_name,
            var_name: &str,
        ) -> Option<InferredType> {
            let value = unsafe { &*ptr };
            match value { #(#arms),* }
        }
    }
}

/// Coverage of the generated value space, not merely its outer enum labels.
///
/// A total arm such as `Ctor(..)` covers every payload of its constructor. A
/// partial arm such as `Var(Free(..))` names the constructor but leaves other
/// payloads (notably `Var(Bound(..))`) uncovered. Keeping those states distinct
/// is the executable counterpart of `ExhaustiveGeneratedMatch.v`'s
/// pattern-space counterexample.
#[derive(Default)]
struct GeneratedPatternCoverage {
    total_labels: BTreeSet<String>,
    partial_labels: BTreeSet<String>,
}

impl GeneratedPatternCoverage {
    fn mark_total(&mut self, label: &syn::Ident) {
        let label = label.to_string();
        self.partial_labels.remove(&label);
        self.total_labels.insert(label);
    }

    fn mark_partial(&mut self, label: &syn::Ident) {
        let label = label.to_string();
        if !self.total_labels.contains(&label) {
            self.partial_labels.insert(label);
        }
    }

    fn is_total(&self, label: &syn::Ident) -> bool {
        self.total_labels.contains(&label.to_string())
    }
}

/// Return `true` when the emitted arm census leaves any generated value
/// pattern uncovered. A fallback is omitted only when every constructor has a
/// total arm; constructor-label presence alone is deliberately insufficient.
fn generated_category_has_uncovered_pattern(
    category: &syn::Ident,
    language: &LanguageDef,
    coverage: &GeneratedPatternCoverage,
) -> bool {
    collect_category_variants(category, language)
        .iter()
        .any(|variant| !coverage.is_total(variant.label()))
}

/// Field kind for inference generation
#[derive(Clone, Debug, PartialEq, Eq)]
enum InferFieldKind {
    Simple,
    /// A container of subterms. Ordered inference uses the shared collection
    /// boundary in reverse-for-LIFO mode, including PathMap's keys and the
    /// value positions present only in homogeneous map mode.
    Collection(CollectionType),
    Map(syn::Ident),
    Binder,      // Scope with single binder
    MultiBinder, // Scope with multiple binders
}

/// Opt-Group: whether a field is wrapped in `Option<T>`. Inner params of
/// `#opt(...)` produce `Option<...>` fields on the AST variant; the
/// generated recursion must gate on `if let Some(__v) = #name.as_ref()`
/// so the recursion only fires when the optional was matched. Top-level
/// (non-optional) fields use `Direct` and bind unconditionally.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InferFieldWrap {
    Direct,
    Optional,
}

/// Opt-Group: build the flat field list from a term context, expanding
/// `TermParam::Optional { params }` into its inner params (each contributing
/// its own field at a flat index, matching the variant emission in
/// `enums.rs::generate_variant_from_term_context`). Non-recursive fields
/// (those whose category is not in `all_cats`) are skipped from the
/// returned list — they need no recursion call. Field name = `f{flat_idx}`.
fn collect_inference_fields(
    params: &[TermParam],
    all_cats: &[&syn::Ident],
    flat_idx: &mut usize,
    wrap: InferFieldWrap,
    out: &mut Vec<(syn::Ident, syn::Ident, InferFieldKind, InferFieldWrap)>,
) -> syn::Result<()> {
    let mut tasks: Vec<_> = params.iter().rev().map(|param| (param, wrap)).collect();
    while let Some((param, wrap)) = tasks.pop() {
        match param {
            TermParam::Simple { ty, .. } => {
                let i = *flat_idx;
                *flat_idx += 1;
                let field_cat = extract_base_cat(ty)?;
                if all_cats
                    .iter()
                    .any(|c| c.to_string() == field_cat.to_string())
                {
                    let kind = match ty {
                        TypeExpr::Collection { coll_type, .. } => {
                            InferFieldKind::Collection(coll_type.clone())
                        },
                        TypeExpr::Map { key, .. } => InferFieldKind::Map(extract_base_cat(key)?),
                        _ => InferFieldKind::Simple,
                    };
                    let name = syn::Ident::new(&format!("f{}", i), proc_macro2::Span::call_site());
                    out.push((name, field_cat, kind, wrap));
                }
            },
            TermParam::Abstraction { ty, .. } => {
                let i = *flat_idx;
                *flat_idx += 1;
                let body_cat = extract_base_cat(ty)?;
                if all_cats
                    .iter()
                    .any(|c| c.to_string() == body_cat.to_string())
                {
                    let name = syn::Ident::new(&format!("f{}", i), proc_macro2::Span::call_site());
                    out.push((name, body_cat, InferFieldKind::Binder, wrap));
                }
            },
            TermParam::MultiAbstraction { ty, .. } => {
                let i = *flat_idx;
                *flat_idx += 1;
                let body_cat = extract_base_cat(ty)?;
                if all_cats
                    .iter()
                    .any(|c| c.to_string() == body_cat.to_string())
                {
                    let name = syn::Ident::new(&format!("f{}", i), proc_macro2::Span::call_site());
                    out.push((name, body_cat, InferFieldKind::MultiBinder, wrap));
                }
            },
            TermParam::GuardBody { .. } => {
                *flat_idx += 1;
            },
            TermParam::Optional { params: inner } => {
                // Inner params each consume their own flat slot. Mark
                // recursion as Optional-wrapped so the emitter gates the
                // sub-call on `if let Some(__v) = field.as_ref() { ... }`.
                tasks.extend(
                    inner
                        .iter()
                        .rev()
                        .map(|param| (param, InferFieldWrap::Optional)),
                );
            },
        }
    }
    Ok(())
}

/// Opt-Group: total flat field count for the term context, accounting for
/// Optional flattening. Used to compute `total` in the destructure-pattern
/// emission so positional `_` placeholders match the variant's actual
/// field layout.
#[cfg(test)]
fn flat_term_param_count(params: &[TermParam]) -> usize {
    let mut count = 0;
    let mut stack: Vec<_> = params.iter().collect();
    while let Some(param) = stack.pop() {
        if let TermParam::Optional { params: inner } = param {
            stack.extend(inner);
        } else {
            count += 1;
        }
    }
    count
}

#[cfg(test)]
fn contains_guard_param(params: &[TermParam]) -> bool {
    let mut stack: Vec<_> = params.iter().collect();
    while let Some(param) = stack.pop() {
        match param {
            TermParam::GuardBody { .. } => return true,
            TermParam::Optional { params: inner } => stack.extend(inner),
            _ => {},
        }
    }
    false
}

/// Push one field's child positions onto the ordered inference worklist.
/// Callers emit fields in reverse and this helper emits collection positions
/// in reverse, so LIFO pop order is byte-for-byte the recursive visitor's
/// original field/element order.
fn inference_field_push(
    name: &syn::Ident,
    field_cat: &syn::Ident,
    kind: &InferFieldKind,
    wrap: InferFieldWrap,
) -> TokenStream {
    let task = format_ident!("Infer{}", field_cat);
    let inner = match kind {
        InferFieldKind::Simple => quote! {
            stack.push(InferenceTask::#task(&**__v as *const _));
        },
        InferFieldKind::Binder | InferFieldKind::MultiBinder => quote! {
            stack.push(InferenceTask::#task(&**__v.unsafe_body() as *const _));
        },
        InferFieldKind::Collection(_) | InferFieldKind::Map(_) => {
            let (coll_type, key_cat) = match kind {
                InferFieldKind::Collection(coll_type) => (coll_type, field_cat),
                InferFieldKind::Map(key_cat) => (&CollectionType::HashMap, key_cat),
                _ => unreachable!(),
            };
            for_each_subterm(
                coll_type,
                &quote! { __v },
                WalkOrder::ReverseForLifo,
                &|element, _, position| {
                    let category = match position {
                        SubtermPosition::Key => key_cat,
                        SubtermPosition::Value | SubtermPosition::Element => field_cat,
                    };
                    let task = format_ident!("Infer{}", category);
                    quote! {
                        stack.push(InferenceTask::#task(#element as *const _));
                    }
                },
            )
        },
    };
    match wrap {
        InferFieldWrap::Direct => quote! {{
            let __v = #name;
            #inner
        }},
        InferFieldWrap::Optional => quote! {
            if let Some(__v) = #name.as_ref() {
                #inner
            }
        },
    }
}

/// Generate a match arm for variable inference in a constructor
fn generate_var_inference_arm(
    rule: &GrammarRule,
    all_cats: &[&syn::Ident],
    _language: &LanguageDef,
) -> Option<TokenStream> {
    let category = &rule.category;
    let label = &rule.label;

    // Skip Var rules (handled separately)
    if is_var_rule(rule) {
        return None;
    }

    let layout = rule
        .term_context
        .as_ref()
        .map(|ctx| field_layout(ctx, rule.syntax_pattern.as_deref()));

    // Get field info from term_context or bindings.
    //
    // Phase 3A-C4 (predicated types): variable bind names use the
    // destructure position (not the term_context index) so they
    // match the variant's actual field layout. Predicate slots are
    // skipped from the field list but tracked separately so the
    // destructure pattern can use `_` placeholders at their positions.
    let fields: Vec<(syn::Ident, syn::Ident, InferFieldKind, InferFieldWrap)> =
        if let Some(layout) = &layout {
            let mut out = Vec::new();
            for (mut idx, slot) in layout.slots.iter().enumerate() {
                let FieldSlotSource::Param(param) = slot.source else {
                    continue;
                };
                let wrap = if slot.optional {
                    InferFieldWrap::Optional
                } else {
                    InferFieldWrap::Direct
                };
                if let Err(error) = collect_inference_fields(
                    std::slice::from_ref(param),
                    all_cats,
                    &mut idx,
                    wrap,
                    &mut out,
                ) {
                    return Some(error.to_compile_error());
                }
            }
            out
        } else {
            // Old syntax - use items
            rule.items
                .iter()
                .enumerate()
                .filter_map(|(i, item)| {
                    let field_name =
                        syn::Ident::new(&format!("f{}", i), proc_macro2::Span::call_site());
                    match item {
                        GrammarItem::NonTerminal { ident: nt, .. } => {
                            if all_cats.iter().any(|c| c.to_string() == nt.to_string()) {
                                Some((
                                    field_name,
                                    nt.clone(),
                                    InferFieldKind::Simple,
                                    InferFieldWrap::Direct,
                                ))
                            } else {
                                None
                            }
                        },
                        GrammarItem::Collection { element_type, coll_type, .. } => {
                            if all_cats
                                .iter()
                                .any(|c| c.to_string() == element_type.to_string())
                            {
                                let kind = InferFieldKind::Collection(coll_type.clone());
                                Some((
                                    field_name,
                                    element_type.clone(),
                                    kind,
                                    InferFieldWrap::Direct,
                                ))
                            } else {
                                None
                            }
                        },
                        GrammarItem::Binder { category, .. } => {
                            if all_cats
                                .iter()
                                .any(|c| c.to_string() == category.to_string())
                            {
                                Some((
                                    field_name,
                                    category.clone(),
                                    InferFieldKind::Binder,
                                    InferFieldWrap::Direct,
                                ))
                            } else {
                                None
                            }
                        },
                        _ => None,
                    }
                })
                .collect()
        };

    if fields.is_empty() {
        // No recursive fields - check if this is a unit variant
        let has_any_fields = if let Some(layout) = &layout {
            !layout.slots.is_empty()
        } else {
            !rule
                .items
                .iter()
                .all(|i| matches!(i, GrammarItem::Terminal(_)))
        };

        return Some(if has_any_fields {
            quote! { #category::#label(..) => None }
        } else {
            quote! { #category::#label => None }
        });
    }

    let field_patterns: Vec<TokenStream> = if let Some(layout) = &layout {
        let total = layout.slots.len();
        let bound_indices: std::collections::HashSet<usize> = fields
            .iter()
            .filter_map(|(name, _, _, _)| {
                let s = name.to_string();
                s.strip_prefix('f').and_then(|n| n.parse::<usize>().ok())
            })
            .collect();
        (0..total)
            .map(|i| {
                if bound_indices.contains(&i) {
                    let name = syn::Ident::new(&format!("f{}", i), proc_macro2::Span::call_site());
                    quote! { ref #name }
                } else {
                    quote! { _ }
                }
            })
            .collect()
    } else {
        // Old syntax: emit one bound pattern per kept field.
        fields
            .iter()
            .map(|(name, _, _, _)| quote! { ref #name })
            .collect()
    };

    let recursive_calls: Vec<TokenStream> = fields
        .iter()
        .rev()
        .map(|(name, field_cat, kind, wrap)| inference_field_push(name, field_cat, kind, *wrap))
        .collect();

    if field_patterns.is_empty() {
        Some(quote! {
            #category::#label(..) => {
                None
            }
        })
    } else {
        Some(quote! {
            #category::#label(#(#field_patterns),*) => {
                #(#recursive_calls)*
                None
            }
        })
    }
}

/// Generate a match arm for full type inference in a constructor
///
/// Similar to generate_var_inference_arm but returns InferredType instead of VarCategory
fn generate_var_type_inference_arm(
    rule: &GrammarRule,
    all_cats: &[&syn::Ident],
) -> Option<TokenStream> {
    let category = &rule.category;
    let label = &rule.label;

    // Skip Var rules (handled separately)
    if is_var_rule(rule) {
        return None;
    }

    let layout = rule
        .term_context
        .as_ref()
        .map(|ctx| field_layout(ctx, rule.syntax_pattern.as_deref()));

    // Get field info from term_context or bindings
    let fields: Vec<(syn::Ident, syn::Ident, InferFieldKind, InferFieldWrap)> =
        if let Some(layout) = &layout {
            let mut out = Vec::new();
            for (mut idx, slot) in layout.slots.iter().enumerate() {
                let FieldSlotSource::Param(param) = slot.source else {
                    continue;
                };
                let wrap = if slot.optional {
                    InferFieldWrap::Optional
                } else {
                    InferFieldWrap::Direct
                };
                if let Err(error) = collect_inference_fields(
                    std::slice::from_ref(param),
                    all_cats,
                    &mut idx,
                    wrap,
                    &mut out,
                ) {
                    return Some(error.to_compile_error());
                }
            }
            out
        } else {
            // Old syntax - use items
            rule.items
                .iter()
                .enumerate()
                .filter_map(|(i, item)| {
                    let field_name =
                        syn::Ident::new(&format!("f{}", i), proc_macro2::Span::call_site());
                    match item {
                        GrammarItem::NonTerminal { ident: nt, .. } => {
                            if all_cats.iter().any(|c| c.to_string() == nt.to_string()) {
                                Some((
                                    field_name,
                                    nt.clone(),
                                    InferFieldKind::Simple,
                                    InferFieldWrap::Direct,
                                ))
                            } else {
                                None
                            }
                        },
                        GrammarItem::Collection { element_type, coll_type, .. } => {
                            if all_cats
                                .iter()
                                .any(|c| c.to_string() == element_type.to_string())
                            {
                                let kind = InferFieldKind::Collection(coll_type.clone());
                                Some((
                                    field_name,
                                    element_type.clone(),
                                    kind,
                                    InferFieldWrap::Direct,
                                ))
                            } else {
                                None
                            }
                        },
                        GrammarItem::Binder { category, .. } => {
                            if all_cats
                                .iter()
                                .any(|c| c.to_string() == category.to_string())
                            {
                                Some((
                                    field_name,
                                    category.clone(),
                                    InferFieldKind::Binder,
                                    InferFieldWrap::Direct,
                                ))
                            } else {
                                None
                            }
                        },
                        _ => None,
                    }
                })
                .collect()
        };

    if fields.is_empty() {
        // No recursive fields - check if this is a unit variant
        let has_any_fields = if let Some(layout) = &layout {
            !layout.slots.is_empty()
        } else {
            !rule
                .items
                .iter()
                .all(|i| matches!(i, GrammarItem::Terminal(_)))
        };

        return Some(if has_any_fields {
            quote! { #category::#label(..) => None }
        } else {
            quote! { #category::#label => None }
        });
    }

    let field_patterns: Vec<TokenStream> = if let Some(layout) = &layout {
        let total = layout.slots.len();
        let bound_indices: std::collections::HashSet<usize> = fields
            .iter()
            .filter_map(|(name, _, _, _)| {
                let s = name.to_string();
                s.strip_prefix('f').and_then(|n| n.parse::<usize>().ok())
            })
            .collect();
        (0..total)
            .map(|i| {
                if bound_indices.contains(&i) {
                    let name = syn::Ident::new(&format!("f{}", i), proc_macro2::Span::call_site());
                    quote! { ref #name }
                } else {
                    quote! { _ }
                }
            })
            .collect()
    } else {
        // Old syntax: emit one bound pattern per kept field.
        fields
            .iter()
            .map(|(name, _, _, _)| quote! { ref #name })
            .collect()
    };

    let recursive_calls: Vec<TokenStream> = fields
        .iter()
        .rev()
        .map(|(name, field_cat, kind, wrap)| inference_field_push(name, field_cat, kind, *wrap))
        .collect();

    if field_patterns.is_empty() {
        Some(quote! {
            #category::#label(..) => {
                None
            }
        })
    } else {
        Some(quote! {
            #category::#label(#(#field_patterns),*) => {
                #(#recursive_calls)*
                None
            }
        })
    }
}

/// Extract the base category from a type expression
fn extract_base_cat(ty: &TypeExpr) -> syn::Result<syn::Ident> {
    crate::gen::type_expr_walk::terminal_base(ty).cloned()
}

#[cfg(test)]
mod exhaustive_match_tests {
    use super::*;

    fn fixture() -> LanguageDef {
        syn::parse_str(
            r#"
                name: InferenceCoverage,
                types { data Meta ![i32] as Int },
                terms {
                    MEmpty . |- "[]" : Meta;
                    MOne . value:Meta |- "[" value "]" : Meta;
                    AddInt . left:Int, right:Int |- left "+" right : Int ![left + right] fold;
                },
                equations {},
                rewrites {},
            "#,
        )
        .expect("inference-coverage fixture must parse")
    }

    #[test]
    fn exhaustive_match_codegen_retains_fallback_for_uncovered_patterns() {
        let language = fixture();
        let meta = syn::parse_str("Meta").expect("identifier must parse");
        let int = syn::parse_str("Int").expect("identifier must parse");
        let mut meta_coverage = GeneratedPatternCoverage::default();
        meta_coverage.mark_total(&syn::parse_str("MEmpty").expect("label must parse"));
        meta_coverage.mark_total(&syn::parse_str("MOne").expect("label must parse"));
        let mut int_coverage = GeneratedPatternCoverage::default();
        int_coverage.mark_total(&syn::parse_str("AddInt").expect("label must parse"));

        assert!(!generated_category_has_uncovered_pattern(&meta, &language, &meta_coverage,));
        assert!(generated_category_has_uncovered_pattern(&int, &language, &int_coverage,));
    }

    #[test]
    fn a_free_variable_arm_does_not_cover_the_bound_payload() {
        let language = crate::gen::singleton_collection_language_for_tests();
        let proc = syn::parse_str("Proc").expect("identifier must parse");
        let mut coverage = GeneratedPatternCoverage::default();
        coverage.mark_total(&syn::parse_str("PZero").expect("label must parse"));
        coverage.mark_partial(&generate_var_label(&proc));

        assert!(generated_category_has_uncovered_pattern(&proc, &language, &coverage,));
    }

    #[test]
    fn closed_hol_result_traverses_application_without_a_nonexistent_variable_head() {
        let language: LanguageDef = syn::parse_str(
            r#"
                name: ClosedHolResult,
                types { Proc Name noadmit CostSig },
                terms {
                    Zero . |- "0" : Proc;
                    Bind . ^x.body:[Name -> Proc] |- "for" x "." body : Proc;
                    N . |- "n" : Name;
                    Ground . n:Name |- n : CostSig;
                },
                equations {},
                rewrites {},
            "#,
        )
        .expect("closed HOL fixture parses");
        let closed: syn::Ident = syn::parse_str("CostSig").expect("category identifier");
        let proc: syn::Ident = syn::parse_str("Proc").expect("category identifier");
        let name: syn::Ident = syn::parse_str("Name").expect("category identifier");
        let categories = [&proc, &name, &closed];
        let generated = generate_type_handler(&closed, &categories, &language).to_string();
        assert!(generated.contains("ApplyName"), "HOL traversal remains available");
        assert!(!generated.contains("CostSig :: CVar"), "no absent variable head may be emitted");
    }
}

#[cfg(test)]
#[path = "../../../tests/support/var_inference_recursive_oracle.rs"]
mod recursive_oracle;
