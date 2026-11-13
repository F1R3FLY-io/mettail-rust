#![allow(
    clippy::cmp_owned,
    clippy::too_many_arguments,
    clippy::needless_borrow,
    clippy::for_kv_map,
    clippy::let_and_return,
    clippy::unused_enumerate_index,
    clippy::expect_fun_call,
    clippy::collapsible_match,
    clippy::unwrap_or_default,
    clippy::unnecessary_filter_map
)]

use crate::gen::capture::{field_layout, FieldSlotSource};
use crate::gen::term_gen::{
    constructor_expression, ident_samples, is_ident_position, is_lang_type,
    required_field_categories, CaptureSamplingContext,
};
use mettail_ast::{
    grammar::{GrammarItem, GrammarRule, NonTerminalKind, TermParam},
    language::LanguageDef,
};
use proc_macro2::TokenStream;
use quote::quote;
use syn::Ident;

/// Generate term generation code for all exported categories
pub fn generate_term_generation(language: &LanguageDef) -> TokenStream {
    let sampling = CaptureSamplingContext::new(language);
    let context_struct = generate_context_struct(language);
    let context_impl = generate_context_impl(language, &sampling);
    let public_apis = generate_public_apis(language);

    quote! {
        #context_struct
        #context_impl
        #public_apis
    }
}

/// Generate the GenerationContext struct that holds memoization tables
fn generate_context_struct(language: &LanguageDef) -> TokenStream {
    let category_fields: Vec<TokenStream> = language
        .types
        .iter()
        .filter(|lang_type| !lang_type.is_data())
        .map(|lang_type| {
            let cat_name = &lang_type.name;
            let field_name = category_to_field_name(cat_name);

            quote! {
                #field_name: std::collections::HashMap<usize, Vec<#cat_name>>
            }
        })
        .collect();

    quote! {
        #[allow(dead_code)]
        struct GenerationContext {
            vars: Vec<String>,
            initial_var_count: usize,  // Track how many vars were in initial pool
            max_depth: usize,
            max_collection_width: usize,
            #(#category_fields),*
        }
    }
}

/// Generate impl GenerationContext with generation methods
fn generate_context_impl(
    language: &LanguageDef,
    sampling: &CaptureSamplingContext<'_>,
) -> TokenStream {
    let new_fields: Vec<TokenStream> = language
        .types
        .iter()
        .filter(|lang_type| !lang_type.is_data())
        .map(|lang_type| {
            let field_name = category_to_field_name(&lang_type.name);
            quote! {
                #field_name: std::collections::HashMap::new()
            }
        })
        .collect();

    let generation_calls: Vec<TokenStream> = language
        .types
        .iter()
        .filter(|lang_type| !lang_type.is_data())
        .map(|lang_type| {
            let method_name = category_to_generate_method(&lang_type.name);
            quote! {
                self.#method_name(depth);
            }
        })
        .collect();

    let category_methods: Vec<TokenStream> = language
        .types
        .iter()
        .filter(|lang_type| !lang_type.is_data())
        .map(|lang_type| {
            generate_category_generation_method(lang_type.name.clone(), language, sampling)
        })
        .collect();

    quote! {
        impl GenerationContext {
            fn new(vars: Vec<String>, max_depth: usize, max_collection_width: usize) -> Self {
                let initial_var_count = vars.len();
                Self {
                    vars,
                    initial_var_count,
                    max_depth,
                    max_collection_width,
                    #(#new_fields),*
                }
            }

            #[allow(dead_code)]
            fn new_with_extended_vars(
                vars: Vec<String>,
                initial_var_count: usize,
                max_depth: usize,
                max_collection_width: usize
            ) -> Self {
                Self {
                    vars,
                    initial_var_count,
                    max_depth,
                    max_collection_width,
                    #(#new_fields),*
                }
            }

            fn generate_all(mut self) -> Self {
                for depth in 0..=self.max_depth {
                    #(#generation_calls)*
                }
                self
            }

            #(#category_methods)*
        }
    }
}

/// Generate generation method for a specific category
fn generate_category_generation_method(
    cat_name: Ident,
    language: &LanguageDef,
    sampling: &CaptureSamplingContext<'_>,
) -> TokenStream {
    let method_name = category_to_generate_method(&cat_name);
    let field_name = category_to_field_name(&cat_name);

    // Get all rules for this category
    let rules: Vec<&GrammarRule> = language
        .terms
        .iter()
        .filter(|r| {
            r.category == cat_name
                && crate::gen::generatability::term_rule_gap(r, language).is_none()
        })
        .collect();

    let depth_0_cases = generate_depth_0_cases(&cat_name, &rules, language, sampling);
    let depth_d_cases = generate_depth_d_cases(&cat_name, &rules, language, sampling);

    quote! {
        fn #method_name(&mut self, depth: usize) {
            let mut terms: Vec<#cat_name> = Vec::new();

            if depth == 0 {
                #depth_0_cases
            } else {
                #depth_d_cases
            }

            // Deduplicate
            terms.sort();
            terms.dedup();

            self.#field_name.insert(depth, terms);
        }
    }
}

/// Generate depth 0 cases (nullary constructors and variables)
fn generate_depth_0_cases(
    cat_name: &Ident,
    rules: &[&GrammarRule],
    language: &LanguageDef,
    sampling: &CaptureSamplingContext<'_>,
) -> TokenStream {
    let mut cases = Vec::new();

    for rule in rules {
        let label = &rule.label;

        // L9-3: a captures-only rule (FLT surface / toy) is NOT nullary — its
        // fields are token-text `String`s; construct it with a deterministic
        // regex-valid sample per capture (decision F.2).
        if let Some(construction) =
            crate::gen::term_gen::capture_only_construction(rule, cat_name, label, sampling)
        {
            cases.push(quote! { terms.push(#construction); });
            continue;
        }

        // Check if this is a nullary constructor
        let non_terminals: Vec<_> = rule
            .items
            .iter()
            .filter(|item| {
                matches!(
                    item,
                    GrammarItem::NonTerminal { .. }
                        | GrammarItem::Binder { .. }
                        | GrammarItem::Collection { .. }
                )
            })
            .collect();

        let layout = rule
            .term_context
            .as_ref()
            .map(|ctx| field_layout(ctx, rule.syntax_pattern.as_deref()));
        let ident_only_cats = if let Some(layout) = &layout {
            required_field_categories(layout).unwrap_or_default()
        } else {
            rule.items
                .iter()
                .filter_map(|item| match item {
                    GrammarItem::NonTerminal { ident, .. } => Some(ident.clone()),
                    _ => None,
                })
                .collect()
        };
        let has_required_scope = layout.as_ref().is_some_and(|layout| {
            layout.slots.iter().any(|slot| {
                !slot.optional
                    && matches!(
                        slot.source,
                        FieldSlotSource::Param(
                            TermParam::Abstraction { .. } | TermParam::MultiAbstraction { .. }
                        )
                    )
            })
        });
        if !ident_only_cats.is_empty()
            && ident_only_cats.iter().all(is_ident_position)
            && !has_required_scope
            && (layout.is_some() || rule.bindings.is_empty())
            && !rule
                .items
                .iter()
                .any(|item| matches!(item, GrammarItem::Collection { .. }))
        {
            let samples = match ident_samples(language) {
                Ok(samples) => samples,
                Err(message) => {
                    cases.push(quote! { compile_error!(#message); });
                    continue;
                },
            };
            let vars: Vec<Ident> = (0..ident_only_cats.len())
                .map(|i| quote::format_ident!("__ident{}", i))
                .collect();
            let args: Vec<TokenStream> = vars.iter().map(|v| quote! { #v.to_string() }).collect();
            let constructor =
                constructor_expression(layout.as_ref(), cat_name, label, sampling, &args);
            let mut inner = quote! { terms.push(#constructor); };
            for var in vars.iter().rev() {
                inner = quote! { for #var in [#(#samples),*] { #inner } };
            }
            cases.push(inner);
            continue;
        }

        if non_terminals.is_empty() {
            // Nullary constructor
            cases.push(quote! {
                terms.push(#cat_name::#label);
            });
        } else if non_terminals.len() == 1 {
            // Check if it's a Var constructor
            if let GrammarItem::NonTerminal { kind, .. } = non_terminals[0] {
                if *kind == NonTerminalKind::Var {
                    // Check if this is NumLit with a native type
                    let label_str = label.to_string();
                    let is_numlit = label_str == "NumLit";
                    let has_native = language
                        .types
                        .iter()
                        .any(|t| t.name == *cat_name && t.native_type.is_some());

                    if has_native && is_numlit {
                        // For NumLit with native types, generate native
                        // values whose set is spec-derived from the
                        // language's effective Integer pattern. The
                        // helper returns the canonical sample set
                        // (zero-or-smallest, 1, 2, 3, plus one
                        // negative for SignedInt patterns).
                        let samples = crate::gen::spec_admitted_integer_samples(
                            language,
                            crate::gen::SamplePurpose::GroundEnum,
                        );
                        let sample_lits: Vec<_> = samples
                            .iter()
                            .map(|s| {
                                let lit: i32 = s.parse().unwrap_or(0);
                                quote! { #lit }
                            })
                            .collect();
                        cases.push(quote! {
                            for val in [#(#sample_lits),*] {
                                terms.push(#cat_name::#label(val));
                            }
                        });
                    } else {
                        // VarRef or other Var rules - generate from var pool
                        cases.push(quote! {
                            for var_name in &self.vars {
                                terms.push(#cat_name::#label(
                                    mettail_runtime::OrdVar(
                                        mettail_runtime::Var::Free(
                                            mettail_runtime::get_or_create_var(var_name)
                                        )
                                    )
                                ));
                            }
                        });
                    }
                }
            }
            // Skip Collection constructors - they can't be exhaustively generated
        }
    }

    quote! {
        #(#cases)*
    }
}

/// Generate depth d cases (recursive constructors)
fn generate_depth_d_cases(
    cat_name: &Ident,
    rules: &[&GrammarRule],
    language: &LanguageDef,
    sampling: &CaptureSamplingContext<'_>,
) -> TokenStream {
    let mut cases = Vec::new();

    for rule in rules {
        // Check if this rule has collections
        let has_collection = rule
            .items
            .iter()
            .any(|item| matches!(item, GrammarItem::Collection { .. }));

        if has_collection {
            // Handle collection constructors
            cases.push(generate_collection_constructor_case(cat_name, rule, language));
            continue;
        }

        if crate::gen::term_gen::complete_term_layout(rule, language) {
            if crate::gen::term_gen::capture_only_construction(
                rule,
                cat_name,
                &rule.label,
                sampling,
            )
            .is_some()
            {
                continue;
            }
            let layout = field_layout(
                rule.term_context.as_deref().unwrap_or(&[]),
                rule.syntax_pattern.as_deref(),
            );
            let has_scope = layout.slots.iter().any(|slot| {
                !slot.optional
                    && matches!(
                        slot.source,
                        FieldSlotSource::Param(
                            TermParam::Abstraction { .. } | TermParam::MultiAbstraction { .. }
                        )
                    )
            });
            if has_scope {
                cases.push(generate_layout_binder_case(cat_name, rule, language, sampling));
                continue;
            }
            if required_field_categories(&layout).is_ok_and(|categories| {
                !categories.is_empty() && categories.iter().all(is_ident_position)
            }) {
                continue;
            }
            if !crate::gen::generatability::is_depth_zero_shape(rule) {
                cases.push(generate_simple_constructor_case(cat_name, rule, language, sampling));
                continue;
            }
        }

        // Skip nullary and var constructors (handled at depth 0)
        let non_terminals: Vec<_> = rule
            .items
            .iter()
            .filter_map(|item| match item {
                GrammarItem::NonTerminal { ident: nt, .. } => Some(nt.clone()),
                GrammarItem::Binder { category } => Some(category.clone()),
                _ => None,
            })
            .collect();

        if non_terminals.is_empty() {
            continue; // Nullary
        }

        if non_terminals.len() == 1 {
            // Skip Var constructor at depth > 0
            if let Some(kind) = rule.items.iter().find_map(|item| {
                if let GrammarItem::NonTerminal { kind, .. } = item {
                    Some(*kind)
                } else {
                    None
                }
            }) {
                if kind == NonTerminalKind::Var {
                    continue; // Var constructor
                }
            }
        }

        // Generate recursive case
        if rule.bindings.is_empty() {
            // Simple constructor without binders
            cases.push(generate_simple_constructor_case(cat_name, rule, language, sampling));
        } else {
            // Constructor with binders
            cases.push(generate_binder_constructor_case(cat_name, rule, language));
        }
    }

    quote! {
        #(#cases)*
    }
}

/// Generate case for simple constructor (no binders).
///
/// Opt-Group: when the rule has Optional inner positions, those are emitted
/// as `Option<Box<T>>` fields. Exhaustive enumeration always emits `None` for
/// optional positions (Some-enumeration is a future enhancement; defaulting
/// to None is a defensible default since exhaustive testing primarily targets
/// non-optional constructor shapes).
fn generate_simple_constructor_case(
    cat_name: &Ident,
    rule: &GrammarRule,
    language: &LanguageDef,
    sampling: &CaptureSamplingContext<'_>,
) -> TokenStream {
    let label = &rule.label;

    // Task #14 amendment A4: a TOP-LEVEL (mandatory) `?g:Guard` slot on a
    // bindings-free rule is unsynthesizable by term generation (no
    // predicate enumeration exists); without this skip, `arg_cats` (which
    // never contains the guard) under-fills the constructor → E0061.
    // Mirrors random.rs's caller-level skip and this file's binder-case
    // skip in `generate_binder_constructor_case`. OPTIONAL guards do NOT
    // skip — they generate as `None` via the count split below.
    let has_top_level_guard_slot = rule
        .term_context
        .as_ref()
        .map(|ctx| {
            ctx.iter()
                .any(|p| matches!(p, mettail_ast::grammar::TermParam::GuardBody { .. }))
        })
        .unwrap_or(false);
    if has_top_level_guard_slot {
        return quote! {};
    }

    // L9-3: a captures-only rule (FLT surface / toy) contributes ONE
    // representative term with a deterministic regex-valid sample per capture.
    // A capture's text ranges over an infinite regex-valid set, so full
    // exhaustive enumeration is undefined; the randomized generator supplies
    // variation, and this one representative keeps the term present in the
    // exhaustive corpus (decision F.2).
    if let Some(construction) =
        crate::gen::term_gen::capture_only_construction(rule, cat_name, label, sampling)
    {
        return quote! { terms.push(#construction); };
    }

    let layout = rule
        .term_context
        .as_ref()
        .map(|ctx| field_layout(ctx, rule.syntax_pattern.as_deref()));
    let arg_cats = if let Some(layout) = &layout {
        match required_field_categories(layout) {
            Ok(cats) => cats,
            Err(error) => return error.to_compile_error(),
        }
    } else {
        rule.items
            .iter()
            .filter_map(|item| match item {
                GrammarItem::NonTerminal { ident: nt, .. } => Some(nt.clone()),
                _ => None,
            })
            .collect()
    };
    let construct = |values: &[TokenStream]| {
        constructor_expression(layout.as_ref(), cat_name, label, sampling, values)
    };
    if arg_cats.is_empty() {
        return quote! {};
    }
    if let Some(case) = generate_ident_bearing_case(&arg_cats, language, &construct) {
        return case;
    }
    if layout
        .as_ref()
        .is_some_and(|layout| layout.slots.iter().any(|slot| slot.optional))
    {
        let loop_vars: Vec<Ident> = (0..arg_cats.len())
            .map(|i| quote::format_ident!("d{}", i + 1))
            .collect();
        let arg_vars: Vec<Ident> = (0..arg_cats.len())
            .map(|i| quote::format_ident!("arg{}", i + 1))
            .collect();
        let field_lookups: Vec<TokenStream> = arg_cats
            .iter()
            .zip(&loop_vars)
            .map(|(cat, dvar)| {
                let field = category_to_field_name(cat);
                quote! { self.#field.get(&#dvar) }
            })
            .collect();
        let values: Vec<_> = arg_vars
            .iter()
            .map(|value| quote! { std::sync::Arc::new(#value.clone()) })
            .collect();
        let constructor = construct(&values);
        let nested = arg_vars.iter().rev().zip(field_lookups.iter().rev()).fold(
            quote! { terms.push(#constructor); },
            |inner, (arg, lookup)| {
                quote! {
                    if let Some(args) = #lookup { for #arg in args { #inner } }
                }
            },
        );
        return loop_vars.iter().rev().fold(nested, |inner, dvar| {
            quote! {
                for #dvar in 0..depth { #inner }
            }
        });
    }
    match arg_cats.len() {
        1 => generate_unary_case(&arg_cats[0], language, &construct),
        2 => generate_binary_case(&arg_cats[0], &arg_cats[1], language, &construct),
        _ => generate_nary_case(&arg_cats, language, &construct),
    }
}

/// Generate unary constructor case
fn generate_unary_case(
    arg_cat: &Ident,
    language: &LanguageDef,
    construct: &dyn Fn(&[TokenStream]) -> TokenStream,
) -> TokenStream {
    let field_name = category_to_field_name(arg_cat);
    let is_var = NonTerminalKind::classify(&arg_cat.to_string()) == NonTerminalKind::Var;

    if is_lang_type(arg_cat, language) {
        let constructor = if is_var {
            construct(&[quote! { arg1.clone() }])
        } else {
            construct(&[quote! { std::sync::Arc::new(arg1.clone()) }])
        };

        quote! {
            for d1 in 0..depth {
                if let Some(args1) = self.#field_name.get(&d1) {
                    for arg1 in args1 {
                        terms.push(#constructor);
                    }
                }
            }
        }
    } else {
        quote! {}
    }
}

/// Generate binary constructor case
fn generate_binary_case(
    arg1_cat: &Ident,
    arg2_cat: &Ident,
    language: &LanguageDef,
    construct: &dyn Fn(&[TokenStream]) -> TokenStream,
) -> TokenStream {
    let field1 = category_to_field_name(arg1_cat);
    let field2 = category_to_field_name(arg2_cat);

    if !is_lang_type(arg1_cat, language) || !is_lang_type(arg2_cat, language) {
        return quote! {};
    }

    let constructor = construct(&[
        quote! { std::sync::Arc::new(arg1.clone()) },
        quote! { std::sync::Arc::new(arg2.clone()) },
    ]);
    quote! {
        for d1 in 0..depth {
            for d2 in 0..depth {
                if d1.max(d2) + 1 == depth {
                    if let Some(args1) = self.#field1.get(&d1) {
                        if let Some(args2) = self.#field2.get(&d2) {
                            for arg1 in args1 {
                                for arg2 in args2 {
                                    terms.push(#constructor);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// (A4) The depth-`d` enumeration case for a constructor with AT LEAST ONE `Ident` position
/// AND at least one category position.
///
/// `None` when the rule has no `Ident` position (the callers then fall through to their
/// pre-existing arity-specific cases UNTOUCHED — the property that keeps every language
/// without an `m:Ident` param byte-identical), when EVERY position is an `Ident` (that is a
/// depth-0 constructor, enumerated by [`generate_depth_0_cases`], and emitting it here too
/// would duplicate it at every depth), or when some non-`Ident` position is not a declared
/// category (the pre-existing refusal).
///
/// ★ WHY: `generate_unary_case` / `_binary_case` / `_nary_case` each answered an `Ident`
/// argument with `quote! {}` because `is_lang_type` is false for `Ident` — dropping the WHOLE
/// constructor from exhaustive enumeration with no diagnostic. An identifier's admitted text
/// ranges over an infinite regex-valid set, so "exhaustive" over it is undefined; the fixed
/// [`ident_samples`] pool is the same decision (F.2) `capture_only_construction` already makes
/// for a `v@Tok` capture — enumerate the category positions exhaustively, and the identifier
/// over a small spec-derived set.
///
/// Category positions are enumerated at `d = depth - 1`, the same simplification
/// [`generate_nary_case`] uses; an `Ident` position is depth-0 (a leaf) and contributes none.
fn generate_ident_bearing_case(
    arg_cats: &[Ident],
    language: &LanguageDef,
    construct: &dyn Fn(&[TokenStream]) -> TokenStream,
) -> Option<TokenStream> {
    if !arg_cats.iter().any(is_ident_position) {
        return None;
    }
    if arg_cats.iter().all(is_ident_position) {
        return None;
    }
    if arg_cats
        .iter()
        .any(|cat| !is_ident_position(cat) && !is_lang_type(cat, language))
    {
        return None;
    }

    let samples = match ident_samples(language) {
        Ok(samples) => samples,
        Err(message) => return Some(quote! { compile_error!(#message); }),
    };
    let arg_vars: Vec<Ident> = (0..arg_cats.len())
        .map(|i| quote::format_ident!("arg{}", i))
        .collect();
    let constructor_args: Vec<TokenStream> = arg_cats
        .iter()
        .zip(arg_vars.iter())
        .map(|(cat, var)| {
            if is_ident_position(cat) {
                // The AST field for an `Ident` position is a BARE `String` — never `Arc`.
                quote! { #var.to_string() }
            } else {
                quote! { std::sync::Arc::new(#var.clone()) }
            }
        })
        .collect();

    let constructor = construct(&constructor_args);
    let mut inner = quote! { terms.push(#constructor); };
    for (i, cat) in arg_cats.iter().enumerate().rev() {
        let var = &arg_vars[i];
        if is_ident_position(cat) {
            inner = quote! {
                for #var in [#(#samples),*] {
                    #inner
                }
            };
        } else {
            let field = category_to_field_name(cat);
            let pool = quote::format_ident!("__pool{}", i);
            inner = quote! {
                if let Some(#pool) = self.#field.get(&d) {
                    for #var in #pool {
                        #inner
                    }
                }
            };
        }
    }

    Some(quote! {
        if depth > 0 {
            let d = depth - 1;
            #inner
        }
    })
}

/// Generate n-ary constructor case (n > 2)
fn generate_nary_case(
    arg_cats: &[Ident],
    language: &LanguageDef,
    construct: &dyn Fn(&[TokenStream]) -> TokenStream,
) -> TokenStream {
    let n = arg_cats.len();

    // Bail if any arg is not a language type
    for cat in arg_cats {
        if !is_lang_type(cat, language) {
            return quote! {};
        }
    }

    // Build constructor arguments
    let constructor_args: Vec<TokenStream> = (0..n)
        .map(|i| {
            let argi = syn::Ident::new(&format!("arg{}", i), proc_macro2::Span::call_site());
            quote! { std::sync::Arc::new(#argi.clone()) }
        })
        .collect();

    // Build nested code from inside out: innermost is the push
    let constructor = construct(&constructor_args);
    let mut inner = quote! { terms.push(#constructor); };

    // Wrap with for loops (innermost arg last, building outward)
    for i in (0..n).rev() {
        let args_i = syn::Ident::new(&format!("args{}", i), proc_macro2::Span::call_site());
        let arg_i = syn::Ident::new(&format!("arg{}", i), proc_macro2::Span::call_site());
        inner = quote! {
            for #arg_i in #args_i {
                #inner
            }
        };
    }

    // Wrap with if-let guards (innermost arg last, building outward)
    for i in (0..n).rev() {
        let field = category_to_field_name(&arg_cats[i]);
        let args_i = syn::Ident::new(&format!("args{}", i), proc_macro2::Span::call_site());
        inner = quote! {
            if let Some(#args_i) = self.#field.get(&d) {
                #inner
            }
        };
    }

    // Simplified: all args at depth-1
    quote! {
        if depth > 0 {
            let d = depth - 1;
            #inner
        }
    }
}

/// Generate case for constructor with binders
fn scope_pool_expression(body_cat: &Ident, multiple: bool, language: &LanguageDef) -> TokenStream {
    let body_field = category_to_field_name(body_cat);
    let var_prefix = crate::gen::spec_admitted_var_name(language);
    let extra_name = if multiple {
        quote! {
            let binder2_name = format!("y{}", current_binding_depth);
            extended_vars.push(binder2_name.clone());
        }
    } else {
        quote! {}
    };
    let construct = if multiple {
        quote! {
            for body in &bodies_with_binder {
                let binder = mettail_runtime::Binder(mettail_runtime::get_or_create_var(&binder_name));
                scopes.push(mettail_runtime::Scope::new(vec![binder], std::sync::Arc::new(body.clone())));
            }
            for body in bodies_with_binder {
                let binder = mettail_runtime::Binder(mettail_runtime::get_or_create_var(&binder_name));
                let binder2 = mettail_runtime::Binder(mettail_runtime::get_or_create_var(&binder2_name));
                scopes.push(mettail_runtime::Scope::new(vec![binder, binder2], std::sync::Arc::new(body)));
            }
        }
    } else {
        quote! {
            for body in bodies_with_binder {
                let binder = mettail_runtime::Binder(mettail_runtime::get_or_create_var(&binder_name));
                scopes.push(mettail_runtime::Scope::new(binder, std::sync::Arc::new(body)));
            }
        }
    };
    quote! {{
        let current_binding_depth = self.vars.len() - self.initial_var_count;
        let binder_name = format!("{}{}", #var_prefix, current_binding_depth);
        let mut extended_vars = self.vars.clone();
        extended_vars.push(binder_name.clone());
        #extra_name
        let temp_ctx = GenerationContext::new_with_extended_vars(
            extended_vars, self.initial_var_count, depth - 1, self.max_collection_width,
        ).generate_all();
        let mut bodies_with_binder = Vec::new();
        for d in 0..depth {
            if let Some(values) = temp_ctx.#body_field.get(&d) {
                bodies_with_binder.extend(values.clone());
            }
        }
        let mut scopes = Vec::new();
        #construct
        scopes
    }}
}

fn generate_layout_binder_case(
    cat_name: &Ident,
    rule: &GrammarRule,
    language: &LanguageDef,
    sampling: &CaptureSamplingContext<'_>,
) -> TokenStream {
    let layout =
        field_layout(rule.term_context.as_deref().unwrap_or(&[]), rule.syntax_pattern.as_deref());
    let mut setup = Vec::new();
    let mut values = Vec::new();
    let mut pools = Vec::new();
    let mut ordinary = 0usize;
    for (index, slot) in layout.slots.iter().enumerate() {
        if slot.optional {
            continue;
        }
        let FieldSlotSource::Param(param) = slot.source else {
            continue;
        };
        let value = quote::format_ident!("arg{}", index);
        match param {
            TermParam::Abstraction { ty, .. } | TermParam::MultiAbstraction { ty, .. } => {
                let body_cat = match ty.physical_category() {
                    Ok((_, cat)) => cat,
                    Err(error) => return error.to_compile_error(),
                };
                let scope_values = quote::format_ident!("scopes{}", index);
                let expression = scope_pool_expression(
                    body_cat,
                    matches!(param, TermParam::MultiAbstraction { .. }),
                    language,
                );
                setup.push(quote! { let #scope_values = #expression; });
                pools.push((value.clone(), quote! { Some(&#scope_values) }));
                values.push(quote! { #value.clone() });
            },
            TermParam::Simple { ty, .. } => {
                ordinary += 1;
                let cat = match ty.physical_category() {
                    Ok((_, cat)) => cat,
                    Err(error) => return error.to_compile_error(),
                };
                if is_ident_position(cat) {
                    let samples = match ident_samples(language) {
                        Ok(values) => values,
                        Err(message) => return quote! { compile_error!(#message) },
                    };
                    let pool = quote::format_ident!("ident_values{}", index);
                    setup.push(quote! { let #pool = [#(#samples),*]; });
                    pools.push((value.clone(), quote! { Some(&#pool) }));
                    values.push(quote! { #value.to_string() });
                } else if NonTerminalKind::classify(&cat.to_string()) == NonTerminalKind::Var {
                    pools.push((value.clone(), quote! { Some(&self.vars) }));
                    values.push(quote! { mettail_runtime::OrdVar(mettail_runtime::Var::Free(mettail_runtime::get_or_create_var(#value))) });
                } else {
                    let field = category_to_field_name(cat);
                    pools.push((value.clone(), quote! { self.#field.get(&d) }));
                    values.push(quote! { std::sync::Arc::new(#value.clone()) });
                }
            },
            _ => {
                return crate::gen::shape_refusal(
                    &rule.label,
                    "has no sampler for a required field",
                )
            },
        }
    }
    let constructor =
        constructor_expression(Some(&layout), cat_name, &rule.label, sampling, &values);
    let mut inner = quote! { terms.push(#constructor); };
    for (value, pool) in pools.iter().rev() {
        inner = quote! { if let Some(values) = #pool { for #value in values { #inner } } };
    }
    let loops = if ordinary == 1 {
        quote! { for d in 0..depth { #inner } }
    } else {
        quote! { let d = depth - 1; #inner }
    };
    quote! { #(#setup)* #loops }
}

fn generate_binder_constructor_case(
    cat_name: &Ident,
    rule: &GrammarRule,
    language: &LanguageDef,
) -> TokenStream {
    let label = &rule.label;

    // Phase 3A (predicated types): exhaustive term generation for
    // guarded constructors requires exhaustive predicate generation,
    // which is out of scope for the current term_gen pipeline.
    // Constructors with `?guard:Guard` slots are skipped from
    // exhaustive generation; tests that need to construct guarded
    // terms should build them by hand.
    // ★★ #150 — THE MIRROR IS KILLED HERE. This predicate was written out a second time in
    // `random.rs`, and a predicate written out twice is a predicate that can be widened once.
    // Both files now call `generatability::term_guard_slot_gap`, and so does the ledger census.
    if crate::gen::generatability::term_guard_slot_gap(rule).is_some() {
        return quote! {};
    }

    // For binder constructors, we need to:
    // 1. Get non-binder, non-body arguments
    // 2. Generate the body at various depths
    // 3. Create a Scope with a fixed binder name "x"

    let (binder_idx, body_indices) = &rule.bindings[0];
    let body_idx = body_indices[0];

    // Collect all argument categories (excluding binder)
    let mut arg_positions: Vec<(usize, Ident)> = Vec::new();
    for (i, item) in rule.items.iter().enumerate() {
        if i == *binder_idx {
            continue; // Skip binder
        }

        match item {
            GrammarItem::NonTerminal { ident: cat, .. } => {
                arg_positions.push((i, cat.clone()));
            },
            GrammarItem::Collection { .. } => {
                // Collections will be handled in Phase 5
                // For now, skip term generation for collection constructors
            },
            GrammarItem::Terminal(_) => {}, // Skip
            GrammarItem::Binder { .. } => {
                // Binder slots are handled in the `binder_idx` branch above;
                // any binder seen here beyond that is an over-multi-binder
                // constructor — skip for exhaustive generation.
            },
        }
    }

    // Find the body category
    // ★ #141 G5 — see `crate::gen::shape_refusal`.
    let GrammarItem::NonTerminal { ident: body_cat, .. } = &rule.items[body_idx] else {
        return crate::gen::shape_refusal(
            &rule.label,
            "declares a binding whose body index does not point at a non-terminal item",
        );
    };

    // Find non-body arguments
    let other_args: Vec<(usize, Ident)> = arg_positions
        .iter()
        .filter(|(i, _)| *i != body_idx)
        .cloned()
        .collect();

    let is_multi_binder = rule.term_context.as_ref().is_some_and(|ctx| {
        ctx.iter()
            .any(|p| matches!(p, TermParam::MultiAbstraction { .. }))
    });

    if other_args.is_empty() {
        // Simple case: only body (e.g., Lambda x. body)
        generate_simple_binder_case(cat_name, label, body_cat, language, is_multi_binder)
    } else if other_args.len() == 1 {
        // One non-body arg (e.g., PInput channel x. body)
        generate_binder_with_one_arg(cat_name, label, &other_args[0].1, body_cat, language)
    } else {
        // Multiple non-body args - use simplified approach
        generate_binder_with_multiple_args(cat_name, label, &other_args, body_cat, language)
    }
}

fn generate_simple_binder_case(
    cat_name: &Ident,
    label: &Ident,
    body_cat: &Ident,
    language: &LanguageDef,
    is_multi_binder: bool,
) -> TokenStream {
    if !is_lang_type(body_cat, language) {
        return quote! {};
    }
    let scopes = scope_pool_expression(body_cat, is_multi_binder, language);
    quote! {
        for scope in #scopes { terms.push(#cat_name::#label(scope)); }
    }
}

fn generate_binder_with_one_arg(
    cat_name: &Ident,
    label: &Ident,
    arg_cat: &Ident,
    body_cat: &Ident,
    language: &LanguageDef,
) -> TokenStream {
    if !is_lang_type(arg_cat, language) || !is_lang_type(body_cat, language) {
        return quote! {};
    }

    let arg_field = category_to_field_name(arg_cat);
    let body_field = category_to_field_name(body_cat);
    // Spec-derived binder name prefix; replaces hard-coded "x".
    let var_prefix = crate::gen::spec_admitted_var_name(language);

    quote! {
        // Generate bodies WITH unique binder variable
        let current_binding_depth = self.vars.len() - self.initial_var_count;
        let binder_name = format!("{}{}", #var_prefix, current_binding_depth);
        let mut extended_vars = self.vars.clone();
        extended_vars.push(binder_name.clone());

        let mut temp_ctx = GenerationContext::new_with_extended_vars(
            extended_vars,
            self.initial_var_count,
            depth - 1,
            self.max_collection_width
        );
        temp_ctx = temp_ctx.generate_all();

        // Collect all bodies from temp context
        let mut bodies_with_binder = Vec::new();
        for d in 0..depth {
            if let Some(terms) = temp_ctx.#body_field.get(&d) {
                bodies_with_binder.extend(terms.clone());
            }
        }

        // Generate with all depth combinations
        for d1 in 0..depth {
            if let Some(args1) = self.#arg_field.get(&d1) {
                for arg1 in args1 {
                    for body in &bodies_with_binder {
                        let binder_var = mettail_runtime::get_or_create_var(&binder_name);
                        let binder = mettail_runtime::Binder(binder_var);
                        // Scope::new will close free binder_var in body to bound variable
                        let scope = mettail_runtime::Scope::new(binder, std::sync::Arc::new(body.clone()));

                        // Check depth constraint
                        // This is approximate since we don't track individual body depths
                        terms.push(#cat_name::#label(
                            std::sync::Arc::new(arg1.clone()),
                            scope
                        ));
                    }
                }
            }
        }
    }
}

fn generate_binder_with_multiple_args(
    cat_name: &Ident,
    label: &Ident,
    other_args: &[(usize, Ident)],
    body_cat: &Ident,
    language: &LanguageDef,
) -> TokenStream {
    // Simplified: use depth-1 for all args
    if !is_lang_type(body_cat, language) {
        return quote! {};
    }
    // Spec-derived binder name prefix; replaces hard-coded "x".
    let var_prefix = crate::gen::spec_admitted_var_name(language);

    // Bail if any arg is not a language type
    for (_, cat) in other_args {
        if !is_lang_type(cat, language) {
            return quote! {};
        }
    }

    let body_field = category_to_field_name(body_cat);
    let n = other_args.len();

    // Build constructor arguments
    let constructor_args: Vec<TokenStream> = (0..n)
        .map(|i| {
            let arg_i = syn::Ident::new(&format!("arg{}", i), proc_macro2::Span::call_site());
            quote! { std::sync::Arc::new(#arg_i.clone()) }
        })
        .collect();

    // Build nested code from inside out: innermost is the body loop + push
    let mut inner = quote! {
        for body in &bodies_with_binder {
            let binder_var = mettail_runtime::get_or_create_var(&binder_name);
            let binder = mettail_runtime::Binder(binder_var);
            let scope = mettail_runtime::Scope::new(binder, std::sync::Arc::new(body.clone()));
            terms.push(#cat_name::#label(
                #(#constructor_args,)*
                scope
            ));
        }
    };

    // Wrap with for loops (innermost arg last, building outward)
    for i in (0..n).rev() {
        let args_i = syn::Ident::new(&format!("args{}", i), proc_macro2::Span::call_site());
        let arg_i = syn::Ident::new(&format!("arg{}", i), proc_macro2::Span::call_site());
        inner = quote! {
            for #arg_i in #args_i {
                #inner
            }
        };
    }

    // Wrap with if-let guards (innermost arg last, building outward)
    for i in (0..n).rev() {
        let field = category_to_field_name(&other_args[i].1);
        let args_i = syn::Ident::new(&format!("args{}", i), proc_macro2::Span::call_site());
        inner = quote! {
            if let Some(#args_i) = self.#field.get(&d) {
                #inner
            }
        };
    }

    quote! {
        if depth > 0 {
            let d = depth - 1;

            // Generate bodies WITH unique binder variable
            let current_binding_depth = self.vars.len() - self.initial_var_count;
            let binder_name = format!("{}{}", #var_prefix, current_binding_depth);
            let mut extended_vars = self.vars.clone();
            extended_vars.push(binder_name.clone());

            let mut temp_ctx = GenerationContext::new_with_extended_vars(
                extended_vars,
                self.initial_var_count,
                d,
                self.max_collection_width
            );
            temp_ctx = temp_ctx.generate_all();

            let mut bodies_with_binder = Vec::new();
            for depth_i in 0..=d {
                if let Some(terms) = temp_ctx.#body_field.get(&depth_i) {
                    bodies_with_binder.extend(terms.clone());
                }
            }

            #inner
        }
    }
}

/// Generate case for constructor with collections
/// Example: PPar(HashBag<Proc>) generates bags of various sizes
fn generate_collection_constructor_case(
    cat_name: &Ident,
    rule: &GrammarRule,
    language: &LanguageDef,
) -> TokenStream {
    let label = &rule.label;

    // Phase 4 #1 (2026-05-11): exhaustive term-gen for multi-
    // collection-slot rules is out of scope; the existing logic
    // only handles a single Collection item. Generating
    // `Cat::Label(bag1, bag2, ...)` with N args requires a separate
    // codegen pathway. Skip rules with more than one Collection
    // item; multi-slot grammars can still be exercised by hand-
    // written property tests using the WPDS parser entry points.
    let collection_count = rule
        .items
        .iter()
        .filter(|item| matches!(item, GrammarItem::Collection { .. }))
        .count();
    if collection_count > 1 {
        return quote! {};
    }

    // Find the collection field
    let (collection_idx, element_cat, coll_type) = rule
        .items
        .iter()
        .enumerate()
        .find_map(|(i, item)| match item {
            GrammarItem::Collection { element_type, coll_type, .. } => {
                Some((i, element_type.clone(), coll_type.clone()))
            },
            _ => None,
        })
        .expect("Collection constructor must have a collection field");

    // Check if there are other (non-collection) fields
    let other_fields: Vec<(usize, Ident)> = rule
        .items
        .iter()
        .enumerate()
        .filter_map(|(i, item)| {
            if i == collection_idx {
                return None;
            }
            match item {
                GrammarItem::NonTerminal { ident: cat, .. } => Some((i, cat.clone())),
                _ => None,
            }
        })
        .collect();

    if other_fields.is_empty() {
        // Pure collection constructor (e.g., PPar(HashBag<Proc>))
        generate_pure_collection_case(cat_name, label, &element_cat, &coll_type, language)
    } else {
        // Mixed constructor (e.g., PAmb(Name, Proc) where Proc is a collection)
        // For now, skip these as they're more complex
        quote! {}
    }
}

/// Generate a pure collection constructor (only one field, which is a collection)
///
/// (#101 sibling) The CONTAINER decides the payload's shape. This emitter used to build a
/// `HashBag` unconditionally, which is correct for the `HashBag` constructors the corpus
/// contains (`PPar`) and does not compile for an ORDERED one
/// (`Boxed . xs:Vec(Term) |- … : Term`), whose AST field is a `Vec<Term>`. The corpus has zero
/// ordered whole-constructor collections, so branching here is byte-identical for every
/// existing language and repairs a shape that could not previously be declared at all.
///
/// `empty` / `push` are the only two things that differ between the containers, so they are
/// the only two things parameterized — the size-0..3 enumeration below stays single-sourced
/// rather than being duplicated per container.
fn generate_pure_collection_case(
    cat_name: &Ident,
    label: &Ident,
    element_cat: &Ident,
    coll_type: &mettail_ast::types::CollectionType,
    language: &LanguageDef,
) -> TokenStream {
    if !is_lang_type(element_cat, language) {
        return quote! {};
    }

    let field_name = category_to_field_name(element_cat);
    let (empty, push): (TokenStream, TokenStream) = match coll_type {
        mettail_ast::types::CollectionType::Vec => {
            (quote! { ::std::vec::Vec::new() }, quote! { push })
        },
        // Changed for sole-collection lane (carrier): a `HashSet(T)` field is
        // `mettail_runtime::HashSetLit<T>` in the AST (`gen/types/enums.rs`), so a set is
        // built as a set, not as a bag. The code was:
        // mettail_ast::types::CollectionType::HashBag
        // | mettail_ast::types::CollectionType::HashSet
        // | mettail_ast::types::CollectionType::HashMap
        // | mettail_ast::types::CollectionType::PathMap => {
        //     (quote! { mettail_runtime::HashBag::new() }, quote! { insert })
        // },
        mettail_ast::types::CollectionType::HashSet => {
            (quote! { mettail_runtime::HashSetLit::new() }, quote! { insert })
        },
        mettail_ast::types::CollectionType::HashBag
        | mettail_ast::types::CollectionType::HashMap
        | mettail_ast::types::CollectionType::PathMap => {
            (quote! { mettail_runtime::HashBag::new() }, quote! { insert })
        },
    };

    quote! {
        // Generate collections of size 0 to max_collection_width
        for size in 0..=self.max_collection_width {
            if size == 0 {
                // Empty collection
                let bag = #empty;
                terms.push(#cat_name::#label(bag));
            } else if size == 1 {
                // Single element bags
                for d in 0..depth {
                    if let Some(elems) = self.#field_name.get(&d) {
                        for elem in elems {
                            let mut bag = #empty;
                            bag.#push(elem.clone());
                            terms.push(#cat_name::#label(bag));
                        }
                    }
                }
            } else if size == 2 {
                // Two-element bags (most common case, optimized)
                for d1 in 0..depth {
                    for d2 in 0..depth {
                        if let Some(elems1) = self.#field_name.get(&d1) {
                            if let Some(elems2) = self.#field_name.get(&d2) {
                                for elem1 in elems1 {
                                    for elem2 in elems2 {
                                        let mut bag = #empty;
                                        bag.#push(elem1.clone());
                                        bag.#push(elem2.clone());
                                        terms.push(#cat_name::#label(bag));
                                    }
                                }
                            }
                        }
                    }
                }
            } else if size == 3 {
                // Three-element bags
                for d1 in 0..depth {
                    for d2 in 0..depth {
                        for d3 in 0..depth {
                            if let Some(elems1) = self.#field_name.get(&d1) {
                                if let Some(elems2) = self.#field_name.get(&d2) {
                                    if let Some(elems3) = self.#field_name.get(&d3) {
                                        for elem1 in elems1 {
                                            for elem2 in elems2 {
                                                for elem3 in elems3 {
                                                    let mut bag = #empty;
                                                    bag.#push(elem1.clone());
                                                    bag.#push(elem2.clone());
                                                    bag.#push(elem3.clone());
                                                    terms.push(#cat_name::#label(bag));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            } else {
                // For size > 3, we skip to avoid explosion
                // Users should use random generation for larger collections
            }
        }
    }
}

/// Generate public API methods for each category
fn generate_public_apis(language: &LanguageDef) -> TokenStream {
    let impls: Vec<TokenStream> = language.types.iter().filter(|lang_type| !lang_type.is_data()).map(|lang_type| {
        let cat_name = &lang_type.name;
        let field_name = category_to_field_name(cat_name);

        quote! {
            impl #cat_name {
                /// Generate all terms up to max_depth
                ///
                /// # Arguments
                /// * `vars` - Pool of variable names for free variables
                /// * `max_depth` - Maximum operator nesting level
                /// * `max_collection_width` - Maximum number of elements in any collection
                ///
                /// # Returns
                /// Sorted, deduplicated vector of terms
                ///
                /// # Warning
                /// Number of terms grows exponentially with depth and collection width!
                /// Recommend max_depth <= 3 and max_collection_width <= 2 for exhaustive generation.
                pub fn generate_terms(vars: &[String], max_depth: usize, max_collection_width: usize) -> Vec<#cat_name> {
                    let ctx = GenerationContext::new(vars.to_vec(), max_depth, max_collection_width);
                    let ctx = ctx.generate_all();

                    let mut all_terms = Vec::new();
                    for depth in 0..=max_depth {
                        if let Some(terms) = ctx.#field_name.get(&depth) {
                            all_terms.extend(terms.clone());
                        }
                    }

                    all_terms.sort();
                    all_terms.dedup();
                    all_terms
                }
            }
        }
    }).collect();

    quote! {
        #(#impls)*
    }
}

/// Helper: convert category name to field name (e.g., Proc -> proc_by_depth)
fn category_to_field_name(cat: &Ident) -> Ident {
    let name = format!("{}_by_depth", cat.to_string().to_lowercase());
    syn::Ident::new(&name, proc_macro2::Span::call_site())
}

/// Helper: convert category name to generation method name (e.g., Proc -> generate_proc)
fn category_to_generate_method(cat: &Ident) -> Ident {
    let name = format!("generate_{}", cat.to_string().to_lowercase());
    syn::Ident::new(&name, proc_macro2::Span::call_site())
}
