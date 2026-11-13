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
use crate::gen::native::{NativeType, NativeTypeFromSynType};
use crate::gen::term_gen::{
    constructor_expression, count_optional_positions, is_ident_position, is_lang_type,
    random_ident_expr, required_field_categories, CaptureSamplingContext,
};
use mettail_ast::{
    grammar::{GrammarItem, GrammarRule, NonTerminalKind, TermParam},
    language::LanguageDef,
};
use proc_macro2::TokenStream;
use quote::quote;
use syn::Ident;

/// Generate random term generation code for all exported categories
pub fn generate_random_generation(language: &LanguageDef) -> TokenStream {
    let sampling = CaptureSamplingContext::new(language);
    let category_impls: Vec<TokenStream> = language
        .types
        .iter()
        .filter(|lang_type| !lang_type.is_data())
        .map(|lang_type| generate_random_for_category(&lang_type.name, language, &sampling))
        .collect();

    quote! {
        #(#category_impls)*
    }
}

/// Generate random generation methods for a specific category
fn generate_random_for_category(
    cat_name: &Ident,
    language: &LanguageDef,
    sampling: &CaptureSamplingContext<'_>,
) -> TokenStream {
    let rules: Vec<&GrammarRule> = language
        .terms
        .iter()
        .filter(|r| {
            r.category == *cat_name
                && crate::gen::generatability::term_rule_gap(r, language).is_none()
        })
        .collect();

    let depth_0_impl = generate_random_depth_0(cat_name, &rules, language, sampling);
    let depth_d_impl = generate_random_depth_d(cat_name, &rules, language, sampling);

    quote! {
        impl #cat_name {
            /// Generate a random term at exactly the given depth
            ///
            /// # Arguments
            /// * `vars` - Pool of variable names for free variables
            /// * `depth` - Target depth (operator nesting level)
            /// * `max_collection_width` - Maximum number of elements in any collection
            ///
            /// # Example
            // ignore-justification: this doc comment is EMITTED into generated code (it is inside `quote!`), so rustdoc never collects it for this crate; in the generated crate `Proc` names whichever category the grammar declared, which no fixed `use` path can reach.
            /// ```ignore
            /// let term = Proc::generate_random_at_depth(&["a".into(), "b".into()], 25, 3);
            /// ```
            pub fn generate_random_at_depth(vars: &[String], depth: usize, max_collection_width: usize) -> Self {
                use rand::Rng;
                let mut rng = rand::thread_rng();
                Self::generate_random_at_depth_internal(vars, depth, max_collection_width, &mut rng, 0)
            }

            /// Generate a random term at exactly the given depth with a seed
            ///
            /// This is deterministic - same seed produces same term.
            ///
            /// # Arguments
            /// * `vars` - Pool of variable names for free variables
            /// * `depth` - Target depth (operator nesting level)
            /// * `max_collection_width` - Maximum number of elements in any collection
            /// * `seed` - Random seed for reproducibility
            pub fn generate_random_at_depth_with_seed(
                vars: &[String],
                depth: usize,
                max_collection_width: usize,
                seed: u64
            ) -> Self {
                use rand::{SeedableRng, Rng};
                let mut rng = rand::rngs::StdRng::seed_from_u64(seed);
                Self::generate_random_at_depth_internal(vars, depth, max_collection_width, &mut rng, 0)
            }

            fn generate_random_at_depth_internal<R: rand::Rng>(
                vars: &[String],
                depth: usize,
                max_collection_width: usize,
                rng: &mut R,
                binding_depth: usize,
            ) -> Self {
                let _ = vars;
                let _ = max_collection_width;
                let _ = &mut *rng;
                let _ = binding_depth;
                if depth == 0 {
                    #depth_0_impl
                } else {
                    #depth_d_impl
                }
            }
        }
    }
}

/// Generate random depth 0 case (nullary constructors and variables)
fn generate_random_depth_0(
    cat_name: &Ident,
    rules: &[&GrammarRule],
    language: &LanguageDef,
    sampling: &CaptureSamplingContext<'_>,
) -> TokenStream {
    let mut cases = Vec::new();

    for rule in rules {
        let label = &rule.label;

        // Skip collection constructors
        let has_collections = rule
            .items
            .iter()
            .any(|item| matches!(item, GrammarItem::Collection { .. }));

        if has_collections {
            continue;
        }

        // L9-3: a captures-only rule (the FLT surface / the L9-3 toy) is not a
        // nullary/var/literal shape — construct it with a deterministic
        // regex-valid sample per `v@Tok` capture (decision F.2).
        if let Some(construction) =
            crate::gen::term_gen::capture_only_construction(rule, cat_name, label, sampling)
        {
            cases.push(construction);
            continue;
        }

        if let Some(ctx) = &rule.term_context {
            let layout = field_layout(ctx, rule.syntax_pattern.as_deref());
            let has_required_scope = layout.slots.iter().any(|slot| {
                !slot.optional
                    && matches!(
                        slot.source,
                        FieldSlotSource::Param(
                            TermParam::Abstraction { .. } | TermParam::MultiAbstraction { .. }
                        )
                    )
            });
            if let Ok(categories) = required_field_categories(&layout) {
                if !categories.is_empty()
                    && categories.iter().all(is_ident_position)
                    && !has_required_scope
                {
                    let values: Vec<_> = categories
                        .iter()
                        .map(|_| random_ident_expr(language))
                        .collect();
                    cases.push(constructor_expression(
                        Some(&layout),
                        cat_name,
                        label,
                        sampling,
                        &values,
                    ));
                    continue;
                }
            }
        }

        // Skip binder constructors at depth 0
        // Binders should only be generated at depth > 0 with correct binding_depth
        if !rule.bindings.is_empty() {
            continue;
        }

        let non_terminals: Vec<_> = rule
            .items
            .iter()
            .filter(|item| {
                matches!(item, GrammarItem::NonTerminal { .. } | GrammarItem::Binder { .. })
            })
            .collect();

        if non_terminals.is_empty() {
            // Nullary constructor
            cases.push(quote! { #cat_name::#label });
        } else if non_terminals.len() == 1 {
            // Check if it's a Var or literal constructor (Integer, Boolean, StringLiteral, FloatLiteral)
            if let GrammarItem::NonTerminal { ident: _nt, kind } = non_terminals[0] {
                if *kind == NonTerminalKind::Var {
                    // VarRef or other Var rules — generate variables
                    // using a spec-derived ident name (replaces
                    // hard-coded "_" fallback). When `vars` is non-
                    // empty we use one from the binder context;
                    // otherwise we use `spec_admitted_var_name(language)`
                    // which derives from the language's effective
                    // Ident pattern.
                    let fallback_name = crate::gen::spec_admitted_var_name(language);
                    cases.push(quote! {
                        if !vars.is_empty() {
                            let idx = rng.gen_range(0..vars.len());
                            #cat_name::#label(
                                mettail_runtime::OrdVar(
                                    mettail_runtime::Var::Free(
                                        mettail_runtime::get_or_create_var(&vars[idx])
                                    )
                                )
                            )
                        } else {
                            #cat_name::#label(
                                mettail_runtime::OrdVar(
                                    mettail_runtime::Var::Free(
                                        mettail_runtime::get_or_create_var(#fallback_name)
                                    )
                                )
                            )
                        }
                    });
                } else if kind.is_literal() {
                    // Literal rules — generate native values whose RANGE
                    // is projected onto the spec's effective lexer
                    // pattern. Reads `effective_pattern_for(language,
                    // "Integer"|"Float"|"StringLit")` and consults
                    // `classify_token` to decide whether the pattern
                    // admits negatives. Replaces hard-coded
                    // `-100..100` / `0..20` ranges with spec-derived
                    // bounds.
                    use crate::gen::test_gen::automaton_walk::classify::{
                        classify_token, effective_pattern_for, language_equivalent, CanonicalKind,
                    };
                    let literal_case = match kind {
                        NonTerminalKind::Integer => {
                            let pattern = effective_pattern_for(language, "Integer");
                            let signed =
                                matches!(classify_token(&pattern), CanonicalKind::SignedInt)
                                    || (matches!(
                                        classify_token(&pattern),
                                        CanonicalKind::Unclassified
                                    ) && language_equivalent(&pattern, "-?[0-9]+"));
                            if signed {
                                quote! {
                                    let val = rng.gen_range(-100i32..100i32);
                                    #cat_name::#label(val)
                                }
                            } else {
                                quote! {
                                    let val = rng.gen_range(0i32..100i32);
                                    #cat_name::#label(val)
                                }
                            }
                        },
                        NonTerminalKind::Boolean => quote! {
                            let val: bool = rng.gen();
                            #cat_name::#label(val)
                        },
                        NonTerminalKind::FloatLiteral => {
                            let is_f32 = language
                                .types
                                .iter()
                                .find(|t| t.name == *cat_name)
                                .and_then(|t| t.native_type.as_ref())
                                .map(|n| {
                                    NativeType::from_syn_type(n).is_float()
                                        && NativeType::from_syn_type(n) == NativeType::Float32
                                })
                                .unwrap_or(false);
                            let pattern = effective_pattern_for(language, "Float");
                            let signed =
                                matches!(classify_token(&pattern), CanonicalKind::SignedFloat)
                                    || (matches!(
                                        classify_token(&pattern),
                                        CanonicalKind::Unclassified
                                    ) && language_equivalent(
                                        &pattern,
                                        r"-?[0-9]+\.[0-9]+([eE][+-]?[0-9]+)?",
                                    ));
                            let (wrapper_ty, val_ty) = if is_f32 {
                                if signed {
                                    (
                                        quote! { mettail_runtime::CanonicalFloat32 },
                                        quote! { rng.gen_range(-100.0f32..100.0f32) },
                                    )
                                } else {
                                    (
                                        quote! { mettail_runtime::CanonicalFloat32 },
                                        quote! { rng.gen_range(0.0f32..100.0f32) },
                                    )
                                }
                            } else if signed {
                                (
                                    quote! { mettail_runtime::CanonicalFloat64 },
                                    quote! { rng.gen_range(-100.0f64..100.0f64) },
                                )
                            } else {
                                (
                                    quote! { mettail_runtime::CanonicalFloat64 },
                                    quote! { rng.gen_range(0.0f64..100.0f64) },
                                )
                            };
                            quote! {
                                let val = #val_ty;
                                #cat_name::#label(#wrapper_ty::from(val))
                            }
                        },
                        NonTerminalKind::StringLiteral => {
                            // The default StringLit pattern admits any
                            // sequence of non-quote/non-backslash bytes
                            // (or escape sequences). For sampling we
                            // emit a small lowercase-ASCII string —
                            // valid under the default pattern. If the
                            // spec overrides StringLit to a more
                            // restrictive pattern the parser will
                            // surface a roundtrip failure loudly per
                            // the user directive.
                            let _ = effective_pattern_for(language, "StringLit");
                            quote! {
                                let len = rng.gen_range(0..20usize);
                                let val = (0..len).map(|_| {
                                    let idx = rng.gen_range(0..26u8);
                                    (b'a' + idx) as char
                                }).collect::<String>();
                                #cat_name::#label(val)
                            }
                        },
                        _ => continue,
                    };
                    cases.push(literal_case);
                } else if *kind == NonTerminalKind::Ident {
                    // (A4) A rule whose ONLY non-terminal is an `m:Ident` param (e.g.
                    // `Tagged . m:Ident |- "tag" m : Num`) is a DEPTH-0 constructor: the text
                    // is a leaf, so there is nothing to recurse into. It reached neither
                    // generator before — `kind.is_literal()` is false for `Ident` so this
                    // block skipped it, and `generate_random_depth_d`'s
                    // single-builtin-non-terminal guard skips it at every depth > 0 — so the
                    // constructor was generated at NO depth at all, silently.
                    let (_, optional_total_count) =
                        count_optional_positions(rule.term_context.as_deref().unwrap_or(&[]));
                    if optional_total_count == 0 {
                        let text = random_ident_expr(language);
                        cases.push(quote! { #cat_name::#label(#text) });
                    } else {
                        let none_args: Vec<TokenStream> =
                            (0..optional_total_count).map(|_| quote! { None }).collect();
                        cases.push(quote! { #cat_name::#label(#(#none_args),*) });
                    }
                }
            }
        }
    }

    if cases.is_empty() {
        // No depth 0 constructors - should not happen, but handle gracefully
        quote! {
            panic!("No depth 0 constructors for {}", stringify!(#cat_name))
        }
    } else if cases.len() == 1 {
        // Only one case, return directly
        let case = &cases[0];
        quote! { #case }
    } else {
        // Multiple cases - generate match arms
        let match_arms: Vec<TokenStream> = cases
            .iter()
            .enumerate()
            .map(|(i, case)| {
                quote! {
                    #i => { #case }
                }
            })
            .collect();

        let num_cases = cases.len();

        quote! {
            {
                let choice = rng.gen_range(0..#num_cases);
                match choice {
                    #(#match_arms,)*
                    _ => unreachable!()
                }
            }
        }
    }
}

/// Generate random depth d case (recursive constructors)
fn generate_random_depth_d(
    cat_name: &Ident,
    rules: &[&GrammarRule],
    language: &LanguageDef,
    sampling: &CaptureSamplingContext<'_>,
) -> TokenStream {
    let mut constructor_cases = Vec::new();

    for rule in rules {
        if crate::gen::term_gen::complete_term_layout(rule, language)
            && !rule
                .items
                .iter()
                .any(|item| matches!(item, GrammarItem::Collection { .. }))
        {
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
                constructor_cases
                    .push(generate_random_layout_binder(cat_name, rule, language, sampling));
                continue;
            }
            if required_field_categories(&layout).is_ok_and(|categories| {
                !categories.is_empty() && categories.iter().all(is_ident_position)
            }) {
                continue;
            }
            if !crate::gen::generatability::is_depth_zero_shape(rule) {
                constructor_cases
                    .push(generate_random_simple_constructor(cat_name, rule, language, sampling));
                continue;
            }
        }

        // Check if this is a multi-binder rule (skip random generation for now)
        let is_multi_binder = rule.term_context.as_ref().is_some_and(|ctx| {
            ctx.iter()
                .any(|p| matches!(p, TermParam::MultiAbstraction { .. }))
        });

        if is_multi_binder {
            // Handle multi-binder constructors (e.g., ^[x,y].body).
            // ★ #150 — the shared classifier decides; the ledger census calls the SAME
            // function. `MultiBinderWithCollection` names what used to be an unlabelled
            // fall-through.
            if crate::gen::generatability::term_multi_binder_gap(rule).is_none() {
                constructor_cases
                    .push(generate_random_multi_binder_constructor(cat_name, rule, language));
            }
            continue;
        }

        // Check if this has collections
        let has_collections = rule
            .items
            .iter()
            .any(|item| matches!(item, GrammarItem::Collection { .. }));

        // B9 / Class 2 (2026-05-08): skip the collection-constructor random
        // generator for multi-Param rules whose collection slot is part of
        // a binder-rule body. The collection-constructor codegen assumes a
        // single-arg HashBag-typed tuple variant (Class-5 collection-literal
        // pattern); both assumptions break for Class-2 binder rules. Future
        // work: add a Class-2 random-term generator that fills both the
        // tag param(s) and the collection.
        let is_class2_binder = rule.term_context.as_ref().is_some_and(|ctx| {
            let simple_count = ctx
                .iter()
                .filter(|p| matches!(p, TermParam::Simple { .. }))
                .count();
            simple_count > 1
        });

        // Phase 4 #3 (2026-05-12): rules with an Optional param (Class-2
        // SimpleCollection inside `*opt(...)`) also have wider arity than
        // the single-arg HashBag-typed tuple variant assumed by
        // generate_random_collection_constructor. Skip them too.
        let has_optional_param = rule
            .term_context
            .as_ref()
            .is_some_and(|ctx| ctx.iter().any(|p| matches!(p, TermParam::Optional { .. })));

        // ★★ #150 — ONE `continue` carried TWO causes. `term_collection_arity_gap` names them
        // separately (`Class2CollectionArity` / `OptionalCollectionArity`) because a row keyed on
        // the SITE could not tell a reader which of the two to fix. The ledger census calls the
        // same function, so the skip set and the measured set are one computation.
        if has_collections {
            let _ = (is_class2_binder, has_optional_param);
            if crate::gen::generatability::term_collection_arity_gap(rule).is_none() {
                constructor_cases
                    .push(generate_random_collection_constructor(cat_name, rule, language));
            }
            continue;
        }

        let non_terminals: Vec<_> = rule
            .items
            .iter()
            .filter_map(|item| match item {
                GrammarItem::NonTerminal { ident: nt, .. } => Some(nt.clone()),
                GrammarItem::Binder { category } => Some(category.clone()),
                _ => None,
            })
            .collect();

        // Skip depth 0 constructors
        if non_terminals.is_empty() {
            continue;
        }

        // Skip Var and literal constructors at depth > 0 (they're depth 0 only)
        if non_terminals.len() == 1 {
            if let Some(kind) = rule.items.iter().find_map(|item| {
                if let GrammarItem::NonTerminal { kind, .. } = item {
                    Some(*kind)
                } else {
                    None
                }
            }) {
                if kind.is_builtin() {
                    continue;
                }
            }
        }

        // Phase 3A (predicated types): random term generation for
        // guarded constructors requires random predicate generation,
        // which is out of scope for the current term_gen pipeline.
        // Constructors with TOP-LEVEL (mandatory) `?guard:Guard` slots
        // are skipped from random generation; tests that need to
        // construct guarded terms should build them by hand. The same
        // skip is applied in `exhaustive.rs`
        // (`generate_simple_constructor_case` /
        // `generate_binder_constructor_case`). Task #14 (Option<Guard>):
        // the top-level-only scan is INTENTIONAL — a guard inside
        // `#opt(...)` is generatable (as `None`, via the Optional count
        // split in `generate_random_simple_constructor`), so
        // `Optional { GuardBody }` must NOT trip this skip.
        if crate::gen::generatability::term_guard_slot_gap(rule).is_some() {
            continue;
        }

        // Generate case for this constructor
        if rule.bindings.is_empty() {
            constructor_cases
                .push(generate_random_simple_constructor(cat_name, rule, language, sampling));
        } else {
            constructor_cases.push(generate_random_binder_constructor(cat_name, rule, language));
        }
    }

    if constructor_cases.is_empty() {
        // No recursive constructors - just return depth 0
        let depth_0 = generate_random_depth_0(cat_name, rules, language, sampling);
        quote! { #depth_0 }
    } else {
        // Generate match arms instead of closures to avoid borrowing issues
        let match_arms: Vec<TokenStream> = constructor_cases
            .iter()
            .enumerate()
            .map(|(i, case)| {
                quote! {
                    #i => { #case }
                }
            })
            .collect();

        let num_cases = constructor_cases.len();

        quote! {
            {
                let choice = rng.gen_range(0..#num_cases);
                match choice {
                    #(#match_arms,)*
                    _ => unreachable!()
                }
            }
        }
    }
}

/// Generate random simple constructor (no binders).
///
/// Opt-Group: when the rule's term_context contains `TermParam::Optional`,
/// the corresponding variant fields are `Option<Box<T>>`. Random generation
/// always emits `None` for those positions (Some-generation is a future
/// enhancement; defaulting to None is a defensible no-coverage-loss choice
/// since shipped random testers don't exercise optional groups).
fn generate_random_simple_constructor(
    cat_name: &Ident,
    rule: &GrammarRule,
    language: &LanguageDef,
    sampling: &CaptureSamplingContext<'_>,
) -> TokenStream {
    let label = &rule.label;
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
    if layout
        .as_ref()
        .is_some_and(|layout| layout.slots.iter().any(|slot| slot.optional))
    {
        let values = random_args_with_ident(&arg_cats, language).unwrap_or_else(|| {
            arg_cats
                .iter()
                .map(|cat| {
                    quote! { std::sync::Arc::new(#cat::generate_random_at_depth_internal(
                        vars, depth - 1, max_collection_width, rng, binding_depth,
                    )) }
                })
                .collect()
        });
        return construct(&values);
    }
    match arg_cats.len() {
        0 => construct(&[]),
        1 => generate_random_unary(&arg_cats[0], language, &construct),
        2 => generate_random_binary(&arg_cats[0], &arg_cats[1], language, &construct),
        _ => generate_random_nary(&arg_cats, language, &construct),
    }
}

/// (A4) A random `OrdVar` for a `Var` argument position — the expression the binary generator
/// already inlines, factored out so the mixed Ident/Var/category emitter below can reuse it
/// verbatim rather than growing a second, drift-capable copy.
fn random_var_expr(language: &LanguageDef) -> TokenStream {
    let fallback = crate::gen::spec_admitted_var_name(language);
    quote! {
        if !vars.is_empty() {
            let idx = rng.gen_range(0..vars.len());
            mettail_runtime::OrdVar(
                mettail_runtime::Var::Free(mettail_runtime::get_or_create_var(&vars[idx]))
            )
        } else {
            mettail_runtime::OrdVar(
                mettail_runtime::Var::Free(mettail_runtime::get_or_create_var(#fallback))
            )
        }
    }
}

/// (A4) Positional argument expressions for a constructor with AT LEAST ONE `Ident` position.
///
/// `None` when no argument is an `Ident` position — the callers then fall through to their
/// pre-existing code paths UNTOUCHED, which is what keeps every language without an `m:Ident`
/// param byte-identical. `None` also when some non-`Ident` argument is neither a `Var` nor a
/// declared category, preserving the existing refusal for a genuinely ungeneratable position.
///
/// ★ WHY THIS EXISTS AT ALL. `generate_random_unary` / `_binary` / `_nary` each answered an
/// `Ident` argument with `quote! {}` or `panic!("Non-exported category")`, because `Ident` is
/// not a declared category and `is_lang_type` is false for it. The effect was that the WHOLE
/// constructor vanished from random generation with no diagnostic — coverage traded for
/// silence. An `Ident` position is depth-0 (a leaf), so the remaining category arguments take
/// `depth - 1` exactly as they do beside a `Var` leaf.
fn random_args_with_ident(arg_cats: &[Ident], language: &LanguageDef) -> Option<Vec<TokenStream>> {
    if !arg_cats.iter().any(is_ident_position) {
        return None;
    }
    let mut out = Vec::with_capacity(arg_cats.len());
    for cat in arg_cats {
        if is_ident_position(cat) {
            out.push(random_ident_expr(language));
        } else if NonTerminalKind::classify(&cat.to_string()) == NonTerminalKind::Var {
            out.push(random_var_expr(language));
        } else if is_lang_type(cat, language) {
            out.push(quote! {
                std::sync::Arc::new(#cat::generate_random_at_depth_internal(
                    vars, depth - 1, max_collection_width, rng, binding_depth,
                ))
            });
        } else {
            return None;
        }
    }
    Some(out)
}

fn generate_random_unary(
    arg_cat: &Ident,
    language: &LanguageDef,
    construct: &dyn Fn(&[TokenStream]) -> TokenStream,
) -> TokenStream {
    if let Some(args) = random_args_with_ident(std::slice::from_ref(arg_cat), language) {
        return construct(&args);
    }
    if !is_lang_type(arg_cat, language) {
        return quote! {};
    }

    let constructor = construct(&[quote! { std::sync::Arc::new(arg) }]);
    quote! {
        let arg = #arg_cat::generate_random_at_depth_internal(vars, depth - 1, max_collection_width, rng, binding_depth);
        #constructor
    }
}

fn generate_random_binary(
    arg1_cat: &Ident,
    arg2_cat: &Ident,
    language: &LanguageDef,
    construct: &dyn Fn(&[TokenStream]) -> TokenStream,
) -> TokenStream {
    // (A4) An `Ident` position takes the mixed emitter; every other shape falls through to the
    // pre-existing branches below, byte-identically.
    if let Some(args) = random_args_with_ident(&[arg1_cat.clone(), arg2_cat.clone()], language) {
        return construct(&args);
    }
    // Handle Var specially - it's a built-in type, generate directly as OrdVar
    let is_arg1_var = NonTerminalKind::classify(&arg1_cat.to_string()) == NonTerminalKind::Var;
    let is_arg2_var = NonTerminalKind::classify(&arg2_cat.to_string()) == NonTerminalKind::Var;

    // If both args are non-exported and not Var, skip this constructor
    if !is_arg1_var && !is_lang_type(arg1_cat, language) {
        return quote! {};
    }
    if !is_arg2_var && !is_lang_type(arg2_cat, language) {
        return quote! {};
    }

    let plain = construct(&[quote! { arg1 }, quote! { arg2 }]);
    let wrapped =
        construct(&[quote! { std::sync::Arc::new(arg1) }, quote! { std::sync::Arc::new(arg2) }]);
    if is_arg1_var {
        // First arg is Var, second is recursive
        quote! {
            let arg1 = if !vars.is_empty() {
                let idx = rng.gen_range(0..vars.len());
                mettail_runtime::OrdVar(
                    mettail_runtime::Var::Free(
                        mettail_runtime::get_or_create_var(&vars[idx])
                    )
                )
            } else {
                mettail_runtime::OrdVar(
                    mettail_runtime::Var::Free(
                        mettail_runtime::get_or_create_var("_")
                    )
                )
            };
            // Var is depth 0, so second arg can be depth - 1
            let arg2 = std::sync::Arc::new(#arg2_cat::generate_random_at_depth_internal(vars, depth - 1, max_collection_width, rng, binding_depth));
            #plain
        }
    } else if is_arg2_var {
        // Second arg is Var, first is recursive
        quote! {
            let arg1 = std::sync::Arc::new(#arg1_cat::generate_random_at_depth_internal(vars, depth - 1, max_collection_width, rng, binding_depth));
            let arg2 = if !vars.is_empty() {
                let idx = rng.gen_range(0..vars.len());
                mettail_runtime::OrdVar(
                    mettail_runtime::Var::Free(
                        mettail_runtime::get_or_create_var(&vars[idx])
                    )
                )
            } else {
                mettail_runtime::OrdVar(
                    mettail_runtime::Var::Free(
                        mettail_runtime::get_or_create_var("_")
                    )
                )
            };
            #plain
        }
    } else {
        // Both are recursive categories
        quote! {
            let d1 = rng.gen_range(0..depth);
            let d2 = if d1 == depth - 1 {
                rng.gen_range(0..depth)
            } else {
                depth - 1
            };

            let arg1 = #arg1_cat::generate_random_at_depth_internal(vars, d1, max_collection_width, rng, binding_depth);
            let arg2 = #arg2_cat::generate_random_at_depth_internal(vars, d2, max_collection_width, rng, binding_depth);
            #wrapped
        }
    }
}

fn generate_random_nary(
    arg_cats: &[Ident],
    language: &LanguageDef,
    construct: &dyn Fn(&[TokenStream]) -> TokenStream,
) -> TokenStream {
    // (A4) An `Ident` position takes the mixed emitter (see `random_args_with_ident`).
    if let Some(args) = random_args_with_ident(arg_cats, language) {
        return construct(&args);
    }
    // Simplified: all args at depth - 1
    let arg_generations: Vec<TokenStream> = arg_cats.iter().map(|cat| {
        if !is_lang_type(cat, language) {
            return quote! { panic!("Non-exported category") };
        }
        quote! {
            std::sync::Arc::new(#cat::generate_random_at_depth_internal(vars, depth - 1, max_collection_width, rng, binding_depth))
        }
    }).collect();

    construct(&arg_generations)
}

/// Generate random binder constructor
fn random_scope_expression(
    body_cat: &Ident,
    multiple: bool,
    body_depth: TokenStream,
    language: &LanguageDef,
) -> TokenStream {
    let var_prefix = crate::gen::spec_admitted_var_name(language);
    if multiple {
        quote! {{
            let num_binders = rng.gen_range(1usize..=3);
            let mut binder_names = Vec::with_capacity(num_binders);
            let mut extended_vars = vars.to_vec();
            for j in 0..num_binders {
                let binder_name = format!("{}{}_{}", #var_prefix, binding_depth, j);
                extended_vars.push(binder_name.clone());
                binder_names.push(binder_name);
            }
            let body = #body_cat::generate_random_at_depth_internal(
                &extended_vars, #body_depth, max_collection_width, rng, binding_depth + num_binders,
            );
            let binders: Vec<mettail_runtime::Binder<String>> = binder_names.into_iter()
                .map(|name| mettail_runtime::Binder(mettail_runtime::get_or_create_var(&name))).collect();
            mettail_runtime::Scope::new(binders, std::sync::Arc::new(body))
        }}
    } else {
        quote! {{
            let binder_name = format!("{}{}", #var_prefix, binding_depth);
            let mut extended_vars = vars.to_vec();
            extended_vars.push(binder_name.clone());
            let body = #body_cat::generate_random_at_depth_internal(
                &extended_vars, #body_depth, max_collection_width, rng, binding_depth + 1,
            );
            let binder = mettail_runtime::Binder(mettail_runtime::get_or_create_var(&binder_name));
            mettail_runtime::Scope::new(binder, std::sync::Arc::new(body))
        }}
    }
}

fn generate_random_layout_binder(
    cat_name: &Ident,
    rule: &GrammarRule,
    language: &LanguageDef,
    sampling: &CaptureSamplingContext<'_>,
) -> TokenStream {
    let layout =
        field_layout(rule.term_context.as_deref().unwrap_or(&[]), rule.syntax_pattern.as_deref());
    let required: Vec<_> = layout
        .slots
        .iter()
        .enumerate()
        .filter_map(|(index, slot)| {
            if slot.optional {
                return None;
            }
            match slot.source {
                FieldSlotSource::Param(param) => Some((index, param)),
                _ => None,
            }
        })
        .collect();
    let scope_count = required
        .iter()
        .filter(|(_, param)| {
            matches!(param, TermParam::Abstraction { .. } | TermParam::MultiAbstraction { .. })
        })
        .count();
    let ordinary_count = required.len() - scope_count;
    let paired = scope_count == 1 && ordinary_count == 1;
    let mut scopes = Vec::new();
    let mut ordinary = Vec::new();
    let mut values = Vec::new();
    for (index, param) in required {
        let value = quote::format_ident!("sample{}", index);
        match param {
            TermParam::Abstraction { ty, .. } | TermParam::MultiAbstraction { ty, .. } => {
                let cat = match ty.physical_category() {
                    Ok((_, cat)) => cat,
                    Err(error) => return error.to_compile_error(),
                };
                let multiple = matches!(param, TermParam::MultiAbstraction { .. });
                let body_depth = if paired && !multiple {
                    quote! { d2 }
                } else {
                    quote! { depth - 1 }
                };
                let expression = random_scope_expression(cat, multiple, body_depth, language);
                scopes.push(quote! { let #value = #expression; });
            },
            TermParam::Simple { ty, .. } => {
                let cat = match ty.physical_category() {
                    Ok((_, cat)) => cat,
                    Err(error) => return error.to_compile_error(),
                };
                let expression = if is_ident_position(cat) {
                    random_ident_expr(language)
                } else if NonTerminalKind::classify(&cat.to_string()) == NonTerminalKind::Var {
                    random_var_expr(language)
                } else {
                    let arg_depth = if paired {
                        quote! { d1 }
                    } else {
                        quote! { depth - 1 }
                    };
                    quote! { std::sync::Arc::new(#cat::generate_random_at_depth_internal(
                        vars, #arg_depth, max_collection_width, rng, binding_depth,
                    )) }
                };
                ordinary.push(quote! { let #value = #expression; });
            },
            _ => {
                return crate::gen::shape_refusal(
                    &rule.label,
                    "has no sampler for a required field",
                )
            },
        }
        values.push(quote! { #value });
    }
    let constructor =
        constructor_expression(Some(&layout), cat_name, &rule.label, sampling, &values);
    if paired {
        quote! {
            let d1 = rng.gen_range(0..depth);
            let d2 = if d1 == depth - 1 { rng.gen_range(0..depth) } else { depth - 1 };
            #(#ordinary)* #(#scopes)* #constructor
        }
    } else {
        quote! { #(#scopes)* #(#ordinary)* #constructor }
    }
}

fn generate_random_binder_constructor(
    cat_name: &Ident,
    rule: &GrammarRule,
    language: &LanguageDef,
) -> TokenStream {
    let label = &rule.label;

    let (binder_idx, body_indices) = &rule.bindings[0];
    let body_idx = body_indices[0];

    // Find body category
    // ★ #141 G5 — see `crate::gen::shape_refusal`.
    let GrammarItem::NonTerminal { ident: body_cat, .. } = &rule.items[body_idx] else {
        return crate::gen::shape_refusal(
            label,
            "declares a binding whose body index does not point at a non-terminal item",
        );
    };

    // Find non-body, non-binder arguments
    let other_args: Vec<(usize, Ident)> = rule
        .items
        .iter()
        .enumerate()
        .filter_map(|(i, item)| {
            if i == *binder_idx || i == body_idx {
                None
            } else {
                match item {
                    GrammarItem::NonTerminal { ident: cat, .. } => Some((i, cat.clone())),
                    _ => None,
                }
            }
        })
        .collect();

    if other_args.is_empty() {
        // Simple binder: just body
        generate_random_simple_binder(cat_name, label, body_cat, language)
    } else if other_args.len() == 1 {
        // One non-body arg (e.g., PInput channel x. body)
        generate_random_binder_with_one_arg(cat_name, label, &other_args[0].1, body_cat, language)
    } else {
        // Multiple args - simplified
        generate_random_binder_with_multiple_args(cat_name, label, &other_args, body_cat, language)
    }
}

/// Generate random multi-binder constructor (e.g., ^[x,y].body)
///
/// Generates 1-3 random binder names, creates `Vec<Binder>`, and wraps with
/// `Scope::new(binders, std::sync::Arc::new(body))`.
fn generate_random_multi_binder_constructor(
    cat_name: &Ident,
    rule: &GrammarRule,
    language: &LanguageDef,
) -> TokenStream {
    let label = &rule.label;

    let (binder_idx, body_indices) = &rule.bindings[0];
    let body_idx = body_indices[0];

    // Find body category
    // ★ #141 G5 — see `crate::gen::shape_refusal`.
    let GrammarItem::NonTerminal { ident: body_cat, .. } = &rule.items[body_idx] else {
        return crate::gen::shape_refusal(
            label,
            "declares a binding whose body index does not point at a non-terminal item",
        );
    };

    if !is_lang_type(body_cat, language) {
        return quote! {};
    }

    // Find non-body, non-binder arguments
    let other_args: Vec<(usize, Ident)> = rule
        .items
        .iter()
        .enumerate()
        .filter_map(|(i, item)| {
            if i == *binder_idx || i == body_idx {
                None
            } else {
                match item {
                    GrammarItem::NonTerminal { ident: cat, .. } => Some((i, cat.clone())),
                    _ => None,
                }
            }
        })
        .collect();

    // Generate multi-binder scope construction
    // Binder name prefix derived from the spec's effective Ident
    // pattern (defaults to "a" for the standard Ident pattern).
    let var_prefix = crate::gen::spec_admitted_var_name(language);
    let scope_construction = quote! {
        // Generate 1-3 binder names
        let num_binders = rng.gen_range(1usize..=3);
        let mut binder_names = Vec::with_capacity(num_binders);
        let mut extended_vars = vars.to_vec();
        for j in 0..num_binders {
            let binder_name = format!("{}{}_{}", #var_prefix, binding_depth, j);
            extended_vars.push(binder_name.clone());
            binder_names.push(binder_name);
        }

        let body = #body_cat::generate_random_at_depth_internal(
            &extended_vars,
            depth - 1,
            max_collection_width,
            rng,
            binding_depth + num_binders,
        );

        let binders: Vec<mettail_runtime::Binder<String>> = binder_names
            .into_iter()
            .map(|s| mettail_runtime::Binder(mettail_runtime::get_or_create_var(&s)))
            .collect();
        let scope = mettail_runtime::Scope::new(binders, std::sync::Arc::new(body));
    };

    if other_args.is_empty() {
        // Simple multi-binder: just body
        quote! {
            #scope_construction
            #cat_name::#label(scope)
        }
    } else if other_args.len() == 1 {
        let arg_cat = &other_args[0].1;
        if !is_lang_type(arg_cat, language) {
            return quote! {};
        }
        quote! {
            let d1 = rng.gen_range(0..depth);
            let d2 = if d1 == depth - 1 {
                rng.gen_range(0..depth)
            } else {
                depth - 1
            };
            let arg1 = #arg_cat::generate_random_at_depth_internal(vars, d1, max_collection_width, rng, binding_depth);
            #scope_construction
            #cat_name::#label(std::sync::Arc::new(arg1), scope)
        }
    } else {
        // Multiple args: simplified
        let other_cats: Vec<Ident> = other_args.iter().map(|(_, cat)| cat.clone()).collect();
        // (A4) An `Ident` position among the non-body args takes the mixed emitter.
        let arg_generations: Vec<TokenStream> = random_args_with_ident(&other_cats, language)
            .unwrap_or_else(|| other_args.iter().map(|(_, cat)| {
                if !is_lang_type(cat, language) {
                    return quote! { panic!("Non-exported category") };
                }
                quote! {
                    std::sync::Arc::new(#cat::generate_random_at_depth_internal(vars, depth - 1, max_collection_width, rng, binding_depth))
                }
            }).collect());

        quote! {
            #scope_construction
            #cat_name::#label(#(#arg_generations,)* scope)
        }
    }
}

fn generate_random_simple_binder(
    cat_name: &Ident,
    label: &Ident,
    body_cat: &Ident,
    language: &LanguageDef,
) -> TokenStream {
    if !is_lang_type(body_cat, language) {
        return quote! {};
    }
    let scope = random_scope_expression(body_cat, false, quote! { depth - 1 }, language);
    quote! { let scope = #scope; #cat_name::#label(scope) }
}

fn generate_random_binder_with_one_arg(
    cat_name: &Ident,
    label: &Ident,
    arg_cat: &Ident,
    body_cat: &Ident,
    language: &LanguageDef,
) -> TokenStream {
    if !is_lang_type(arg_cat, language) || !is_lang_type(body_cat, language) {
        return quote! {};
    }
    let var_prefix = crate::gen::spec_admitted_var_name(language);

    quote! {
        let d1 = rng.gen_range(0..depth);
        let d2 = if d1 == depth - 1 {
            rng.gen_range(0..depth)
        } else {
            depth - 1
        };

        let arg1 = #arg_cat::generate_random_at_depth_internal(vars, d1, max_collection_width, rng, binding_depth);

        let binder_name = format!("{}{}", #var_prefix, binding_depth);
        let mut extended_vars = vars.to_vec();
        extended_vars.push(binder_name.clone());
        let body = #body_cat::generate_random_at_depth_internal(
            &extended_vars,
            d2,
            max_collection_width,
            rng,
            binding_depth + 1
        );

        let binder_var = mettail_runtime::get_or_create_var(&binder_name);
        let binder = mettail_runtime::Binder(binder_var);
        let scope = mettail_runtime::Scope::new(binder, std::sync::Arc::new(body));

        #cat_name::#label(std::sync::Arc::new(arg1), scope)
    }
}

fn generate_random_binder_with_multiple_args(
    cat_name: &Ident,
    label: &Ident,
    other_args: &[(usize, Ident)],
    body_cat: &Ident,
    language: &LanguageDef,
) -> TokenStream {
    if !is_lang_type(body_cat, language) {
        return quote! {};
    }

    let other_cats: Vec<Ident> = other_args.iter().map(|(_, cat)| cat.clone()).collect();
    // (A4) An `Ident` position among the non-body args takes the mixed emitter.
    let arg_generations: Vec<TokenStream> = random_args_with_ident(&other_cats, language)
        .unwrap_or_else(|| other_args.iter().map(|(_, cat)| {
            if !is_lang_type(cat, language) {
                return quote! { panic!("Non-exported category") };
            }
            quote! {
                std::sync::Arc::new(#cat::generate_random_at_depth_internal(vars, depth - 1, max_collection_width, rng, binding_depth))
            }
        }).collect());

    let var_prefix = crate::gen::spec_admitted_var_name(language);
    quote! {
        let binder_name = format!("{}{}", #var_prefix, binding_depth);
        let mut extended_vars = vars.to_vec();
        extended_vars.push(binder_name.clone());
        let body = #body_cat::generate_random_at_depth_internal(
            &extended_vars,
            depth - 1,
            max_collection_width,
            rng,
            binding_depth + 1
        );

        let binder_var = mettail_runtime::get_or_create_var(&binder_name);
        let binder = mettail_runtime::Binder(binder_var);
        let scope = mettail_runtime::Scope::new(binder, std::sync::Arc::new(body));

        #cat_name::#label(#(#arg_generations,)* scope)
    }
}

/// Generate random collection constructor
fn generate_random_collection_constructor(
    cat_name: &Ident,
    rule: &GrammarRule,
    language: &LanguageDef,
) -> TokenStream {
    use mettail_ast::language::CollectionCategory;

    let label = &rule.label;

    // Find the collection field and its type
    let (element_cat, coll_type) = rule
        .items
        .iter()
        .find_map(|item| match item {
            GrammarItem::Collection { element_type, coll_type, .. } => {
                Some((element_type.clone(), coll_type.clone()))
            },
            _ => None,
        })
        .expect("Collection constructor must have a collection field");

    if !is_lang_type(&element_cat, language) {
        return quote! { panic!("Non-type collection element category") };
    }

    // (#101 sibling) ORDERED-ness is a property of the CONSTRUCTOR's container, not only of
    // the category. The category test below answers `List` for a collection-LITERAL category
    // (`![Vec<Proc>] as List`); it answers `false` for an ordinary category that happens to
    // declare a `Vec` collection constructor (`Boxed . xs:Vec(Term) |- … : Term`), and such a
    // constructor then received `HashBag`-shaped generation for a `Vec<Term>` field — which
    // does not compile. The corpus has zero instances (every whole-constructor collection in
    // the tree is a `HashBag`), so reading the container here is byte-identical for every
    // existing language and repairs a shape that could not previously be declared at all.
    let is_vec_constructor = matches!(coll_type, mettail_ast::types::CollectionType::Vec);
    let is_list = is_vec_constructor
        || language
            .get_type(cat_name)
            .and_then(|t| t.collection_kind.as_ref())
            .map(|ck| matches!(ck, CollectionCategory::List(_)))
            .unwrap_or(false);
    let is_map = language
        .get_type(cat_name)
        .and_then(|t| t.collection_kind.as_ref())
        .map(|ck| matches!(ck, CollectionCategory::Map(_)))
        .unwrap_or(false);

    if is_list {
        quote! {
            {
                let size = rng.gen_range(0..=max_collection_width);
                let mut vec = Vec::new();
                for _ in 0..size {
                    let elem_depth = if depth > 0 { rng.gen_range(0..depth) } else { 0 };
                    let elem = #element_cat::generate_random_at_depth_internal(
                        vars,
                        elem_depth,
                        max_collection_width,
                        rng,
                        binding_depth
                    );
                    vec.push(elem);
                }
                #cat_name::#label(vec)
            }
        }
    } else if is_map {
        quote! {
            {
                let size = rng.gen_range(0..=max_collection_width);
                let mut m = mettail_runtime::HashMapLit::new();
                for _ in 0..size {
                    let dk = if depth > 0 { rng.gen_range(0..depth) } else { 0 };
                    let dv = if depth > 0 { rng.gen_range(0..depth) } else { 0 };
                    let k = #element_cat::generate_random_at_depth_internal(
                        vars,
                        dk,
                        max_collection_width,
                        rng,
                        binding_depth
                    );
                    let v = #element_cat::generate_random_at_depth_internal(
                        vars,
                        dv,
                        max_collection_width,
                        rng,
                        binding_depth
                    );
                    m.insert(k, v);
                }
                #cat_name::#label(m)
            }
        }
    } else {
        // Changed for sole-collection lane (carrier): a `HashSet(T)` field is
        // `mettail_runtime::HashSetLit<T>` in the AST (`gen/types/enums.rs`), so a set is
        // built as a set. The other carriers keep the bag (a `Vec` takes the `is_list`
        // branch above). The emitted line was:
        // let mut bag = mettail_runtime::HashBag::new();
        let empty_carrier = match coll_type {
            mettail_ast::types::CollectionType::HashSet => {
                quote! { mettail_runtime::HashSetLit::new() }
            },
            mettail_ast::types::CollectionType::HashBag
            | mettail_ast::types::CollectionType::HashMap
            | mettail_ast::types::CollectionType::PathMap
            | mettail_ast::types::CollectionType::Vec => {
                quote! { mettail_runtime::HashBag::new() }
            },
        };
        // List and Bag both use the same bag-shaped generation when not is_list
        quote! {
            {
                let size = rng.gen_range(0..=max_collection_width);
                let mut bag = #empty_carrier;
                for _ in 0..size {
                    let elem_depth = if depth > 0 { rng.gen_range(0..depth) } else { 0 };
                    let elem = #element_cat::generate_random_at_depth_internal(
                        vars,
                        elem_depth,
                        max_collection_width,
                        rng,
                        binding_depth
                    );
                    bag.insert(elem);
                }
                #cat_name::#label(bag)
            }
        }
    }
}
