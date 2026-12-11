//! Trampolined (iterative) Drop generation for MeTTaIL AST enums
//!
//! Generates stack-safe `impl Drop` for each category enum to prevent stack
//! overflow on deeply nested terms. Deeply nested `Box<T>` chains cause O(n)
//! recursive `Drop::drop` calls, which overflow the stack for terms with
//! 100K+ nesting depth (common in rewriting systems).
//!
//! ## Architecture: Iterative Work Stack
//!
//! Instead of relying on the compiler-generated recursive drop, each category
//! gets a manual `impl Drop` that:
//!
//! 1. Extracts owned children from `Box<T>` fields via `std::mem::replace`,
//!    substituting cheap dummy leaf values.
//! 2. Pushes extracted children as `DropTask` variants onto a thread-local
//!    work stack.
//! 3. The outermost `drop()` call iteratively processes the stack, extracting
//!    and dropping children level by level.
//!
//! This mirrors the `MatchTask` pattern from `match_pattern.rs` and ensures
//! O(1) stack usage regardless of term depth.
//!
//! ## Re-Entrancy Safety
//!
//! A thread-local `DROP_ACTIVE` flag prevents re-entrant drops from executing
//! the iterative logic. When the outermost drop sets this flag and enters the
//! work loop, any inner `Drop::drop` calls (from dummy-filled values being
//! deallocated) see the flag and return immediately, letting the compiler's
//! default field-by-field deallocation handle the leaf dummies.
//!
//! ## Thread Shutdown Safety
//!
//! `Drop::drop` uses `try_with` (not `with`) to access TLS, returning early
//! when TLS has been destroyed during thread shutdown. A fallback local stack
//! is used if the pool is unavailable, ensuring safe deallocation even during
//! thread teardown.
//!
//! ## Generated Items
//!
//! - `DropTask` enum: one variant per category (e.g., `DropInt(Int)`)
//! - `DROP_TASK_POOL`: thread-local `Cell<Vec<DropTask>>` for zero-allocation
//!   steady-state operation
//! - `dummy_Cat() -> Cat`: returns the cheapest possible leaf value per category
//! - `push_drop_children_Cat(&mut Cat, &mut Vec<DropTask>)`: dispatches to a
//!   non-inlined, per-constructor extractor that pushes children as drop tasks
//! - `impl Drop for Cat`: orchestrates the iterative drop for each category

use crate::gen::generate_var_label;
use crate::gen::native::{NativeType, NativeTypeFromSynType};
use crate::gen::term_ops::collection_walk::{
    for_each_owned_subterm, plan_for, CollectionPlan, OrderSensitivity,
};
use crate::gen::term_ops::subst::{
    collect_category_variants, FieldInfo, OpaqueLeafKind, VariantKind,
};
use mettail_ast::language::LanguageDef;
use mettail_ast::types::CollectionType;
use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use syn::Ident;

// =============================================================================
// Main Entry Point
// =============================================================================

/// Generate the `DropTask` enum, TLS pool, dummy functions, child-extraction
/// functions, and `impl Drop` for all exported categories.
pub fn generate_iterative_drop(language: &LanguageDef) -> TokenStream {
    let drop_task_enum = generate_drop_task_enum(language);
    let dummy_fns = generate_dummy_functions(language);
    let push_children_fns = generate_push_children_functions(language);
    let drop_impls = generate_drop_impls(language);

    quote! {
        #drop_task_enum
        #dummy_fns
        #push_children_fns
        #drop_impls
    }
}

// =============================================================================
// DropTask Enum + TLS Pool
// =============================================================================

/// Generate the `DropTask` enum and thread-local pool.
///
/// `DropTask` has one variant per category: `DropInt(Int)`, `DropProc(Proc)`,
/// etc. The work stack holds values whose children need to be extracted and
/// dropped iteratively.
fn generate_drop_task_enum(language: &LanguageDef) -> TokenStream {
    let variants: Vec<TokenStream> = language
        .types
        .iter()
        .map(|t| {
            let cat = &t.name;
            let variant_name = format_ident!("Drop{}", cat);
            quote! {
                #variant_name(#cat)
            }
        })
        .collect();

    quote! {
        /// Work item for the iterative drop engine.
        ///
        /// Each variant wraps an owned value of one category. The iterative
        /// engine pops tasks, extracts their children (replacing with dummies),
        /// pushes children as new tasks, and lets the (now dummy-filled) value
        /// be dropped cheaply by the compiler.
        #[allow(dead_code)]
        enum DropTask {
            #(#variants),*
        }

        thread_local! {
            /// Pool for reusing `DropTask` work stacks across `drop()` calls.
            ///
            /// The `Cell<Vec<DropTask>>` pattern allows zero-allocation
            /// steady-state operation: the first drop allocates, subsequent
            /// drops reuse the same buffer. Re-entrant drops (from inner
            /// values being dropped during processing) get fresh empty vectors;
            /// the outermost call retains pool capacity.
            static DROP_TASK_POOL: std::cell::Cell<Vec<DropTask>> =
                std::cell::Cell::new(Vec::new());

            /// Flag indicating the current thread is inside the iterative
            /// drop loop. When set, inner `Drop::drop` calls skip the
            /// iterative logic — the value being dropped has already had its
            /// children extracted (replaced with dummies), so the compiler's
            /// default field-by-field drop is safe and O(1).
            static DROP_ACTIVE: std::cell::Cell<bool> = std::cell::Cell::new(false);
        }
    }
}

// =============================================================================
// Dummy Value Functions
// =============================================================================

/// The constructors already chosen by the existing dummy-selection rules.
///
/// Variable-admitting categories occur first in dependency_order and select
/// leaf recipes. Variable-closed categories (Data or `noadmit` Object) follow
/// in their actual fixed-point selection order. An uninhabited closed category
/// has no entry; its renderer refuses it.
/// VariantKind retains field order, multiplicity and native-carrier descriptors
/// so rendering and resource projection need no second field algebra.
pub(super) struct DummyPlan {
    pub(super) selected: std::collections::BTreeMap<String, VariantKind>,
    // The finite-recipe witness consumed by the checked cost projection.
    pub(super) dependency_order: Vec<Ident>,
}

/// Generate a `dummy_Cat() -> Cat` function for each category.
///
/// Returns the cheapest possible leaf value: a Nullary constructor if one
/// exists, otherwise a Literal with default value, otherwise a Var with a
/// dummy FreeVar.
fn generate_dummy_functions(language: &LanguageDef) -> TokenStream {
    let plan = select_dummy_plan(language);
    let fns: Vec<TokenStream> = language
        .types
        .iter()
        .map(|lang_type| {
            let selected = plan.selected.get(&lang_type.name.to_string());
            if !lang_type.admits_variables() {
                generate_closed_dummy_fn(&lang_type.name, selected, language)
            } else {
                generate_dummy_fn(
                    &lang_type.name,
                    selected.expect("variable-admitting categories always select a dummy"),
                    language,
                )
            }
        })
        .collect();

    quote! { #(#fns)* }
}

/// Select once; rendering and resource projection share the actual choices.
pub(super) fn select_dummy_plan(language: &LanguageDef) -> DummyPlan {
    // A variable-closed category (Data or `noadmit` Object) has no synthetic
    // Var sentinel. Select a finite declared constructor by least fixed point over
    // constructor dependencies. Collection and optional fields are productive
    // at width zero; a scalar data field becomes productive only after its
    // target category does. This is a finite graph analysis at macro time, not
    // a recursive runtime search.
    let closed_names: std::collections::BTreeSet<String> = language
        .types
        .iter()
        .filter(|category| !category.admits_variables())
        .map(|category| category.name.to_string())
        .collect();
    let mut selected = std::collections::BTreeMap::<String, VariantKind>::new();
    let mut dependency_order = Vec::new();

    // Admitted categories have the historical finite variable fallback.
    // Seeding their leaf recipes does not change any closed constructor choice.
    for category in language
        .types
        .iter()
        .filter(|category| category.admits_variables())
    {
        selected.insert(category.name.to_string(), select_ordinary_dummy(&category.name, language));
        dependency_order.push(category.name.clone());
    }
    loop {
        let mut changed = false;
        for category in language
            .types
            .iter()
            .filter(|category| !category.admits_variables())
        {
            let name = category.name.to_string();
            if selected.contains_key(&name) {
                continue;
            }
            if let Some(variant) = collect_category_variants(&category.name, language)
                .into_iter()
                .find(|variant| closed_variant_is_productive(variant, &closed_names, &selected))
            {
                selected.insert(name, variant);
                dependency_order.push(category.name.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    DummyPlan { selected, dependency_order }
}

fn select_ordinary_dummy(category: &Ident, language: &LanguageDef) -> VariantKind {
    let variants = collect_category_variants(category, language);
    let selected_index = variants
        .iter()
        .position(|variant| matches!(variant, VariantKind::Nullary { .. }))
        .or_else(|| {
            variants.iter().position(|variant| {
                matches!(
                    variant,
                    VariantKind::Literal { .. } | VariantKind::CollectionLiteral { .. }
                )
            })
        });
    match selected_index {
        Some(index) => variants
            .into_iter()
            .nth(index)
            .expect("selected index belongs to the collected variants"),
        // Preserve the old RecursiveNativeLiteral-only variable fallback too.
        None => VariantKind::Var { label: generate_var_label(category) },
    }
}

#[cfg(test)]
mod dummy_plan_tests {
    use super::*;

    fn dependency_fixture() -> LanguageDef {
        syn::parse_str(
            r#"
                name: DummyDependencies,
                types { Proc data A data B data C data Choice data Dead },
                terms {
                    PZero . |- "0" : Proc;
                    ANeedsB . b:B |- "a" b : A;
                    BNeedsC . c:C |- "b" c : B;
                    CFirst . |- "c0" : C;
                    CSecond . |- "c1" : C;
                    ChoiceWait . a:A |- "wait" a : Choice;
                    ChoiceNow . |- "now" : Choice;
                    DeadCycle . dead:Dead |- "dead" dead : Dead;
                },
                equations {},
                rewrites {},
            "#,
        )
        .expect("dummy dependency fixture parses")
    }

    #[test]
    fn selection_records_multi_pass_order_without_reselecting() {
        let language = dependency_fixture();
        let plan = select_dummy_plan(&language);
        let order: Vec<_> = plan
            .dependency_order
            .iter()
            .map(ToString::to_string)
            .collect();
        assert_eq!(order, ["Proc", "C", "Choice", "B", "A"]);
        assert_eq!(plan.selected["C"].label().to_string(), "CFirst");
        // ChoiceWait becomes productive later; do not replace ChoiceNow.
        assert_eq!(plan.selected["Choice"].label().to_string(), "ChoiceNow");
        assert_eq!(plan.selected["B"].label().to_string(), "BNeedsC");
        assert_eq!(plan.selected["A"].label().to_string(), "ANeedsB");
        assert!(!plan.selected.contains_key("Dead"));
    }

    #[test]
    fn noadmit_semantic_categories_use_finite_declared_replacements() {
        let language: LanguageDef = syn::parse_str(
            r#"
                name: ClosedObjectDummies,
                types { Name noadmit CostSig noadmit CostStack },
                terms {
                    Ground . name:Name |- name : CostSig;
                    Empty . |- "()" : CostStack;
                },
                equations {},
                rewrites {},
            "#,
        )
        .expect("noadmit object fixture parses");
        let plan = select_dummy_plan(&language);
        assert_eq!(plan.selected["CostSig"].label().to_string(), "Ground");
        assert_eq!(plan.selected["CostStack"].label().to_string(), "Empty");
        let order: Vec<_> = plan
            .dependency_order
            .iter()
            .map(ToString::to_string)
            .collect();
        assert_eq!(order, ["Name", "CostSig", "CostStack"]);
        let generated = generate_dummy_functions(&language).to_string();
        assert!(generated.contains("dummy_costsig"));
        assert!(!generated.contains("CostSig :: CVar"));
    }

    #[test]
    fn uninhabited_data_keeps_existing_diagnostic() {
        let language = dependency_fixture();
        let plan = select_dummy_plan(&language);
        let category = format_ident!("Dead");
        let rendered = generate_closed_dummy_fn(&category, plan.selected.get("Dead"), &language);
        assert_eq!(
            rendered.to_string(),
            generate_closed_dummy_fn(&category, None, &language).to_string()
        );
        let rendered = rendered.to_string();
        assert!(
            rendered.contains("variable-closed category `Dead` has no finite declared constructor")
        );
        assert!(rendered.contains("compile_error"));
    }

    #[test]
    fn ordinary_choices_keep_nullary_literal_collection_and_variable_priority() {
        let language = crate::gen::collection_literal_language_for_tests();
        let plan = select_dummy_plan(&language);
        for category in language
            .types
            .iter()
            .filter(|category| category.admits_variables())
        {
            let variants = collect_category_variants(&category.name, &language);
            let expected = variants
                .iter()
                .find(|variant| matches!(variant, VariantKind::Nullary { .. }))
                .or_else(|| {
                    variants.iter().find(|variant| {
                        matches!(
                            variant,
                            VariantKind::Literal { .. } | VariantKind::CollectionLiteral { .. }
                        )
                    })
                })
                .map(|variant| variant.label().to_string())
                .unwrap_or_else(|| generate_var_label(&category.name).to_string());
            assert_eq!(
                plan.selected[&category.name.to_string()]
                    .label()
                    .to_string(),
                expected
            );
        }
    }

    #[test]
    fn ordinary_recursive_native_keeps_variable_fallback() {
        let language: LanguageDef = syn::parse_str(
            r#"
            name: DummyNativeFallback,
            types {
                Proc
                ![std::sync::Arc<mettail_runtime::ReadZipperLit<Proc, Proc>>] as ReadZipper
            },
            terms { PZero . |- "0" : Proc; },
            equations {},
            rewrites {},
        "#,
        )
        .expect("recursive native fixture parses");
        let category = format_ident!("ReadZipper");
        let variants = collect_category_variants(&category, &language);
        assert!(variants
            .iter()
            .any(|variant| matches!(variant, VariantKind::RecursiveNativeLiteral { .. })));
        assert!(matches!(select_ordinary_dummy(&category, &language),
            VariantKind::Var { label } if label == generate_var_label(&category)));
    }

    fn scalar(category: &str) -> FieldInfo {
        FieldInfo {
            map_key_category: None,
            category: format_ident!("{}", category),
            is_collection: false,
            coll_type: None,
            is_predicate: false,
            is_optional: false,
            opaque_leaf: None,
            scope: None,
        }
    }

    #[test]
    fn selected_fields_retain_multiplicity_and_empty_cases() {
        let mut optional = scalar("Dead");
        optional.is_optional = true;
        let mut collection = scalar("Dead");
        collection.is_collection = true;
        collection.coll_type = Some(CollectionType::Vec);
        let mut text = scalar("String");
        text.opaque_leaf = Some(OpaqueLeafKind::TokenText);
        let variant = VariantKind::Regular {
            label: format_ident!("Composite"),
            fields: vec![scalar("C"), scalar("C"), optional, collection, text],
        };
        let closed_names = ["Composite", "C", "Dead"]
            .into_iter()
            .map(str::to_owned)
            .collect();
        let selected = [("C".to_owned(), VariantKind::Nullary { label: format_ident!("CFirst") })]
            .into_iter()
            .collect();
        assert!(closed_variant_is_productive(&variant, &closed_names, &selected));
        let rendered: String = generate_closed_dummy_fn(
            &format_ident!("Composite"),
            Some(&variant),
            &dependency_fixture(),
        )
        .to_string()
        .split_whitespace()
        .collect();
        assert!(rendered.contains("Composite::Composite(std::sync::Arc::new(dummy_c()),std::sync::Arc::new(dummy_c()),None,Default::default(),std::string::String::new())"));
    }

    #[test]
    fn fixture_drop_expansions_parse_and_optionally_capture_exact_tokens() {
        for (name, language) in [
            ("dependencies", dependency_fixture()),
            ("collections", crate::gen::collection_literal_language_for_tests()),
            ("singleton", crate::gen::singleton_collection_language_for_tests()),
        ] {
            let expansion = generate_iterative_drop(&language);
            let parsed = syn::parse2::<syn::File>(expansion.clone())
                .expect("Drop expansion parses as Rust items");
            for category in &language.types {
                let prefix =
                    format!("push_drop_children_{}_arm_", category.name.to_string().to_lowercase());
                let helpers: Vec<_> = parsed
                    .items
                    .iter()
                    .filter_map(|item| match item {
                        syn::Item::Fn(function)
                            if function.sig.ident.to_string().starts_with(&prefix) =>
                        {
                            Some(function)
                        },
                        _ => None,
                    })
                    .collect();
                assert_eq!(
                    helpers.len(),
                    collect_category_variants(&category.name, &language)
                        .iter()
                        .filter(|variant| !matches!(variant, VariantKind::Refused { .. }))
                        .count(),
                    "{name}: every admitted constructor has one isolated drop helper"
                );
                assert!(helpers.iter().all(|helper| helper.attrs.iter().any(|attribute| {
                    attribute.path().is_ident("inline")
                        && matches!(&attribute.meta, syn::Meta::List(list) if list.tokens.to_string() == "never")
                })));
            }
            if let Ok(phase) = std::env::var("METTAIL_DROP_EXPANSION_PHASE") {
                assert!(matches!(phase.as_str(), "before" | "after"));
                let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("../target/verification/drop-emitter")
                    .join(phase);
                std::fs::create_dir_all(&directory)
                    .expect("create target-local Drop capture directory");
                std::fs::write(directory.join(format!("{name}.tokens")), expansion.to_string())
                    .expect("capture exact Drop tokens");
            }
        }
    }
}

fn closed_variant_is_productive(
    variant: &VariantKind,
    closed_names: &std::collections::BTreeSet<String>,
    selected: &std::collections::BTreeMap<String, VariantKind>,
) -> bool {
    match variant {
        VariantKind::Nullary { .. }
        | VariantKind::Literal { .. }
        | VariantKind::Collection { .. }
        | VariantKind::CollectionLiteral { .. }
        | VariantKind::RecursiveNativeLiteral { .. } => true,
        VariantKind::Regular { fields, .. } => fields.iter().all(|field| {
            if field.is_optional || field.is_collection {
                return true;
            }
            if field.is_predicate {
                return false;
            }
            match field.opaque_leaf {
                Some(OpaqueLeafKind::TokenText) => true,
                Some(OpaqueLeafKind::GuestBody) => false,
                None => {
                    let dependency = field.category.to_string();
                    !closed_names.contains(&dependency) || selected.contains_key(&dependency)
                },
            }
        }),
        VariantKind::Refused { .. }
        | VariantKind::Var { .. }
        | VariantKind::Binder { .. }
        | VariantKind::MultiBinder { .. } => false,
    }
}

fn generate_closed_dummy_fn(
    category: &Ident,
    variant: Option<&VariantKind>,
    language: &LanguageDef,
) -> TokenStream {
    let fn_name = format_ident!("dummy_{}", category.to_string().to_lowercase());
    let Some(variant) = variant else {
        let message = format!(
            "variable-closed category `{category}` has no finite declared constructor; \
             iterative destruction requires an inhabited finite replacement"
        );
        return quote! {
            #[inline]
            #[allow(dead_code)]
            fn #fn_name() -> #category {
                compile_error!(#message);
                unreachable!()
            }
        };
    };

    let constructor = match variant {
        VariantKind::Nullary { label } => quote! { #category::#label },
        VariantKind::Literal { label } => {
            let value = generate_literal_default(category, language);
            quote! { #category::#label(#value) }
        },
        VariantKind::Collection { label, .. } | VariantKind::CollectionLiteral { label, .. } => {
            quote! { #category::#label(Default::default()) }
        },
        VariantKind::RecursiveNativeLiteral { label, .. } => {
            quote! { #category::#label(Default::default()) }
        },
        VariantKind::Regular { label, fields } => {
            let arguments = fields.iter().map(|field| {
                if field.is_optional {
                    return quote! { None };
                }
                if field.is_collection {
                    return quote! { Default::default() };
                }
                if matches!(field.opaque_leaf, Some(OpaqueLeafKind::TokenText)) {
                    return quote! { std::string::String::new() };
                }
                let child_fn = format_ident!("dummy_{}", field.category.to_string().to_lowercase());
                quote! { std::sync::Arc::new(#child_fn()) }
            });
            quote! { #category::#label(#(#arguments),*) }
        },
        VariantKind::Refused { .. }
        | VariantKind::Var { .. }
        | VariantKind::Binder { .. }
        | VariantKind::MultiBinder { .. } => {
            let message = format!(
                "mettail internal error: closed-category productivity selected an unsupported `{category}` constructor shape",
            );
            quote! {{
                compile_error!(#message);
                loop {}
            }}
        },
    };

    quote! {
        #[inline]
        #[allow(dead_code)]
        fn #fn_name() -> #category {
            #constructor
        }
    }
}

/// Generate a single `dummy_Cat()` function for one category.
fn generate_dummy_fn(
    category: &Ident,
    selected: &VariantKind,
    language: &LanguageDef,
) -> TokenStream {
    let fn_name = format_ident!("dummy_{}", category.to_string().to_lowercase());

    // Strategy 1: Find a Nullary variant (cheapest — no allocation)
    if let VariantKind::Nullary { label } = selected {
        return quote! {
            /// Return the cheapest possible leaf value for this category.
            ///
            /// Used as a leaf fallback when extracting children during
            /// iterative drop. Must be a leaf (no `Box<T>` children).
            #[inline]
            #[allow(dead_code)]
            fn #fn_name() -> #category {
                #category::#label
            }
        };
    }

    // Strategy 2: Find a Literal variant (one allocation for String, zero for numeric)
    if let VariantKind::Literal { label } | VariantKind::CollectionLiteral { label, .. } = selected
    {
        let default_value = generate_literal_default(category, language);
        return quote! {
            #[inline]
            #[allow(dead_code)]
            fn #fn_name() -> #category {
                #category::#label(#default_value)
            }
        };
    }

    // Strategy 3: Use the Var variant with a dummy FreeVar (always exists)
    let VariantKind::Var { label: var_label } = selected else {
        // Ordinary dummy selection returns only nullary, literal or variable
        // constructors; any other shape is refused as `generate_closed_dummy_fn` does.
        let message = format!(
            "mettail internal error: ordinary dummy selection selected an unsupported \
             `{category}` constructor shape",
        );
        return quote! {
            #[inline]
            #[allow(dead_code)]
            fn #fn_name() -> #category {
                compile_error!(#message);
                loop {}
            }
        };
    };
    quote! {
        #[inline]
        #[allow(dead_code)]
        fn #fn_name() -> #category {
            #category::#var_label(mettail_runtime::OrdVar(
                mettail_runtime::Var::Free(mettail_runtime::FreeVar::fresh(None))
            ))
        }
    }
}

/// Generate a default literal value expression for a category's literal type.
fn generate_literal_default(category: &Ident, language: &LanguageDef) -> TokenStream {
    let lang_type = language.get_type(category);
    match lang_type.and_then(|t| t.native_type.as_ref()) {
        Some(native_type) => {
            let nt = crate::gen::native::NativeType::from_syn_type(native_type);
            match nt {
                NativeType::Int32 => quote! { 0i32 },
                NativeType::Int64 => quote! { 0i64 },
                NativeType::UInt32 => quote! { 0u32 },
                NativeType::UInt64 => quote! { 0u64 },
                NativeType::Isize => quote! { 0isize },
                NativeType::Usize => quote! { 0usize },
                NativeType::Float32 => quote! { mettail_runtime::CanonicalFloat32::from(0.0f32) },
                NativeType::Float64 => quote! { mettail_runtime::CanonicalFloat64::from(0.0f64) },
                NativeType::Bool => quote! { false },
                NativeType::Str => quote! { std::string::String::new() },
                _ => quote! { Default::default() },
            }
        },
        None => quote! { 0i32 }, // fallback
    }
}

// =============================================================================
// Push Children Functions
// =============================================================================

/// Generate a `push_drop_children_Cat(&mut Cat, &mut Vec<DropTask>)` function
/// for each category.
///
/// These functions inspect the variant, extract ownership of `Box<T>` children
/// via `std::mem::replace`, and push the extracted children as `DropTask`
/// variants onto the work stack.
fn generate_push_children_functions(language: &LanguageDef) -> TokenStream {
    let fns: Vec<TokenStream> = language
        .types
        .iter()
        .map(|lang_type| generate_push_children_fn(&lang_type.name, language))
        .collect();

    quote! { #(#fns)* }
}

/// Generate a single `push_drop_children_Cat` function for one category.
fn generate_push_children_fn(category: &Ident, language: &LanguageDef) -> TokenStream {
    let fn_name = format_ident!("push_drop_children_{}", category.to_string().to_lowercase());
    let variants = collect_category_variants(category, language);
    let mut helpers = Vec::with_capacity(variants.len());
    let mut dispatch_arms = Vec::with_capacity(variants.len());
    for (index, variant) in variants.iter().enumerate() {
        let arm = generate_push_children_arm(category, variant, language);
        if matches!(variant, VariantKind::Refused { .. }) {
            dispatch_arms.push(arm);
            continue;
        }
        let helper = format_ident!("{}_arm_{}", fn_name, index);
        let label = variant.label();
        helpers.push(quote! {
            // Keep the constructor-local extraction frame separate from the
            // category dispatcher. A single giant match made rustc reserve
            // the combined frame for every constructor on each drop.
            #[inline(never)]
            #[allow(dead_code, unused_variables)]
            fn #helper(value: &mut #category, stack: &mut Vec<DropTask>) {
                match value {
                    #arm,
                    _ => unreachable!("iterative drop dispatched the wrong constructor"),
                }
            }
        });
        dispatch_arms.push(match variant {
            VariantKind::Nullary { .. } => quote! {
                #category::#label => #helper(value, stack),
            },
            _ => quote! {
                #category::#label(..) => #helper(value, stack),
            },
        });
    }

    quote! {
        #(#helpers)*

        /// Extract `Box<T>` children from a category value, replacing them
        /// with dummy values, and push them as `DropTask`s onto the work stack.
        /// Per-constructor helpers keep compiled stack frames independent of
        /// the number of constructors in a category.
        #[allow(dead_code, unused_variables)]
        fn #fn_name(value: &mut #category, stack: &mut Vec<DropTask>) {
            match value {
                #(#dispatch_arms)*
            }
        }
    }
}

/// Generate a single match arm for `push_drop_children_Cat`.
fn generate_push_children_arm(
    category: &Ident,
    variant: &VariantKind,
    language: &LanguageDef,
) -> TokenStream {
    match variant {
        // ★ #141 G5 — a classification that refuses carries its diagnostic into
        // the emitted code, where `rustc` renders it. See `VariantKind::Refused`.
        VariantKind::Refused { message, .. } => quote! { compile_error!(#message); },
        // Var: leaf value, no children to extract
        VariantKind::Var { label } => {
            quote! {
                #category::#label(_) => {}
            }
        },

        // Literal: an OPAQUE native leaf owns no sub-terms.
        VariantKind::Literal { label } => {
            quote! {
                #category::#label(_) => {}
            }
        },

        // ★★ #162 — A CORRECTION TO A CLAIM THAT WAS ON RECORD AS PERMANENT.
        //
        // This arm used to share `Literal`'s `#category::#label(_) => {}`, and
        // `arm_integrity`'s ratchet listed all five collection-literal categories
        // under a heading that read:
        //
        //     ── PERMANENT — leaf treatment is CORRECT here ──
        //     `iterative_drop`: the arm extracts CHILDREN for the trampolined
        //     drop. A collection literal's wrapper owns its elements and its own
        //     `Drop` frees them, so there is no child to hand to the trampoline.
        //     The `_` is the right emission; these rows are permanent.
        //
        // ⚠ MEASURED FALSE. "Its own `Drop` frees them" is true and is exactly the
        // problem: `Vec<Proc>`'s derived `Drop` frees the elements RECURSIVELY, one
        // native frame per level, which is what the trampoline exists to prevent.
        // `ast_drop` bisected to 254 B/level in debug and 94 in release on the
        // `CastList`/`ListLit` ladder — sloped, while its `Add`-chain twin was flat.
        // The rows are not permanent; they were the defect.
        //
        // ★ `Drop` is also the EASIEST of the family to convert, because
        // destruction order is unobservable — so unlike `Hash`/`Ord`/`Debug` it can
        // walk EVERY container shape, not just the order-faithful ones.
        VariantKind::CollectionLiteral { label, element_cat, value_cat, coll_type } => {
            match plan_for(element_cat, coll_type, OrderSensitivity::OrderAgnostic, language) {
                CollectionPlan::PerElement { element_cat, coll_type } => {
                    let pushes =
                        for_each_owned_subterm(&coll_type, &quote! { coll }, &|owned, position| {
                            let category =
                                if position == super::collection_walk::SubtermPosition::Value {
                                    value_cat
                                } else {
                                    &element_cat
                                };
                            let task_variant = format_ident!("Drop{}", category);
                            quote! {
                                stack.push(DropTask::#task_variant(#owned));
                            }
                        });
                    quote! {
                        #category::#label(ref mut coll) => {
                            #pushes
                        }
                    }
                },
                // A container of PRIMITIVES (`![Vec<u8>]`): no sub-terms, so its
                // own `Drop` is already O(1) in stack. Leaf treatment is correct
                // here, and this is the ONLY reason it ever is.
                CollectionPlan::WholeValue { .. } => quote! {
                    #category::#label(_) => {}
                },
            }
        },

        VariantKind::RecursiveNativeLiteral { label, carrier } => {
            let key_task = format_ident!("Drop{}", carrier.key_category());
            let value_task = format_ident!("Drop{}", carrier.value_category());
            let drain = quote! {
                for __native_entry in __native_pathmap.into_iter() {
                    match __native_entry {
                        mettail_runtime::PathMapEntry::Set(key) => {
                            stack.push(DropTask::#key_task(key));
                        },
                        mettail_runtime::PathMapEntry::Map(key, value) => {
                            stack.push(DropTask::#key_task(key));
                            stack.push(DropTask::#value_task(value));
                        },
                    }
                }
            };
            let body = match carrier.storage() {
                crate::gen::native_carrier::NativeCarrierStorage::Direct => quote! {
                    let __native_pathmap = std::mem::take(&mut native.0);
                    #drain
                },
                crate::gen::native_carrier::NativeCarrierStorage::Arc => quote! {
                    let __native_old = std::mem::replace(
                        native,
                        std::sync::Arc::new(Default::default()),
                    );
                    if let Some(mut __native_owned) = std::sync::Arc::into_inner(__native_old) {
                        let __native_pathmap = std::mem::take(&mut __native_owned.0);
                        #drain
                    }
                },
            };
            quote! {
                #category::#label(native) => {
                    #body
                }
            }
        },

        // Nullary: leaf value, no fields at all
        VariantKind::Nullary { label } => {
            quote! {
                #category::#label => {}
            }
        },

        // Regular: extract Box<T> children, push as DropTasks
        VariantKind::Regular { label, fields } => {
            generate_regular_push_arm(category, label, fields, language)
        },

        // Collection: take the collection, push each element
        VariantKind::Collection { label, element_cat, coll_type } => {
            generate_collection_push_arm(category, label, element_cat, coll_type, language)
        },

        // Binder: extract pre-scope Box<T> children and the scope body
        VariantKind::Binder { label, pre_scope_fields, body_cat, .. } => {
            generate_binder_push_arm(category, label, pre_scope_fields, body_cat, language)
        },

        // MultiBinder: same as Binder
        VariantKind::MultiBinder { label, pre_scope_fields, body_cat, .. } => {
            generate_multi_binder_push_arm(category, label, pre_scope_fields, body_cat, language)
        },
    }
}

/// Generate push arm for a Regular variant.
///
/// For each field:
/// - If it's a `Box<T>` (non-collection): replace with `Box::new(dummy_T())`
///   and push the extracted child as `DropTask::DropT(*child)`
/// - If it's a collection: take the collection, push each element
fn scope_field_push(
    name: &Ident,
    body_category: &Ident,
    multiple: bool,
    optional: bool,
) -> TokenStream {
    let task = format_ident!("Drop{}", body_category);
    let unpack = quote! {
        let (_pattern, body) = old_scope.into_parts_unsafe();
        if let Some(body) = std::sync::Arc::into_inner(body) { stack.push(DropTask::#task(body)); }
    };
    if optional {
        quote! { if let Some(old_scope) = #name.take() { #unpack } }
    } else {
        let dummy = format_ident!("dummy_{}", body_category.to_string().to_lowercase());
        let pattern = if multiple {
            quote! { Vec::new() }
        } else {
            quote! { mettail_runtime::Binder(mettail_runtime::FreeVar::fresh(None)) }
        };
        quote! {{
            let replacement = mettail_runtime::Scope::from_parts_unsafe(#pattern, std::sync::Arc::new(#dummy()));
            let old_scope = std::mem::replace(#name, replacement);
            #unpack
        }}
    }
}

fn generate_regular_push_arm(
    category: &Ident,
    label: &Ident,
    fields: &[FieldInfo],
    _language: &LanguageDef,
) -> TokenStream {
    let field_names: Vec<Ident> = (0..fields.len()).map(|i| format_ident!("f{}", i)).collect();

    let push_stmts: Vec<TokenStream> = fields
        .iter()
        .zip(field_names.iter())
        .map(|(field, name)| {
            if let Some(scope) = &field.scope {
                return scope_field_push(name, &field.category, scope.multiple, field.is_optional);
            }
            // Phase 3A-B3: predicate fields are bare (non-boxed)
            // BehavioralPred values that drop in place when their
            // parent is dropped. No DropTask, no dummy needed. Bind
            // the field name with `_` prefix to suppress unused-var
            // warnings while keeping destructure arity correct.
            // L9-3: a token-text capture (`String`) drops in place identically
            // — no DropTask, no dummy `String` category exists.
            if field.is_predicate || field.is_opaque_leaf() {
                return quote! {
                    let _ = #name;
                };
            }
            let task_variant = format_ident!("Drop{}", field.category);
            let key_task = format_ident!("Drop{}", field.key_category());
            let dummy_fn = format_ident!("dummy_{}", field.category.to_string().to_lowercase());

            if field.is_optional {
                if field.is_collection {
                    // Phase 4 #3 (2026-05-12): Optional-Collection — `take()`
                    // extracts the inner container (Vec/HashBag/HashSet), then
                    // we iterate and push DropTask per element.
                    let _ = dummy_fn.clone();
                    return match field.coll_type.as_ref().unwrap_or(&CollectionType::Vec) {
                        CollectionType::Vec | CollectionType::HashSet => quote! {
                            if let Some(__c) = #name.take() {
                                for elem in __c {
                                    stack.push(DropTask::#task_variant(elem));
                                }
                            }
                        },
                        CollectionType::HashMap => quote! {
                            if let Some(__c) = #name.take() {
                                for (key, value) in __c.into_iter() {
                                    stack.push(DropTask::#key_task(key));
                                    stack.push(DropTask::#task_variant(value));
                                }
                            }
                        },
                        CollectionType::HashBag | CollectionType::PathMap => quote! {
                            if let Some(__c) = #name.take() {
                                for (elem, _count) in __c.into_iter() {
                                    stack.push(DropTask::#task_variant(elem));
                                }
                            }
                        },
                    };
                }
                // Opt-Group: `Option<Arc<Cat>>` field. `take()` extracts
                // the Arc (leaves None). ARC refactor: only descend
                // (push a DropTask) when this is the LAST owner via
                // `Arc::into_inner`; a shared Arc just drops its handle
                // cheaply here. Keeps Drop stack-safe + O(1) for shared
                // subtrees.
                let _ = dummy_fn.clone();
                return quote! {
                    if let Some(__b) = #name.take() {
                        if let Some(__inner) = std::sync::Arc::into_inner(__b) {
                            stack.push(DropTask::#task_variant(__inner));
                        }
                    }
                };
            }

            if field.is_collection {
                // Collection field inside a Regular variant: take and push elements
                match field.coll_type.as_ref().unwrap_or(&CollectionType::Vec) {
                    CollectionType::Vec => {
                        quote! {
                            for elem in std::mem::take(#name) {
                                stack.push(DropTask::#task_variant(elem));
                            }
                        }
                    },
                    CollectionType::HashBag => {
                        quote! {
                            for (elem, count) in std::mem::take(#name).into_iter() {
                                // Each element in a HashBag is unique; count is multiplicity.
                                // We only need to drop each unique element once.
                                stack.push(DropTask::#task_variant(elem));
                            }
                        }
                    },
                    CollectionType::HashMap | CollectionType::PathMap => {
                        // Phase 4 #5b (2026-05-12): HashMap field — HashMapLit
                        // is a key-value store, not a multiset. `take` swaps
                        // the field with a fresh empty HashMapLit (via
                        // `mem::take` + `HashMapLit::default()` provided
                        // by the Default impl). The drained map's entries
                        // are (key, value) pairs.
                        quote! {
                            let __taken = std::mem::take(#name);
                            for (k, v) in __taken.into_inner().into_iter() {
                                stack.push(DropTask::#key_task(k));
                                stack.push(DropTask::#task_variant(v));
                            }
                        }
                    },
                    CollectionType::HashSet => {
                        quote! {
                            for elem in std::mem::take(#name) {
                                stack.push(DropTask::#task_variant(elem));
                            }
                        }
                    },
                }
            } else {
                // Arc<T> field (ARC refactor): replace with a cheap dummy
                // Arc, then descend ONLY if we are the last owner
                // (`Arc::into_inner` → Some). Shared subtrees drop their
                // handle in O(1) without recursing. Preserves stack-safety.
                quote! {
                    let child = std::mem::replace(#name, std::sync::Arc::new(#dummy_fn()));
                    if let Some(__inner) = std::sync::Arc::into_inner(child) {
                        stack.push(DropTask::#task_variant(__inner));
                    }
                }
            }
        })
        .collect();

    // Only generate the arm if there are actual children to push
    if push_stmts.is_empty() {
        quote! {
            #category::#label(..) => {}
        }
    } else {
        quote! {
            #category::#label(#(ref mut #field_names),*) => {
                #(#push_stmts)*
            }
        }
    }
}

/// Generate push arm for a Collection variant.
///
/// Takes the collection, pushes each element as a DropTask.
fn generate_collection_push_arm(
    category: &Ident,
    label: &Ident,
    element_cat: &Ident,
    coll_type: &CollectionType,
    _language: &LanguageDef,
) -> TokenStream {
    let task_variant = format_ident!("Drop{}", element_cat);

    match coll_type {
        CollectionType::Vec => {
            quote! {
                #category::#label(ref mut coll) => {
                    for elem in std::mem::take(coll) {
                        stack.push(DropTask::#task_variant(elem));
                    }
                }
            }
        },
        CollectionType::HashBag | CollectionType::HashMap | CollectionType::PathMap => {
            quote! {
                #category::#label(ref mut coll) => {
                    for (elem, _count) in std::mem::take(coll).into_iter() {
                        stack.push(DropTask::#task_variant(elem));
                    }
                }
            }
        },
        CollectionType::HashSet => {
            quote! {
                #category::#label(ref mut coll) => {
                    for elem in std::mem::take(coll) {
                        stack.push(DropTask::#task_variant(elem));
                    }
                }
            }
        },
    }
}

/// Generate push arm for a Binder variant.
///
/// Extracts pre-scope `Box<T>` children and the scope body.
/// The scope is replaced with a dummy scope containing a dummy body.
fn generate_binder_push_arm(
    category: &Ident,
    label: &Ident,
    pre_scope_fields: &[FieldInfo],
    body_cat: &Ident,
    _language: &LanguageDef,
) -> TokenStream {
    let total_fields = pre_scope_fields.len() + 1; // pre-scope fields + scope
    let field_names: Vec<Ident> = (0..total_fields).map(|i| format_ident!("f{}", i)).collect();

    let mut push_stmts: Vec<TokenStream> = Vec::new();

    // Handle pre-scope fields
    for (i, field) in pre_scope_fields.iter().enumerate() {
        let name = &field_names[i];
        if let Some(scope) = &field.scope {
            push_stmts.push(scope_field_push(
                name,
                &field.category,
                scope.multiple,
                field.is_optional,
            ));
            continue;
        }
        // Phase 3A-B3: predicate fields (BehavioralPred) are bare
        // value payloads. They drop in place when the parent is
        // dropped — no DropTask, no dummy needed.
        if field.is_predicate || field.is_opaque_leaf() {
            push_stmts.push(quote! {
                let _ = #name;
            });
            continue;
        }
        let task_variant = format_ident!("Drop{}", field.category);
        let dummy_fn = format_ident!("dummy_{}", field.category.to_string().to_lowercase());

        // Phase 4 #4 (2026-05-12): Optional-Collection — `take()` extracts
        // the inner container (Vec/HashBag/HashSet/HashMapLit). If Some,
        // iterate and push DropTask per element.
        if field.is_optional && field.is_collection {
            let _ = dummy_fn.clone();
            match field.coll_type.as_ref().unwrap_or(&CollectionType::Vec) {
                CollectionType::Vec | CollectionType::HashSet => {
                    push_stmts.push(quote! {
                        if let Some(__c) = #name.take() {
                            for elem in __c {
                                stack.push(DropTask::#task_variant(elem));
                            }
                        }
                    });
                },
                CollectionType::HashBag | CollectionType::HashMap | CollectionType::PathMap => {
                    push_stmts.push(quote! {
                        if let Some(__c) = #name.take() {
                            for (elem, _count) in __c.into_iter() {
                                stack.push(DropTask::#task_variant(elem));
                            }
                        }
                    });
                },
            }
            continue;
        }

        if field.is_collection {
            match field.coll_type.as_ref().unwrap_or(&CollectionType::Vec) {
                CollectionType::Vec => {
                    push_stmts.push(quote! {
                        for elem in std::mem::take(#name) {
                            stack.push(DropTask::#task_variant(elem));
                        }
                    });
                },
                CollectionType::HashBag | CollectionType::HashMap | CollectionType::PathMap => {
                    push_stmts.push(quote! {
                        for (elem, _count) in std::mem::take(#name).into_iter() {
                            stack.push(DropTask::#task_variant(elem));
                        }
                    });
                },
                CollectionType::HashSet => {
                    push_stmts.push(quote! {
                        for elem in std::mem::take(#name) {
                            stack.push(DropTask::#task_variant(elem));
                        }
                    });
                },
            }
        } else {
            push_stmts.push(quote! {
                let child = std::mem::replace(#name, std::sync::Arc::new(#dummy_fn()));
                if let Some(__inner) = std::sync::Arc::into_inner(child) {
                    stack.push(DropTask::#task_variant(__inner));
                }
            });
        }
    }

    // Handle the scope field (last field)
    let scope_name = &field_names[total_fields - 1];
    push_stmts.push(scope_field_push(scope_name, body_cat, false, false));

    quote! {
        #category::#label(#(ref mut #field_names),*) => {
            #(#push_stmts)*
        }
    }
}

/// Generate push arm for a MultiBinder variant.
///
/// Same as Binder but the pattern is `Vec<Binder<String>>`.
fn generate_multi_binder_push_arm(
    category: &Ident,
    label: &Ident,
    pre_scope_fields: &[FieldInfo],
    body_cat: &Ident,
    _language: &LanguageDef,
) -> TokenStream {
    let total_fields = pre_scope_fields.len() + 1;
    let field_names: Vec<Ident> = (0..total_fields).map(|i| format_ident!("f{}", i)).collect();

    let mut push_stmts: Vec<TokenStream> = Vec::new();

    // Handle pre-scope fields
    for (i, field) in pre_scope_fields.iter().enumerate() {
        let name = &field_names[i];
        if let Some(scope) = &field.scope {
            push_stmts.push(scope_field_push(
                name,
                &field.category,
                scope.multiple,
                field.is_optional,
            ));
            continue;
        }
        // Phase 3A-B3: predicate fields drop in place.
        if field.is_predicate || field.is_opaque_leaf() {
            push_stmts.push(quote! {
                let _ = #name;
            });
            continue;
        }
        let task_variant = format_ident!("Drop{}", field.category);
        let dummy_fn = format_ident!("dummy_{}", field.category.to_string().to_lowercase());

        // Phase 4 #4 (2026-05-12): Optional-Collection — `take()` extracts
        // the inner container; iterate and push DropTask per element.
        if field.is_optional && field.is_collection {
            let _ = dummy_fn.clone();
            match field.coll_type.as_ref().unwrap_or(&CollectionType::Vec) {
                CollectionType::Vec | CollectionType::HashSet => {
                    push_stmts.push(quote! {
                        if let Some(__c) = #name.take() {
                            for elem in __c {
                                stack.push(DropTask::#task_variant(elem));
                            }
                        }
                    });
                },
                CollectionType::HashBag | CollectionType::HashMap | CollectionType::PathMap => {
                    push_stmts.push(quote! {
                        if let Some(__c) = #name.take() {
                            for (elem, _count) in __c.into_iter() {
                                stack.push(DropTask::#task_variant(elem));
                            }
                        }
                    });
                },
            }
            continue;
        }

        if field.is_collection {
            match field.coll_type.as_ref().unwrap_or(&CollectionType::Vec) {
                CollectionType::Vec => {
                    push_stmts.push(quote! {
                        for elem in std::mem::take(#name) {
                            stack.push(DropTask::#task_variant(elem));
                        }
                    });
                },
                CollectionType::HashBag | CollectionType::HashMap | CollectionType::PathMap => {
                    push_stmts.push(quote! {
                        for (elem, _count) in std::mem::take(#name).into_iter() {
                            stack.push(DropTask::#task_variant(elem));
                        }
                    });
                },
                CollectionType::HashSet => {
                    push_stmts.push(quote! {
                        for elem in std::mem::take(#name) {
                            stack.push(DropTask::#task_variant(elem));
                        }
                    });
                },
            }
        } else {
            push_stmts.push(quote! {
                let child = std::mem::replace(#name, std::sync::Arc::new(#dummy_fn()));
                if let Some(__inner) = std::sync::Arc::into_inner(child) {
                    stack.push(DropTask::#task_variant(__inner));
                }
            });
        }
    }

    // Handle the scope field (last field)
    let scope_name = &field_names[total_fields - 1];
    push_stmts.push(scope_field_push(scope_name, body_cat, true, false));

    quote! {
        #category::#label(#(ref mut #field_names),*) => {
            #(#push_stmts)*
        }
    }
}

// =============================================================================
// Drop Implementations
// =============================================================================

/// Generate `impl Drop for Cat` for each category.
fn generate_drop_impls(language: &LanguageDef) -> TokenStream {
    let impls: Vec<TokenStream> = language
        .types
        .iter()
        .map(|lang_type| generate_drop_impl(&lang_type.name, language))
        .collect();

    quote! { #(#impls)* }
}

/// Generate `impl Drop` for a single category.
///
/// The drop implementation:
/// 1. Takes the TLS work stack (or gets a fresh empty one if re-entrant)
/// 2. Extracts children from `self`, pushing them as `DropTask`s
/// 3. If this is the outermost drop (stack was empty before), iteratively
///    processes the stack until empty
/// 4. Returns the stack to the TLS pool
fn generate_drop_impl(category: &Ident, language: &LanguageDef) -> TokenStream {
    let push_fn = format_ident!("push_drop_children_{}", category.to_string().to_lowercase());

    // Generate the match arms for the iterative engine (processing DropTasks)
    let process_arms: Vec<TokenStream> = language
        .types
        .iter()
        .map(|lang_type| {
            let cat = &lang_type.name;
            let task_variant = format_ident!("Drop{}", cat);
            let cat_push_fn =
                format_ident!("push_drop_children_{}", cat.to_string().to_lowercase());
            quote! {
                DropTask::#task_variant(mut val) => {
                    #cat_push_fn(&mut val, &mut stack);
                    // `val` drops here. Its children were extracted and
                    // replaced with dummies, so its drop is cheap.
                    // The inner drop() call will take an empty Vec from
                    // the pool, push nothing (dummies have no children),
                    // and return the empty Vec.
                }
            }
        })
        .collect();

    quote! {
        impl Drop for #category {
            fn drop(&mut self) {
                // If the DROP_ACTIVE flag is set, we are inside the iterative
                // drop loop. The value being dropped has already had its
                // children extracted (replaced with leaf dummies), so the
                // compiler's default field-by-field deallocation is safe and
                // O(1). Skip the iterative logic to avoid redundant work and
                // re-entrant TLS access.
                let skip = DROP_ACTIVE.try_with(|flag| flag.get()).unwrap_or(false);
                if skip {
                    return;
                }

                // Use try_with to handle the case where TLS is being destroyed
                // during thread shutdown. If TLS is unavailable, fall back to
                // a local stack (allocates, but avoids the panic).
                let tls_available = DROP_TASK_POOL.try_with(|cell| {
                    let mut stack = cell.take();
                    let is_outermost = stack.is_empty();

                    // Extract children from self, replacing with dummies
                    #push_fn(self, &mut stack);

                    if is_outermost {
                        // Set the DROP_ACTIVE flag so that inner drops of
                        // dummy-filled values skip the iterative logic.
                        let _ = DROP_ACTIVE.try_with(|flag| flag.set(true));

                        // Process the entire work stack iteratively until all
                        // children have been extracted and dropped.
                        while let Some(task) = stack.pop() {
                            match task {
                                #(#process_arms)*
                            }
                        }

                        // Clear the flag and return the stack to the pool.
                        let _ = DROP_ACTIVE.try_with(|flag| flag.set(false));
                        cell.set(stack);
                    } else {
                        // Re-entrant call (we're inside the outermost loop's
                        // val drop). Put the stack back with our additions.
                        // The outermost loop will continue processing.
                        cell.set(stack);
                    }
                });

                if tls_available.is_err() {
                    // TLS is being destroyed (thread shutdown). Fall back to
                    // a local stack to avoid panicking. This allocates but is
                    // safe and only happens during thread teardown.
                    let mut stack = Vec::new();
                    #push_fn(self, &mut stack);
                    while let Some(task) = stack.pop() {
                        match task {
                            #(#process_arms)*
                        }
                    }
                }
            }
        }
    }
}

#[cfg(test)]
pub(super) fn indexed_scope_fixture_arm(
    category: &Ident,
    variant: &VariantKind,
    language: &LanguageDef,
) -> TokenStream {
    generate_push_children_arm(category, variant, language)
}
