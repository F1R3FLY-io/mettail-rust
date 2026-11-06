#![allow(clippy::single_match)]

use crate::gen::capture::{field_layout, FieldSlotSource};
use crate::gen::native::{NativeType, NativeTypeFromSynType};
use crate::gen::{
    category_emits_implicit_var, generate_literal_label, generate_var_label, is_literal_rule,
    is_var_rule,
};
use mettail_ast::{
    grammar::{GrammarItem, GrammarRule, NonTerminalKind, SyntaxExpr, TermParam},
    language::LanguageDef,
    types::{CollectionType, TypeExpr},
};
use proc_macro2::{Delimiter, Group, TokenStream, TokenTree};
use quote::quote;
use std::collections::HashMap;

/// The FIRST generic argument of a declared collection native type — the
/// collection's ELEMENT type.
///
/// `![mettail_runtime::PathMapLit<Proc, Proc>] as Pathmap` declares its payload
/// as a two-parameter wrapper, but only the first parameter is information: the
/// second is the homogeneous map value type. This extracts the shared `E` used
/// by `PathMapLit<E, E>`; set-vs-map optionality belongs to the container mode,
/// never to each entry.
///
/// Returns `None` when the native type has no angle-bracketed arguments (a bare
/// `![HashMap] as Map`-style declaration), in which case the caller falls back to
/// the language's primary category.
fn collection_value_elem(native_type: &syn::Type) -> Option<TokenStream> {
    let syn::Type::Path(type_path) = native_type else {
        return None;
    };
    let seg = type_path.path.segments.last()?;
    let syn::PathArguments::AngleBracketed(args) = &seg.arguments else {
        return None;
    };
    match args.args.first()? {
        syn::GenericArgument::Type(elem) => Some(quote! { #elem }),
        _ => None,
    }
}

/// Generate just the AST enums (without parser)
pub fn generate_ast_enums(language: &LanguageDef) -> TokenStream {
    // Group rules by category
    let mut rules_by_cat: HashMap<String, Vec<&GrammarRule>> = HashMap::new();

    for rule in &language.terms {
        let cat_name = rule.category.to_string();
        rules_by_cat.entry(cat_name).or_default().push(rule);
    }

    // Generate enum for each exported category
    let enums: Vec<TokenStream> = language.types.iter().map(|lang_type| {
        let cat_name = &lang_type.name;

        let rules = rules_by_cat
            .get(&cat_name.to_string())
            .map(|v| v.as_slice())
            .unwrap_or(&[]);

        let has_literal_rule = rules.iter().any(|rule| is_literal_rule(rule));
        let has_var_rule = rules.iter().any(|rule| is_var_rule(rule));

        let mut variants: Vec<TokenStream> = rules.iter().map(|rule| {
            generate_variant(rule, language)
        }).collect();

        // Auto-generate literal variant for native types without explicit literal rule.
        // Skip for collection categories (List/Bag/Map) — they get ListLit/BagLit/MapLit below instead.
        let is_collection_category = lang_type.collection_kind.is_some();
        if let Some(native_type) = &lang_type.native_type {
            if !has_literal_rule && !is_collection_category {
                variants.push(native_literal_variant(native_type));
            }
        }

        // Auto-generate ListLit/BagLit/MapLit literal variant for collection categories
        // whose delimiters are declared in `types { ... }` (List/Bag/Map kinds).
        // Payload:
        //   - `![T] as List`  → `T` from native_type
        //   - bare `List`     → `Vec<Proc>` (Proc is the primary category)
        //   - similarly for Bag (`HashBag<Proc>`) and Map (`HashMapLit<Proc, Proc>`)
        if !has_literal_rule {
            if let Some(variant) = collection_literal_variant(cat_name, language) {
                variants.push(variant);
            }
        }

        // Auto-generate Var variant if no explicit Var rule exists
        if !has_var_rule && category_emits_implicit_var(cat_name, language) {
            let var_label = generate_var_label(cat_name);
            variants.push(quote! {
                #var_label(mettail_runtime::OrdVar)
            });
        }

        // Auto-generate the HOL family for the (cat, domain) pairs that
        // `compute_hol_domain_pairs` flags. This is the primary cut: the enum
        // definition is what every downstream emitter keys off of.
        //
        // #98: that set is the full (category × domain) cross-product for a language
        // that DECLARES A BINDER, and EMPTY for one that does not — so a binderless
        // language gets no `Lam{D}` / `MLam{D}` / `Apply{D}` / `MApply{D}` at all.
        //
        // ⚠ The comment that stood here described a per-pair gate ("structurally
        // implied by an `Abstraction` param, or appearing by name in a `rust_code`
        // body") which the function had never implemented — it returned the
        // unconditional cross-product, and the claim was recorded as defect F-2 in
        // `docs/languages/monoid.md`. Do not reintroduce a per-pair gate here without
        // reading the HOL-B post-mortem in `logic/common.rs`: narrowing the enum below
        // what the other emitters reference is what produced 96+ dangling references.
        let hol_pairs = crate::logic::common::compute_hol_domain_pairs(language);
        let cat_str = cat_name.to_string();
        for domain_lang_type in &language.types {
            let domain_name = &domain_lang_type.name;
            let domain_str = domain_name.to_string();

            if !hol_pairs.contains(&(cat_str.clone(), domain_str)) {
                continue;
            }

            // Single-binder lambda: Lam{Domain}
            let lam_variant = syn::Ident::new(
                &format!("Lam{}", domain_name),
                proc_macro2::Span::call_site()
            );
            variants.push(quote! {
                #lam_variant(mettail_runtime::Scope<mettail_runtime::Binder<String>, std::sync::Arc<#cat_name>>)
            });

            // Multi-binder lambda: MLam{Domain}
            let mlam_variant = syn::Ident::new(
                &format!("MLam{}", domain_name),
                proc_macro2::Span::call_site()
            );
            variants.push(quote! {
                #mlam_variant(mettail_runtime::Scope<Vec<mettail_runtime::Binder<String>>, std::sync::Arc<#cat_name>>)
            });

            // Application variant: Apply{Domain}
            // Represents unevaluated application of a lambda to an argument
            let apply_variant = syn::Ident::new(
                &format!("Apply{}", domain_name),
                proc_macro2::Span::call_site()
            );
            variants.push(quote! {
                #apply_variant(std::sync::Arc<#cat_name>, std::sync::Arc<#domain_name>)
            });

            // Multi-application variant: MApply{Domain}
            let mapply_variant = syn::Ident::new(
                &format!("MApply{}", domain_name),
                proc_macro2::Span::call_site()
            );
            variants.push(quote! {
                #mapply_variant(std::sync::Arc<#cat_name>, Vec<#domain_name>)
            });
        }

        // Float categories use canonical wrapper payload (Eq/Hash/Ord).
        // NOTE: Debug is NOT derived — it is manually implemented via an iterative work-stack
        // in gen/syntax/debug.rs to avoid stack overflow on deeply nested terms.
        // NOTE: Clone is manually generated. Ordinary recursive children are
        // `Arc<Cat>` and therefore remain shallow clones, preserving pointer
        // sharing exactly. Owned terms inside Vec/Set/Bag/Map/PathMap fields do
        // not cross an Arc boundary, so their clone is driven by the generated
        // collection PDA instead of recursing through `Container::clone`.
        // NOTE: PartialEq, Eq, PartialOrd, Ord, Hash are NOT derived — they are manually
        // implemented via iterative work-stacks in gen/term_ops/iterative_cmp.rs and
        // gen/term_ops/iterative_hash.rs to avoid stack overflow on deeply nested terms
        // (these still traverse the full tree, so iterative stack-safety is retained).
        let derives = quote! { #[derive(mettail_runtime::BoundTerm)] };
        quote! {
            #derives
            pub enum #cat_name {
                #(#variants),*
            }
        }
    }).collect();

    quote! {
        #(#enums)*
    }
}

fn native_literal_variant(native_type: &syn::Type) -> TokenStream {
    let literal_label = generate_literal_label(native_type);
    let nt = NativeType::from_syn_type(native_type);
    // str is unsized; use String. f32/f64 use canonical wrapper for Eq/Hash/Ord.
    let payload_type = match nt {
        NativeType::Str => quote! { std::string::String },
        NativeType::Float64 => quote! { mettail_runtime::CanonicalFloat64 },
        NativeType::Float32 => quote! { mettail_runtime::CanonicalFloat32 },
        _ => quote! { #native_type },
    };
    quote! { #literal_label(#payload_type) }
}

fn collection_literal_variant(
    category: &syn::Ident,
    language: &LanguageDef,
) -> Option<TokenStream> {
    use mettail_ast::language::CollectionCategory;
    let lang_type = language.get_type(category)?;
    let collection_kind = lang_type.collection_kind.as_ref()?;
    let elem_type = language
        .types
        .iter()
        .find(|t| t.name.to_string() == "Proc")
        .map(|t| &t.name)
        .or_else(|| language.types.first().map(|t| &t.name));
    let payload_opt: Option<TokenStream> = if let Some(ref native_type) = lang_type.native_type {
        // Preserve the existing map shorthand and collection payload policy.
        let nt = NativeType::from_syn_type(native_type);
        if matches!(collection_kind, CollectionCategory::Map(_))
            && matches!(nt, NativeType::Other(ref s) if s == "HashMap")
        {
            elem_type.map(|elem_type| {
                quote! { mettail_runtime::HashMapLit<#elem_type, #elem_type> }
            })
        } else if matches!(collection_kind, CollectionCategory::Pathmap(_)) {
            // A PathMap's mode carries set/map optionality once. Its declared
            // element supplies both homogeneous roles, never Option<element>.
            collection_value_elem(native_type)
                .or_else(|| elem_type.map(|e| quote! { #e }))
                .map(|elem| quote! { mettail_runtime::PathMapLit<#elem, #elem> })
        } else {
            Some(quote! { #native_type })
        }
    } else {
        elem_type.map(|elem_type| match collection_kind {
            CollectionCategory::List(_) => quote! { Vec<#elem_type> },
            CollectionCategory::Bag(_) => quote! { mettail_runtime::HashBag<#elem_type> },
            CollectionCategory::Map(_) => {
                quote! { mettail_runtime::HashMapLit<#elem_type, #elem_type> }
            },
            CollectionCategory::Set(_) => quote! { mettail_runtime::HashSetLit<#elem_type> },
            CollectionCategory::Pathmap(_) => {
                quote! { mettail_runtime::PathMapLit<#elem_type, #elem_type> }
            },
        })
    };
    let payload_type = payload_opt?;
    let literal_label = match collection_kind {
        CollectionCategory::List(_) => quote::format_ident!("ListLit"),
        CollectionCategory::Bag(_) => quote::format_ident!("BagLit"),
        CollectionCategory::Map(_) => quote::format_ident!("MapLit"),
        CollectionCategory::Set(_) => quote::format_ident!("SetLit"),
        CollectionCategory::Pathmap(_) => quote::format_ident!("PathmapLit"),
    };
    Some(quote! { #literal_label(#payload_type) })
}

/// Return the actual emitted field type of one native or collection literal.
///
/// Capability gates need the Rust payload, not merely the declared native
/// family: explicit literal rules can choose a different field type. At macro
/// expansion time this reads exactly one variant from the existing emitter.
/// It does not generate or parse an entire enum, inspect runtime terms, resolve
/// Rust aliases, or assert that the returned type implements any trait.
/// Nonliteral constructors and missing variants return `None`.
pub(crate) fn native_variant_payload(
    category: &syn::Ident,
    label: &syn::Ident,
    language: &LanguageDef,
) -> Option<syn::Type> {
    let lang_type = language.get_type(category)?;
    let tokens = if let Some(rule) = language
        .terms
        .iter()
        .find(|rule| rule.category == *category && rule.label == *label)
    {
        if !is_literal_rule(rule) {
            return None;
        }
        generate_variant(rule, language)
    } else {
        if language
            .terms
            .iter()
            .any(|rule| rule.category == *category && is_literal_rule(rule))
        {
            return None;
        }
        if lang_type.collection_kind.is_some() {
            collection_literal_variant(category, language)?
        } else {
            native_literal_variant(lang_type.native_type.as_ref()?)
        }
    };
    let variant = syn::parse2::<syn::Variant>(tokens).ok()?;
    if variant.ident != *label {
        return None;
    }
    match variant.fields {
        syn::Fields::Unnamed(fields) if fields.unnamed.len() == 1 => {
            fields.unnamed.into_iter().next().map(|field| field.ty)
        },
        _ => None,
    }
}

/// Rust type for a literal rule's single field (Integer, Boolean, StringLiteral, FloatLiteral).
fn literal_payload_type(
    kind: NonTerminalKind,
    category: &syn::Ident,
    language: &LanguageDef,
) -> TokenStream {
    let native_type_for_category = || {
        language
            .types
            .iter()
            .find(|t| t.name == *category)
            .and_then(|t| t.native_type.as_ref())
    };
    match kind {
        NonTerminalKind::Integer => {
            if let Some(native_type) = native_type_for_category() {
                quote! { #native_type }
            } else {
                quote! { i32 }
            }
        },
        NonTerminalKind::Boolean => quote! { bool },
        NonTerminalKind::StringLiteral => quote! { std::string::String },
        NonTerminalKind::FloatLiteral => {
            if let Some(native_type) = native_type_for_category() {
                match NativeType::from_syn_type(native_type) {
                    NativeType::Float32 => quote! { mettail_runtime::CanonicalFloat32 },
                    _ => quote! { mettail_runtime::CanonicalFloat64 },
                }
            } else {
                quote! { mettail_runtime::CanonicalFloat64 }
            }
        },
        _ => quote! { std::string::String }, // fallback for str/other
    }
}

/// The exact variant tokens this module writes for `rule` into the generated
/// `ast_enums.rs`.
///
/// ★ #139: exists so the positional gate's cells
/// (`gen/runtime/wpda_codegen/binder.rs`) can assert the DEFINITION against the
/// CONSTRUCTION on the same rule, at the generator, on token streams — with no
/// build of the generated crate. It is the same entry point the enum emitter
/// uses, not a re-derivation of it, so a cell cannot pass against a variant that
/// is never written.
pub(crate) fn variant_tokens_for_rule(rule: &GrammarRule, language: &LanguageDef) -> TokenStream {
    generate_variant(rule, language)
}

fn generate_variant(rule: &GrammarRule, language: &LanguageDef) -> TokenStream {
    let label = &rule.label;

    // Check if this rule uses new syntax (term_context)
    if let Some(ref term_context) = rule.term_context {
        return generate_variant_from_term_context(
            label,
            term_context,
            rule.syntax_pattern.as_deref(),
            language,
            &rule.category,
        );
    }

    // Check if this rule has bindings (old syntax)
    if !rule.bindings.is_empty() {
        // This constructor has binders - generate Scope type
        return generate_binder_variant(rule);
    }

    // Count non-terminal and collection items (these become fields)
    #[derive(Clone)]
    enum FieldType {
        NonTerminal(syn::Ident, NonTerminalKind),
        Collection {
            coll_type: CollectionType,
            element_type: syn::Ident,
        },
    }

    let fields: Vec<FieldType> = rule
        .items
        .iter()
        .filter_map(|item| match item {
            GrammarItem::NonTerminal { ident, kind } => {
                Some(FieldType::NonTerminal(ident.clone(), *kind))
            },
            GrammarItem::Collection { coll_type, element_type, .. } => {
                Some(FieldType::Collection {
                    coll_type: coll_type.clone(),
                    element_type: element_type.clone(),
                })
            },
            GrammarItem::Binder { .. } => None, // Handled above
            _ => None,
        })
        .collect();

    if fields.is_empty() {
        // Unit variant
        quote! { #label }
    } else if fields.len() == 1 {
        match &fields[0] {
            FieldType::NonTerminal(_, kind) if kind.is_literal() => {
                // Literal rule: payload type from nonterminal kind (Integer, Boolean, StringLiteral, FloatLiteral)
                let payload_type = literal_payload_type(*kind, &rule.category, language);
                quote! { #label(#payload_type) }
            },
            FieldType::NonTerminal(_, NonTerminalKind::Var) => {
                // Special case: Var field - always use OrdVar
                quote! { #label(mettail_runtime::OrdVar) }
            },
            FieldType::NonTerminal(ident, _) => {
                // Single non-terminal field
                quote! { #label(std::sync::Arc<#ident>) }
            },
            FieldType::Collection { coll_type, element_type } => {
                // Single collection field
                let coll_type_ident = match coll_type {
                    CollectionType::HashBag | CollectionType::HashMap | CollectionType::PathMap => {
                        quote! { mettail_runtime::HashBag }
                    },
                    // Changed for sole-collection lane (carrier): std `HashSet` has no
                    // `BoundTerm`, `Hash` or `Ord`, and the parser action, Debug and reflect
                    // code already build `mettail_runtime::HashSetLit`. The code was:
                    // CollectionType::HashSet => quote! { std::collections::HashSet },
                    CollectionType::HashSet => quote! { mettail_runtime::HashSetLit },
                    CollectionType::Vec => quote! { Vec },
                };
                quote! { #label(#coll_type_ident<#element_type>) }
            },
        }
    } else {
        // Multiple fields - tuple variant
        let field_types: Vec<TokenStream> = fields
            .iter()
            .map(|f| match f {
                FieldType::NonTerminal(_, NonTerminalKind::Var) => {
                    quote! { mettail_runtime::OrdVar }
                },
                FieldType::NonTerminal(ident, _) => {
                    quote! { std::sync::Arc<#ident> }
                },
                FieldType::Collection { coll_type, element_type } => {
                    let coll_type_ident = match coll_type {
                        CollectionType::HashBag
                        | CollectionType::HashMap
                        | CollectionType::PathMap => {
                            quote! { mettail_runtime::HashBag }
                        },
                        CollectionType::HashSet => quote! { std::collections::HashSet },
                        CollectionType::Vec => quote! { Vec },
                    };
                    quote! { #coll_type_ident<#element_type> }
                },
            })
            .collect();

        quote! { #label(#(#field_types),*) }
    }
}

/// Generate the AST variant for a rule written in judgement (`term_context`) form.
///
/// ★ Task #139 — the field ORDER is not decided here. It comes from
/// [`crate::gen::capture::field_layout`], the ONE derivation shared with the
/// construction site (`gen/runtime/wpda_codegen/binder.rs::emit_binder_action_entry`,
/// which emits `Cat::Label(field_names…, scope)`). This function decides only
/// each slot's TYPE.
///
/// # What this replaced, and why the split is the repair
///
/// Until #139 this function walked `term_context` — the DECLARATION order —
/// while the constructor walked `syntax_pattern` — the SURFACE order. The two
/// lists were independent, and they agreed only when the author happened to
/// declare parameters in the order the surface mentions them. Two same-typed
/// parameters written the other way round —
///
/// ```text
///   Sub . a:Proc, b:Proc |- "sub" "(" b "," a ")" : Proc ;
/// ```
///
/// — made the constructor emit `Sub(Arc::new(b), Arc::new(a))` against a
/// definition `Sub(Arc<Proc>, Arc<Proc>)`: type-correct, operands transposed,
/// no diagnostic anywhere. Adding a case for the shape that was noticed would
/// have left the class intact; deriving the order from one list removes it.
///
/// The capture-bearing branch that used to sit here was already correct for
/// exactly this reason — it walked the syntax pattern. It is gone because it is
/// now the general case, not a special one.
fn generate_variant_from_term_context(
    label: &syn::Ident,
    term_context: &[TermParam],
    syntax_pattern: Option<&[SyntaxExpr]>,
    language: &LanguageDef,
    category: &syn::Ident,
) -> TokenStream {
    let layout = field_layout(term_context, syntax_pattern);
    let mut fields: Vec<TokenStream> = Vec::new();
    for slot in &layout.slots {
        match (&slot.source, slot.optional) {
            // L9-3: a `v@Tok` capture is the matched token's TEXT, extracted by
            // the walker via `as_token_text()` and carried inertly as a bare
            // `String` — no `Arc`/`Box`, because a capture is plain text.
            (FieldSlotSource::TokenText { .. }, false) => {
                fields.push(quote! { std::string::String })
            },
            (FieldSlotSource::TokenText { .. }, true) => {
                fields.push(quote! { Option<std::string::String> })
            },
            // L9-4: a `*flt(…)` guest body is an opaque `Arc<FltNode>` leaf.
            (FieldSlotSource::GuestBody { .. }, optional) => {
                let field = quote! { std::sync::Arc<mettail_runtime::FltNode> };
                fields.push(if optional {
                    quote! { Option<#field> }
                } else {
                    field
                });
            },
            (FieldSlotSource::Param(param), false) => {
                fields.extend(required_param_field(param, language, category))
            },
            (FieldSlotSource::Param(param), true) => fields.extend(optional_param_field(param)),
        }
    }

    if fields.is_empty() {
        // Unit variant
        quote! { #label }
    } else if fields.len() == 1 {
        let field = &fields[0];
        quote! { #label(#field) }
    } else {
        quote! { #label(#(#fields),*) }
    }
}

/// The field type of a term-context parameter declared OUTSIDE any `#opt(…)`
/// group. Empty when the parameter contributes no field — an abstraction whose
/// declared type is not an arrow has no codomain to put in the `Scope`, so there
/// is nothing to emit.
fn required_param_field(
    param: &TermParam,
    language: &LanguageDef,
    category: &syn::Ident,
) -> Vec<TokenStream> {
    match param {
        TermParam::Simple { ty, .. } => {
            vec![type_expr_to_field_type(ty, Some((language, category)))]
        },
        // Single abstraction `^x.p:[A -> B]` → `Scope<Binder<String>, Arc<B>>`.
        TermParam::Abstraction { ty, .. } => match ty {
            TypeExpr::Arrow { codomain, .. } => {
                let body_type = type_expr_to_rust_type(codomain);
                vec![quote! {
                    mettail_runtime::Scope<mettail_runtime::Binder<String>, std::sync::Arc<#body_type>>
                }]
            },
            _ => Vec::new(),
        },
        // Multi-abstraction `^[xs].p:[Name* -> B]` → `Scope<Vec<Binder<String>>, Arc<B>>`.
        TermParam::MultiAbstraction { ty, .. } => match ty {
            TypeExpr::Arrow { codomain, .. } => {
                let body_type = type_expr_to_rust_type(codomain);
                vec![quote! {
                    mettail_runtime::Scope<Vec<mettail_runtime::Binder<String>>, std::sync::Arc<#body_type>>
                }]
            },
            _ => Vec::new(),
        },
        // Phase 2D (predicated types, 2026-04-08): a positional
        // `mettail_runtime::BehavioralPred` carrying the per-instance behavioral
        // predicate parsed at source-parse time by the language-generic
        // `mettail_prattail::parser::predicate::PredicateParser` (Phase 1B).
        //
        // The field is passive runtime data used for shape dispatch, display,
        // and hash-consing — not for runtime evaluation. At run time the
        // predicate is enforced host-side at COMM (RSpace matching, a Rholang
        // `where` guard, or a `RhoNativeJoin`) for Rho-backed languages, or
        // evaluated by `mettail_runtime::evaluate_pred_with_bindings` for WPDA
        // refinement guards (§8 of `docs/design/predicated-types.md`). The
        // legacy Ascent JOIN-clause lowering was retired in P6.
        TermParam::GuardBody { .. } => vec![quote! { mettail_runtime::BehavioralPred }],
        // `field_layout` flattens opt-groups into one slot per inner parameter,
        // so an `Optional` never arrives as a slot source.
        TermParam::Optional { .. } => Vec::new(),
    }
}

/// The field type of a term-context parameter declared INSIDE an `#opt(…)`
/// group: each inner parameter contributes its own `Option<T>` field (separate,
/// not a tuple). At runtime, when the syntax-pattern opt block matches, the
/// action populates each `Option` with `Some(…)`; when absent, each is `None`.
/// Nested `Optional` flattens — the engine never produces `Some(Some(…))`.
///
/// ⚠ These types are pinned to what `binder.rs`'s `ActionArgKind::Optional` arm
/// actually constructs, which is `Option<Arc<Cat>>` for a term slot
/// (`binder.rs`'s `into_term::<#cat_id>().map(std::sync::Arc::new)`). A
/// `type_expr_to_field_type` here would render a native-typed parameter as a
/// bare `Option<i64>` and disagree with that construction.
fn optional_param_field(param: &TermParam) -> Vec<TokenStream> {
    match param {
        TermParam::Simple { ty, .. } => {
            // `Ident` is a builtin token class, not a generated semantic
            // category.  The optional action path therefore yields the same
            // exact `Option<String>` carrier as its required sibling; wrapping
            // it as `Option<Arc<Ident>>` invents a nonexistent AST type and
            // disagrees with `ActionArgKind::IdentText`.
            if let TypeExpr::Base(ident) = ty {
                if NonTerminalKind::classify(&ident.to_string()) == NonTerminalKind::Ident {
                    return vec![quote! { Option<std::string::String> }];
                }
            }
            let inner_ty = type_expr_to_rust_type(ty);
            // Phase 4 #3 (2026-05-12): collections / maps inside Optional emit
            // `Option<Vec<T>>` / `Option<HashBag<T>>` / `Option<HashSet<T>>` /
            // `Option<HashMapLit<K,V>>` — NOT boxed. Matches the top-level
            // Class-2 convention (bare container, no Box). Container types are
            // already heap-allocated so Box is redundant.
            match ty {
                TypeExpr::Collection { .. } | TypeExpr::Map { .. } => {
                    vec![quote! { Option<#inner_ty> }]
                },
                _ => vec![quote! { Option<std::sync::Arc<#inner_ty>> }],
            }
        },
        TermParam::Abstraction { ty, .. } => match ty {
            TypeExpr::Arrow { codomain, .. } => {
                let body = type_expr_to_rust_type(codomain);
                vec![
                    quote! { Option<mettail_runtime::Scope<mettail_runtime::Binder<String>, std::sync::Arc<#body>>> },
                ]
            },
            _ => Vec::new(),
        },
        TermParam::MultiAbstraction { ty, .. } => match ty {
            TypeExpr::Arrow { codomain, .. } => {
                let body = type_expr_to_rust_type(codomain);
                vec![
                    quote! { Option<mettail_runtime::Scope<Vec<mettail_runtime::Binder<String>>, std::sync::Arc<#body>>> },
                ]
            },
            _ => Vec::new(),
        },
        TermParam::GuardBody { .. } => vec![quote! { Option<mettail_runtime::BehavioralPred> }],
        // `field_layout` flattens nested opt-groups, so this is unreachable; it
        // is written as the same flatten rather than as an `unreachable!`.
        TermParam::Optional { params } => params.iter().flat_map(optional_param_field).collect(),
    }
}

fn generate_binder_variant(rule: &GrammarRule) -> TokenStream {
    let label = &rule.label;

    // For now, support single binder binding in single body
    // Future: support multiple binders and bodies
    let (binder_idx, body_indices) = &rule.bindings[0];
    let body_idx = body_indices[0];

    // Get the binder and body categories
    // ★ #141 G5 — see `crate::gen::shape_refusal`. `generate_binder_variant`
    // returns the variant's tokens, so the refusal simply IS the variant.
    let GrammarItem::Binder { category: _binder_cat } = &rule.items[*binder_idx] else {
        return crate::gen::shape_refusal(
            label,
            "declares a binding whose binder index does not point at a binder item",
        );
    };

    let GrammarItem::NonTerminal { ident: body_cat, .. } = &rule.items[body_idx] else {
        return crate::gen::shape_refusal(
            label,
            "declares a binding whose body index does not point at a non-terminal item",
        );
    };

    let mut fields = Vec::new();

    for (i, item) in rule.items.iter().enumerate() {
        if i == *binder_idx {
            // Skip the binder - it's part of the Scope
            continue;
        }

        if i == body_idx {
            // This is the body - generate Scope
            fields.push(quote! {
                mettail_runtime::Scope<mettail_runtime::Binder<String>, std::sync::Arc<#body_cat>>
            });
        } else {
            // Regular field (comes before or after, but not binder or body)
            match item {
                GrammarItem::NonTerminal { kind: NonTerminalKind::Var, .. } => {
                    fields.push(quote! { mettail_runtime::Var<String> });
                },
                GrammarItem::NonTerminal { ident: cat, .. } => {
                    fields.push(quote! { std::sync::Arc<#cat> });
                },
                GrammarItem::Collection { coll_type, element_type, .. } => {
                    // Collection becomes a field with the appropriate collection type
                    let coll_type_ident = match coll_type {
                        CollectionType::HashBag
                        | CollectionType::HashMap
                        | CollectionType::PathMap => {
                            quote! { mettail_runtime::HashBag }
                        },
                        CollectionType::HashSet => quote! { std::collections::HashSet },
                        CollectionType::Vec => quote! { Vec },
                    };
                    fields.push(quote! { #coll_type_ident<#element_type> });
                },
                GrammarItem::Binder { .. } => {
                    // ★ #141 G5. The binder at `binder_idx` is skipped above, so
                    // reaching here means the rule declares a SECOND binder that
                    // its single `bindings[0]` entry does not describe.
                    let _ = i;
                    return crate::gen::shape_refusal(
                        label,
                        "carries a binder item that its declared binding structure does \
                         not account for (only one binder per rule is lowered)",
                    );
                },
                GrammarItem::Terminal(_) => {
                    // Terminals don't become fields
                },
            }
        }
    }

    // Generate the variant
    quote! {
        #label(#(#fields),*)
    }
}

/// Convert TypeExpr to a Rust field type (for enum variant fields).
/// When language and category are provided, FloatLiteral uses the category's canonical float type (f32/f64).
fn type_expr_to_field_type(
    ty: &TypeExpr,
    language_category: Option<(&LanguageDef, &syn::Ident)>,
) -> TokenStream {
    if ty.contains_rewrite_alias() {
        return syn::Error::new(
            proc_macro2::Span::call_site(),
            "rewrite aliases must be normalized before field generation",
        )
        .to_compile_error();
    }
    let mut ty = ty;
    loop {
        return match ty {
            TypeExpr::RewriteAlias(_) => syn::Error::new(
                proc_macro2::Span::call_site(),
                "rewrite aliases must be normalized before field generation",
            )
            .to_compile_error(),
            TypeExpr::Base(ident) => match NonTerminalKind::classify(&ident.to_string()) {
                NonTerminalKind::Var => quote! { mettail_runtime::OrdVar },
                NonTerminalKind::Integer => quote! { i64 },
                NonTerminalKind::Boolean => quote! { bool },
                NonTerminalKind::StringLiteral => quote! { std::string::String },
                // An `Ident`-typed param is the token's TEXT, carried inertly. It is the SAME
                // Rust type as `StringLiteral` on purpose — every String-field seam (Eq/Hash/
                // Ord/subst/normalize/semantic_hash/Display) already treats it as an opaque
                // leaf, so no term operation can bind, capture, or rename it. Deliberately NOT
                // `OrdVar`: see `NonTerminalKind::Ident`'s doc for why binder semantics here
                // would let `new nth in { … }` capture a method name.
                NonTerminalKind::Ident => quote! { std::string::String },
                NonTerminalKind::FloatLiteral => language_category
                    .and_then(|(lang, cat)| {
                        lang.types
                            .iter()
                            .find(|t| t.name == *cat)
                            .and_then(|t| t.native_type.as_ref())
                    })
                    .map(|native_type| match NativeType::from_syn_type(native_type) {
                        NativeType::Float32 => quote! { mettail_runtime::CanonicalFloat32 },
                        _ => quote! { mettail_runtime::CanonicalFloat64 },
                    })
                    .unwrap_or_else(|| quote! { mettail_runtime::CanonicalFloat64 }),
                NonTerminalKind::Category => quote! { std::sync::Arc<#ident> },
            },
            TypeExpr::Collection { coll_type, element } => {
                let elem_type = type_expr_to_rust_type(element);
                match coll_type {
                    CollectionType::HashBag | CollectionType::HashMap | CollectionType::PathMap => {
                        quote! { mettail_runtime::HashBag<#elem_type> }
                    },
                    // Changed for sole-collection lane (carrier): std `HashSet` has no
                    // `BoundTerm`, `Hash` or `Ord`, and the parser action, Debug and reflect
                    // code already build `mettail_runtime::HashSetLit`. The code was:
                    // CollectionType::HashSet => quote! { std::collections::HashSet<#elem_type> },
                    CollectionType::HashSet => quote! { mettail_runtime::HashSetLit<#elem_type> },
                    CollectionType::Vec => quote! { Vec<#elem_type> },
                }
            },
            TypeExpr::Arrow { .. } => {
                // Arrow types in simple params shouldn't happen, but handle gracefully
                quote! { Box<dyn std::any::Any> }
            },
            TypeExpr::MultiBinder(inner) => {
                // MultiBinder in simple context: Vec<T>
                let inner_type = type_expr_to_rust_type(inner);
                quote! { Vec<#inner_type> }
            },
            TypeExpr::Refined { base, .. } => {
                ty = base;
                continue;
            },
            TypeExpr::Map { key, value } => {
                // Phase 4 #5b (2026-05-12): Map binder slot. Lower to
                // `HashMapLit<K, V>` for consistency with the action body's
                // CollectionDrain materialization (which produces a
                // `HashMapLit<elem, elem>` per binder.rs::3072-3090). The
                // prior behavior — `type_expr_to_field_type(value)` →
                // `Box<#value>` for `Base` value — was incorrect: it
                // produced a Box<Proc> field that did not match the
                // materialized HashMapLit container, causing a type
                // mismatch at variant construction.
                let k = type_expr_to_rust_type(key);
                let v = type_expr_to_rust_type(value);
                quote! { mettail_runtime::HashMapLit<#k, #v> }
            },
        };
    }
}

/// Convert TypeExpr to a Rust type (for use inside Box<>, etc.)
fn type_expr_to_rust_type(ty: &TypeExpr) -> TokenStream {
    enum Task<'ty> {
        Visit(&'ty TypeExpr),
        Tokens(TokenStream),
        FinishParen(TokenStream),
    }

    let mut tasks = vec![Task::Visit(ty)];
    let mut output = TokenStream::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(TypeExpr::Base(ident)) => output.extend(quote! { #ident }),
            Task::Visit(TypeExpr::RewriteAlias(_)) => {
                return syn::Error::new(
                    proc_macro2::Span::call_site(),
                    "rewrite aliases must be normalized before type generation",
                )
                .to_compile_error()
            },
            Task::Visit(TypeExpr::Collection { coll_type, element }) => {
                output.extend(match coll_type {
                    CollectionType::HashBag | CollectionType::HashMap | CollectionType::PathMap => {
                        quote! { mettail_runtime::HashBag< }
                    },
                    CollectionType::HashSet => quote! { std::collections::HashSet< },
                    CollectionType::Vec => quote! { Vec< },
                });
                tasks.push(Task::Tokens(quote! { > }));
                tasks.push(Task::Visit(element));
            },
            Task::Visit(TypeExpr::Arrow { domain, codomain }) => {
                let outer = std::mem::take(&mut output);
                tasks.push(Task::FinishParen(outer));
                tasks.push(Task::Visit(codomain));
                tasks.push(Task::Tokens(quote! { -> }));
                tasks.push(Task::Visit(domain));
            },
            Task::Visit(TypeExpr::MultiBinder(inner)) => {
                output.extend(quote! { Vec< });
                tasks.push(Task::Tokens(quote! { > }));
                tasks.push(Task::Visit(inner));
            },
            Task::Visit(TypeExpr::Refined { base, .. }) => tasks.push(Task::Visit(base)),
            Task::Visit(TypeExpr::Map { key, value }) => {
                output.extend(quote! { mettail_runtime::HashMapLit< });
                tasks.push(Task::Tokens(quote! { > }));
                tasks.push(Task::Visit(value));
                tasks.push(Task::Tokens(quote! { , }));
                tasks.push(Task::Visit(key));
            },
            Task::Tokens(tokens) => output.extend(tokens),
            Task::FinishParen(mut outer) => {
                outer.extend(std::iter::once(TokenTree::Group(Group::new(
                    Delimiter::Parenthesis,
                    output,
                ))));
                output = outer;
            },
        }
    }
    output
}

#[cfg(test)]
#[path = "../../../tests/support/type_expr_emit_recursive_oracle.rs"]
mod recursive_oracle;

#[cfg(test)]
mod native_payload_tests {
    use super::*;
    use quote::{format_ident, ToTokens};

    fn actual_payload(
        language: &LanguageDef,
        category: &syn::Ident,
        label: &syn::Ident,
    ) -> syn::Type {
        let file = syn::parse2::<syn::File>(generate_ast_enums(language))
            .expect("production enum tokens parse");
        let variant = file
            .items
            .into_iter()
            .find_map(|item| match item {
                syn::Item::Enum(item) if item.ident == *category => item
                    .variants
                    .into_iter()
                    .find(|variant| variant.ident == *label),
                _ => None,
            })
            .expect("actual emitted variant");
        let syn::Fields::Unnamed(fields) = variant.fields else {
            panic!("one native payload");
        };
        assert_eq!(fields.unnamed.len(), 1);
        fields.unnamed.into_iter().next().expect("sole field").ty
    }

    fn check(language: &LanguageDef, category: &str, label: &syn::Ident, expected: &str) {
        let category = format_ident!("{}", category);
        let payload = native_variant_payload(&category, label, language).expect("native metadata");
        assert_eq!(
            payload.to_token_stream().to_string(),
            actual_payload(language, &category, label)
                .to_token_stream()
                .to_string()
        );
        let expected: syn::Type = syn::parse_str(expected).expect("expected Rust type");
        assert_eq!(payload.to_token_stream().to_string(), expected.to_token_stream().to_string());
    }

    #[test]
    fn auto_native_metadata_matches_normalized_and_qualified_payloads() {
        for (native, expected) in [
            ("str", "std::string::String"),
            ("String", "std::string::String"),
            ("f32", "mettail_runtime::CanonicalFloat32"),
            ("f64", "mettail_runtime::CanonicalFloat64"),
            ("foreign::i64", "foreign::i64"),
            ("foreign::UserBigInt", "foreign::UserBigInt"),
            ("mettail_runtime::CanonicalBigInt", "mettail_runtime::CanonicalBigInt"),
            ("Vec<u8>", "Vec<u8>"),
        ] {
            let language: LanguageDef = syn::parse_str(&format!(
                "name: PayloadFixture, types {{ ![{native}] as Atom }}, terms {{}}, equations {{}}, rewrites {{}},"
            )).expect("native fixture");
            let native: syn::Type = syn::parse_str(native).expect("native type");
            let label = generate_literal_label(&native);
            check(&language, "Atom", &label, expected);
            // Exact pre-extraction auto-variant token recipe.
            let payload_type = match NativeType::from_syn_type(&native) {
                NativeType::Str => quote! { std::string::String },
                NativeType::Float64 => quote! { mettail_runtime::CanonicalFloat64 },
                NativeType::Float32 => quote! { mettail_runtime::CanonicalFloat32 },
                _ => quote! { #native },
            };
            assert_eq!(
                native_literal_variant(&native).to_string(),
                quote! { #label(#payload_type) }.to_string()
            );
        }
    }

    #[test]
    fn explicit_literal_metadata_uses_actual_old_and_new_emitters() {
        for (declaration, kind, new_expected, old_expected) in [
            ("Atom", "Integer", "i64", "i32"),
            ("![u32] as Atom", "Integer", "i64", "u32"),
            ("![i64] as Atom", "Boolean", "bool", "bool"),
            (
                "![i64] as Atom",
                "FloatLiteral",
                "mettail_runtime::CanonicalFloat64",
                "mettail_runtime::CanonicalFloat64",
            ),
            (
                "![f32] as Atom",
                "FloatLiteral",
                "mettail_runtime::CanonicalFloat32",
                "mettail_runtime::CanonicalFloat32",
            ),
            ("Atom", "StringLiteral", "std::string::String", "std::string::String"),
        ] {
            let mut language: LanguageDef = syn::parse_str(&format!(
                "name: ExplicitPayload, types {{ {declaration} }}, terms {{ Lit . n:{kind} |- n : Atom; }}, equations {{}}, rewrites {{}},"
            )).expect("explicit literal fixture");
            assert!(is_literal_rule(&language.terms[0]));
            let label = format_ident!("Lit");
            check(&language, "Atom", &label, new_expected);
            // Keep the same legacy item but select its existing old-syntax
            // emitter: this intentionally exposes the i32/i64 distinction.
            language.terms[0].term_context = None;
            language.terms[0].syntax_pattern = None;
            check(&language, "Atom", &label, old_expected);
            if let Some(native) = &language.types[0].native_type {
                let automatic = generate_literal_label(native);
                if automatic != label {
                    assert!(native_variant_payload(&format_ident!("Atom"), &automatic, &language)
                        .is_none());
                }
            }
        }
    }

    #[test]
    fn collection_metadata_preserves_synthesis_and_pathmap_override() {
        let mut language = crate::gen::collection_literal_language_for_tests();
        for (category, label) in [
            ("List", "ListLit"),
            ("Bag", "BagLit"),
            ("Set", "SetLit"),
            ("Map", "MapLit"),
            ("Pathmap", "PathmapLit"),
        ] {
            let category = format_ident!("{}", category);
            let label = format_ident!("{}", label);
            let payload =
                native_variant_payload(&category, &label, &language).expect("collection metadata");
            assert_eq!(
                payload.to_token_stream().to_string(),
                actual_payload(&language, &category, &label)
                    .to_token_stream()
                    .to_string()
            );
        }
        for (category, label, expected) in [
            ("List", "ListLit", "Vec<Proc>"),
            ("Bag", "BagLit", "mettail_runtime::HashBag<Proc>"),
            ("Set", "SetLit", "mettail_runtime::HashSetLit<Proc>"),
            ("Map", "MapLit", "mettail_runtime::HashMapLit<Proc,Proc>"),
            ("Pathmap", "PathmapLit", "mettail_runtime::PathMapLit<Proc,Proc>"),
        ] {
            language
                .types
                .iter_mut()
                .find(|ty| ty.name == category)
                .expect("collection category")
                .native_type = None;
            check(&language, category, &format_ident!("{}", label), expected);
        }
        language
            .types
            .iter_mut()
            .find(|ty| ty.name == "Pathmap")
            .expect("Pathmap category")
            .native_type = Some(syn::parse_quote!(foreign::Carrier<Proc, Option<Proc>>));
        check(
            &language,
            "Pathmap",
            &format_ident!("PathmapLit"),
            "mettail_runtime::PathMapLit<Proc,Proc>",
        );
    }

    #[test]
    fn native_metadata_refuses_nonliteral_and_missing_variants() {
        let language: LanguageDef = syn::parse_str(
            "name: NonLiteral, types { Proc }, terms { Zero . |- \"zero\" : Proc; Wrap . p:Proc |- \"wrap\" p : Proc; }, equations {}, rewrites {},"
        ).expect("nonliteral fixture");
        for label in [
            format_ident!("Zero"),
            format_ident!("Wrap"),
            generate_var_label(&format_ident!("Proc")),
            format_ident!("Missing"),
        ] {
            assert!(native_variant_payload(&format_ident!("Proc"), &label, &language).is_none());
        }
        assert!(native_variant_payload(
            &format_ident!("Missing"),
            &format_ident!("Zero"),
            &language
        )
        .is_none());
    }
}
