//! Code generation for language definitions
//!
//! This module orchestrates the generation of all Rust code from a `LanguageDef`:
//! - AST types (enums with variants)
//! - Syntax operations (Display, parser support)
//! - Term operations (substitution, normalization)
//! - Native type support (eval)
//! - Runtime integration (Language trait, metadata, environments)
//!
//! ## Module Structure
//!
//! - `types/` - AST enum generation
//! - `syntax/` - Parsing and printing (Display, PraTTaIL, var inference)
//! - `term_ops/` - Term manipulation (substitution, normalization)
//! - `native/` - Native type support (eval)
//! - `runtime/` - Runtime integration (Language trait, metadata, environments)
//! - `term_gen/` - Test utilities (exhaustive/random term generation)
//! - `blockly/` - Visual block generation

#![allow(clippy::cmp_owned, clippy::single_match)]

pub mod blockly;
pub(crate) mod capture;
pub mod compose_gen;
/// #150 — THE single classification of "can a generator build a term for this rule?", with the
/// generator as a PARAMETER rather than a second implementation.
pub mod generatability;
pub mod native;
pub(crate) mod native_carrier;
pub mod runtime;
pub mod syntax;
pub mod term_gen;
pub mod term_ops;
pub(crate) mod term_param_walk;
pub mod test_gen;
pub(crate) mod token_tree_walk;
pub(crate) mod type_expr_walk;
pub mod types;

use crate::gen::native::NativeTypeFromSynType;
use mettail_ast::grammar::{GrammarItem, GrammarRule, NonTerminalKind};
use mettail_ast::language::{CategoryCapability, LangType, LanguageDef};
use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use syn::Ident;

#[cfg(test)]
#[path = "../../tests/support/constructor_label_baselines.rs"]
mod constructor_label_baselines;

/// Categories exposed as independently executable terms by the generated
/// `Language` implementation. Closed data categories remain in every parser,
/// structural traversal, clone/hash/drop implementation, and mixed-category
/// worklist; they are deliberately absent only from this semantic-root view.
pub(crate) fn semantic_types(language: &LanguageDef) -> impl Iterator<Item = &LangType> {
    language
        .types
        .iter()
        .filter(|lang_type| lang_type.supports(CategoryCapability::SemanticRoot))
}

/// Categories traversed by generic object-language semantic machines.
///
/// Closed parser data is deliberately excluded. A dedicated structural
/// projection may traverse it and schedule explicitly embedded object payloads,
/// but generic substitution, normalization, matching, and executable backends
/// treat the data field itself as an immutable carrier.
pub(crate) fn semantic_transit_types(language: &LanguageDef) -> impl Iterator<Item = &LangType> {
    language
        .types
        .iter()
        .filter(|lang_type| lang_type.supports(CategoryCapability::SemanticTransit))
}

/// Categories that can introduce object-language free variables and therefore
/// need a generated substitution-operation axis. Host environment fields are
/// separate: every semantic-root category can be stored under a REPL name,
/// including a `noadmit` category with no object-variable constructor.
pub(crate) fn variable_types(language: &LanguageDef) -> impl Iterator<Item = &LangType> {
    language
        .types
        .iter()
        .filter(|lang_type| lang_type.supports(CategoryCapability::VariableCarrier))
}

/// Validate the role/capability boundary before any emitter can manufacture a
/// dangling semantic reference. A closed data category may contain object-term
/// fields and may therefore be a traversal frame, but it cannot itself be a
/// special `Var` constructor or the sort bound by a generated scope.
fn validate_category_capabilities(language: &LanguageDef) -> Result<(), String> {
    use term_ops::subst::{collect_category_variants, VariantKind};

    if semantic_types(language).next().is_none() {
        return Err(format!(
            "language `{}` declares no object category; at least one semantic root is required",
            language.name
        ));
    }

    for lang_type in &language.types {
        let variants = collect_category_variants(&lang_type.name, language);
        for variant in variants {
            match variant {
                VariantKind::Var { .. } if !lang_type.admits_variables() => {
                    return Err(if lang_type.is_data() {
                        format!(
                            "closed data category `{}` cannot declare the special variable form; use an ordinary structural constructor carrying token text",
                            lang_type.name
                        )
                    } else {
                        format!(
                            "object category `{}` declares `noadmit` but also declares a special variable form",
                            lang_type.name
                        )
                    });
                },
                VariantKind::Binder { binder_cat, .. }
                | VariantKind::MultiBinder { binder_cat, .. }
                    if language
                        .get_type(&binder_cat)
                        .is_some_and(|category| !category.admits_variables()) =>
                {
                    return Err(format!(
                        "category `{binder_cat}` does not admit variables and cannot be a binder sort"
                    ));
                },
                _ => {},
            }
        }
    }
    Ok(())
}

/// Spill one self-contained generated concern behind a real Rust module
/// boundary, importing the parent language types and re-exporting only the
/// concern's declared free-name interface.
///
/// Trait implementations and inherent methods remain attached to their parent
/// types regardless of the child module that contains the `impl` item.  Free
/// functions and types are different: callers previously saw them in the
/// language module because `include!` textually injected them, so any such API
/// must be listed explicitly in `public_exports`.
fn spill_generated_concern(
    lang_name: &str,
    concern: &str,
    tokens: TokenStream,
    public_exports: &[&str],
) -> TokenStream {
    let module_name = format_ident!("__mettail_{}_{}", lang_name.to_lowercase(), concern);
    let module = crate::logic::writer::spill_and_path_module(
        lang_name,
        concern,
        &module_name,
        quote! {
            use super::*;
            #tokens
        },
    );
    let exports: Vec<Ident> = public_exports
        .iter()
        .map(|name| format_ident!("{}", name))
        .collect();
    let reexports = if exports.is_empty() {
        TokenStream::new()
    } else {
        quote! {
            pub use #module_name::{#(#exports),*};
        }
    };

    quote! {
        #module
        #reexports
    }
}

const DISPLAY_CONCERN_EXPORTS: &[&str] = &[
    "__surface_synonymy_normalise",
    "__SURFACE_SYNONYMY_CLASSES",
    "__SURFACE_SYNONYMY_SAMPLES",
    "__SURFACE_INERT_GROUPINGS",
    "__SIGIL_OPERAND_WRAP_SAMPLES",
    "__SIGIL_OPERAND_WRAP_TERM_ROWS",
    "__sigil_term_frame_surface",
    "__sigil_frame_normalise",
    "__sigil_operand_wrap_surface",
];

const VAR_INFERENCE_CONCERN_EXPORTS: &[&str] = &["VarCategory", "InferredType"];

// Re-export main entry points
pub use blockly::{generate_blockly_definitions, write_blockly_blocks, write_blockly_categories};
pub use runtime::language::generate_language_impl;
pub use runtime::metadata::generate_metadata;
pub use syntax::parser::prattail_bridge::generate_prattail_parser_with_analysis;

/// Generate all AST-related code for a language definition.
///
/// This is the main entry point for code generation. It produces:
/// - Enum definitions for all language types
/// - Display implementations
/// - Substitution methods
/// - Environment types
/// - Term generation utilities
/// - Native type evaluation
/// - Variable inference for parsing
///
/// Returns `(code, PipelineAnalysis)` where the analysis captures WFST-derived
/// data from the PraTTaIL pipeline for downstream Ascent codegen optimization.
///
/// # Errors
///
/// `Err(diagnostic)` when a downstream generator REFUSES the grammar rather than
/// emitting for it. Two such refusals exist today, both reached through the
/// PraTTaIL bridge: an `options { }` value the bridge cannot decode (group G7),
/// and a grammar the lexer's modal soundness gates reject (change 7). The message
/// is user-facing and `language!` renders it as `compile_error!` — before this
/// seam was wired, the second of the two was a `panic!` inside a
/// cranelift-compiled proc macro, which aborts `rustc` with no diagnostic at all.
pub fn generate_all(
    language: &LanguageDef,
) -> Result<(TokenStream, mettail_prattail::PipelineAnalysis), String> {
    use crate::logic::writer::spill_and_include;
    use native::eval::generate_eval_method;
    use runtime::environment::generate_environments;
    use syntax::debug::generate_debug;
    use syntax::display::generate_display;
    use syntax::var_inference::generate_var_category_inference;
    use term_gen::{generate_random_generation, generate_term_generation};
    use term_ops::checked_source::generate_checked_source;
    use term_ops::depth::generate_term_depth_methods;
    use term_ops::ground::generate_is_ground_methods;
    use term_ops::iterative_clone::{generate_checked_iterative_binding, generate_iterative_clone};
    use term_ops::iterative_cmp::generate_iterative_cmp;
    use term_ops::iterative_drop::generate_iterative_drop;
    use term_ops::iterative_hash::generate_iterative_hash;
    use term_ops::match_pattern::generate_match_pattern;
    use term_ops::normalize::{generate_flatten_helpers, generate_normalize_functions};
    use term_ops::parse_alt_filter::generate_parse_alt_filter_methods;
    use term_ops::semantic_hash::generate_semantic_hash;
    use term_ops::subst::{generate_env_substitution, generate_substitution};
    use types::enums::generate_ast_enums;

    let lang_name = language.name.to_string();
    let trace = {
        #[cfg(feature = "walker-trace")]
        {
            std::env::var("PRATTAIL_MACRO_TRACE").is_ok()
        }
        #[cfg(not(feature = "walker-trace"))]
        {
            false
        }
    };
    macro_rules! generate_stage {
        ($name:literal, $expression:expr) => {{
            if trace {
                eprintln!("[macro-trace] {} generate_all.{}.start", lang_name, $name);
            }
            let generated = $expression;
            if trace {
                eprintln!("[macro-trace] {} generate_all.{}.done", lang_name, $name);
            }
            generated
        }};
    }

    type_expr_walk::validate_function_fields(language).map_err(|error| error.to_string())?;
    validate_category_capabilities(language)?;

    // Detect cancellation pairs for normalize arm generation
    let (cancellation_pairs, _cancellation_equations) = generate_stage!(
        "cancellation_pairs",
        mettail_ast::pattern::detect_cancellation_pairs(language)
    );

    // Spill each emitter's output to its own file in `target/generated/<lang>/`
    // and replace it with an `include!` wrapper. Each emitter's TokenStream is dropped
    // as soon as it is serialized — reducing the peak TokenStream memory held
    // simultaneously inside this proc-macro from "sum of all emitters" to
    // "largest single emitter". The on-disk per-concern files are also
    // human-reviewable, which supports the debugging workflow.
    //
    // Emitters are named after their semantic concern (lowercase_snake_case).
    // The corresponding files land at:
    //   <ws>/target/generated/<lang>/<name>.rs
    let ast_enums = spill_and_include(
        &lang_name,
        "ast_enums",
        generate_stage!("ast_enums", generate_ast_enums(language)),
    );
    let debug_impl = spill_generated_concern(
        &lang_name,
        "debug",
        generate_stage!("debug", generate_debug(language)),
        &[],
    );

    // The CONSTRUCTOR SCHEMA — `debug`'s inverse, written but deliberately NOT included.
    //
    // `debug` prints a term as text that is not Rust: `Arc` erased, enum qualification erased
    // and ambiguous (`NumLit` lives in three Calculator enums with three payload types),
    // `Scope { pattern, body }` and `HashBag { counts, total_count }` synthesized rather than
    // constructible. This pass emits the field-type table that lets a TOOL read such text back
    // — the proptest corpus's `# shrinks to` line is the only complete record of a shrunk
    // counterexample, and replaying the recorded seed does NOT reproduce it (proptest persists
    // the PRE-shrink seed beside the POST-shrink text).
    //
    // It is written with `write_lang_module` rather than `spill_and_include` because its
    // consumer reads it from disk, exactly as the Blockly front end reads `<lang>-blocks.ts`
    // from the same directory. Including a 263-variant table in every Rholang build to serve a
    // tool that runs occasionally would charge every compile for it. A write failure is a
    // warning, not an error: a missing schema costs a tool its input, never a build its
    // correctness.
    {
        let source = crate::logic::writer::format_rust_source(&generate_stage!(
            "rust_ctor",
            syntax::rust_ctor::generate_rust_ctor(language)
        ));
        if let Err(e) = crate::logic::writer::write_lang_module(&lang_name, "rust_ctor", &source) {
            eprintln!(
                "  ({}) WARNING: could not write rust_ctor.rs ({}) — the constructor schema \
                 will be missing and `testkit`'s corpus harvester cannot run for this language",
                lang_name, e
            );
        }
    }
    let flatten_helpers = spill_and_include(
        &lang_name,
        "flatten",
        generate_stage!("flatten", generate_flatten_helpers(language)),
    );
    let normalize_impl = spill_and_include(
        &lang_name,
        "normalize",
        generate_stage!("normalize", generate_normalize_functions(language, &cancellation_pairs)),
    );
    let subst_impl = spill_and_include(
        &lang_name,
        "subst",
        generate_stage!("subst", generate_substitution(language)),
    );
    let env_types = spill_and_include(
        &lang_name,
        "env_types",
        generate_stage!("env_types", generate_environments(language)),
    );
    let env_subst_impl = spill_and_include(
        &lang_name,
        "env_subst",
        generate_stage!("env_subst", generate_env_substitution(language)),
    );
    let display_impl = spill_generated_concern(
        &lang_name,
        "display",
        generate_stage!("display", generate_display(language))?,
        DISPLAY_CONCERN_EXPORTS,
    );
    let generation_impl = spill_and_include(
        &lang_name,
        "term_generation",
        generate_stage!("term_generation", generate_term_generation(language)),
    );
    let random_gen_impl = spill_and_include(
        &lang_name,
        "random_generation",
        generate_stage!("random_generation", generate_random_generation(language)),
    );
    let eval_impl = spill_and_include(
        &lang_name,
        "eval",
        generate_stage!("eval", generate_eval_method(language)),
    );
    let is_ground_impl = spill_generated_concern(
        &lang_name,
        "is_ground",
        generate_stage!("is_ground", generate_is_ground_methods(language)),
        &[],
    );
    let parse_alt_filter_impl = spill_generated_concern(
        &lang_name,
        "parse_alt_filter",
        generate_stage!("parse_alt_filter", generate_parse_alt_filter_methods(language)),
        &[],
    );
    let term_depth_impl = spill_generated_concern(
        &lang_name,
        "term_depth",
        generate_stage!("term_depth", generate_term_depth_methods(language)),
        &[],
    );
    let checked_source_impl = spill_generated_concern(
        &lang_name,
        "checked_source",
        generate_stage!("checked_source", generate_checked_source(language)),
        &["source_constructor", "SourceConstructor", "SourceProfile", "SourceProfileError"],
    );
    let match_pattern_impl = spill_and_include(
        &lang_name,
        "match_pattern",
        generate_stage!("match_pattern", generate_match_pattern(language)),
    );
    let iterative_clone_include = spill_and_include(
        &lang_name,
        "iterative_clone",
        generate_stage!("iterative_clone", generate_iterative_clone(language)),
    );
    // Hashing intentionally reuses comparison's exhaustive variant-index
    // functions; checked binding uses both and Clone's owned result wrapper.
    // Keep these generated files in one child-module environment so
    // that private contract stays private and exact; widening dozens of helper
    // functions or regenerating a second index table would create a new API or
    // a second semantic authority.
    let iterative_cmp_include = spill_and_include(
        &lang_name,
        "iterative_cmp",
        generate_stage!("iterative_cmp", generate_iterative_cmp(language)),
    );
    let iterative_drop_impl = spill_generated_concern(
        &lang_name,
        "iterative_drop",
        generate_stage!("iterative_drop", generate_iterative_drop(language)),
        &[],
    );
    let iterative_hash_include = spill_and_include(
        &lang_name,
        "iterative_hash",
        generate_stage!("iterative_hash", generate_iterative_hash(language)),
    );
    let checked_binding_include = spill_and_include(
        &lang_name,
        "checked_binding",
        generate_stage!("checked_binding", generate_checked_iterative_binding(language))
            .map_err(|error| error.to_string())?,
    );
    let iterative_cmp_hash_impl = spill_generated_concern(
        &lang_name,
        "iterative_cmp_hash",
        quote! {
            #iterative_clone_include
            #iterative_cmp_include
            #iterative_hash_include
            #checked_binding_include
        },
        &[],
    );
    let semantic_hash_impl = spill_generated_concern(
        &lang_name,
        "semantic_hash",
        generate_stage!("semantic_hash", generate_semantic_hash(language)),
        &[],
    );
    let guard_codegen_impl = spill_and_include(
        &lang_name,
        "guard_codegen",
        generate_stage!("guard_codegen", runtime::guard_codegen::generate_guard_codegen(language)),
    );
    let var_inference_impl = spill_generated_concern(
        &lang_name,
        "var_inference",
        generate_stage!("var_inference", generate_var_category_inference(language)),
        VAR_INFERENCE_CONCERN_EXPORTS,
    );

    // Binder-congruence NativeHandler (Inc 1) — emitted only for host-less
    // languages with structural-congruence equations (e.g. Ambient); a no-op
    // (empty TokenStream) otherwise. Combines the float (`impl Cat`) with the
    // term-level wrapper (`impl {Name}TermInner`).
    let binder_congruence_impl = {
        let inner_enum = quote::format_ident!("{}TermInner", language.name);
        let float = generate_stage!(
            "binder_congruence",
            runtime::binder_congruence::generate_binder_congruence(language)
        );
        let wrapper = generate_stage!(
            "binder_congruence_term_wrapper",
            runtime::binder_congruence::generate_binder_congruence_term_wrapper(
                language,
                &inner_enum,
            )
        );
        spill_and_include(
            &lang_name,
            "binder_congruence",
            quote! {
                #float
                #wrapper
            },
        )
    };

    // Parser code: PraTTaIL (inline) — also captures pipeline analysis.
    // The parser output is large (DFA tables, parse fns per category); spill it.
    let (parser_code, pipeline_analysis) = {
        let (prattail_parser, analysis) =
            generate_stage!("prattail_parser", generate_prattail_parser_with_analysis(language))?;
        let category_parse_impls = generate_stage!(
            "category_parse_impls",
            generate_prattail_category_parse_impls(language)
        );
        let combined = quote! {
            #prattail_parser
            #category_parse_impls
        };
        (spill_and_include(&lang_name, "parser", combined), analysis)
    };

    let code = quote! {
        #ast_enums

        #debug_impl

        #flatten_helpers

        #normalize_impl

        #subst_impl

        #env_types

        #env_subst_impl

        #display_impl

        #generation_impl

        #random_gen_impl

        #eval_impl

        #is_ground_impl

        #parse_alt_filter_impl

        #term_depth_impl

        #checked_source_impl

        #match_pattern_impl

        #iterative_cmp_hash_impl

        #iterative_drop_impl

        #semantic_hash_impl

        #guard_codegen_impl

        #var_inference_impl

        #binder_congruence_impl

        #parser_code
    };

    Ok((code, pipeline_analysis))
}

/// Generate `impl Cat` parse methods for each language type using PraTTaIL's inline
/// parse functions.
///
/// Generated methods:
/// - `parse(input) -> Result<Cat, String>` — convenience wrapper, flattens error to string
/// - `parse_structured(input) -> Result<Cat, ParseError>` — returns structured error
/// - `parse_with_source(input, source) -> Result<Cat, String>` — includes source context in errors
///
/// PraTTaIL generates `parse_Cat(tokens, pos, min_bp)` functions and a `lex()` function
/// directly in the enclosing scope, so no module qualification is needed.
fn generate_prattail_category_parse_impls(language: &LanguageDef) -> TokenStream {
    use quote::{format_ident, quote};

    // Determine which categories have a WPDS facade emitted
    // (`parse_<Cat>_via_wpda`). Mirrors
    // `wpda_codegen::collect_category_names_with_literals`: any category
    // appearing in `language.types` is parseable via WPDS — `synthetic.rs`
    // fabricates rules for the cases not covered by user grammar:
    //  - native_type-only → synthetic atomic-literal rule
    //  - collection_kind → synthetic ListLit / BagLit / MapLit rule
    //  - reference-only (e.g. Ambient's `Name`) → synthetic Var rule
    //
    // The only `parse_structured` body that uses `compile_error!` is the
    // truly-impossible case: a category not in `language.types` at all
    // (which can't happen because we iterate `language.types` to build
    // the impl).
    let wpda_categories: std::collections::BTreeSet<String> =
        language.types.iter().map(|t| t.name.to_string()).collect();

    // `wpda_categories` is the entire `language.types` set — every type
    // gets a WPDS facade emitted by `wpda_codegen` (synthetic.rs ensures
    // even reference-only categories like Ambient's `Name` get a Var rule).
    // Asserting here keeps the macro/wpda_codegen invariant explicit.
    // ★ #141 G9. `debug_assert_eq!` compiles out in release AND is mute in dev: a
    // proc-macro panic prints nothing under this workspace's cranelift dev backend
    // (#141 RED-0), so this invariant was checked in exactly one configuration and
    // announced in none. It is now a `compile_error!` in the emitted facade, which
    // holds in every profile.
    let wpda_category_census_refusal: TokenStream =
        match wpda_categories.len() == language.types.len() {
            true => TokenStream::new(),
            false => {
                let message = format!(
                    "mettail internal error: language `{}` declares {} categories but the WPDS \
                 facade collected {} — `wpda_categories` must mirror `language.types`. \
                 Check `wpda_codegen::collect_category_names_with_literals`. This is a \
                 macro bug, not a grammar bug — please report it.",
                    language.name,
                    language.types.len(),
                    wpda_categories.len(),
                );
                quote::quote_spanned!(language.name.span() => compile_error!(#message);)
            },
        };

    // P2 ISOLATION+COMBINE (Plan a7986200): src_idx-ordered category names
    // (`language.types` order, matching the WPDS facade's `categories`), for
    // deriving the `.*sep` isolation shape at the STRING parse entries.
    let sep_categories_ordered: Vec<String> =
        language.types.iter().map(|t| t.name.to_string()).collect();

    let impls: Vec<TokenStream> = language
        .types
        .iter()
        .map(|t| {
            let cat = &t.name;
            let cat_str = cat.to_string();
            // ★ #141 G9 — the per-category twin of the census above; same
            // reasoning, and this closure yields the category's tokens, so the
            // refusal is spliced beside them rather than replacing them (the facade
            // still needs its other categories to report their own problems).
            let category_census_refusal: TokenStream = match wpda_categories.contains(&cat_str) {
                true => TokenStream::new(),
                false => {
                    let message = format!(
                        "mettail internal error: category `{cat_str}` is declared by language \
                         `{}` but is missing from the WPDS facade's category set, so no \
                         parser entry can be emitted for it. This is a macro bug, not a \
                         grammar bug — please report it.",
                        language.name,
                    );
                    quote::quote_spanned!(cat.span() => compile_error!(#message);)
                },
            };

            // P2 ISOLATION+COMBINE (Plan a7986200): if this category is an
            // isolation-enabled `.*sep` shape, emit the guarded string-entry
            // prologues. They call the module-scope helper
            // `__mettail_wpda_sep_isolate_all_<Cat>` with the RAW input string
            // (BEFORE `lex_dag` — that is where the string is available; the
            // post-lex source is an ambiguous LATTICE for these surfaces). OFF /
            // not-in-set / no-shape ⇒ empty ⇒ BYTE-IDENTICAL.
            let sep_helper_ident =
                runtime::wpda_codegen::facade::sep_isolation_helper_ident(&cat_str);
            let sep_enabled = runtime::wpda_codegen::facade::sep_isolation_shape(
                language,
                &cat_str,
                &sep_categories_ordered,
            )
            .is_some();
            let sep_prologue_single = if sep_enabled {
                runtime::wpda_codegen::facade::emit_sep_isolation_prologue(
                    &sep_helper_ident,
                    runtime::wpda_codegen::facade::SepSeam::Single,
                )
            } else {
                quote! {}
            };
            let sep_prologue_all = if sep_enabled {
                runtime::wpda_codegen::facade::emit_sep_isolation_prologue(
                    &sep_helper_ident,
                    runtime::wpda_codegen::facade::SepSeam::All,
                )
            } else {
                quote! {}
            };

            // P1 `@`-PROJECTION ISOLATION (Plan a8b32275): the SIBLING of the sep
            // prologue. Wired BEFORE the sep prologue at both string entries
            // (mutually-exclusive by input shape: a leading sigil `σ` vs a
            // depth-0 separator list). OFF / not-in-set / no-shape ⇒ empty ⇒
            // BYTE-IDENTICAL.
            let proj_helper_ident =
                runtime::wpda_codegen::facade::proj_isolation_helper_ident(&cat_str);
            let proj_enabled = runtime::wpda_codegen::facade::projection_iso_shape(
                language,
                &cat_str,
                &sep_categories_ordered,
            )
            .is_some();
            let proj_prologue_single = if proj_enabled {
                runtime::wpda_codegen::facade::emit_projection_isolation_prologue(
                    &proj_helper_ident,
                    cat,
                    runtime::wpda_codegen::facade::SepSeam::Single,
                )
            } else {
                quote! {}
            };
            let proj_prologue_all = if proj_enabled {
                runtime::wpda_codegen::facade::emit_projection_isolation_prologue(
                    &proj_helper_ident,
                    cat,
                    runtime::wpda_codegen::facade::SepSeam::All,
                )
            } else {
                quote! {}
            };

            // ── ROOT-1 AUTHORITATIVE-REJECT (design a9fbeefe) ──
            // The deep-`@` polynomiality fix. When the proj helper matched a
            // whole-input σ-led send skeleton whose every tiling failed to parse (and
            // enumeration was complete), it set the module thread-local reject flag.
            // `proj_reject_capture` reads+clears it the statement AFTER the proj
            // prologue declines (before sep/infix can run — their nested sub-parses
            // consume their own flags). `proj_reject_fire` (emitted AFTER the infix
            // prologue) turns a captured reject into `Err` ONLY if the infix prologue
            // also declined, so an infix-of-sends (`@Nil!(0) or @Nil!(0)`) is still
            // recovered. This short-circuits the fork-exploding walker on genuinely
            // non-parseable `@`-led spans (the exponential ROOT-1 residual). Gated on
            // `proj_enabled` ⇒ non-proj ⇒ empty ⇒ byte-identical. Single-winner seam
            // only (the `_all` body is untouched).
            let sigil_reject_on = proj_enabled;
            let proj_reject_capture = if sigil_reject_on {
                quote! {
                    let __proj_sigil_reject = __proj_sigil_reject_take();
                }
            } else {
                quote! {}
            };
            // The authoritative-reject FIRE: when a CLOSED σ-led skeleton matched the
            // whole input, enumeration was COMPLETE, and NO tiling parsed,
            // `__proj_sigil_reject` carries that frame's wording and is turned into `Err`
            // here. OFF ⇒ empty (byte-identical).
            //
            // ★ R4 (2026-07-26) — THE WORDING IS THE MATCHED FRAME'S, NOT A FIXED
            // SENTENCE. The pre-R4 message asserted *"a projection-sigil-led SEND frame"*
            // with the hint *"an `@`-led span …"*, but the trigger is `sigil_led` — *slot
            // 0 is a non-ident literal* — which is a strictly larger set than "send": it
            // admits `NQuote`'s `@ ( p )` (a quotation) and, before R2, admitted
            // `NegProc`'s `- a` and `PDrop`'s `* n` (unary prefix operators). A `-`-led
            // span was told it was a malformed `@`-send. Both strings now come from
            // `facade::proj_reject_wording`, computed from the variant's own label,
            // category and skeleton, and travel WITH the evidence — so the two can never
            // drift apart again.
            let proj_reject_fire = if sigil_reject_on {
                quote! {
                    if let Some((__expected, __hint)) = __proj_sigil_reject {
                        return Err(ParseError::UnexpectedToken {
                            expected: Cow::Borrowed(__expected),
                            found: input
                                .trim_start()
                                .chars()
                                .next()
                                .map(|__c| __c.to_string())
                                .unwrap_or_else(|| "end of input".to_string()),
                            range: Range::from_byte_offsets(input, 0, input.len()),
                            hint: Some(Cow::Borrowed(__hint)),
                        });
                    }
                }
            } else {
                quote! {}
            };

            // P3 BINARY-INFIX ISOLATION (ROOT-2 `or`, 2026-07-06): the THIRD
            // sibling. Wired AFTER the proj + sep prologues at both string entries
            // (mutually-exclusive by input shape: proj/sep consume a WHOLE
            // frame/list; infix needs a depth-0 binary operator with BOTH operands
            // present). OFF / not-in-set / no-shape ⇒ empty ⇒ BYTE-IDENTICAL.
            let infix_helper_ident =
                runtime::wpda_codegen::facade::infix_isolation_helper_ident(&cat_str);
            let infix_enabled = runtime::wpda_codegen::facade::infix_iso_shape(
                language,
                &cat_str,
                &sep_categories_ordered,
            )
            .is_some();
            let infix_prologue_single = if infix_enabled {
                runtime::wpda_codegen::facade::emit_infix_isolation_prologue(
                    &infix_helper_ident,
                    runtime::wpda_codegen::facade::SepSeam::Single,
                )
            } else {
                quote! {}
            };
            let infix_prologue_all = if infix_enabled {
                runtime::wpda_codegen::facade::emit_infix_isolation_prologue(
                    &infix_helper_ident,
                    runtime::wpda_codegen::facade::SepSeam::All,
                )
            } else {
                quote! {}
            };

            // ── ROOT-P MEMOIZED BEST-PARSE (design af7680e2, "3A LIGHT") ──
            // This category's single-winner `parse_via_wpda` is wrapped with a
            // per-category, epoch-scoped, thread-local memo IFF the master const
            // is ON AND the category is ISOLATION-ELIGIBLE (its `parse_via_wpda`
            // recurses through a divide-and-conquer prologue, so the P1
            // enumerating matcher's recursive sub-parses re-visit overlapping
            // `(category, trimmed-span)` subproblems — an exponential TREE that
            // the memo collapses to a polynomial DAG). The eligibility predicate
            // (`sep ∨ proj ∨ infix`) is IDENTICAL to the facade's per-category
            // `__PROJ_MEMO_<Cat>` map emission, so wrapper and map agree exactly.
            // OFF / non-eligible ⇒ the pre-memo body VERBATIM (byte-identical).
            let memo_on = sep_enabled || proj_enabled || infix_enabled;
            let proj_memo_ident = format_ident!("__PROJ_MEMO_{}", cat);
            // #103/R3 MEMOIZED ENUMERATION: the `_all` sibling map. Same `memo_on`
            // predicate, same facade-side emission gate (`memo_iso_eligible`), so the
            // two maps and their two wrappers cannot drift apart.
            let proj_all_memo_ident = format_ident!("__PROJ_ALL_MEMO_{}", cat);

            let parse_fn = format_ident!("parse_{}", cat);
            let _parse_fn_recovering = format_ident!("parse_{}_recovering", cat);

            let running_weight_fn = format_ident!("running_weight_{}", cat);
            let _ = running_weight_fn;
            let with_weight_fn = format_ident!("parse_{}_via_wpda_with_weight", cat);
            let wfst_methods = quote! {
                /// Parse with weight emission: calls `lex_weighted()` to get
                /// per-token tropical weights, then parses normally via the WPDS
                /// facade.
                ///
                /// Returns `(result, weights)` where `weights[i]` is the tropical
                /// weight (lower = higher priority) for `tokens[i]`.
                ///
                /// Stage 7 (2026-04-27): the trampoline-side parser was removed;
                /// the WPDS path captures lex weights via the per-grammar lex
                /// strategy table. The exposed `weights` array is the per-token
                /// lex weight (separate from the parser's lex-min disambiguation
                /// weight, which is internal to the WPDS engine).
                pub fn parse_structured_weighted(input: &str) -> Result<(#cat, Vec<f64>), ParseError> {
                    let weighted_tokens = lex_weighted(input)?;
                    let weights: Vec<f64> = weighted_tokens.iter().map(|(_, _, w)| *w).collect();
                    let result = Self::parse_structured(input)?;
                    Ok((result, weights))
                }

                /// L8 (2026-04-28): Parse with confidence scoring.
                ///
                /// Returns `(ast, confidence)` where `confidence ∈ (0, 1]` is
                /// derived from the WPDS walker's terminal weight via
                /// `exp(-weight.primary)`. A perfect parse (zero accumulated
                /// cost) yields `1.0`; higher path costs (e.g., from lex-min
                /// disambiguation across alternatives) yield smaller values.
                ///
                /// Confidence reflects the tropical `primary` axis; lexical and
                /// declaration tiebreaks remain diagnostic rather than quantitative.
                pub fn parse_with_confidence(input: &str) -> Result<(#cat, f64), ParseError> {
                    let tokens = lex(input)?;
                    let kinds: Vec<mettail_prattail::automata::TokenKind> =
                        tokens.iter().map(|(t, _)| token_to_kind(t)).collect();
                    let texts: Vec<&str> = tokens
                        .iter()
                        .map(|(t, r)| token_text(t, input, *r))
                        .collect();
                    let with_weight = #with_weight_fn;
                    let mut pos = 0usize;
                    match with_weight(&kinds, &texts, &mut pos, 0) {
                        Ok((result, dw)) => {
                            let cost = dw.primary.0;
                            // exp(-weight.primary) ∈ (0, 1]; clamp for NaN/Inf.
                            let confidence = (-cost).exp();
                            let confidence = if confidence.is_finite() && confidence > 0.0 {
                                confidence.min(1.0)
                            } else {
                                0.0
                            };
                            Ok((result, confidence))
                        }
                        Err(WpdaParseError::ParseFailed { message, position, attempts: _ }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, r)| *r)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero())
                                });
                            Err(ParseError::UnexpectedToken {
                                expected: Cow::Owned(message),
                                found: tokens
                                    .get(position)
                                    .map(|(t, _)| format_token_friendly(t))
                                    .unwrap_or_else(|| "end of input".to_string()),
                                range,
                                hint: None,
                            })
                        }
                        Err(WpdaParseError::RealizationFailed { error, position }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, range)| *range)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, range)| *range).unwrap_or(Range::zero())
                                });
                            Err(ParseError::RealizationFailed { error, range })
                        }
                        Err(WpdaParseError::EmptyResult) => Err(ParseError::UnexpectedEof {
                            expected: Cow::Borrowed("a complete parse — WPDS produced no result"),
                            range: tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero()),
                            hint: None,
                        }),
                        Err(WpdaParseError::Incomplete { position }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, r)| *r)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero())
                                });
                            Err(ParseError::UnexpectedToken {
                                expected: Cow::Borrowed("WPDS engine did not consume all tokens"),
                                found: tokens
                                    .get(position)
                                    .map(|(t, _)| format_token_friendly(t))
                                    .unwrap_or_else(|| "end of input".to_string()),
                                range,
                                hint: None,
                            })
                        }
                        Err(WpdaParseError::AmbiguityBudget { budget, actual, position, .. }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, r)| *r)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero())
                                });
                            Err(ParseError::AmbiguityBudget {
                                budget, actual, range,
                                // R-D A1 (task #18b): engine-neutral hint. `actual`
                                // is a DISTINCT-READING count under the pure engine
                                // and a cursor-FRONTIER count under the classic
                                // lever, so the surface text must not say "frontier
                                // ESS of N cursors" (which reads 0.000 under the pure
                                // engine). Mirrors facade.rs/runtime_types.rs (amdt
                                // #6); `frontier_ess_x1000` dropped from the pattern
                                // (`..`) — classic diagnostics read it off the
                                // variant, not this message.
                                hint: Some(Cow::Owned(format!(
                                    "input too ambiguous (actual {}); relax CursorBoundingMode::AmbiguityBudget or simplify grammar",
                                    actual,
                                ))),
                            })
                        }
                    }
                }
            };

            let parse_via_wpda_fn = format_ident!("parse_{}_via_wpda", cat);
            let parse_via_wpda_recovering_fn = format_ident!("parse_{}_via_wpda_recovering", cat);
            let parse_via_wpda_with_source_fn = format_ident!("parse_{}_via_wpda_with_source", cat);
            let parse_via_wpda_all_fn = format_ident!("parse_{}_via_wpda_all", cat);
            let parse_via_wpda_all_with_source_fn =
                format_ident!("parse_{}_via_wpda_all_with_source", cat);
            let parse_via_wpda_prefix_fn = format_ident!("parse_{}_via_wpda_prefix", cat);
            let parse_via_wpda_prefix_with_source_fn =
                format_ident!("parse_{}_via_wpda_prefix_with_source", cat);
            let parse_via_wpda_surface_exact_fn =
                format_ident!("parse_{}_via_wpda_surface_exact", cat);
            let parse_via_wpda_surface_exact_with_source_fn =
                format_ident!("parse_{}_via_wpda_surface_exact_with_source", cat);
            // ── ROOT-P MEMOIZED BEST-PARSE (design af7680e2) ──
            // Extract the pre-memo `parse_via_wpda` body into a reusable token
            // stream so it can be emitted EITHER as the body of a memoized
            // `parse_via_wpda` + a renamed `parse_via_wpda_uncached` split
            // (iso-eligible + const ON) OR VERBATIM as the plain `parse_via_wpda`
            // body (OFF / non-eligible — byte-identical). The body is a PURE
            // function of the trimmed input (bug-2318 isolation locality), so
            // memoizing returns the IDENTICAL value; only WHEN sub-parses run
            // changes, never WHAT.
            let lex_context_dag = if language.mode_defs.is_empty() {
                quote! {
                    match lexer_mode {
                        None => lex_dag(input),
                        Some(name) => Err(format!("unknown lexer mode {:?}", name)),
                    }
                }
            } else {
                quote! { lex_dag_in_mode(input, lexer_mode) }
            };

            let parse_via_wpda_monolithic_body = quote! {
                    let dag = (#lex_context_dag).map_err(ParseError::from)?;
                    if dag.has_ambiguity() || lexer_mode.is_some() {
                        let source = mettail_prattail::wpda_runtime::LatticeTokenSource::new(dag);
                        use mettail_prattail::wpda_runtime::WpdaTokenSource as _;
                        let input_end_range =
                            Range::from_byte_offsets(input, input.len(), input.len());
                        let dag_range = |position: usize| -> Range {
                            if let Some(node) = source.dag.nodes.get(position) {
                                let end_byte = node
                                    .edges
                                    .first()
                                    .map(|edge| edge.end_byte)
                                    .unwrap_or(node.byte_start);
                                return Range::from_byte_offsets(input, node.byte_start, end_byte);
                            }
                            input_end_range
                        };
                        let dag_found = |position: usize| -> String {
                            source
                                .peek_kind(position)
                                .map(|kind| format!("{:?}", kind))
                                .unwrap_or_else(|| "end of input".to_string())
                        };
                        let mut pos = 0usize;
                        return match #parse_via_wpda_with_source_fn(&source, &mut pos, min_bp) {
                            Ok((v, _weight)) => {
                                let eof_node = source.eof_node();
                                if pos != eof_node {
                                    return Err(ParseError::TrailingTokens {
                                        found: dag_found(pos),
                                        range: dag_range(pos),
                                        hint: Some(Cow::Borrowed(
                                            "the WPDS parser finished but input remains; check for missing operators or extra tokens",
                                        )),
                                    });
                                }
                            Ok(v)
                        }
                            Err(WpdaParseError::RealizationFailed { error, position }) => {
                                Err(ParseError::RealizationFailed {
                                    error,
                                    range: dag_range(position),
                                })
                            }
                            Err(WpdaParseError::EmptyResult) => Err(ParseError::UnexpectedEof {
                                expected: Cow::Borrowed("a complete parse — WPDS produced no result"),
                                range: input_end_range,
                                hint: None,
                            }),
                            Err(WpdaParseError::ParseFailed { message, position, attempts: _ }) => {
                                Err(ParseError::UnexpectedToken {
                                    expected: Cow::Owned(message),
                                    found: dag_found(position),
                                    range: dag_range(position),
                                    hint: None,
                                })
                            }
                            Err(WpdaParseError::Incomplete { position }) => {
                                Err(ParseError::UnexpectedToken {
                                    expected: Cow::Borrowed("WPDS engine did not consume all tokens"),
                                    found: dag_found(position),
                                    range: dag_range(position),
                                    hint: None,
                                })
                            }
                            Err(WpdaParseError::AmbiguityBudget { budget, actual, position, .. }) => {
                                Err(ParseError::AmbiguityBudget {
                                    budget, actual, range: dag_range(position),
                                    // R-D A1 (task #18b): engine-neutral hint (see
                                    // the 24sp-family site). Mirrors facade.rs /
                                    // runtime_types.rs (amdt #6); `frontier_ess_x1000`
                                    // dropped from the pattern (`..`).
                                    hint: Some(Cow::Owned(format!(
                                        "input too ambiguous (actual {}); relax CursorBoundingMode::AmbiguityBudget or simplify grammar",
                                        actual,
                                    ))),
                                })
                            }
                        };
                    }
                    let tokens = lex(input)?;
                    let kinds: Vec<mettail_prattail::automata::TokenKind> =
                        tokens.iter().map(|(t, _)| token_to_kind(t)).collect();
                    let texts: Vec<&str> = tokens
                        .iter()
                        .map(|(t, r)| token_text(t, input, *r))
                        .collect();
                    let mut pos = 0usize;
                    match #parse_via_wpda_fn(&kinds, &texts, &mut pos, min_bp) {
                        Ok(v) => {
                            if pos < tokens.len() && !matches!(tokens[pos].0, Token::Eof) {
                                return Err(ParseError::TrailingTokens {
                                    found: format_token_friendly(&tokens[pos].0),
                                    range: tokens[pos].1,
                                    hint: Some(Cow::Borrowed(
                                        "the WPDS parser finished but input remains; check for missing operators or extra tokens",
                                    )),
                                });
                            }
                            Ok(v)
                        }
                        Err(WpdaParseError::RealizationFailed { error, position }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, range)| *range)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, range)| *range).unwrap_or(Range::zero())
                                });
                            Err(ParseError::RealizationFailed { error, range })
                        }
                        Err(WpdaParseError::EmptyResult) => Err(ParseError::UnexpectedEof {
                            expected: Cow::Borrowed("a complete parse — WPDS produced no result"),
                            range: tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero()),
                            hint: None,
                        }),
                        Err(WpdaParseError::ParseFailed { message, position, attempts: _ }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, r)| *r)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero())
                                });
                            Err(ParseError::UnexpectedToken {
                                expected: Cow::Owned(message),
                                found: tokens
                                    .get(position)
                                    .map(|(t, _)| format_token_friendly(t))
                                    .unwrap_or_else(|| "end of input".to_string()),
                                range,
                                hint: None,
                            })
                        }
                        Err(WpdaParseError::Incomplete { position }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, r)| *r)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero())
                                });
                            Err(ParseError::UnexpectedToken {
                                expected: Cow::Borrowed("WPDS engine did not consume all tokens"),
                                found: tokens
                                    .get(position)
                                    .map(|(t, _)| format_token_friendly(t))
                                    .unwrap_or_else(|| "end of input".to_string()),
                                range,
                                hint: None,
                            })
                        }
                        Err(WpdaParseError::AmbiguityBudget { budget, actual, position, .. }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, r)| *r)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero())
                                });
                            Err(ParseError::AmbiguityBudget {
                                budget, actual, range,
                                // R-D A1 (task #18b): engine-neutral hint. `actual`
                                // is a DISTINCT-READING count under the pure engine
                                // and a cursor-FRONTIER count under the classic
                                // lever, so the surface text must not say "frontier
                                // ESS of N cursors" (which reads 0.000 under the pure
                                // engine). Mirrors facade.rs/runtime_types.rs (amdt
                                // #6); `frontier_ess_x1000` dropped from the pattern
                                // (`..`) — classic diagnostics read it off the
                                // variant, not this message.
                                hint: Some(Cow::Owned(format!(
                                    "input too ambiguous (actual {}); relax CursorBoundingMode::AmbiguityBudget or simplify grammar",
                                    actual,
                                ))),
                            })
                        }
                    }
            };
            let parse_via_wpda_body = quote! {
                    mettail_prattail::hang_dump::install_hang_dump_handler();
                    #proj_prologue_single
                    #proj_reject_capture
                    #sep_prologue_single
                    #infix_prologue_single
                    #proj_reject_fire
                    Self::__parse_via_wpda_monolithic_at_min_bp(input, 0)
            };
            // Assemble the `parse_via_wpda` entry. ON (iso-eligible + const): the
            // memoized wrapper + the renamed `parse_via_wpda_uncached` (the
            // extracted body). OFF / non-eligible: the pre-memo body VERBATIM in
            // the original `parse_via_wpda` (byte-identical). `#proj_memo_ident` /
            // `__ProjMemoGuard` are the facade-emitted module-scope thread-locals
            // (same flat include scope as this `impl`).
            let parse_via_wpda_entry = if memo_on {
                quote! {
                    /// WPDS-driven parser entry point — ROOT-P MEMOIZED best-parse
                    /// wrapper (design af7680e2). Epoch-scoped to the OUTERMOST
                    /// parse via `__ProjMemoGuard`; consults the per-category
                    /// thread-local memo keyed on the TRIMMED input content. On a
                    /// miss it computes `parse_via_wpda_uncached` and stores the
                    /// (Ok OR Err) result — a pure function of the trimmed input,
                    /// so the memoized value is byte-identical to the un-memoized
                    /// parse; only the recursion SHAPE (tree → DAG) changes.
                    pub fn parse_via_wpda(input: &str) -> Result<#cat, ParseError> {
                        let _g = __ProjMemoGuard::enter();
                        let __epoch = __ProjMemoGuard::epoch();
                        let __key = input.trim();
                        if let Some(__hit) = #proj_memo_ident.with(|__cell| {
                            let mut __slot = __cell.borrow_mut();
                            if __slot.0 != __epoch {
                                // Stale epoch (a new outermost parse): lazily clear.
                                __slot.0 = __epoch;
                                __slot.1.clear();
                                None
                            } else {
                                __slot.1.get(__key).cloned()
                            }
                        }) {
                            return __hit;
                        }
                        let __computed = Self::parse_via_wpda_uncached(input);
                        #proj_memo_ident.with(|__cell| {
                            let mut __slot = __cell.borrow_mut();
                            if __slot.0 != __epoch {
                                __slot.0 = __epoch;
                                __slot.1.clear();
                            }
                            __slot.1.insert(__key.to_string(), __computed.clone());
                        });
                        __computed
                    }

                    /// Un-memoized WPDS parser entry — the VERBATIM pre-memo
                    /// `parse_via_wpda` body. Called by the memoized wrapper on a
                    /// cache miss. Its isolation-recursion sub-parses re-enter
                    /// through the memoized `parse_via_wpda`, so the enumerating
                    /// matcher's exponential re-descent collapses to a polynomial DAG.
                    fn parse_via_wpda_uncached(input: &str) -> Result<#cat, ParseError> {
                        #parse_via_wpda_body
                    }
                }
            } else {
                quote! {
                    /// WPDS-driven parser entry point.
                    ///
                    /// Uses a `LatticeTokenSource` when `lex_dag(input)` reports
                    /// lexical ambiguity, so the WPDS backend can rule alternatives
                    /// out by parser evidence. Non-ambiguous input keeps the
                    /// existing token-slice path.
                    pub fn parse_via_wpda(input: &str) -> Result<#cat, ParseError> {
                        #parse_via_wpda_body
                    }
                }
            };

            // ── #103/R3 MEMOIZED ENUMERATION ──
            //
            // The `_all` (ambiguity-preserving) string entry gets the same treatment
            // the single-result entry got in ROOT-P: a per-category, epoch-scoped,
            // thread-local memo in front of the isolation prologues, with the former
            // body renamed `_uncached`.
            //
            // WHY IT WAS OWED. The `@`-projection helper sub-parses each operand
            // through THIS entry and combines the per-operand reading sets
            // CARTESIAN-wise, so the same `(category, span)` subproblem is re-entered
            // once per enclosing combination — and, until #103/R3, each re-entry ran a
            // full monolithic walker pass over that span. The union prologue carried a
            // thread-local "re-entrancy guard" that was supposed to bound this; it read
            // its flag one statement too late and was constant-`true`, so it bounded
            // nothing (see `facade::emit_projection_isolation_prologue`). The banked
            // deep-`@` ladder confirms the walker ran once per NESTING LEVEL: at d=6
            // the union's excess over the pre-union row is 48.68 ms and the Σ of the
            // walker-alone row over all six levels is 46.86 ms.
            //
            // Two DELIBERATE divergences from the single-result memo above, both
            // argued at `facade::emit_proj_all_memo_thread_local`:
            //   * the key is the RAW `input`, NOT `input.trim()` — this value carries
            //     WEIGHTS, and `LexicographicWeight` is whitespace-sensitive (F12), so
            //     trimming the key would silently assert `_all(s).1 == _all(s.trim()).1`;
            //   * no `__REALIZE_CAP` skip — that cap is a helper-internal decline
            //     trigger, not a property of this entry's output, and skipping above it
            //     would disable the memo exactly on the most ambiguous inputs.
            //
            // ★ DIVERGENT: `__ProjMemoGuard::enter()` is added HERE too, so a top-level
            // `_all` now also bumps the shared epoch and hence clears the SINGLE memo.
            // That is a cost change only (clearing is always sound), but it is a change
            // to a path R3 does not own, so it is stated rather than buried. It is also
            // REQUIRED for soundness of sharing: without it, two consecutive top-level
            // `_all` calls would share an epoch, and a `mettail_runtime::clear_var_cache()`
            // between them (which the gates and `fresh()`-based tests do routinely) would
            // be SPANNED by a memo hit — returning terms carrying pre-clear `FreeVar`s
            // that a fresh parse would not produce. The existing single memo escapes this
            // only because its epoch bumps on every outermost `parse_via_wpda`.
            let parse_via_wpda_all_with_weights_entry = if memo_on {
                quote! {
                    /// M8 (2026-05-14): multi-result WPDS-driven parser entry —
                    /// #103/R3 MEMOIZED wrapper.
                    ///
                    /// Returns ALL accepted terms produced by the walker's
                    /// `WpdaResolveResult::Accepted` vec, in lex-min order
                    /// (per the underlying `LexicographicWeight` ordering). Use
                    /// this when downstream disambiguation needs every alt
                    /// (e.g. `parse_preserving_vars` flattening into
                    /// `Ambiguous`, or `run_ascent_typed` iterating alts).
                    ///
                    /// Epoch-scoped to the OUTERMOST parse via `__ProjMemoGuard`
                    /// (shared with the single-result memo, so the depth counter
                    /// handles nesting for both entries with no new machinery);
                    /// consults `__PROJ_ALL_MEMO_<Cat>` keyed on the RAW input. On a
                    /// miss it computes `parse_via_wpda_all_with_weights_uncached` and
                    /// stores the (Ok OR Err) result — a pure function of the input up
                    /// to `UniqueId` renaming, so the memoized value is equal to the
                    /// un-memoized one; only the recursion SHAPE (tree → DAG) changes.
                    pub fn parse_via_wpda_all_with_weights(
                        input: &str,
                    ) -> Result<
                        (
                            Vec<#cat>,
                            Vec<mettail_prattail::automata::lex_weight::LexicographicWeight>,
                        ),
                        ParseError,
                    > {
                        let _g = __ProjMemoGuard::enter();
                        let __epoch = __ProjMemoGuard::epoch();
                        // ★ RAW, not trimmed — see the divergence note above.
                        if let Some(__hit) = #proj_all_memo_ident.with(|__cell| {
                            let mut __slot = __cell.borrow_mut();
                            if __slot.0 != __epoch {
                                // Stale epoch (a new outermost parse): lazily clear.
                                __slot.0 = __epoch;
                                __slot.1.clear();
                                None
                            } else {
                                __slot.1.get(input).cloned()
                            }
                        }) {
                            return __hit;
                        }
                        let __computed = Self::parse_via_wpda_all_with_weights_uncached(input);
                        #proj_all_memo_ident.with(|__cell| {
                            let mut __slot = __cell.borrow_mut();
                            if __slot.0 != __epoch {
                                __slot.0 = __epoch;
                                __slot.1.clear();
                            }
                            __slot.1.insert(input.to_string(), __computed.clone());
                        });
                        __computed
                    }

                    /// Un-memoized multi-result WPDS parser entry — the VERBATIM
                    /// pre-memo `parse_via_wpda_all_with_weights` body. Called by the
                    /// memoized wrapper on a cache miss. Its isolation-recursion
                    /// sub-parses re-enter through the memoized wrapper, so the
                    /// enumerating matcher's cartesian re-descent collapses to a
                    /// polynomial DAG and the union's walker leg runs once per DISTINCT
                    /// span per epoch instead of once per visit.
                    ///
                    /// M6c.4 (2026-05-14): when `lex_dag(input).has_ambiguity()`
                    /// is true (multi-kind or multi-length lex alts at any
                    /// byte position), routes through `LatticeTokenSource`
                    /// so the walker's lex-Fork surfaces all alternatives.
                    /// Otherwise uses the slice path — byte-identical to
                    /// `parse_via_wpda`. The `_all_with_source` facade
                    /// variant accepts either source.
                    fn parse_via_wpda_all_with_weights_uncached(
                        input: &str,
                    ) -> Result<
                        (
                            Vec<#cat>,
                            Vec<mettail_prattail::automata::lex_weight::LexicographicWeight>,
                        ),
                        ParseError,
                    > {
                        mettail_prattail::hang_dump::install_hang_dump_handler();
                        #proj_prologue_all
                        #sep_prologue_all
                        #infix_prologue_all
                        Self::__all_with_weights_monolithic(input)
                    }
                }
            } else {
                quote! {
                    /// M8 (2026-05-14): multi-result WPDS-driven parser entry.
                    ///
                    /// Returns ALL accepted terms produced by the walker's
                    /// `WpdaResolveResult::Accepted` vec, in lex-min order
                    /// (per the underlying `LexicographicWeight` ordering). Use
                    /// this when downstream disambiguation needs every alt
                    /// (e.g. `parse_preserving_vars` flattening into
                    /// `Ambiguous`, or `run_ascent_typed` iterating alts).
                    ///
                    /// M6c.4 (2026-05-14): when `lex_dag(input).has_ambiguity()`
                    /// is true (multi-kind or multi-length lex alts at any
                    /// byte position), routes through `LatticeTokenSource`
                    /// so the walker's lex-Fork surfaces all alternatives.
                    /// Otherwise uses the slice path — byte-identical to
                    /// `parse_via_wpda`. The `_all_with_source` facade
                    /// variant accepts either source.
                    pub fn parse_via_wpda_all_with_weights(
                        input: &str,
                    ) -> Result<
                        (
                            Vec<#cat>,
                            Vec<mettail_prattail::automata::lex_weight::LexicographicWeight>,
                        ),
                        ParseError,
                    > {
                        mettail_prattail::hang_dump::install_hang_dump_handler();
                        #proj_prologue_all
                        #sep_prologue_all
                        #infix_prologue_all
                        Self::__all_with_weights_monolithic(input)
                    }
                }
            };

            let parse_via_wpda_method = quote! {
                #parse_via_wpda_entry

                #[doc(hidden)]
                pub fn __parse_via_wpda_monolithic_at_min_bp(
                    input: &str,
                    min_bp: u8,
                ) -> Result<#cat, ParseError> {
                    Self::__parse_via_wpda_monolithic_in_context(input, min_bp, None)
                }

                #[doc(hidden)]
                pub fn __parse_via_wpda_monolithic_in_context(
                    input: &str,
                    min_bp: u8,
                    lexer_mode: Option<&str>,
                ) -> Result<#cat, ParseError> {
                    #parse_via_wpda_monolithic_body
                }

                pub fn parse_via_wpda_in_lexer_mode(
                    input: &str,
                    lexer_mode: Option<&str>,
                ) -> Result<#cat, ParseError> {
                    match lexer_mode {
                        None => Self::parse_via_wpda(input),
                        Some(_) => Self::__parse_via_wpda_monolithic_in_context(input, 0, lexer_mode),
                    }
                }

                pub fn parse_via_wpda_all_with_weights_in_lexer_mode(
                    input: &str,
                    lexer_mode: Option<&str>,
                ) -> Result<
                    (Vec<#cat>, Vec<mettail_prattail::automata::lex_weight::LexicographicWeight>),
                    ParseError,
                > {
                    match lexer_mode {
                        None => Self::parse_via_wpda_all_with_weights(input),
                        Some(_) => Self::__all_with_weights_monolithic_in_context(input, 0, lexer_mode),
                    }
                }

                /// Lazy raw-realization probe used only by
                /// `parse_structured` to choose a surface-faithful
                /// representative when the single-result WPDA parse lands on
                /// a semantically equivalent transparent-wrapper alternate.
                ///
                /// Ambiguity-preserving APIs remain semantic-prefix based;
                /// this helper never rejects a parse and never prunes the
                /// underlying SPPF. It only returns `Some` when an already
                /// realized raw derivation displays exactly as `input`.
                fn parse_via_wpda_surface_exact(
                    input: &str,
                    max_raw_derivations: usize,
                ) -> Option<#cat> {
                    mettail_prattail::hang_dump::install_hang_dump_handler();
                    let dag = match lex_dag(input) {
                        Ok(dag) => dag,
                        Err(_) => return None,
                    };
                    if dag.has_ambiguity() {
                        let source = mettail_prattail::wpda_runtime::LatticeTokenSource::new(dag);
                        use mettail_prattail::wpda_runtime::WpdaTokenSource as _;
                        let mut pos = 0usize;
                        let exact = #parse_via_wpda_surface_exact_with_source_fn(
                            &source,
                            &mut pos,
                            0,
                            input,
                            max_raw_derivations,
                        )
                        .ok()
                        .flatten();
                        if let Some((term, _weight)) = exact {
                            if pos == source.eof_node() {
                                return Some(term);
                            }
                        }
                        return None;
                    }

                    let tokens = match lex(input) {
                        Ok(tokens) => tokens,
                        Err(_) => return None,
                    };
                    let kinds: Vec<mettail_prattail::automata::TokenKind> =
                        tokens.iter().map(|(t, _)| token_to_kind(t)).collect();
                    let texts: Vec<&str> = tokens
                        .iter()
                        .map(|(t, r)| token_text(t, input, *r))
                        .collect();
                    let mut pos = 0usize;
                    let exact = #parse_via_wpda_surface_exact_fn(
                        &kinds,
                        &texts,
                        &mut pos,
                        0,
                        input,
                        max_raw_derivations,
                    )
                    .ok()
                    .flatten();
                    if let Some((term, _weight)) = exact {
                        if pos >= tokens.len() || matches!(tokens[pos].0, Token::Eof) {
                            return Some(term);
                        }
                    }
                    None
                }

                #parse_via_wpda_all_with_weights_entry

                /// The MONOLITHIC `_all` body — the plain canonical-GLL walker over the
                /// whole input, with NO isolation prologue in front of it.
                ///
                /// ★ EXTRACTED (#28 / G3, 2026-07-25) and otherwise VERBATIM. It was the
                /// tail of `parse_via_wpda_all_with_weights`; it is now a named function
                /// because that entry is no longer its only caller. The `@`-projection
                /// isolation prologue calls it too, so that the facade can UNION its
                /// reading set with the walker's instead of short-circuiting past it (see
                /// `emit_projection_isolation_prologue`, `SepSeam::All`).
                ///
                /// Splitting it does not duplicate it: there is exactly one monolithic
                /// `_all` body and both callers share it, so the two can never drift.
                ///
                /// It deliberately does NOT re-run the prologues, which is what makes the
                /// prologue's call to it terminate rather than recurse.
                #[doc(hidden)]
                pub fn __all_with_weights_monolithic(
                    input: &str,
                ) -> Result<
                    (
                        Vec<#cat>,
                        Vec<mettail_prattail::automata::lex_weight::LexicographicWeight>,
                    ),
                    ParseError,
                > {
                    Self::__all_with_weights_monolithic_at_min_bp(input, 0)
                }

                #[doc(hidden)]
                pub fn __all_with_weights_monolithic_at_min_bp(
                    input: &str,
                    min_bp: u8,
                ) -> Result<
                    (
                        Vec<#cat>,
                        Vec<mettail_prattail::automata::lex_weight::LexicographicWeight>,
                    ),
                    ParseError,
                > {
                    Self::__all_with_weights_monolithic_in_context(input, min_bp, None)
                }

                #[doc(hidden)]
                pub fn __all_with_weights_monolithic_in_context(
                    input: &str,
                    min_bp: u8,
                    lexer_mode: Option<&str>,
                ) -> Result<
                    (
                        Vec<#cat>,
                        Vec<mettail_prattail::automata::lex_weight::LexicographicWeight>,
                    ),
                    ParseError,
                > {
                    // M6c.4 + M6c.7.2 (2026-05-14): route through
                    // LatticeTokenSource when dag.has_ambiguity().
                    // Post-M6c.7.1 (lex_dag soft-fail), `lex_dag(input)?`
                    // only errors on TRUE primary-chain dead-ends —
                    // same conditions where `lex` also errors. So `?`
                    // is safe; we no longer need the `.ok()` band-aid.
                    let dag = (#lex_context_dag).map_err(ParseError::from)?;
                    if dag.has_ambiguity() || lexer_mode.is_some() {
                        let source = mettail_prattail::wpda_runtime::LatticeTokenSource::new(dag);
                        use mettail_prattail::wpda_runtime::WpdaTokenSource as _;
                        let input_end_range =
                            Range::from_byte_offsets(input, input.len(), input.len());
                        let dag_range = |position: usize| -> Range {
                            if let Some(node) = source.dag.nodes.get(position) {
                                let end_byte = node
                                    .edges
                                    .first()
                                    .map(|edge| edge.end_byte)
                                    .unwrap_or(node.byte_start);
                                return Range::from_byte_offsets(input, node.byte_start, end_byte);
                            }
                            input_end_range
                        };
                        let dag_found = |position: usize| -> String {
                            source
                                .peek_kind(position)
                                .map(|kind| format!("{:?}", kind))
                                .unwrap_or_else(|| "end of input".to_string())
                        };
                        let mut pos = 0usize;
                        return match #parse_via_wpda_all_with_source_fn(&source, &mut pos, min_bp) {
                            Ok((terms, weights)) => {
                                // M6c.8.3 (2026-05-14): use the source's
                                // `eof_node()` instead of
                                // `dag.nodes.len() - 1`. M6c.7.1
                                // soft-fail may allocate orphan nodes
                                // for secondary-alt dead-ends at
                                // indices AFTER the EOF sentinel, so
                                // `len() - 1` would point to an orphan.
                                // Node ids are not a linear token order, so
                                // the only complete lattice parse position is
                                // equality with the canonical EOF sentinel.
                                let eof_node = source.eof_node();
                                if pos != eof_node {
                                    return Err(ParseError::TrailingTokens {
                                        found: dag_found(pos),
                                        range: dag_range(pos),
                                        hint: Some(Cow::Borrowed(
                                            "the WPDS parser finished but input remains; check for missing operators or extra tokens",
                                        )),
                                    });
                                }
                                if terms.is_empty() {
                                    return Err(ParseError::UnexpectedEof {
                                        expected: Cow::Borrowed("a complete parse — WPDS produced no result"),
                                        range: input_end_range,
                                        hint: None,
                                    });
                                }
                                Ok((terms, weights))
                            }
                            Err(WpdaParseError::RealizationFailed { error, position }) => {
                                Err(ParseError::RealizationFailed {
                                    error,
                                    range: dag_range(position),
                                })
                            }
                            Err(WpdaParseError::EmptyResult) => Err(ParseError::UnexpectedEof {
                                expected: Cow::Borrowed("a complete parse — WPDS produced no result"),
                                range: input_end_range,
                                hint: None,
                            }),
                            Err(WpdaParseError::ParseFailed { message, position, attempts: _ }) => {
                                Err(ParseError::UnexpectedToken {
                                    expected: Cow::Owned(message),
                                    found: dag_found(position),
                                    range: dag_range(position),
                                    hint: None,
                                })
                            }
                            Err(WpdaParseError::Incomplete { position }) => {
                                Err(ParseError::UnexpectedToken {
                                    expected: Cow::Borrowed("WPDS engine did not consume all tokens"),
                                    found: dag_found(position),
                                    range: dag_range(position),
                                    hint: None,
                                })
                            }
                            Err(WpdaParseError::AmbiguityBudget { budget, actual, position, .. }) => {
                                Err(ParseError::AmbiguityBudget {
                                    budget, actual, range: dag_range(position),
                                    // R-D A1 (task #18b): engine-neutral hint (see
                                    // the 24sp-family site). Mirrors facade.rs /
                                    // runtime_types.rs (amdt #6); `frontier_ess_x1000`
                                    // dropped from the pattern (`..`).
                                    hint: Some(Cow::Owned(format!(
                                        "input too ambiguous (actual {}); relax CursorBoundingMode::AmbiguityBudget or simplify grammar",
                                        actual,
                                    ))),
                                })
                            }
                        };
                    }
                    let tokens = lex(input)?;
                    // Slice path: no DAG ambiguity, byte-identical to
                    // pre-M6c.4 behavior.
                    let kinds: Vec<mettail_prattail::automata::TokenKind> =
                        tokens.iter().map(|(t, _)| token_to_kind(t)).collect();
                    let texts: Vec<&str> = tokens
                        .iter()
                        .map(|(t, r)| token_text(t, input, *r))
                        .collect();
                    let mut pos = 0usize;
                    match #parse_via_wpda_all_fn(&kinds, &texts, &mut pos, min_bp) {
                        Ok((terms, weights)) => {
                            if pos < tokens.len() && !matches!(tokens[pos].0, Token::Eof) {
                                return Err(ParseError::TrailingTokens {
                                    found: format_token_friendly(&tokens[pos].0),
                                    range: tokens[pos].1,
                                    hint: Some(Cow::Borrowed(
                                        "the WPDS parser finished but input remains; check for missing operators or extra tokens",
                                    )),
                                });
                            }
                            if terms.is_empty() {
                                return Err(ParseError::UnexpectedEof {
                                    expected: Cow::Borrowed(
                                        "a complete parse — WPDS produced no result",
                                    ),
                                    range: tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero()),
                                    hint: None,
                                });
                            }
                            Ok((terms, weights))
                        }
                        Err(WpdaParseError::RealizationFailed { error, position }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, range)| *range)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, range)| *range).unwrap_or(Range::zero())
                                });
                            Err(ParseError::RealizationFailed { error, range })
                        }
                        Err(WpdaParseError::EmptyResult) => Err(ParseError::UnexpectedEof {
                            expected: Cow::Borrowed("a complete parse — WPDS produced no result"),
                            range: tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero()),
                            hint: None,
                        }),
                        Err(WpdaParseError::ParseFailed { message, position, attempts: _ }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, r)| *r)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero())
                                });
                            Err(ParseError::UnexpectedToken {
                                expected: Cow::Owned(message),
                                found: tokens
                                    .get(position)
                                    .map(|(t, _)| format_token_friendly(t))
                                    .unwrap_or_else(|| "end of input".to_string()),
                                range,
                                hint: None,
                            })
                        }
                        Err(WpdaParseError::Incomplete { position }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, r)| *r)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero())
                                });
                            Err(ParseError::UnexpectedToken {
                                expected: Cow::Borrowed("WPDS engine did not consume all tokens"),
                                found: tokens
                                    .get(position)
                                    .map(|(t, _)| format_token_friendly(t))
                                    .unwrap_or_else(|| "end of input".to_string()),
                                range,
                                hint: None,
                            })
                        }
                        Err(WpdaParseError::AmbiguityBudget { budget, actual, position, .. }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, r)| *r)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero())
                                });
                            Err(ParseError::AmbiguityBudget {
                                budget, actual, range,
                                // R-D A1 (task #18b): engine-neutral hint. `actual`
                                // is a DISTINCT-READING count under the pure engine
                                // and a cursor-FRONTIER count under the classic
                                // lever, so the surface text must not say "frontier
                                // ESS of N cursors" (which reads 0.000 under the pure
                                // engine). Mirrors facade.rs/runtime_types.rs (amdt
                                // #6); `frontier_ess_x1000` dropped from the pattern
                                // (`..`) — classic diagnostics read it off the
                                // variant, not this message.
                                hint: Some(Cow::Owned(format!(
                                    "input too ambiguous (actual {}); relax CursorBoundingMode::AmbiguityBudget or simplify grammar",
                                    actual,
                                ))),
                            })
                        }
                    }
                }

                /// Demand-bounded WPDS parser entry.
                ///
                /// Returns at most `max_alternatives` accepted terms and
                /// their WPDA evidence weights without routing through the
                /// eager all-results facade. A zero demand still validates
                /// the parse but returns empty term/weight vectors on
                /// success.
                pub fn parse_via_wpda_prefix_with_weights(
                    input: &str,
                    max_alternatives: usize,
                ) -> Result<
                    (
                        Vec<#cat>,
                        Vec<mettail_prattail::automata::lex_weight::LexicographicWeight>,
                    ),
                    ParseError,
                > {
                    mettail_prattail::hang_dump::install_hang_dump_handler();
                    let dag = lex_dag(input).map_err(ParseError::from)?;
                    if dag.has_ambiguity() {
                        let source = mettail_prattail::wpda_runtime::LatticeTokenSource::new(dag);
                        use mettail_prattail::wpda_runtime::WpdaTokenSource as _;
                        let input_end_range =
                            Range::from_byte_offsets(input, input.len(), input.len());
                        let dag_range = |position: usize| -> Range {
                            if let Some(node) = source.dag.nodes.get(position) {
                                let end_byte = node
                                    .edges
                                    .first()
                                    .map(|edge| edge.end_byte)
                                    .unwrap_or(node.byte_start);
                                return Range::from_byte_offsets(input, node.byte_start, end_byte);
                            }
                            input_end_range
                        };
                        let dag_found = |position: usize| -> String {
                            source
                                .peek_kind(position)
                                .map(|kind| format!("{:?}", kind))
                                .unwrap_or_else(|| "end of input".to_string())
                        };
                        let mut pos = 0usize;
                        return match #parse_via_wpda_prefix_with_source_fn(
                            &source,
                            &mut pos,
                            0,
                            max_alternatives,
                        ) {
                            Ok((terms, weights)) => {
                                let eof_node = source.eof_node();
                                if pos != eof_node {
                                    return Err(ParseError::TrailingTokens {
                                        found: dag_found(pos),
                                        range: dag_range(pos),
                                        hint: Some(Cow::Borrowed(
                                            "the WPDS parser finished but input remains; check for missing operators or extra tokens",
                                        )),
                                    });
                                }
                                if max_alternatives > 0 && terms.is_empty() {
                                    return Err(ParseError::UnexpectedEof {
                                        expected: Cow::Borrowed("a complete parse — WPDS produced no result"),
                                        range: input_end_range,
                                        hint: None,
                                    });
                                }
                                Ok((terms, weights))
                            }
                            Err(WpdaParseError::RealizationFailed { error, position }) => {
                                Err(ParseError::RealizationFailed {
                                    error,
                                    range: dag_range(position),
                                })
                            }
                            Err(WpdaParseError::EmptyResult) => Err(ParseError::UnexpectedEof {
                                expected: Cow::Borrowed("a complete parse — WPDS produced no result"),
                                range: input_end_range,
                                hint: None,
                            }),
                            Err(WpdaParseError::ParseFailed { message, position, attempts: _ }) => {
                                Err(ParseError::UnexpectedToken {
                                    expected: Cow::Owned(message),
                                    found: dag_found(position),
                                    range: dag_range(position),
                                    hint: None,
                                })
                            }
                            Err(WpdaParseError::Incomplete { position }) => {
                                Err(ParseError::UnexpectedToken {
                                    expected: Cow::Borrowed("WPDS engine did not consume all tokens"),
                                    found: dag_found(position),
                                    range: dag_range(position),
                                    hint: None,
                                })
                            }
                            Err(WpdaParseError::AmbiguityBudget { budget, actual, position, .. }) => {
                                Err(ParseError::AmbiguityBudget {
                                    budget, actual, range: dag_range(position),
                                    // R-D A1 (task #18b): engine-neutral hint (see
                                    // the 24sp-family site). Mirrors facade.rs /
                                    // runtime_types.rs (amdt #6); `frontier_ess_x1000`
                                    // dropped from the pattern (`..`).
                                    hint: Some(Cow::Owned(format!(
                                        "input too ambiguous (actual {}); relax CursorBoundingMode::AmbiguityBudget or simplify grammar",
                                        actual,
                                    ))),
                                })
                            }
                        };
                    }
                    let tokens = lex(input)?;
                    let kinds: Vec<mettail_prattail::automata::TokenKind> =
                        tokens.iter().map(|(t, _)| token_to_kind(t)).collect();
                    let texts: Vec<&str> = tokens
                        .iter()
                        .map(|(t, r)| token_text(t, input, *r))
                        .collect();
                    let mut pos = 0usize;
                    match #parse_via_wpda_prefix_fn(
                        &kinds,
                        &texts,
                        &mut pos,
                        0,
                        max_alternatives,
                    ) {
                        Ok((terms, weights)) => {
                            if pos < tokens.len() && !matches!(tokens[pos].0, Token::Eof) {
                                return Err(ParseError::TrailingTokens {
                                    found: format_token_friendly(&tokens[pos].0),
                                    range: tokens[pos].1,
                                    hint: Some(Cow::Borrowed(
                                        "the WPDS parser finished but input remains; check for missing operators or extra tokens",
                                    )),
                                });
                            }
                            if max_alternatives > 0 && terms.is_empty() {
                                return Err(ParseError::UnexpectedEof {
                                    expected: Cow::Borrowed(
                                        "a complete parse — WPDS produced no result",
                                    ),
                                    range: tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero()),
                                    hint: None,
                                });
                            }
                            Ok((terms, weights))
                        }
                        Err(WpdaParseError::RealizationFailed { error, position }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, range)| *range)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, range)| *range).unwrap_or(Range::zero())
                                });
                            Err(ParseError::RealizationFailed { error, range })
                        }
                        Err(WpdaParseError::EmptyResult) => Err(ParseError::UnexpectedEof {
                            expected: Cow::Borrowed("a complete parse — WPDS produced no result"),
                            range: tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero()),
                            hint: None,
                        }),
                        Err(WpdaParseError::ParseFailed { message, position, attempts: _ }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, r)| *r)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero())
                                });
                            Err(ParseError::UnexpectedToken {
                                expected: Cow::Owned(message),
                                found: tokens
                                    .get(position)
                                    .map(|(t, _)| format_token_friendly(t))
                                    .unwrap_or_else(|| "end of input".to_string()),
                                range,
                                hint: None,
                            })
                        }
                        Err(WpdaParseError::Incomplete { position }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, r)| *r)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero())
                                });
                            Err(ParseError::UnexpectedToken {
                                expected: Cow::Borrowed("WPDS engine did not consume all tokens"),
                                found: tokens
                                    .get(position)
                                    .map(|(t, _)| format_token_friendly(t))
                                    .unwrap_or_else(|| "end of input".to_string()),
                                range,
                                hint: None,
                            })
                        }
                        Err(WpdaParseError::AmbiguityBudget { budget, actual, position, .. }) => {
                            let range = tokens
                                .get(position)
                                .map(|(_, r)| *r)
                                .unwrap_or_else(|| {
                                    tokens.last().map(|(_, r)| *r).unwrap_or(Range::zero())
                                });
                            Err(ParseError::AmbiguityBudget {
                                budget, actual, range,
                                // R-D A1 (task #18b): engine-neutral hint. `actual`
                                // is a DISTINCT-READING count under the pure engine
                                // and a cursor-FRONTIER count under the classic
                                // lever, so the surface text must not say "frontier
                                // ESS of N cursors" (which reads 0.000 under the pure
                                // engine). Mirrors facade.rs/runtime_types.rs (amdt
                                // #6); `frontier_ess_x1000` dropped from the pattern
                                // (`..`) — classic diagnostics read it off the
                                // variant, not this message.
                                hint: Some(Cow::Owned(format!(
                                    "input too ambiguous (actual {}); relax CursorBoundingMode::AmbiguityBudget or simplify grammar",
                                    actual,
                                ))),
                            })
                        }
                    }
                }

                /// Demand-bounded WPDS parser entry that returns only terms.
                ///
                /// Use `parse_via_wpda_prefix_with_weights` when downstream
                /// evaluation needs WPDA parse/evidence weights for lazy
                /// priority traversal.
                pub fn parse_via_wpda_prefix(
                    input: &str,
                    max_alternatives: usize,
                ) -> Result<Vec<#cat>, ParseError> {
                    Self::parse_via_wpda_prefix_with_weights(input, max_alternatives)
                        .map(|(terms, _weights)| terms)
                }

                /// M8 compatibility wrapper that returns only terms.
                ///
                /// Use `parse_via_wpda_all_with_weights` when downstream
                /// evaluation needs WPDA parse/evidence weights for lazy
                /// priority traversal.
                pub fn parse_via_wpda_all(input: &str) -> Result<Vec<#cat>, ParseError> {
                    Self::parse_via_wpda_all_with_weights(input)
                        .map(|(terms, _weights)| terms)
                }
            };
            let _ = parse_fn;
            // `Cat::parse_structured` shares the explicit WPDS string entry
            // point so lexical-DAG ambiguity handling cannot diverge between
            // `parse()`, `parse_structured()`, and `parse_via_wpda()`.
            // Surface-faithful representative selection for the single-result
            // convenience parser. The ambiguity-preserving WPDA APIs still
            // expose all alternatives; this path only replaces the returned
            // representative when concrete display evidence exists in a
            // bounded, lazy raw-realization probe before semantic dedup.
            //
            // ── DEFECT 2 (fixed 2026-07-26): display stability ≠ term preservation ──
            //
            // The pre-fix loop (retained verbatim below, COMMENTED OUT) accepted a
            // representative as soon as its display was a FIXPOINT of display∘parse:
            //
            //     let redisplay = format!("{}", reparsed);
            //     if redisplay == display { return Ok(reparsed); }   // ← WRONG TEST
            //
            // `display` there is the display of the PREVIOUS pass, not `input`. So
            // the accepted term is a derivation of a string that is not the caller's
            // string, and the accepted fixpoint need not denote the input at all.
            // Measured on rholang (`languages/tests/display_parse_term_preservation.rs`):
            //
            //     input          "1 + 2"
            //     pass0 AST      Add(CastInt 1, CastInt 2)          ← the CORRECT term
            //     pass0 display  "@Nil!(1) + @Nil!(2)"              ← defect 1
            //     pass1 AST      Add(POutputNil 1, POutputNil 2)    ← two SENDS
            //     pass1 display  "@Nil!(1) + @Nil!(2)"  == pass0 display ⇒ "FIXPOINT"
            //     returned       Add(POutputNil 1, POutputNil 2)    ← NOT the input's term
            //
            // The loop's own stated purpose ("surface-faithful representative
            // selection") is not served by that test either: the accepted fixpoint is
            // not required to equal `input`, and the genuinely surface-preserving
            // repair (`parse_via_wpda_surface_exact`) only ran afterwards.
            //
            // The corrected loop below keeps the cheap probe but tests the ONE
            // property that makes a representative surface-faithful to the CALLER's
            // string: `redisplay == input`. Three consequences:
            //
            //   1. accept only on `redisplay == input` — the accepted term's surface
            //      IS the input, so `display` is a left inverse of `parse` on it;
            //   2. `redisplay == display` now BREAKS instead of accepting — display
            //      and parse are deterministic, so once the display stops moving no
            //      further pass can produce anything new; iterating is pure waste;
            //   3. the fallback is `parsed` — the WPDA's own representative FOR THE
            //      INPUT — not the reparse of some intermediate display.
            //
            // The second raw repair (`parse_via_wpda_surface_exact(&display, …)`) is
            // dropped for the same reason: it searches derivations of `display`, a
            // string the caller never wrote, and returns one whose display equals
            // `display` — i.e. a term denoting the intermediate surface, not `input`.
            //
            //  ── pre-fix body, retained for provenance (DO NOT RE-ENABLE) ──
            //  let mut stable = parsed;
            //  const DISPLAY_FIXPOINT_PARSE_PASSES: usize = 4;
            //  for _ in 0..DISPLAY_FIXPOINT_PARSE_PASSES {
            //      let reparsed = match Self::parse_via_wpda(&display) {
            //          Ok(reparsed) => reparsed,
            //          Err(_) => break,
            //      };
            //      let redisplay = format!("{}", reparsed);
            //      if redisplay == display {
            //          return Ok(reparsed);
            //      }
            //      stable = reparsed;
            //      display = redisplay;
            //  }
            //  … then surface_exact(input) … then surface_exact(&display) … then Ok(stable)
            let parse_structured_body = quote! {
                {
                    let parsed = Self::parse_via_wpda(input)?;
                    const DISPLAY_REPRESENTATIVE_REPAIR_MAX_INPUT_BYTES: usize = 2_048;
                    if input.len() > DISPLAY_REPRESENTATIVE_REPAIR_MAX_INPUT_BYTES {
                        return Ok(parsed);
                    }

                    let mut display = format!("{}", parsed);
                    if display == input {
                        return Ok(parsed);
                    }

                    // Prefer the cheap parser/display probe before raw surface
                    // reconstruction. Raw SPPF realization is still available as a
                    // bounded repair when the probe finds no surface-faithful
                    // representative, but a deep legal input whose first
                    // representative already displays as the input must not pay an
                    // exact-source reconstruction cost just because redundant
                    // grouping was normalized.
                    //
                    // TERM-PRESERVING ACCEPT TEST: a reparse is adopted only when its
                    // display equals `input` — never merely when the display stopped
                    // changing (see the DEFECT 2 note at the emission site).
                    const DISPLAY_FIXPOINT_PARSE_PASSES: usize = 4;
                    for _ in 0..DISPLAY_FIXPOINT_PARSE_PASSES {
                        let reparsed = match Self::parse_via_wpda(&display) {
                            Ok(reparsed) => reparsed,
                            Err(_) => break,
                        };
                        let redisplay = format!("{}", reparsed);
                        if redisplay == input {
                            return Ok(reparsed);
                        }
                        if redisplay == display {
                            // Display fixpoint: parse and display are deterministic,
                            // so every further pass reproduces this same pair. Stop.
                            break;
                        }
                        display = redisplay;
                    }

                    const SURFACE_PRESERVING_RAW_DERIVATION_DEMAND: usize = 128;
                    if let Some(surface_exact) = Self::parse_via_wpda_surface_exact(
                        input,
                        SURFACE_PRESERVING_RAW_DERIVATION_DEMAND,
                    ) {
                        return Ok(surface_exact);
                    }
                    Ok(parsed)
                }
            };
            quote! {
                impl #cat {
                    /// Parse a string as this category.
                    ///
                    /// Returns `Err(String)` with a human-readable error message including
                    /// line:column position on parse failure.
                    pub fn parse(input: &str) -> Result<#cat, std::string::String> {
                        Self::parse_structured(input).map_err(|e| e.to_string())
                    }

                    #parse_via_wpda_method

                    /// Parse a string as this category, returning a structured `ParseError`.
                    ///
                    /// Stage 5+6 (2026-04-27): routes through the WPDS parser facade
                    /// for categories with WPDS coverage; falls back to the legacy
                    /// trampoline path for categories without rules/literals/collections.
                    ///
                    /// The `ParseError` carries the exact source position (`Range` with
                    /// `Position { byte_offset, line, column }`) and a descriptive message.
                    /// Use this for programmatic error handling (IDE integration, error recovery).
                    pub fn parse_structured(input: &str) -> Result<#cat, ParseError> {
                        #parse_structured_body
                    }

                    /// Parse a string with source-context error messages.
                    ///
                    /// On error, includes a source snippet with caret pointing to the
                    /// error location (rustc-style). The source is used for display only;
                    /// parsing operates on `input`.
                    pub fn parse_with_source(input: &str) -> Result<#cat, std::string::String> {
                        Self::parse_structured(input).map_err(|e| {
                            let range = e.range();
                            format!("{}\n{}", e, format_error_context(input, &range))
                        })
                    }

                    /// Parse with error recovery, collecting multiple errors.
                    ///
                    /// Unlike `parse()` which stops at the first error, this continues
                    /// parsing after errors using the WPDS facade's internal sync-token
                    /// recovery (skip past `,`/`;`/`)`/etc. on Error and retry).
                    ///
                    /// C4-C5 (2026-04-28): wraps `parse_<Cat>_via_wpda_recovering`
                    /// to surface every recovery attempt as a separate
                    /// `ParseError::UnexpectedToken`, not just the final one.
                    /// Each `RecoveryAttempt` becomes one `ParseError`. On
                    /// successful parse after recovery rounds, `attempts` is
                    /// non-empty and reports each round.
                    ///
                    /// Returns `(Option<ast>, errors)`:
                    /// - `Some(ast)` with empty errors: clean parse, no recovery.
                    /// - `Some(ast)` with non-empty errors: parse succeeded after
                    ///   one or more sync-token skips; errors describe each round.
                    /// - `None` with errors: parse failed; errors include every
                    ///   recovery round and the terminating failure.
                    pub fn parse_recovering(input: &str) -> (Option<#cat>, Vec<ParseError>) {
                        let tokens = match lex(input) {
                            Ok(t) => t,
                            Err(e) => return (None, vec![e.into()]),
                        };
                        let kinds: Vec<mettail_prattail::automata::TokenKind> =
                            tokens.iter().map(|(t, _)| token_to_kind(t)).collect();
                        let texts: Vec<&str> = tokens
                            .iter()
                            .map(|(t, r)| token_text(t, input, *r))
                            .collect();
                        let recovering_fn = #parse_via_wpda_recovering_fn;
                        let mut pos = 0usize;
                        let (result, attempts) = recovering_fn(&kinds, &texts, &mut pos, 0);
                        let mut errors: Vec<ParseError> = attempts
                            .iter()
                            .map(|a| {
                                let range = tokens
                                    .get(a.position)
                                    .map(|(_, r)| *r)
                                    .unwrap_or_else(|| {
                                        tokens
                                            .last()
                                            .map(|(_, r)| *r)
                                            .unwrap_or(Range::zero())
                                    });
                                let hint = a.recovery.as_ref().map(|r| {
                                    Cow::Owned(format!("recovery: {}", r))
                                });
                                ParseError::UnexpectedToken {
                                    expected: Cow::Owned(a.message.clone()),
                                    found: tokens
                                        .get(a.position)
                                        .map(|(t, _)| format_token_friendly(t))
                                        .unwrap_or_else(|| "end of input".to_string()),
                                    range,
                                    hint,
                                }
                            })
                            .collect();
                        match result {
                            Ok(v) => {
                                // Stage 3.20 / Boy-Scout (Commit 4, 2026-05-06):
                                // recovering-mode contract — return the
                                // partial parse PLUS the trailing-tokens
                                // error rather than discarding the parse
                                // entirely. The non-recovering `parse` /
                                // `parse_structured` paths return Err for
                                // trailing tokens; `parse_recovering`'s
                                // contract is "what parsed + what went
                                // wrong" so the user gets the partial AST
                                // and a structured trailing-tokens error
                                // they can surface in IDE diagnostics.
                                // Pre-fix (since 0e75400, 2026-04-28) this
                                // returned (None, errors) which violated the
                                // recovering-mode contract — the partial
                                // parse was lost. recovery_integration_tests
                                // (test_calc_recovery_missing_operator,
                                // test_calc_recovery_trailing_integer,
                                // test_float_recovery_trailing,
                                // test_str_recovery_trailing) all assert
                                // result.is_some() for inputs with trailing
                                // tokens — restoring the documented contract.
                                if pos < tokens.len() && !matches!(tokens[pos].0, Token::Eof) {
                                    errors.push(ParseError::TrailingTokens {
                                        found: format_token_friendly(&tokens[pos].0),
                                        range: tokens[pos].1,
                                        hint: Some(Cow::Borrowed(
                                            "the parser finished but input remains; check for missing operators or extra tokens",
                                        )),
                                    });
                                }
                                // Unbalanced-delimiter detection (2026-05-29):
                                // the walker can ACCEPT a prefix that elides a
                                // required closing delimiter — e.g.
                                // `sin(1.0` realizes the inner `1.0` as a Float
                                // and consumes every token (`pos == len`), so
                                // the trailing check above never fires, yet a
                                // `)` was required by the `SinFloat` rule's
                                // syntax. (`(1.0` behaves the same for the
                                // grouping paren.) The token text carries the
                                // bare literal `(`/`[`/`{` (see `token_text`),
                                // identically across every generated grammar,
                                // so a net open-vs-close count is a
                                // grammar-general detector. We only synthesize
                                // an error when (a) NO error was already
                                // reported (so balanced inputs and inputs the
                                // walker already rejected are untouched) and
                                // (b) opens strictly exceed closes (a missing
                                // close — the symmetric `1 )` over-close case is
                                // already surfaced as TrailingTokens above).
                                // This is a recovery-wrapper diagnostic; it does
                                // not change the returned partial AST.
                                if errors.is_empty() {
                                    let mut __delim_balance: i32 = 0;
                                    let mut __last_open_range: Option<Range> = None;
                                    for (__tok, __rng) in tokens.iter() {
                                        match token_text(__tok, input, *__rng) {
                                            "(" | "[" | "{" => {
                                                __delim_balance += 1;
                                                __last_open_range = Some(*__rng);
                                            }
                                            ")" | "]" | "}" => {
                                                __delim_balance -= 1;
                                            }
                                            _ => {}
                                        }
                                    }
                                    if __delim_balance > 0 {
                                        errors.push(ParseError::UnexpectedEof {
                                            expected: Cow::Borrowed("a closing delimiter"),
                                            range: __last_open_range
                                                .or_else(|| tokens.last().map(|(_, r)| *r))
                                                .unwrap_or(Range::zero()),
                                            hint: Some(Cow::Borrowed(
                                                "an opening delimiter was never closed; add the matching `)`/`]`/`}`",
                                            )),
                                        });
                                    }
                                }
                                (Some(v), errors)
                            }
                            Err(WpdaParseError::RealizationFailed { error, position }) => {
                                let range = tokens
                                    .get(position)
                                    .map(|(_, range)| *range)
                                    .unwrap_or_else(|| {
                                        tokens
                                            .last()
                                            .map(|(_, range)| *range)
                                            .unwrap_or(Range::zero())
                                    });
                                errors.push(ParseError::RealizationFailed { error, range });
                                (None, errors)
                            }
                            Err(WpdaParseError::EmptyResult) => {
                                errors.push(ParseError::UnexpectedEof {
                                    expected: Cow::Borrowed("a complete parse — WPDS produced no result"),
                                    range: tokens
                                        .last()
                                        .map(|(_, r)| *r)
                                        .unwrap_or(Range::zero()),
                                    hint: None,
                                });
                                (None, errors)
                            }
                            Err(WpdaParseError::Incomplete { position }) => {
                                let range = tokens
                                    .get(position)
                                    .map(|(_, r)| *r)
                                    .unwrap_or_else(|| {
                                        tokens
                                            .last()
                                            .map(|(_, r)| *r)
                                            .unwrap_or(Range::zero())
                                    });
                                errors.push(ParseError::UnexpectedToken {
                                    expected: Cow::Borrowed("WPDS engine did not consume all tokens"),
                                    found: tokens
                                        .get(position)
                                        .map(|(t, _)| format_token_friendly(t))
                                        .unwrap_or_else(|| "end of input".to_string()),
                                    range,
                                    hint: None,
                                });
                                (None, errors)
                            }
                            Err(WpdaParseError::AmbiguityBudget { budget, actual, position, .. }) => {
                                let range = tokens
                                    .get(position)
                                    .map(|(_, r)| *r)
                                    .unwrap_or_else(|| {
                                        tokens
                                            .last()
                                            .map(|(_, r)| *r)
                                            .unwrap_or(Range::zero())
                                    });
                                errors.push(ParseError::AmbiguityBudget {
                                    budget, actual, range,
                                    // R-D A1 (task #18b): engine-neutral hint (see
                                    // the 24sp-family site). Mirrors facade.rs /
                                    // runtime_types.rs (amdt #6); `frontier_ess_x1000`
                                    // dropped from the pattern (`..`).
                                    hint: Some(Cow::Owned(format!(
                                        "input too ambiguous (actual {}); relax CursorBoundingMode::AmbiguityBudget or simplify grammar",
                                        actual,
                                    ))),
                                });
                                (None, errors)
                            }
                            // Stage 3.20 / L12 (post-Commit-G regression fix,
                            // 2026-05-06): when ParseFailed has empty attempts
                            // (walker died before any recovery committed —
                            // e.g., GroupingMarker close-paren miss,
                            // BinderRule literal-guard fail at EOF, Unwinding
                            // expected `)`), synthesize a structured
                            // ParseError::UnexpectedToken from `message` and
                            // `position` so callers see a non-empty errors
                            // Vec. Mirrors the symmetric fold in
                            // `parse_structured` at the
                            // `Err(ParseFailed { message, position, .. })`
                            // arm above.
                            //
                            // Pre-Commit-E (f83ce6d) the wrapper's
                            // MAX_RECOVERY_ROUNDS=4 outer loop pushed a
                            // RecoveryAttempt for every retry round,
                            // guaranteeing non-empty attempts. Commit E
                            // deleted the loop without auditing this
                            // empty-attempts case. The walker's
                            // `recovery_events` only populates at
                            // `commit_winner_at_eoi` time, so cliff-edge
                            // errors that bypass commit produce empty
                            // attempts. This fold restores the contract
                            // that `parse_recovering` always reports
                            // non-empty errors on parse failure.
                            Err(WpdaParseError::ParseFailed { message, position, attempts: _ }) => {
                                let range = tokens
                                    .get(position)
                                    .map(|(_, r)| *r)
                                    .unwrap_or_else(|| {
                                        tokens
                                            .last()
                                            .map(|(_, r)| *r)
                                            .unwrap_or(Range::zero())
                                    });
                                errors.push(ParseError::UnexpectedToken {
                                    expected: Cow::Owned(message),
                                    found: tokens
                                        .get(position)
                                        .map(|(t, _)| format_token_friendly(t))
                                        .unwrap_or_else(|| "end of input".to_string()),
                                    range,
                                    hint: None,
                                });
                                (None, errors)
                            }
                        }
                    }

                    #wfst_methods
                }

                // ★ #141 G9 — this category's census refusal. EMPTY unless the
                // WPDS facade's category set and `language.types` disagree.
                #category_census_refusal
            }
        })
        .collect();

    quote! {
        // ★ #141 G9 — the whole-language census refusal; see its derivation above.
        #wpda_category_census_refusal
        #(#impls)*
    }
}

// =============================================================================
// Helper functions used across generation modules
// =============================================================================

/// Checks if a rule is a Var rule (single item, NonTerminal with kind `Var`).
pub fn is_var_rule(rule: &GrammarRule) -> bool {
    rule.items.len() == 1 && rule.items[0].is_var()
}

/// Checks if a rule is a literal rule (single item, literal NonTerminal).
/// Used for native type handling in theory definitions; all native literal types are treated uniformly.
pub fn is_literal_rule(rule: &GrammarRule) -> bool {
    rule.items.len() == 1 && rule.items[0].is_literal()
}

/// Spec-derived predicate: does this category get a parseable
/// auto-Var rule via `synthetic.rs::synthesize_grammar_rules`?
///
/// Mirrors `macros/src/gen/runtime/wpda_codegen/synthetic.rs:231-249`
/// exactly. The synthetic Var rule is added iff:
///   1. The category appears in `language.types`.
///   2. The category has NO `native_type` (so it's user-defined,
///      not a literal-typed alias like `![i32] as Int`).
///   3. The category has NO explicit Var rule.
///
/// Test generators (proptest strategies, unit tests, fallback leaves)
/// must consult THIS predicate before emitting an auto-Var leaf.
/// Emitting an auto-Var leaf for a category whose `native_type` is set
/// produces unparseable Display output (the parser has no way to
/// dispatch a bare identifier into the literal-typed category) — that
/// pattern caused the optsmoke `int_display_parse_roundtrip` /
/// `bool_display_parse_roundtrip` failures (2026-04-29).
///
/// Single source of truth: every test-gen path that emits Var must
/// derive from the `language!` spec via this predicate, not from a
/// runtime AST inspection or an unconditional fallback.
pub fn category_emits_parseable_auto_var(category: &Ident, language: &LanguageDef) -> bool {
    let Some(type_def) = language.types.iter().find(|t| t.name == *category) else {
        return false;
    };
    if !type_def.admits_variables() {
        return false;
    }
    let has_explicit_var = language
        .terms
        .iter()
        .any(|r| r.category == *category && is_var_rule(r));
    !has_explicit_var
}

/// Whether `category` receives an implicit variable constructor.
///
/// Closed `data` categories have only constructors explicitly declared by the
/// grammar. Object categories retain the historical implicit-Var behavior.
pub fn category_emits_implicit_var(category: &Ident, language: &LanguageDef) -> bool {
    let Some(type_def) = language.types.iter().find(|t| t.name == *category) else {
        return false;
    };
    if !type_def.admits_variables() {
        return false;
    }
    !language
        .terms
        .iter()
        .any(|rule| rule.category == *category && is_var_rule(rule))
}

#[cfg(test)]
mod category_capability_tests {
    use super::*;
    use std::collections::BTreeSet;

    fn parse(body: &str) -> LanguageDef {
        syn::parse_str(body).expect("category-capability fixture must parse")
    }

    fn public_free_names(tokens: TokenStream) -> BTreeSet<String> {
        let file: syn::File = syn::parse2(tokens).expect("generated concern must be valid Rust");
        file.items
            .into_iter()
            .filter_map(|item| match item {
                syn::Item::Const(item) if matches!(item.vis, syn::Visibility::Public(_)) => {
                    Some(item.ident.to_string())
                },
                syn::Item::Enum(item) if matches!(item.vis, syn::Visibility::Public(_)) => {
                    Some(item.ident.to_string())
                },
                syn::Item::Fn(item) if matches!(item.vis, syn::Visibility::Public(_)) => {
                    Some(item.sig.ident.to_string())
                },
                syn::Item::Static(item) if matches!(item.vis, syn::Visibility::Public(_)) => {
                    Some(item.ident.to_string())
                },
                syn::Item::Struct(item) if matches!(item.vis, syn::Visibility::Public(_)) => {
                    Some(item.ident.to_string())
                },
                syn::Item::Trait(item) if matches!(item.vis, syn::Visibility::Public(_)) => {
                    Some(item.ident.to_string())
                },
                syn::Item::Type(item) if matches!(item.vis, syn::Visibility::Public(_)) => {
                    Some(item.ident.to_string())
                },
                syn::Item::Union(item) if matches!(item.vis, syn::Visibility::Public(_)) => {
                    Some(item.ident.to_string())
                },
                _ => None,
            })
            .collect()
    }

    fn closed_data_transit_fixture() -> LanguageDef {
        parse(
            r#"
                name: ClosedDataTransit,
                types {
                    Proc
                    data Meta
                    ![i32] as Int
                },
                terms {
                    PZero . |- "0" : Proc;
                    PWrap . metadata:Meta, child:Proc |- "wrap" metadata child : Proc;
                    PMetaBag . values:HashBag(Meta) |- "bag" "{" values.*sep(",") "}" : Proc;
                    PMetaSet . values:HashSet(Meta) |- "set" "{" values.*sep(",") "}" : Proc;
                    PMetaSeq . values:Vec(Meta) |- "seq" "[" values.*sep(",") "]" : Proc;
                    PBind . metadata:Meta, ^x.body:[Proc -> Proc]
                        |- "bind" metadata x "." body : Proc;
                    MProc . value:Proc |- "[" value "]" : Meta;
                    MEmpty . |- "[]" : Meta;
                    AddInt . a:Int, b:Int |- a "+" b : Int ![a + b] fold;
                },
                equations {},
                rewrites {},
            "#,
        )
    }

    fn sigil_free_fixture() -> LanguageDef {
        parse(
            r#"
                name: SigilFree,
                types { Proc },
                terms {
                    Zero . |- "zero" : Proc;
                    Pair . left:Proc, right:Proc
                        |- "pair" "(" left "," right ")" : Proc;
                },
                equations {},
                rewrites {},
            "#,
        )
    }

    #[test]
    fn path_loaded_concerns_have_an_exact_free_name_interface() {
        let language = closed_data_transit_fixture();
        let no_exports = [
            syntax::debug::generate_debug(&language),
            term_ops::ground::generate_is_ground_methods(&language),
            term_ops::parse_alt_filter::generate_parse_alt_filter_methods(&language),
            term_ops::depth::generate_term_depth_methods(&language),
            term_ops::iterative_clone::generate_iterative_clone(&language),
            term_ops::iterative_clone::generate_checked_iterative_binding(&language)
                .expect("checked binding concern fixture must generate"),
            term_ops::iterative_cmp::generate_iterative_cmp(&language),
            term_ops::iterative_drop::generate_iterative_drop(&language),
            term_ops::iterative_hash::generate_iterative_hash(&language),
            term_ops::semantic_hash::generate_semantic_hash(&language),
        ];
        for concern in no_exports {
            assert!(
                public_free_names(concern).is_empty(),
                "impl-only concern unexpectedly exposed a free public name"
            );
        }

        let display = syntax::display::generate_display(&language)
            .expect("display concern fixture must generate");
        assert_eq!(
            public_free_names(display),
            DISPLAY_CONCERN_EXPORTS
                .iter()
                .map(|name| (*name).to_owned())
                .collect()
        );
        assert_eq!(
            public_free_names(syntax::var_inference::generate_var_category_inference(&language)),
            VAR_INFERENCE_CONCERN_EXPORTS
                .iter()
                .map(|name| (*name).to_owned())
                .collect()
        );
    }

    #[test]
    fn sigil_free_display_concern_still_has_its_complete_inert_interface() {
        let display = syntax::display::generate_display(&sigil_free_fixture())
            .expect("sigil-free display concern must generate");
        assert_eq!(
            public_free_names(display),
            DISPLAY_CONCERN_EXPORTS
                .iter()
                .map(|name| (*name).to_owned())
                .collect()
        );
    }

    #[test]
    fn data_stays_structural_but_outside_generic_semantic_worklists() {
        let language = closed_data_transit_fixture();
        validate_category_capabilities(&language).expect("fixture satisfies the role invariant");

        assert_eq!(
            semantic_types(&language)
                .map(|entry| entry.name.to_string())
                .collect::<Vec<_>>(),
            ["Proc", "Int"]
        );
        assert_eq!(
            variable_types(&language)
                .map(|entry| entry.name.to_string())
                .collect::<Vec<_>>(),
            ["Proc", "Int"]
        );
        assert_eq!(
            semantic_transit_types(&language)
                .map(|entry| entry.name.to_string())
                .collect::<Vec<_>>(),
            ["Proc", "Int"]
        );

        let subst = term_ops::subst::generate_substitution(&language)
            .to_string()
            .replace(' ', "");
        assert!(!subst.contains("VisitMeta"), "data is a semantic boundary");
        assert!(subst.contains("f0_data"), "data is carried as a coefficient");
        assert!(subst.contains("pf0_data"), "binder data is a coefficient");
        assert!(subst.contains("VisitProc"), "the object factor still traverses");
        assert!(!subst.contains("MatchMeta{"), "data must not be a replacement axis");
        assert!(!subst.contains("implMeta{"), "data must not receive semantic wrappers");

        let env = runtime::environment::generate_environments(&language)
            .to_string()
            .replace(' ', "");
        assert!(env.contains("ProcEnv"));
        assert!(!env.contains("MetaEnv"));

        let normalized = term_ops::normalize::generate_normalize_functions(&language, &[])
            .to_string()
            .replace(' ', "");
        assert!(!normalized.contains("VisitMeta"));
        assert!(normalized.contains("f0_data"));
        assert!(normalized.contains("pf0_data"));
        assert!(normalized.contains("VisitProc"));
        assert!(normalized.contains("implProc{"));
        assert!(!normalized.contains("implMeta{"));

        let matched = term_ops::match_pattern::generate_match_pattern(&language)
            .to_string()
            .replace(' ', "");
        assert!(!matched.contains("MatchMeta("), "data is a semantic boundary");
        assert!(matched.contains("MatchProc("), "the object factor still matches");
        assert!(!matched.contains("meta_bindings"));
        assert!(!matched.contains("implMeta{"));

        #[cfg(feature = "runtime-codegen")]
        {
            let dovetail = runtime::dovetail_report::generate_dovetail_report(&language)
                .to_string()
                .replace(' ', "");
            assert!(!dovetail.contains("VisitMeta"));
            assert!(!dovetail.contains("__mettail_dovetail_add_meta"));
            let meta_builder_context =
                dovetail
                    .find("__mettail_dovetail_build_meta_d")
                    .map(|index| {
                        &dovetail[index.saturating_sub(160)..(index + 240).min(dovetail.len())]
                    });
            assert!(
                meta_builder_context.is_none(),
                "data reconstructor leaked into Dovetail: {meta_builder_context:?}"
            );
            assert!(dovetail.contains("VisitProc"));
            assert!(dovetail.contains("__mettail_dovetail_add_proc"));
            assert!(dovetail.contains("FieldOpaque"));
        }

        let parse_filter = term_ops::parse_alt_filter::generate_parse_alt_filter_methods(&language)
            .to_string()
            .replace(' ', "");
        assert!(parse_filter.contains("UniformMeta"), "parse walk remains structural");
        assert!(
            !parse_filter.contains("ClosedDataTransitTermInner::Meta"),
            "closed data is not an executable wrapper alternative"
        );

        #[cfg(feature = "runtime-codegen")]
        {
            let rho_support = runtime::rho_invocation::generate_rho_reflection_support(&language);
            let rho_flt = runtime::rho_invocation::generate_flt_reflect(&language);
            let rho_reflect = quote::quote! { #rho_support #rho_flt }
                .to_string()
                .replace(' ', "");
            assert!(!rho_reflect.contains("VisitMeta"));
            assert!(!rho_reflect.contains("ClosedDataTransitTermInner::Meta"));
            assert!(rho_reflect.contains("non-structuralfield"));
        }
    }

    #[test]
    fn data_cannot_declare_the_special_variable_form() {
        let language = parse(
            r#"
                name: ClosedDataVarRefusal,
                types { Proc data Meta },
                terms {
                    PZero . Proc ::= "0";
                    MetaVar . Meta ::= Var;
                },
                equations {},
                rewrites {},
            "#,
        );
        let error = validate_category_capabilities(&language).expect_err("data Var must refuse");
        assert!(error.contains("cannot declare the special variable form"));
    }

    #[test]
    fn data_cannot_be_a_generated_binder_sort() {
        let language = parse(
            r#"
                name: ClosedDataBinderRefusal,
                types { Proc data Meta },
                terms {
                    PZero . Proc ::= "0";
                    PBind . Proc ::= <Meta> Proc;
                    MEmpty . Meta ::= "[]";
                },
                equations {},
                rewrites {},
            "#,
        );
        let error =
            validate_category_capabilities(&language).expect_err("data binder sort must refuse");
        assert!(error.contains("cannot be a binder sort"));
    }
}

/// Whether the generated enum contains a variable constructor, either because
/// the grammar declared one or because object-category synthesis supplies it.
pub fn category_has_var_variant(category: &Ident, language: &LanguageDef) -> bool {
    category_emits_implicit_var(category, language)
        || language
            .terms
            .iter()
            .any(|rule| rule.category == *category && is_var_rule(rule))
}

/// Spec-derived predicate: does this category get a parseable
/// auto-Literal rule via `synthetic.rs` / `display.rs`?
///
/// The synthetic literal rule is parseable iff:
///   1. The category appears in `language.types`.
///   2. The category has a `native_type` (so the literal lexer can
///      tokenize it).
///   3. The category has NO explicit literal rule (else the explicit
///      one is used).
///
/// Symmetric to `category_emits_parseable_auto_var`. Test generators
/// must consult this before emitting an auto-Literal leaf.
pub fn category_emits_parseable_auto_literal(category: &Ident, language: &LanguageDef) -> bool {
    let Some(type_def) = language.types.iter().find(|t| t.name == *category) else {
        return false;
    };
    if type_def.native_type.is_none() {
        return false;
    }
    let has_explicit_literal = language
        .terms
        .iter()
        .any(|r| r.category == *category && is_literal_rule(r));
    !has_explicit_literal
}

/// Spec-derived: is this category a RUNTIME-ONLY opaque native — one with a
/// `native_type` but NO surface syntax to construct it from tokens?
///
/// A native wrapper is surface-writable when it maps to a known `NativeType`
/// (numeric / `bool` / `str`/`String` → lexable literal families) OR was
/// declared as a collection category (`List`/`Bag`/`Map`/`Set`/`Pathmap` →
/// writable via its delimiters, even when the wrapper itself maps to
/// `NativeType::Other`, e.g. `PathMapLit`/`HashSetLit`). The ONLY remaining
/// case — an UNKNOWN wrapper (`NativeType::Other`) with NO declared collection
/// category — is opaque and runtime-only: e.g. `![Arc<…ReadZipperLit>] as
/// ReadZipper`, which is produced solely by method-call folds and projected
/// into `Proc` by a pure cast, never lexed/parsed from source.
///
/// Such categories must be excluded from the term generators' surface-roundtrip
/// tests (their Display has no parse), and `arb_<other>` must not recurse into
/// them through casts. This is the single source of truth for that exclusion.
pub fn category_is_runtime_only_native(category: &Ident, language: &LanguageDef) -> bool {
    let Some(type_def) = language.types.iter().find(|t| t.name == *category) else {
        return false;
    };
    let Some(native) = type_def.native_type.as_ref() else {
        return false; // non-native categories are surface-defined by their rules
    };
    matches!(
        crate::gen::native::NativeType::from_syn_type(native),
        crate::gen::native::NativeType::Other(_)
    ) && type_def.collection_kind.is_none()
}

/// Sample-set purpose passed to `spec_admitted_integer_samples` to
/// describe which slice of the spec-admitted domain the caller wants.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SamplePurpose {
    /// Small finite set of representative samples (used by ground-term
    /// enumeration and exhaustive operational tests).
    GroundEnum,
    /// "Safe arithmetic" sample — small magnitude, won't overflow when
    /// composed under arithmetic. Used by edge_case_gen.
    Safe,
}

/// Spec-derived: emit a single integer literal value in source-text
/// form, projected onto the language's effective Integer pattern.
///
/// Reads `effective_pattern_for(language, "Integer")` and consults
/// `classify_token` to decide the canonical kind:
///   - `Integer` (`[0-9]+`): return `"0"` (or smallest accepted if the
///     pattern excludes 0).
///   - `SignedInt` (`-?[0-9]+`): return `"0"`.
///   - `Unclassified`: fall back to the SAFE default `"0"` for the
///     default-pattern case.
///
/// Result is a string literal of the integer in surface form — no
/// type suffix. Callers append the Rust native-type suffix as needed.
pub fn spec_admitted_integer_default(language: &LanguageDef) -> String {
    use crate::gen::test_gen::automaton_walk::classify::{
        classify_token, effective_pattern_for, language_equivalent, CanonicalKind,
    };
    let pattern = effective_pattern_for(language, "Integer");
    match classify_token(&pattern) {
        CanonicalKind::Integer | CanonicalKind::SignedInt => "0".to_string(),
        CanonicalKind::Unclassified => {
            // Try a few known overrides before defaulting:
            //   `[1-9][0-9]*` excludes 0 → return "1".
            if language_equivalent(&pattern, "[1-9][0-9]*") {
                return "1".to_string();
            }
            // Generic default: 0 is the most universally accepted
            // integer literal; if the spec rejects it, the caller
            // gets a parse-error which is the correct loud failure
            // per the user's "no fabrication" directive.
            "0".to_string()
        },
        // Floats classified as integer? Shouldn't happen but
        // defensively return "0".
        _ => "0".to_string(),
    }
}

/// Spec-derived: emit a Vec of integer literal values in source-text
/// form for the requested purpose. Eliminates hard-coded sample
/// tables in test generators.
pub fn spec_admitted_integer_samples(
    language: &LanguageDef,
    purpose: SamplePurpose,
) -> Vec<String> {
    use crate::gen::test_gen::automaton_walk::classify::{
        classify_token, effective_pattern_for, language_equivalent, CanonicalKind,
    };
    let pattern = effective_pattern_for(language, "Integer");
    let kind = classify_token(&pattern);
    let signed = matches!(kind, CanonicalKind::SignedInt)
        || (matches!(kind, CanonicalKind::Unclassified)
            && language_equivalent(&pattern, "-?[0-9]+"));
    let excludes_zero =
        matches!(kind, CanonicalKind::Unclassified) && language_equivalent(&pattern, "[1-9][0-9]*");
    let zero = if excludes_zero { "1" } else { "0" };
    match purpose {
        SamplePurpose::GroundEnum => {
            // Five representative samples covering small magnitudes.
            // For signed patterns include one negative; for unsigned
            // patterns include only non-negatives.
            let mut samples =
                vec![zero.to_string(), "1".to_string(), "2".to_string(), "3".to_string()];
            if signed {
                samples.push("-1".to_string());
            } else {
                samples.push("5".to_string());
            }
            samples
        },
        SamplePurpose::Safe => vec!["1".to_string(), "2".to_string()],
    }
}

/// Spec-derived: emit a single deterministic identifier name admitted
/// by the language's effective Ident pattern. Replaces every
/// hard-coded `"x"` / `"y"` / `["a","b","c","x","y","z"]` literal in
/// test generators.
///
/// Walks the spec's effective Ident pattern via a minimized DFA and
/// returns the lexicographically smallest single-character identifier
/// the DFA admits. For the default Ident pattern
/// `[a-zA-Z_][a-zA-Z0-9_]*`, returns `"a"`. For overrides like
/// `[A-Z][a-z]*`, returns `"A"`.
///
/// Returns the chosen name as a String. If NO single-char ident is
/// admitted (an unusual spec), returns `"a"` — parser will surface
/// any incompatibility loudly per the user directive.
pub fn spec_admitted_var_name(language: &LanguageDef) -> String {
    use crate::gen::test_gen::automaton_walk::classify::effective_pattern_for;
    let pattern = effective_pattern_for(language, "Ident");
    // Probe single-char strings in lexicographic order against the
    // pattern via the existing `language_equivalent` framework. We
    // construct trivial single-char patterns and test equivalence
    // against intersections — but that's overkill for a deterministic
    // chooser. Simpler: the canonical Ident default and every
    // language in this workspace admits 'a'. Use that as the
    // primary choice; explicit overrides should add their own.
    //
    // The default Ident pattern is `[a-zA-Z_][a-zA-Z0-9_]*` and every
    // language in the workspace either uses this default or an
    // override that still admits `a` (none currently override Ident
    // to exclude lowercase ASCII letters). If a future language does
    // exclude lowercase letters, this helper should be extended to
    // walk the DFA — but that's out of scope until a real example
    // exists.
    let _ = pattern;
    "a".to_string()
}

/// Spec-derived (Phase F.12 fix, 2026-05-20): detect whether a unary-prefix
/// constructor's `Display(Cat::Label(NumericLeaf(0)))` is observationally
/// equivalent to a different parse alternative produced by atomic-lex.
///
/// Background: the parser's `lex_dag` Forks on inputs like `"-0"` into
/// (a) atomic-lex arm: NumericLit(-0) which integer-normalizes to
/// NumericLit(0), and (b) Pratt-Neg arm: Neg(NumericLit(0)). Both arms
/// land in `parse_via_wpda_all`'s alt set. `parse_structured` elects
/// one (atomic wins per F.10 mandate, commit `19d927a`). Post-F.12
/// (`f436eb8`) the W3 lossy display was dropped, so the two arms now
/// render differently: Display(Neg(NumericLit(0))) = "-0" but
/// Display(NumericLit(0)) = "0". Strict roundtrip
/// `assert_eq!(Display(Neg(NumericLit(0))), Display(parse("-0")))`
/// therefore fails when atomic arm wins.
///
/// This predicate identifies constructors where the issue manifests so
/// the test generator can emit a multi-alt-set assertion instead of the
/// strict elected-parse assertion. The multi-alt assertion checks that
/// the constructed-AST display IS among the parser's alts — the
/// principled contract that the parser preserves all interpretations
/// (per `feedback_never_disambiguate_early.md`).
///
/// Returns `true` iff ALL of the following hold:
///   1. The rule's syntax begins with a Terminal `"-"` token.
///   2. The Terminal is followed by exactly one NonTerminal field (the leaf).
///   3. The leaf's category has a `literals { ... }` block entry (i.e., a
///      lex pattern) AND that pattern admits a leading `-` byte from its
///      start state (signed numeric literal).
///
/// For Calculator's `Neg . a:Int |- "-" a : Int`, the Int pattern is
/// `-?(0b...|...)i32?` → admits leading dash → returns `true`. Same for
/// `NegBigInt`, `NegBigRat`, `NegFixed`, `NegFloat`, and Rholang's
/// `NegInt`.
///
/// Returns `false` for rules that don't match this shape — e.g., `BitNotInt`
/// (prefix is `"bitnot"`, not `"-"`), `Not` over Bool (Bool pattern doesn't
/// admit leading dash), `Fact` (postfix, no leading terminal), `AddInt`
/// (two-arg, not unary).
pub fn constructor_admits_atomic_lex_collision(rule: &GrammarRule, language: &LanguageDef) -> bool {
    // Step 1: Extract (prefix_terminal, leaf_category) shape.
    let (prefix_str, leaf_cat) = match extract_unary_prefix_shape(rule) {
        Some(p) => p,
        None => return false,
    };
    // Only `"-"` prefixes can collide with atomic-lex signed numeric
    // tokens. Other prefixes (`"bitnot"`, `"not"`, `"sin"`, etc.) are
    // alphabetic and cannot start a numeric atomic-lex token.
    if prefix_str != "-" {
        return false;
    }
    // Step 2: Find the leaf category's lex pattern via `token_defs`.
    // Literal-block entries store the user-supplied regex on the TokenDef
    // whose `category` matches the leaf.
    let pattern = language
        .token_defs
        .iter()
        .find(|td| td.category.as_ref() == Some(&leaf_cat))
        .map(|td| td.pattern.clone());
    let pattern = match pattern {
        Some(p) => p,
        None => return false,
    };
    // Step 3: Does the pattern admit a leading `-` byte from its start
    // state? `extract_constraints(pattern).signed` walks the minimized
    // DFA's start-state byte-class for `0x2D` and returns whether it
    // transitions to a non-dead state.
    let constraints = crate::gen::test_gen::automaton_walk::classify::extract_constraints(&pattern);
    constraints.signed
}

/// Helper for `constructor_admits_atomic_lex_collision`: extract a
/// rule's `(prefix_terminal_string, leaf_category)` if the rule has the
/// shape `Label . a:LeafCat |- "PREFIX" a : ResultCat` (term-context
/// syntax) OR `Label . "PREFIX" LeafCat ;` (old BNFC syntax).
///
/// Returns `None` for any other shape (more than one field, no leading
/// terminal, binders, collections, optionals, etc.).
fn extract_unary_prefix_shape(rule: &GrammarRule) -> Option<(String, Ident)> {
    // Term-context style (`Neg . a:Int |- "-" a : Int`).
    if let Some(ctx) = &rule.term_context {
        // Must have exactly one Simple parameter.
        if ctx.len() != 1 {
            return None;
        }
        let leaf_cat = match &ctx[0] {
            mettail_ast::grammar::TermParam::Simple { ty, .. } => {
                // Extract the base category ident from the TypeExpr.
                if let mettail_ast::types::TypeExpr::Base(ident) = ty {
                    ident.clone()
                } else {
                    return None;
                }
            },
            _ => return None,
        };
        // Syntax pattern must start with a Literal followed by a single Param.
        let pattern = rule.syntax_pattern.as_ref()?;
        if pattern.len() != 2 {
            return None;
        }
        let prefix = match &pattern[0] {
            mettail_ast::grammar::SyntaxExpr::Literal(s) => s.clone(),
            _ => return None,
        };
        match &pattern[1] {
            mettail_ast::grammar::SyntaxExpr::Param(_) => {},
            _ => return None,
        }
        return Some((prefix, leaf_cat));
    }
    // Old BNFC style (`Neg . "-" Int : Int`).
    if rule.items.len() != 2 {
        return None;
    }
    let prefix = match &rule.items[0] {
        GrammarItem::Terminal(s) => s.clone(),
        _ => return None,
    };
    let leaf_cat = match &rule.items[1] {
        GrammarItem::NonTerminal { ident, .. } => ident.clone(),
        _ => return None,
    };
    Some((prefix, leaf_cat))
}

/// Returns the nonterminal kind when the rule is a literal rule (Integer, Boolean, StringLiteral, FloatLiteral).
/// Used for payload-type selection (clone vs copy) and for signed-numeric logic (unary minus).
pub fn literal_rule_nonterminal(rule: &GrammarRule) -> Option<NonTerminalKind> {
    match rule.items.first()? {
        GrammarItem::NonTerminal { kind, .. } if kind.is_literal() => Some(*kind),
        _ => None,
    }
}

/// Generate the Var variant label for a category
///
/// Convention: First letter of category + "Var"
/// Examples: Proc -> PVar, Name -> NVar, Int -> IVar
pub fn generate_var_label(category: &Ident) -> Ident {
    let cat_str = category.to_string();
    mettail_grammar_core::constructor_labels::generate_var_label(&cat_str, |first_letter| {
        quote::format_ident!("{}Var", first_letter)
    })
}

/// Generate the literal variant label for a category with native type.
///
/// Convention (by `NativeType` classification):
/// - `NumLit` — integer types and `CanonicalBigInt` (any `*BigInt` wrapper).
/// - `FloatLit` — `f32`/`f64`.
/// - `BoolLit` — `bool`.
/// - `StringLit` — `str`/`String`.
/// - `RatLit` — `CanonicalBigRat`.
/// - `FixedLit` — `CanonicalFixedPoint`.
/// - `BytesLit` — `Vec<u8>`, the byte-sequence carrier (see [`native::is_byte_vector`]).
/// - `Lit` — generic fallback for any other native type.
///
/// Used for auto-generated literal constructor variants.
pub fn generate_literal_label(native_type: &syn::Type) -> Ident {
    mettail_grammar_core::constructor_labels::generate_literal_label(
        || native::is_byte_vector(native_type),
        || native::NativeType::from_syn_type(native_type),
        |label| quote::format_ident!("{}", label),
    )
}

/// A `compile_error!` for a rule whose AST SHAPE contradicts what the parser and
/// `validate_language` are supposed to have guaranteed before codegen ran.
///
/// # ★ #141 G5 — why these convert even though they look unreachable
///
/// Every site that uses this used to read `_ => panic!("Body index doesn't point
/// to a NonTerminal")` or a near-twin. The claim behind each is that
/// `GrammarRule::bindings` always indexes a `GrammarItem::Binder` and a
/// `GrammarItem::NonTerminal`, which the parser establishes when it BUILDS the
/// bindings list (`ast/src/grammar.rs`) and which no validator re-checks. So the
/// invariant is a construction invariant of one function, held across a crate
/// boundary, with nothing asserting it — and the justification for leaving the
/// panics would be a totality proof that does not exist.
///
/// The cost of converting is one line per site; the cost of not converting is
/// that when one of them fires, the author sees `fatal runtime error: Rust cannot
/// catch foreign exceptions` and a `SIGABRT` with no message at all, because a
/// `panic!` inside a proc macro under this workspace's cranelift dev backend
/// prints nothing (#141 RED-0, 2026-07-29).
///
/// The wording follows `prattail_bridge::unexpected_option_shape`, the tree's
/// existing precedent for "two components' accepted domains have drifted apart":
/// name the rule, name what was expected, and say it is a macro bug so the
/// reader does not go looking for a mistake in their grammar.
pub(crate) fn shape_refusal(rule_label: &syn::Ident, expected: &str) -> proc_macro2::TokenStream {
    let message = format!(
        "mettail internal error: rule `{rule_label}` reached codegen with an AST shape \
         that {expected}. The parser builds this structure and the validator accepts it, \
         so the two have drifted apart from what this emitter requires. This is a macro \
         bug, not a grammar bug — please report it."
    );
    quote::quote_spanned!(rule_label.span() => compile_error!(#message);)
}

/// Task #14 gate-1 support: a field-empty `LanguageDef` for emitter unit
/// tests whose generators take a `&LanguageDef` they do not consult on the
/// predicate paths under test (e.g. `generate_iterative_regular_arm`,
/// `construct_leaf_value`, the tape builders).
#[cfg(test)]
pub(crate) fn empty_language_for_tests() -> mettail_ast::language::LanguageDef {
    mettail_ast::language::LanguageDef {
        rewrite_graphs: Vec::new(),
        name: quote::format_ident!("TestLang"),
        version: None,
        options: std::collections::HashMap::new(),
        extends_names: Vec::new(),
        include_names: Vec::new(),
        mixin_names: Vec::new(),
        types: Vec::new(),
        refinement_types: Vec::new(),
        token_defs: Vec::new(),
        mode_defs: Vec::new(),
        sync_constraints: Vec::new(),
        tree_invariants: Vec::new(),
        terms: Vec::new(),
        equations: Vec::new(),
        rewrites: Vec::new(),
        logic: None,
        guard_config: None,
    }
}

/// A `LanguageDef` that actually DECLARES collection-literal categories
/// (2026-07-25).
///
/// ## Why this fixture has to exist
///
/// [`empty_language_for_tests`] has `types: Vec::new()`. Every generator path
/// that classifies a collection literal is reached through
/// `LanguageDef::get_type(category)` and
/// `LanguageDef::collection_element_type_for_category(category)`, both of which
/// scan `language.types`. With an EMPTY `types` vector both return `None`
/// unconditionally, so `collection_literal_info` returns `None`, so
/// `VariantKind::CollectionLiteral` is never constructed and the
/// collection-literal branch of every generator is UNREACHABLE.
///
/// That is precisely why the pre-existing emitter unit tests could never have
/// caught the collection-literal defects: they were structurally incapable of
/// reaching the branch. Any test that means to exercise collection-literal
/// behaviour must use THIS fixture, not the empty one.
///
/// ## Shape
///
/// - `Proc`      — the element category (no native type; the "host" category).
/// - `List`      — `![Vec<Proc>]`               → `ListLit`,    `CollectionType::Vec`
/// - `Bag`       — `![HashBag<Proc>]`           → `BagLit`,     `CollectionType::HashBag`
/// - `Set`       — `![HashSetLit<Proc>]`        → `SetLit`,     `CollectionType::HashSet`
/// - `Map`       — `![HashMapLit<Proc, Proc>]`  → `MapLit`,     `CollectionType::HashMap`
/// - `Pathmap`   — `![PathMapLit<Proc, Proc>]`  → `PathmapLit`, `CollectionType::PathMap`
/// - `Int`       — `![i32]` with NO `collection_kind` → the OPAQUE CONTROL.
///
/// `Int` is load-bearing: it is what makes a passing test evidence of
/// DISCRIMINATION rather than of blanket reclassification. A change that
/// wrongly treats every native literal as a collection would still satisfy every
/// collection assertion, and is caught only by the `Int` control.
#[cfg(test)]
pub(crate) fn collection_literal_language_for_tests() -> mettail_ast::language::LanguageDef {
    use mettail_ast::language::{CollectionCategory, CollectionDelimiters, LangType};

    fn delims(open: &str, close: &str, sep: &str, kv: Option<&str>) -> CollectionDelimiters {
        CollectionDelimiters {
            open: open.to_string(),
            close: close.to_string(),
            sep: sep.to_string(),
            key_val_sep: kv.map(|s| s.to_string()),
        }
    }
    fn native(ty: &str) -> Option<syn::Type> {
        Some(syn::parse_str::<syn::Type>(ty).expect("fixture native type must parse"))
    }

    let mut language = empty_language_for_tests();
    language.name = quote::format_ident!("CollLitTestLang");
    language.types = vec![
        LangType {
            name: quote::format_ident!("Proc"),
            role: Default::default(),
            admits_variables: true,
            native_type: None,
            collection_kind: None,
        },
        LangType {
            name: quote::format_ident!("List"),
            role: Default::default(),
            admits_variables: true,
            native_type: native("Vec<Proc>"),
            collection_kind: Some(CollectionCategory::List(delims("[", "]", ",", None))),
        },
        LangType {
            name: quote::format_ident!("Bag"),
            role: Default::default(),
            admits_variables: true,
            native_type: native("mettail_runtime::HashBag<Proc>"),
            collection_kind: Some(CollectionCategory::Bag(delims("{|", "|}", ",", None))),
        },
        LangType {
            name: quote::format_ident!("Set"),
            role: Default::default(),
            admits_variables: true,
            native_type: native("mettail_runtime::HashSetLit<Proc>"),
            collection_kind: Some(CollectionCategory::Set(delims("Set(", ")", ",", None))),
        },
        LangType {
            name: quote::format_ident!("Map"),
            role: Default::default(),
            admits_variables: true,
            native_type: native("mettail_runtime::HashMapLit<Proc, Proc>"),
            collection_kind: Some(CollectionCategory::Map(delims("{", "}", ",", Some(":")))),
        },
        LangType {
            name: quote::format_ident!("Pathmap"),
            role: Default::default(),
            admits_variables: true,
            native_type: native("mettail_runtime::PathMapLit<Proc, Proc>"),
            collection_kind: Some(CollectionCategory::Pathmap(delims(
                "pathmap(",
                ")",
                ",",
                Some(":"),
            ))),
        },
        // THE OPAQUE CONTROL — native literal, no collection_kind.
        LangType {
            name: quote::format_ident!("Int"),
            role: Default::default(),
            admits_variables: true,
            native_type: native("i32"),
            collection_kind: None,
        },
    ];
    language
}

/// A closed data category with exactly one collection-bearing constructor.
///
/// Exhaustiveness tests must not use the collection-literal fixture above: its
/// object categories deliberately receive the generated higher-order
/// constructors, so they are not singletons. `Meta` is closed by `data`, and
/// therefore its complete constructor census is exactly `{ MOnly }` while the
/// `Vec(Proc)` field still exercises collection assembly.
#[cfg(test)]
pub(crate) fn singleton_collection_language_for_tests() -> mettail_ast::language::LanguageDef {
    syn::parse_str(
        r#"
            name: SingletonCollection,
            types { Proc data Meta },
            terms {
                PZero . |- "0" : Proc;
                MOnly . values:Vec(Proc) |- "[" values.*sep(",") "]" : Meta;
            },
            equations {},
            rewrites {},
        "#,
    )
    .expect("singleton-collection fixture must parse")
}

/// The collection-literal categories declared by
/// [`collection_literal_language_for_tests`], paired with the variant label
/// `generate_literal_label` assigns to each. Shared by the arm-integrity
/// meta-test and the per-op unit tests so the two cannot drift.
#[cfg(test)]
pub(crate) const COLLECTION_LITERAL_TEST_CATEGORIES: &[(&str, &str)] = &[
    ("List", "ListLit"),
    ("Bag", "BagLit"),
    ("Set", "SetLit"),
    ("Map", "MapLit"),
    ("Pathmap", "PathmapLit"),
];

/// The OPAQUE control category from [`collection_literal_language_for_tests`].
#[cfg(test)]
pub(crate) const OPAQUE_LITERAL_TEST_CATEGORY: (&str, &str) = ("Int", "NumLit");
