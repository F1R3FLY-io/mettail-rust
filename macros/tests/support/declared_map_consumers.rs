//! Library-level fixture for the checked comparison and hash consumers of a declared map whose
//! key and value categories differ.
//!
//! `language!` emits only `Clone` and `CheckedIterativeBinding` for a generated language, so
//! the checked comparison and hash oracles of `![HashMap<Key, Value>] as Map` cannot live in the
//! integration fixture `declared_map_categories.rs`. This module calls the generators directly,
//! in the pattern of `indexed_scope_consumers.rs`, and emits one Rust file that
//! `scripts/verify-declared-map-consumers.sh` compiles and runs in a scratch crate.

use mettail_ast::language::LanguageDef;
use quote::{format_ident, quote};

/// The `types` and `terms` of the `DeclaredMapCategories` integration fixture.
///
/// That fixture's `options { ... }` block is left out. The parser accepts it, but it only
/// selects what `language!` emits besides the term operations, and no generator called by
/// [`fixture`] reads it. The syntax patterns parse with the same parser that `language!` uses.
/// They are cleared afterwards, as `indexed_scope_consumers.rs` does: every rule here has at
/// most one field, so the declared field order is the complete layout, and the `MapLit`
/// constructor comes from the `Map` type declaration, not from a pattern.
pub(crate) fn language() -> LanguageDef {
    let mut language: LanguageDef = syn::parse_str(
        r#"
        name: DeclaredMapConsumers,
        types {
            noadmit Key;
            noadmit Value;
            noadmit Boxed;
            ![HashMap<Key, Value>] as Map {
                open_parts: ["{"], close_parts: ["}"], sep: ",", key_val_sep: ":",
            }
        },
        terms {
            K0 . |- "k0" : Key;
            K1 . |- "k1" : Key;
            V0 . |- "v0" : Value;
            V1 . |- "v1" : Value;
            Authored . entries:HashMap(Key, Value) |- "auth" "(" entries.*sep(",") ")" : Boxed;
            KeyNested . child:Map |- "key(" child ")" : Key;
            ValueNested . child:Map |- "value(" child ")" : Value;
            ValueEntries . entries:HashMap(Key, Value) |- "nested(" entries.*sep(",") ")" : Value;
            Optional . *opt(entries:HashMap(Key, Value))
                |- "optional" *opt("(" entries.*sep(",") ")") : Boxed;
            Homogeneous . entries:HashMap(Key, Key) |- "same(" entries.*sep(",") ")" : Boxed;
        }, equations {}, rewrites {}
    "#,
    )
    .expect("the DeclaredMapConsumers language declaration parses");
    for rule in &mut language.terms {
        rule.syntax_pattern = None;
    }
    language
}

/// One Rust file: the emitted categories and their consumers, then the behavior source.
///
/// `Clone`, `Eq` and `Hash` are required by the derived `BoundTerm` of every category that
/// holds a `HashMapLit`. Ordinary comparison also supplies the `variant_index_*` functions that
/// both checked emitters call, and the checked hash schedules each map through the checked
/// comparison of its key and value categories, so all four are emitted together.
pub(crate) fn fixture() -> syn::File {
    let language = language();
    let enums = crate::gen::types::enums::generate_ast_enums(&language);
    let clone = super::iterative_clone::generate_iterative_clone(&language);
    let cmp = super::iterative_cmp::generate_iterative_cmp(&language);
    let checked_cmp = super::iterative_cmp::generate_checked_iterative_cmp(&language);
    let hash = super::iterative_hash::generate_iterative_hash(&language);
    // The checked hash emitters (`HashEmissionNames::checked`, `generate_hash_task_enum`,
    // `generate_hash_engine` and `generate_hash_impls`) are private to `iterative_hash`. This
    // function is their only entry reachable from a sibling module. Its name is historical: its
    // body composes exactly those emitters for any language and has no scope-specific part.
    let checked_hash = super::iterative_hash::indexed_scope_checked_fixture(&language);
    let debug = crate::gen::syntax::debug::generate_debug(&language);
    let map_var_label = crate::gen::generate_var_label(&format_ident!("Map"));
    let behavior: syn::File =
        syn::parse_str(include_str!("../fixtures/declared_map_checked_operations.rs"))
            .expect("the declared map behavior source parses as Rust items");
    syn::parse2(quote! {
        #![allow(
            dead_code,
            unused_variables,
            unreachable_patterns,
            non_snake_case,
            non_camel_case_types
        )]
        use std::hash::{Hash, Hasher};
        use std::sync::Arc;
        use mettail_runtime::{
            Binder, BindingFailure, BoundTerm, CheckedFxHasher, CheckedIterativeComparison,
            CheckedIterativeHash, FreeVar, HashMapLit, KeyHashFailure, NativeComparisonFailure,
            OrdVar, Var,
        };
        use proptest::prelude::*;
        #enums #clone #cmp #checked_cmp #hash #checked_hash #debug
        fn map_variable(variable: OrdVar) -> Map { Map::#map_var_label(variable) }
        #behavior
    })
    .expect("the emitted declared map consumers form one Rust file")
}

#[test]
fn declared_map_consumers_emit_executable_fixture() {
    let fixture = fixture();
    if let Some(destination) = std::env::var_os("METTAIL_DECLARED_MAP_CONSUMERS_FIXTURE") {
        let destination = std::path::PathBuf::from(destination);
        let directory = destination
            .parent()
            .expect("METTAIL_DECLARED_MAP_CONSUMERS_FIXTURE names a file inside a directory");
        std::fs::create_dir_all(directory)
            .expect("the directory of the emitted declared map fixture can be created");
        std::fs::write(destination, prettyplease::unparse(&fixture))
            .expect("the emitted declared map fixture can be written");
    }
}
