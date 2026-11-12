use mettail_ast::language::LanguageDef;
use quote::{format_ident, quote};

pub(crate) fn language() -> LanguageDef {
    let mut language: LanguageDef = syn::parse_str(r#"
        name: ScopeConsumers,
        types { Term Case },
        terms {
            Z . |- "z" : Term;
            S . t:Term |- "s" t : Term;
            Empty . |- "empty" : Case;
            Sequence . *opt(^x.a:[Term -> Term]), ts:Vec(Term) |- "seq" *opt(x a) ts : Case;
            ScopeSequence . *opt(^x.a:[Term -> Term]), ts:Vec(Term), ^z.body:[Term -> Term]
                |- "scope_seq" *opt(x a) ts z body : Case;
            Maybe . *opt(^x.body:[Term -> Term]) |- "maybe" *opt(x body) : Case;
            Fields . *opt(^x.a:[Term -> Term]), t:Term, *opt(^[ys].b:[Term* -> Term])
                |- "fields" *opt(x a) t *opt(ys b) : Case;
            Prefix . *opt(^x.a:[Term -> Term]), *opt(^[ys].b:[Term* -> Term]), ^z.body:[Term -> Term]
                |- "prefix" *opt(x a) *opt(ys b) z body : Case;
            MultiPrefix . *opt(^x.a:[Term -> Term]), *opt(^[ys].b:[Term* -> Term]), ^[zs].body:[Term* -> Term]
                |- "multi" *opt(x a) *opt(ys b) zs body : Case;
        }, equations {}, rewrites {}
    "#).unwrap();
    for rule in &mut language.terms {
        rule.syntax_pattern = None;
    }
    language
}

pub(crate) fn fixture() -> syn::File {
    let language = language();
    let enums = crate::gen::types::enums::generate_ast_enums(&language);
    let clone = super::iterative_clone::generate_iterative_clone(&language);
    let comparison_fields = super::iterative_cmp::indexed_scope_comparison_fixture(&language);
    let hash_fields = super::iterative_hash::indexed_scope_hash_fixture(&language);
    let semantic_hash_fields = super::semantic_hash::indexed_scope_semantic_hash_fixture();
    let identity_behavior: syn::File =
        syn::parse_str(include_str!("../fixtures/indexed_scope_identity.rs")).unwrap();
    let cmp = super::iterative_cmp::generate_iterative_cmp(&language);
    let checked_cmp = super::iterative_cmp::generate_checked_iterative_cmp(&language);
    let hash = super::iterative_hash::generate_iterative_hash(&language);
    let checked_hash = super::iterative_hash::indexed_scope_checked_fixture(&language);
    let semantic = super::semantic_hash::generate_semantic_hash(&language);
    let debug = crate::gen::syntax::debug::generate_debug(&language);
    let depth = super::depth::generate_term_depth_methods(&language);
    let ground = super::ground::generate_is_ground_methods(&language);
    let source = super::checked_source::generate_checked_source(&language);
    let source_fields = super::checked_source::indexed_scope_source_fixture();
    let depth_fields = super::depth::indexed_scope_depth_fixture(&language);
    let ground_fields = super::ground::indexed_scope_ground_fixture(&language);
    let debug_fields = crate::gen::syntax::debug::indexed_scope_debug_fixture(&language);
    let observation_behavior: syn::File =
        syn::parse_str(include_str!("../fixtures/indexed_scope_observations.rs")).unwrap();
    let subst = super::subst::generate_substitution(&language);
    let normalize = super::normalize::generate_normalize_functions(&language, &[]);
    let normalize_fields = super::normalize::indexed_scope_normalization_fixture(&language);
    let normalize_optional = super::normalize::indexed_scope_optional_normalization_fixture();
    let normalization_behavior: syn::File =
        syn::parse_str(include_str!("../fixtures/indexed_scope_normalization.rs")).unwrap();
    let var = crate::gen::generate_var_label(&format_ident!("Term"));
    use crate::gen::runtime::dovetail_report::{
        op_enum, reconstruct, semantic_adapter::SemanticAdapterLayout, typed_lowering,
    };
    let layout = SemanticAdapterLayout::derive(&language).unwrap();
    let string_lowerers =
        crate::gen::runtime::dovetail_report::indexed_scope_string_fixture(&language);
    let string_fields =
        crate::gen::runtime::dovetail_report::indexed_scope_string_fields_fixture(&language);
    let string_behavior: syn::File =
        syn::parse_str(include_str!("../fixtures/indexed_scope_string.rs")).unwrap();
    let operators = op_enum::generate_dovetail_op_enum_from_layout(&language, &layout);
    let lower_engine = typed_lowering::lowering_pda_support(&language, &layout);
    let lowerers = language
        .types
        .iter()
        .map(|ty| typed_lowering::category_lowering_typed(&language, &ty.name, &layout));
    let reconstructors = reconstruct::all_reconstructors(&language, &layout);
    let inverse_fields = reconstruct::indexed_scope_inverse_fixture(&language);
    let lower_fields = typed_lowering::indexed_scope_lower_fixture(&language);
    let semantic_behavior: syn::File =
        syn::parse_str(include_str!("../fixtures/indexed_scope_semantic.rs")).unwrap();
    let behavior: syn::File =
        syn::parse_str(include_str!("../fixtures/indexed_scope_consumers.rs")).unwrap();
    syn::parse2(quote! {
        #![allow(dead_code, unused_variables, unreachable_patterns, non_snake_case, non_camel_case_types)]
        use std::sync::Arc;
        use std::hash::{Hash, Hasher};
        use mettail_runtime::{Binder, BoundVar, FreeVar, OrdVar, Scope, Var, CheckedIterativeComparison, CheckedIterativeHash};
        use proptest::prelude::*;
        type Single = Scope<Binder<String>, Arc<Term>>;
        type Multiple = Scope<Vec<Binder<String>>, Arc<Term>>;
        #enums #clone #cmp #checked_cmp #hash #checked_hash #semantic
        #debug #depth #ground #source #subst #normalize
        fn variable(v: OrdVar) -> Term { Term::#var(v) }
        #comparison_fields #hash_fields #semantic_hash_fields #identity_behavior
        #source_fields #depth_fields #ground_fields #debug_fields
        #normalize_fields #normalize_optional #normalization_behavior
        #behavior #observation_behavior
        mod string_semantic { use super::*; #string_lowerers #string_fields #string_behavior }
        mod typed_semantic {
            use super::*;
            use rigail::Semiring;
            #operators #lower_engine #(#lowerers)* #(#reconstructors)*
            #inverse_fields #lower_fields #semantic_behavior
        }
    }).unwrap()
}

#[test]
fn indexed_scope_consumers_emit_executable_fixture() {
    let fixture = fixture();
    if let Some(destination) = std::env::var_os("METTAIL_INDEXED_SCOPE_CONSUMERS_FIXTURE") {
        let destination = std::path::PathBuf::from(destination);
        std::fs::create_dir_all(destination.parent().unwrap()).unwrap();
        std::fs::write(destination, prettyplease::unparse(&fixture)).unwrap();
    }
}
