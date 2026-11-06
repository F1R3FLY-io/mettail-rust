//! Shared category / HOL-domain helpers for the WPDA/Dovetail codegen path.
//!
//! (The Ascent Datalog generator that previously dominated this module was
//! retired in P6; only the HOL-domain utilities remain.)

use mettail_ast::language::LanguageDef;
use std::collections::BTreeSet;

use crate::gen::term_param_walk::{TermParamLeafKind, TermParamLeaves};
use mettail_ast::types::TypeExpr;

pub(crate) fn contains_function(ty: &TypeExpr) -> bool {
    let mut pending = vec![ty];
    while let Some(ty) = pending.pop() {
        match ty {
            TypeExpr::Arrow { .. } => return true,
            TypeExpr::Base(_) => {},
            TypeExpr::RewriteAlias(inner) | TypeExpr::MultiBinder(inner) => pending.push(inner),
            TypeExpr::Collection { element, .. } => pending.push(element),
            TypeExpr::Refined { base, .. } => pending.push(base),
            TypeExpr::Map { key, value } => {
                pending.push(value);
                pending.push(key);
            },
        }
    }
    false
}

pub(crate) fn has_hol_demand(language: &LanguageDef) -> bool {
    mettail_ast::grammar_shapes::declares_binder(language)
        || language.terms.iter().any(|rule| {
            TermParamLeaves::new(rule.term_context.as_deref().unwrap_or(&[]), false).any(|leaf| {
                match leaf.kind {
                    TermParamLeafKind::Simple { ty, .. }
                    | TermParamLeafKind::Abstraction { ty, .. }
                    | TermParamLeafKind::MultiAbstraction { ty, .. } => contains_function(ty),
                    TermParamLeafKind::GuardBody { .. } => false,
                }
            })
        })
}

pub fn compute_hol_domain_pairs(language: &LanguageDef) -> BTreeSet<(String, String)> {
    if !has_hol_demand(language) {
        return BTreeSet::new();
    }

    let result_categories: Vec<String> = language
        .types
        .iter()
        .filter(|t| !t.is_data())
        .map(|t| t.name.to_string())
        .collect();
    let binder_domains: Vec<String> = language
        .types
        .iter()
        .filter(|t| t.admits_variables())
        .map(|t| t.name.to_string())
        .collect();
    let mut pairs: BTreeSet<(String, String)> = BTreeSet::new();
    for cat in &result_categories {
        for domain in &binder_domains {
            pairs.insert((cat.clone(), domain.clone()));
        }
    }
    pairs
}

#[cfg(test)]
mod tests {
    use super::*;
    use mettail_ast::binder_census::binder_census;
    use mettail_ast::grammar::GrammarItem;
    use std::path::{Path, PathBuf};

    fn parse(body: &str) -> LanguageDef {
        syn::parse_str::<LanguageDef>(body).expect("the test grammar must parse")
    }

    fn repo_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("`macros` is a workspace member, so its manifest dir has a parent")
            .to_path_buf()
    }

    /// Two grammars over the SAME two categories, differing ONLY in whether one rule binds.
    ///
    /// `binding` spells `^x.body:[Name -> Proc]` (a `TermParam::Abstraction`); `inert`
    /// replaces it with a plain `n:Name` parameter. Everything else — the category set, the
    /// rule count, the surface syntax shape — is held fixed, so any difference in the
    /// emitted HOL set is attributable to binder declaration and to nothing else.
    fn minimal_pair() -> (LanguageDef, LanguageDef) {
        let binding = parse(
            r#"
                name: BindingTwin,
                types {
                    Proc
                    Name
                },
                terms {
                    Zero . |- "0" : Proc ;
                    Bind . ^x.body:[Name -> Proc] |- "for" x "." body : Proc ;
                    NLit . |- "n" : Name ;
                },
                equations {},
                rewrites {},
            "#,
        );
        let inert = parse(
            r#"
                name: InertTwin,
                types {
                    Proc
                    Name
                },
                terms {
                    Zero . |- "0" : Proc ;
                    Bind . n:Name, body:Proc |- "for" n "." body : Proc ;
                    NLit . |- "n" : Name ;
                },
                equations {},
                rewrites {},
            "#,
        );
        (binding, inert)
    }

    /// ★ The gate, on a minimal pair: the ONLY difference is one abstraction param.
    #[test]
    fn the_hol_set_is_the_cross_product_with_a_binder_and_empty_without_one() {
        let (binding, inert) = minimal_pair();

        assert!(
            mettail_ast::grammar_shapes::declares_binder(&binding),
            "the binding twin spells `^x.body:[Name -> Proc]`, which is a \
             `TermParam::Abstraction`; if the predicate cannot see it, the gate is reading \
             the wrong field."
        );
        assert!(
            !mettail_ast::grammar_shapes::declares_binder(&inert),
            "the inert twin has no abstraction param and no `GrammarItem::Binder`, so it \
             must not be treated as binding."
        );

        let with_binder = compute_hol_domain_pairs(&binding);
        let without = compute_hol_domain_pairs(&inert);

        // n = 2 categories ⇒ the full cross-product is n² = 4 pairs ⇒ 4·n² = 16 variants.
        assert_eq!(
            with_binder.len(),
            4,
            "a binder-declaring language of 2 categories must get the full 2² cross-product \
             of (category, domain) pairs, got {with_binder:?}"
        );
        for cat in ["Proc", "Name"] {
            for domain in ["Proc", "Name"] {
                assert!(
                    with_binder.contains(&(cat.to_string(), domain.to_string())),
                    "({cat}, {domain}) is missing from the cross-product: {with_binder:?}"
                );
            }
        }

        assert!(
            without.is_empty(),
            "a language that declares no binder must receive NO HOL pairs, got {without:?}. \
             Without a `Lam{{D}}` introduction form the family cannot be constructed and \
             `Apply{{D}}` has nothing to β-reduce."
        );
    }

    #[test]
    fn noadmit_object_is_a_result_category_but_not_a_binding_domain() {
        let language = parse(
            r#"
                name: ClosedObjectHolDomain,
                types { Proc Name noadmit Signature },
                terms {
                    Zero . |- "0" : Proc;
                    Bind . ^x.body:[Name -> Proc] |- "for" x "." body : Proc;
                    Ground . n:Name |- n : Signature;
                },
                equations {},
                rewrites {},
            "#,
        );
        let pairs = compute_hol_domain_pairs(&language);
        assert_eq!(pairs.len(), 6);
        assert!(pairs.contains(&("Signature".into(), "Name".into())));
        assert!(!pairs.iter().any(|(_, domain)| domain == "Signature"));
    }

    /// The legacy positional style spells binding in `items` as a `GrammarItem::Binder`
    /// rather than as a term-context param. Both styles are demand.
    #[test]
    fn a_legacy_positional_binder_is_also_demand() {
        let legacy = parse(
            r#"
                name: LegacyBinderTwin,
                types {
                    Proc
                    Name
                },
                terms {
                    Zero . |- "0" : Proc ;
                    NLit . |- "n" : Name ;
                },
                equations {},
                rewrites {},
            "#,
        );
        // Confirm the fixture is inert BEFORE the positional binder is attached, so the
        // assertion below cannot pass for some unrelated reason.
        assert!(
            compute_hol_domain_pairs(&legacy).is_empty(),
            "the fixture must start inert, or attaching a binder proves nothing"
        );

        let mut with_positional = legacy.clone();
        with_positional.terms[0].items.push(GrammarItem::Binder {
            category: syn::Ident::new("Name", proc_macro2::Span::call_site()),
        });
        assert_eq!(
            compute_hol_domain_pairs(&with_positional).len(),
            4,
            "a rule carrying a `GrammarItem::Binder` binds a variable just as an \
             abstraction param does, so the language must receive the full family."
        );
    }

    #[test]
    fn the_gate_agrees_with_complete_source_demand_over_the_whole_corpus() {
        let census = binder_census(&repo_root()).expect("the language corpus must be walkable");

        // Anti-vacuity floor FIRST: the loop below asserts a property of what the census
        // reports, which is vacuously true over an empty census.
        assert!(
            census.len() >= 30,
            "the census reports only {} declared languages; the loop below would be \
             near-vacuous.",
            census.len()
        );
        let binding = census.iter().filter(|e| e.declares_binder).count();
        assert!(
            binding > 0 && binding < census.len(),
            "the census must report BOTH kinds for this correspondence to have content: \
             {binding} binding of {} total.",
            census.len()
        );

        let mut checked = 0usize;
        for entry in &census {
            // The census answers PRE-composition, and a composed language's `types` are
            // filled in by `merge::apply_*` at macro time. Re-deriving that here would
            // need the macro-time registry, which is empty in a test, so the composed
            // languages are covered by the emission guard instead — it reads output that
            // was produced WITH composition applied.
            if entry.composes {
                continue;
            }
            let path = repo_root().join(&entry.source);
            let source = std::fs::read_to_string(&path)
                .unwrap_or_else(|err| panic!("read {}: {err}", path.display()));
            let file = syn::parse_file(&source)
                .unwrap_or_else(|err| panic!("parse {}: {err}", path.display()));

            for item in &file.items {
                let syn::Item::Macro(item_macro) = item else {
                    continue;
                };
                if !item_macro.mac.path.is_ident("language") {
                    continue;
                }
                let def: LanguageDef = syn::parse2(item_macro.mac.tokens.clone())
                    .unwrap_or_else(|err| panic!("parse a body in {}: {err}", entry.source));
                if def.name.to_string() != entry.name {
                    continue;
                }
                let pairs = compute_hol_domain_pairs(&def);
                let demand =
                    entry.declares_binder || super::function_demand::source_has_function(&def);
                let eligible = def.types.iter().any(|category| !category.is_data())
                    && def.types.iter().any(|category| category.admits_variables());
                assert_eq!(pairs.is_empty(), !(demand && eligible), "{}", entry.name);
                if demand {
                    let open_category_count = def
                        .types
                        .iter()
                        .filter(|category| !category.is_data())
                        .count();
                    let admitted_domain_count = def
                        .types
                        .iter()
                        .filter(|category| category.admits_variables())
                        .count();
                    assert_eq!(
                        pairs.len(),
                        open_category_count * admitted_domain_count,
                        "{} declares {} categories ({} semantic, {} variable-admitting), \
                         so the HOL cross-product has {} result/domain pairs, but {} were produced.",
                        entry.name,
                        entry.category_count,
                        open_category_count,
                        admitted_domain_count,
                        open_category_count * admitted_domain_count,
                        pairs.len(),
                    );
                }
                checked += 1;
            }
        }

        assert!(
            checked >= 30,
            "only {checked} language definition(s) were re-derived and compared against the \
             census; the correspondence is near-vacuous."
        );
    }
}

#[cfg(test)]
#[path = "../../tests/support/function_demand.rs"]
mod function_demand;
