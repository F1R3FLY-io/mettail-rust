use super::*;

pub(crate) fn scope_field(multiple: bool, optional: bool) -> FieldInfo {
    let domain = if multiple {
        TypeExpr::MultiBinder(Box::new(TypeExpr::Base(format_ident!("Term"))))
    } else {
        TypeExpr::Base(format_ident!("Term"))
    };
    scope_field_info(&domain, &TypeExpr::Base(format_ident!("Term")), multiple, optional).unwrap()
}

fn match_arms(tokens: TokenStream) -> Vec<syn::Arm> {
    syn::parse2::<syn::ExprMatch>(quote! { match value { #tokens } })
        .unwrap()
        .arms
}

pub(crate) fn fixture() -> (syn::File, LanguageDef, Vec<VariantKind>) {
    let mut language: LanguageDef = syn::parse_str(
        "name: IndexedScopes, types { Term Case }, terms {
            Z . |- \"z\" : Term;
            Pair . a:Term, b:Term |- \"pair\" a b : Term;
            Lam . body:Term |- \"lam\" body : Term;
            Many . body:Term |- \"many\" body : Term;
            Empty . |- \"empty\" : Case;
        }, equations {}, rewrites {}",
    )
    .unwrap();
    for (label, multiple) in [("Lam", false), ("Many", true)] {
        let rule = language
            .terms
            .iter_mut()
            .find(|r| r.label == label)
            .unwrap();
        let domain = if multiple {
            TypeExpr::MultiBinder(Box::new(TypeExpr::Base(format_ident!("Term"))))
        } else {
            TypeExpr::Base(format_ident!("Term"))
        };
        let ty = TypeExpr::Arrow {
            domain: Box::new(domain),
            codomain: Box::new(TypeExpr::Base(format_ident!("Term"))),
        };
        rule.term_context = Some(vec![if multiple {
            TermParam::MultiAbstraction {
                binder: format_ident!("xs"),
                body: format_ident!("body"),
                ty,
            }
        } else {
            TermParam::Abstraction {
                binder: format_ident!("x"),
                body: format_ident!("body"),
                ty,
            }
        }]);
        rule.syntax_pattern = None;
    }
    let ordinary = FieldInfo {
        map_key_category: None,
        category: format_ident!("Term"),
        is_collection: false,
        coll_type: None,
        is_predicate: false,
        is_optional: false,
        opaque_leaf: None,
        scope: None,
    };
    let variants = [
        VariantKind::Regular {
            label: format_ident!("Fields"),
            fields: vec![
                scope_field(false, false),
                ordinary,
                scope_field(true, true),
                scope_field(true, false),
                scope_field(false, true),
            ],
        },
        VariantKind::Binder {
            label: format_ident!("Prefix"),
            pre_scope_fields: vec![scope_field(false, true), scope_field(true, false)],
            binder_cat: format_ident!("Term"),
            body_cat: format_ident!("Term"),
        },
        VariantKind::MultiBinder {
            label: format_ident!("MultiPrefix"),
            pre_scope_fields: vec![scope_field(false, false), scope_field(true, true)],
            binder_cat: format_ident!("Term"),
            body_cat: format_ident!("Term"),
        },
        VariantKind::Regular {
            label: format_ident!("Absent"),
            fields: vec![scope_field(false, true)],
        },
    ];
    let mut declarations: syn::File =
        syn::parse2(crate::gen::types::enums::generate_ast_enums(&language)).unwrap();
    declarations.items.retain(|item| matches!(item, syn::Item::Enum(item) if language.types.iter().any(|ty| ty.name == item.ident)));
    for item in &mut declarations.items {
        let syn::Item::Enum(item) = item else {
            unreachable!()
        };
        item.attrs = vec![syn::parse_quote!(#[derive(Clone, Debug, PartialEq, Eq)])];
        if item.ident == "Case" {
            let extra: syn::ItemEnum = syn::parse_quote! {
                enum Extra {
                    Fields(Single, Arc<Term>, Option<Multiple>, Multiple, Option<Single>),
                    Prefix(Option<Single>, Multiple, Single),
                    MultiPrefix(Single, Option<Multiple>, Multiple),
                    Absent(Option<Single>),
                }
            };
            item.variants.extend(extra.variants);
        }
    }
    let mut generated: syn::File = syn::parse2(generate_substitution(&language)).unwrap();
    let category = format_ident!("Case");
    let visits: Vec<_> = variants
        .iter()
        .flat_map(|v| match_arms(generate_visit_variant_arm(&category, v, &language)))
        .collect();
    let assemblies: Vec<_> = variants
        .iter()
        .flat_map(|v| {
            match_arms(generate_assemble_arm_for_variant(&category, v, &language).unwrap())
        })
        .collect();
    let tasks: Vec<_> = variants
        .iter()
        .map(|v| {
            let declaration = generate_assemble_variant_decl(&category, v, &language).unwrap();
            let item: syn::ItemEnum = syn::parse2(quote! { enum Task { #declaration } }).unwrap();
            item.variants.into_iter().next().unwrap()
        })
        .collect();
    let mut replaced = [false; 3];
    for item in &mut generated.items {
        match item {
            syn::Item::Enum(item) if item.ident == "SubstTask" => {
                item.variants.extend(tasks.clone());
                replaced[0] = true;
            },
            syn::Item::Fn(item) if item.sig.ident == "subst_visit_case" => {
                let Some(syn::Stmt::Expr(syn::Expr::Match(dispatch), _)) =
                    item.block.stmts.last_mut()
                else {
                    panic!("production visit dispatch")
                };
                dispatch.arms.extend(visits.clone());
                replaced[1] = true;
            },
            syn::Item::Fn(item) if item.sig.ident == "subst_iterative" => {
                let Some(syn::Stmt::Expr(syn::Expr::While(driver), _)) =
                    item.block.stmts.first_mut()
                else {
                    panic!("production work stack")
                };
                let Some(syn::Stmt::Expr(syn::Expr::Match(dispatch), _)) =
                    driver.body.stmts.first_mut()
                else {
                    panic!("production task dispatch")
                };
                dispatch.arms.extend(assemblies.clone());
                replaced[2] = true;
            },
            _ => {},
        }
    }
    assert_eq!(replaced, [true; 3]);
    let behavior: syn::File =
        syn::parse_str(include_str!("../fixtures/indexed_scope_binding.rs")).unwrap();
    let variable = generate_var_label(&format_ident!("Term"));
    let file = syn::parse2(quote! {
        #![allow(dead_code, unused_variables, unreachable_patterns, non_snake_case, non_camel_case_types)]
        use std::sync::Arc;
        use mettail_runtime::{Binder, BoundVar, FreeVar, OrdVar, Scope, Var};
        use proptest::prelude::*;
        type Single = Scope<Binder<String>, Arc<Term>>;
        type Multiple = Scope<Vec<Binder<String>>, Arc<Term>>;
        #declarations
        #generated
        fn tvar(variable: OrdVar) -> Term { Term::#variable(variable) }
        #behavior
    }).unwrap();
    (file, language, variants.to_vec())
}

#[test]
fn indexed_scope_binding_emits_executable_fixture() {
    let (fixture, _, _) = fixture();
    if let Some(destination) = std::env::var_os("METTAIL_INDEXED_SCOPE_FIXTURE") {
        let destination = std::path::PathBuf::from(destination);
        std::fs::create_dir_all(destination.parent().unwrap()).unwrap();
        std::fs::write(destination, prettyplease::unparse(&fixture)).unwrap();
    }
}
