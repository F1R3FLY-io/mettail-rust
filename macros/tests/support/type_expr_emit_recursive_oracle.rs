use super::*;
use mettail_ast::types::CollectionType;
use proc_macro2::Span;
use syn::Ident;

fn ident(name: &str) -> Ident {
    Ident::new(name, Span::call_site())
}

fn rust_type_recursive(ty: &TypeExpr) -> TokenStream {
    match ty {
        TypeExpr::RewriteAlias(_) => syn::Error::new(
            Span::call_site(),
            "rewrite aliases must be normalized before type generation",
        )
        .to_compile_error(),
        TypeExpr::Base(ident) => quote! { #ident },
        TypeExpr::Collection { coll_type, element } => {
            let element = rust_type_recursive(element);
            match coll_type {
                CollectionType::HashBag | CollectionType::HashMap | CollectionType::PathMap => {
                    quote! { mettail_runtime::HashBag<#element> }
                },
                CollectionType::HashSet => quote! { mettail_runtime::HashSetLit<#element> },
                CollectionType::Vec => quote! { Vec<#element> },
            }
        },
        TypeExpr::Arrow { codomain, .. } => rust_type_recursive(codomain),
        TypeExpr::MultiBinder(inner) => {
            let inner = rust_type_recursive(inner);
            quote! { Vec<#inner> }
        },
        TypeExpr::Refined { base, .. } => rust_type_recursive(base),
        TypeExpr::Map { key, value } => {
            let key = rust_type_recursive(key);
            let value = rust_type_recursive(value);
            quote! { mettail_runtime::HashMapLit<#key, #value> }
        },
    }
}

fn field_type_recursive(ty: &TypeExpr) -> TokenStream {
    match ty {
        TypeExpr::RewriteAlias(_) => syn::Error::new(
            Span::call_site(),
            "rewrite aliases must be normalized before field generation",
        )
        .to_compile_error(),
        TypeExpr::Base(ident) => match NonTerminalKind::classify(&ident.to_string()) {
            NonTerminalKind::Var => quote! { mettail_runtime::OrdVar },
            NonTerminalKind::Integer => quote! { i64 },
            NonTerminalKind::Boolean => quote! { bool },
            NonTerminalKind::StringLiteral | NonTerminalKind::Ident => {
                quote! { std::string::String }
            },
            NonTerminalKind::FloatLiteral => quote! { mettail_runtime::CanonicalFloat64 },
            NonTerminalKind::Category => quote! { std::sync::Arc<#ident> },
        },
        TypeExpr::Collection { coll_type, element } => {
            let element = rust_type_recursive(element);
            match coll_type {
                CollectionType::HashBag | CollectionType::HashMap | CollectionType::PathMap => {
                    quote! { mettail_runtime::HashBag<#element> }
                },
                CollectionType::HashSet => quote! { mettail_runtime::HashSetLit<#element> },
                CollectionType::Vec => quote! { Vec<#element> },
            }
        },
        TypeExpr::Arrow { codomain, .. } => {
            let result = rust_type_recursive(codomain);
            quote! { std::sync::Arc<#result> }
        },
        TypeExpr::MultiBinder(inner) => {
            let inner = rust_type_recursive(inner);
            quote! { Vec<#inner> }
        },
        TypeExpr::Refined { base, .. } => field_type_recursive(base),
        TypeExpr::Map { key, value } => {
            let key = rust_type_recursive(key);
            let value = rust_type_recursive(value);
            quote! { mettail_runtime::HashMapLit<#key, #value> }
        },
    }
}

fn all_variant_fixture() -> TypeExpr {
    TypeExpr::Map {
        key: Box::new(TypeExpr::Refined {
            var: ident("key"),
            base: Box::new(TypeExpr::Base(ident("Key"))),
            predicate_repr: "KeyPred(key)".to_string(),
        }),
        value: Box::new(TypeExpr::Collection {
            coll_type: CollectionType::HashSet,
            element: Box::new(TypeExpr::MultiBinder(Box::new(TypeExpr::Collection {
                coll_type: CollectionType::PathMap,
                element: Box::new(TypeExpr::Arrow {
                    domain: Box::new(TypeExpr::Base(ident("Domain"))),
                    codomain: Box::new(TypeExpr::Base(ident("Value"))),
                }),
            }))),
        }),
    }
}

#[test]
fn iterative_type_emitters_match_recursive_equations() {
    let fixture = all_variant_fixture();
    assert_eq!(
        type_expr_to_rust_type(&fixture).to_string(),
        rust_type_recursive(&fixture).to_string()
    );

    let field_fixtures = [
        TypeExpr::Base(ident("Var")),
        TypeExpr::Base(ident("Integer")),
        TypeExpr::Base(ident("Boolean")),
        TypeExpr::Base(ident("StringLiteral")),
        TypeExpr::Base(ident("Ident")),
        TypeExpr::Base(ident("FloatLiteral")),
        TypeExpr::Base(ident("Proc")),
        fixture,
    ];
    for ty in &field_fixtures {
        assert_eq!(
            type_expr_to_field_type(ty, None).to_string(),
            field_type_recursive(ty).to_string(),
            "field type moved for {}",
            rust_type_recursive(ty)
        );
    }
}

#[test]
fn optional_ident_field_uses_the_exact_token_text_carrier() {
    let ident_param = TermParam::Simple {
        name: ident("name"),
        ty: TypeExpr::Base(ident("Ident")),
    };
    assert_eq!(
        optional_param_field(&ident_param)
            .into_iter()
            .next()
            .unwrap()
            .to_string(),
        quote! { Option<std::string::String> }.to_string(),
        "an optional builtin Ident is token text, never an Arc to an invented category",
    );

    let category_param = TermParam::Simple {
        name: ident("child"),
        ty: TypeExpr::Base(ident("Proc")),
    };
    assert_eq!(
        optional_param_field(&category_param)
            .into_iter()
            .next()
            .unwrap()
            .to_string(),
        quote! { Option<std::sync::Arc<Proc>> }.to_string(),
        "ordinary optional categories retain their typed Arc carrier",
    );
}

#[test]
fn iterative_type_emitters_handle_20k_nesting_on_a_256k_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut rust_ty = TypeExpr::Base(ident("Leaf"));
            for _ in 0..20_000 {
                rust_ty = TypeExpr::MultiBinder(Box::new(rust_ty));
            }
            let emitted = type_expr_to_rust_type(&rust_ty);
            assert!(emitted.to_string().contains("Leaf"));

            let mut field_ty = TypeExpr::Base(ident("Proc"));
            for depth in 0..20_000 {
                field_ty = TypeExpr::Refined {
                    var: ident("x"),
                    base: Box::new(field_ty),
                    predicate_repr: depth.to_string(),
                };
            }
            assert_eq!(
                type_expr_to_field_type(&field_ty, None).to_string(),
                "std :: sync :: Arc < Proc >"
            );
        })
        .expect("spawn low-stack type-emitter gate")
        .join()
        .expect("type emitters must not consume nesting-proportional native stack");
}

#[test]
fn graph_alias_type_emitters_refuse_without_inventing_a_carrier() {
    for source in [
        "Rewrite(Expr)",
        "Vec(Rewrite(Expr))",
        "[Rewrite(Expr) -> Expr]",
        "HashMap(Rewrite(Expr), Expr)",
    ] {
        let ty: TypeExpr = syn::parse_str(source).unwrap();
        for tokens in [type_expr_to_rust_type(&ty), type_expr_to_field_type(&ty, None)] {
            let text = tokens.to_string();
            assert!(text.contains("compile_error"), "{source}: {text}");
            assert!(text.contains("rewrite aliases must be normalized"));
            assert!(!text.contains("Unknown"));
            assert!(!text.contains("dyn"));
        }
    }
}

#[test]
fn structural_function_results_require_a_declared_category() {
    for source in ["[Proc -> Vec(Proc)]", "[Proc -> HashMap(Proc, Proc)]"] {
        let ty: TypeExpr = syn::parse_str(source).unwrap();
        for tokens in [type_expr_to_rust_type(&ty), type_expr_to_field_type(&ty, None)] {
            assert!(tokens.to_string().contains("compile_error"));
            assert!(tokens.to_string().contains("structural container"));
        }
    }
}
