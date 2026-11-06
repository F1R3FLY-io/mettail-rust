use super::*;
use crate::gen::term_ops::subst::{rule_to_variant_kind, VariantKind};
use crate::gen::types::enums::generate_ast_enums;
use mettail_ast::grammar::TermParam;
use mettail_ast::types::CollectionType;
use proptest::prelude::*;
use quote::ToTokens;
use std::sync::atomic::{AtomicUsize, Ordering};

fn id(name: &str) -> syn::Ident {
    syn::Ident::new(name, proc_macro2::Span::call_site())
}

fn base(name: &str) -> TypeExpr {
    TypeExpr::Base(id(name))
}

fn arrow(domain: TypeExpr, codomain: TypeExpr) -> TypeExpr {
    TypeExpr::Arrow {
        domain: Box::new(domain),
        codomain: Box::new(codomain),
    }
}

fn refined(ty: TypeExpr) -> TypeExpr {
    TypeExpr::Refined {
        var: id("x"),
        base: Box::new(ty),
        predicate_repr: "preserved(x)".into(),
    }
}

fn language(ty: TypeExpr, optional: bool) -> LanguageDef {
    let mut language: LanguageDef = syn::parse_str(
        r#"
        name: FunctionCarrier,
        types { Proc Name noadmit Closed data Token }
        terms { Hold . value:Proc |- "hold" value : Proc; }
        equations {} rewrites {}
    "#,
    )
    .unwrap();
    let param = TermParam::Simple { name: id("value"), ty };
    language.terms[0].term_context = Some(vec![if optional {
        TermParam::Optional { params: vec![param] }
    } else {
        param
    }]);
    language
}

fn field_tokens(language: &LanguageDef) -> String {
    let file: syn::File = syn::parse2(generate_ast_enums(language)).unwrap();
    for item in file.items {
        if let syn::Item::Enum(item) = item {
            if item.ident != "Proc" {
                continue;
            }
            for variant in item.variants {
                if variant.ident == "Hold" {
                    assert_eq!(variant.fields.len(), 1);
                    return variant
                        .fields
                        .iter()
                        .next()
                        .unwrap()
                        .ty
                        .to_token_stream()
                        .to_string();
                }
            }
        }
    }
    panic!("missing emitted Hold field")
}

fn descriptor(language: &LanguageDef) -> (String, Option<CollectionType>, bool, bool) {
    match rule_to_variant_kind(&language.terms[0], language) {
        VariantKind::Regular { fields, .. } => {
            assert_eq!(fields.len(), 1);
            let info = &fields[0];
            assert_eq!(info.is_collection, info.coll_type.is_some());
            assert!(!info.is_predicate);
            (
                info.category.to_string(),
                info.coll_type.clone(),
                info.is_optional,
                info.opaque_leaf.is_some(),
            )
        },
        VariantKind::Collection { element_cat, coll_type, .. } => {
            (element_cat.to_string(), Some(coll_type), false, false)
        },
        _ => panic!("field classification must describe the emitted field"),
    }
}

fn assert_field(
    ty: TypeExpr,
    expected: &str,
    category: &str,
    collection: Option<CollectionType>,
    optional: bool,
) {
    let language = language(ty, optional);
    validate_function_fields(&language).unwrap();
    let expected: syn::Type = syn::parse_str(expected).unwrap();
    assert_eq!(field_tokens(&language), expected.to_token_stream().to_string());
    assert_eq!(
        descriptor(&language),
        (category.into(), collection, optional, category == "String")
    );
}

fn assert_refusal(ty: TypeExpr, optional: bool) {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let mut language = language(ty, optional);
    language.name = id(&format!(
        "CarrierRefusal{}N{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let destination = crate::logic::writer::lang_generated_dir(&language.name.to_string());
    assert!(!destination.exists());
    assert!(validate_function_fields(&language).is_err());
    assert!(matches!(
        rule_to_variant_kind(&language.terms[0], &language),
        VariantKind::Refused { .. }
    ));
    let emitted = generate_ast_enums(&language).to_string();
    assert!(emitted.contains("compile_error"));
    assert!(!emitted.contains("pub enum"));
    assert!(crate::gen::generate_all(&language).is_err());
    assert!(!destination.exists(), "refusal published generated files");
}

fn arb_carrier() -> BoxedStrategy<(TypeExpr, String)> {
    prop_oneof![Just((base("Proc"), "Proc".into())), Just((base("Name"), "Name".into()))]
        .prop_recursive(4, 48, 2, |inner| {
            prop_oneof![
                inner
                    .clone()
                    .prop_map(|(ty, category)| (refined(ty), category)),
                (inner.clone(), inner, any::<bool>()).prop_map(
                    |((domain, _), (result, category), multiple)| {
                        let domain = if multiple {
                            TypeExpr::MultiBinder(Box::new(domain))
                        } else {
                            domain
                        };
                        (arrow(domain, result), category)
                    }
                ),
            ]
        })
        .boxed()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn emitted_fields_and_metadata_keep_the_source_selected_carrier((domain, _) in arb_carrier(), (result, category) in arb_carrier(), optional in any::<bool>()) {
        let ty = arrow(domain, result);
        let before = ty.clone();
        let (original, selected) = physical_category(&ty).unwrap();
        prop_assert!(std::ptr::eq(original, &ty));
        prop_assert_eq!(selected.to_string(), category.as_str());
        prop_assert_eq!(&ty, &before);
        let expected = if optional { format!("Option<std::sync::Arc<{category}>>") } else { format!("std::sync::Arc<{category}>") };
        assert_field(ty, &expected, &category, None, optional);
    }

    #[test]
    fn flat_container_fields_and_refinements_keep_exact_outer_shape((element, category) in arb_carrier(), kind in 0usize..4, optional in any::<bool>(), depth in 0usize..6) {
        let element = arrow(base("Proc"), element);
        let (mut ty, coll_type, token) = match kind {
            0 => (TypeExpr::Collection { coll_type: CollectionType::Vec, element: Box::new(element) }, CollectionType::Vec, format!("Vec<{category}>")),
            1 => (TypeExpr::Collection { coll_type: CollectionType::HashBag, element: Box::new(element) }, CollectionType::HashBag, format!("mettail_runtime::HashBag<{category}>")),
            2 => (TypeExpr::Collection { coll_type: CollectionType::HashSet, element: Box::new(element) }, CollectionType::HashSet, format!("mettail_runtime::HashSetLit<{category}>")),
            _ => (TypeExpr::Map { key: Box::new(element.clone()), value: Box::new(element) }, CollectionType::HashMap, format!("mettail_runtime::HashMapLit<{category}, {category}>")),
        };
        for _ in 0..depth { ty = refined(ty); }
        let token = if optional { format!("Option<{token}>") } else { token };
        assert_field(ty, &token, &category, Some(coll_type), optional);
    }

    #[test]
    fn missing_pairs_and_aliases_refuse_at_every_publication_entry(choice in 0usize..5, nesting in 0usize..6, optional in any::<bool>()) {
        let mut ty = match choice {
            0 => arrow(base("Closed"), base("Proc")),
            1 => arrow(base("Proc"), base("Token")),
            2 => arrow(base("Missing"), base("Proc")),
            3 => arrow(base("Proc"), base("Missing")),
            _ => arrow(TypeExpr::RewriteAlias(Box::new(base("Proc"))), base("Proc")),
        };
        for _ in 0..nesting { ty = arrow(base("Proc"), ty); }
        assert_refusal(ty, optional);
    }

    #[test]
    fn unsupported_function_field_shapes_never_publish(kind in 0usize..7, depth in 0usize..5, optional in any::<bool>()) {
        let function = arrow(base("Proc"), base("Proc"));
        let mut ty = match kind {
            0 => TypeExpr::MultiBinder(Box::new(function)),
            1 => TypeExpr::Collection { coll_type: CollectionType::Vec, element: Box::new(TypeExpr::Collection { coll_type: CollectionType::Vec, element: Box::new(function) }) },
            2 => TypeExpr::Map { key: Box::new(function), value: Box::new(base("Name")) },
            3 => arrow(base("Proc"), TypeExpr::Collection { coll_type: CollectionType::Vec, element: Box::new(function) }),
            4 => arrow(TypeExpr::Collection { coll_type: CollectionType::Vec, element: Box::new(function) }, base("Proc")),
            5 => TypeExpr::Collection { coll_type: CollectionType::HashMap, element: Box::new(function) },
            _ => TypeExpr::Collection { coll_type: CollectionType::PathMap, element: Box::new(function) },
        };
        for _ in 0..depth { ty = refined(ty); }
        assert_refusal(ty, optional);
    }

    #[test]
    fn authored_scope_outer_arrow_does_not_require_a_hol_pair(multiple in any::<bool>(), nested_function in any::<bool>()) {
        let body = if nested_function { arrow(base("Proc"), base("Proc")) } else { base("Token") };
        let domain = if multiple { TypeExpr::MultiBinder(Box::new(base("Name"))) } else { base("Name") };
        let ty = arrow(domain, body);
        let mut language = language(base("Proc"), false);
        language.terms[0].term_context = Some(vec![if multiple {
            TermParam::MultiAbstraction { binder: id("xs"), body: id("value"), ty }
        } else { TermParam::Abstraction { binder: id("x"), body: id("value"), ty } }]);
        validate_function_fields(&language).unwrap();
        let tokens = field_tokens(&language);
        prop_assert!(tokens.contains("Scope"));
        prop_assert!(tokens.contains(if nested_function { "Proc" } else { "Token" }), "scope body category changed");
        prop_assert!(matches!(rule_to_variant_kind(&language.terms[0], &language), VariantKind::Binder { .. } | VariantKind::MultiBinder { .. }), "scope classification changed");
    }
}

#[test]
fn source_types_remain_distinct_when_physical_carriers_coincide() {
    let first = arrow(base("Proc"), base("Name"));
    let second = arrow(base("Name"), base("Name"));
    assert_ne!(first, second);
    assert_eq!(physical_category(&first).unwrap().1, physical_category(&second).unwrap().1);
    assert_field(arrow(first, second), "std::sync::Arc<Name>", "Name", None, false);
}

#[test]
fn unchanged_nonfunction_fields_keep_native_and_collection_shapes() {
    for optional in [false, true] {
        assert_field(
            base("Proc"),
            if optional {
                "Option<std::sync::Arc<Proc>>"
            } else {
                "std::sync::Arc<Proc>"
            },
            "Proc",
            None,
            optional,
        );
        assert_field(
            refined(base("Ident")),
            if optional {
                "Option<std::string::String>"
            } else {
                "std::string::String"
            },
            "String",
            None,
            optional,
        );
        assert_field(
            TypeExpr::Collection {
                coll_type: CollectionType::Vec,
                element: Box::new(base("Proc")),
            },
            if optional {
                "Option<Vec<Proc>>"
            } else {
                "Vec<Proc>"
            },
            "Proc",
            Some(CollectionType::Vec),
            optional,
        );
    }
}

#[test]
fn validation_checks_authored_scope_children_and_both_map_children() {
    for bad_key in [false, true] {
        let good = arrow(base("Proc"), base("Proc"));
        let bad = arrow(base("Missing"), base("Proc"));
        let ty = if bad_key {
            TypeExpr::Map {
                key: Box::new(bad),
                value: Box::new(good),
            }
        } else {
            TypeExpr::Map {
                key: Box::new(good),
                value: Box::new(bad),
            }
        };
        assert_refusal(ty, false);
    }
    let mut language = language(base("Proc"), false);
    language.terms[0].term_context = Some(vec![TermParam::Abstraction {
        binder: id("x"),
        body: id("value"),
        ty: arrow(base("Name"), arrow(base("Missing"), base("Proc"))),
    }]);
    assert!(validate_function_fields(&language).is_err());
}

#[test]
fn structural_carriers_are_never_selected_by_discarding_containers() {
    for ty in [
        TypeExpr::Collection {
            coll_type: CollectionType::Vec,
            element: Box::new(base("Proc")),
        },
        TypeExpr::Map {
            key: Box::new(base("Proc")),
            value: Box::new(base("Proc")),
        },
        TypeExpr::MultiBinder(Box::new(base("Proc"))),
    ] {
        assert!(physical_category(&ty).is_err());
    }
}

#[test]
fn deep_carrier_selection_and_preflight_use_a_bounded_call_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut ty = base("Proc");
            for _ in 0..20_000 {
                ty = arrow(base("Name"), ty);
            }
            assert_eq!(physical_category(&ty).unwrap().1, "Proc");
            let mut ty = arrow(base("Name"), base("Proc"));
            for _ in 0..20_000 {
                ty = refined(ty);
            }
            let language = language(ty, false);
            validate_function_fields(&language).unwrap();
            assert_eq!(descriptor(&language).0, "Proc");
        })
        .unwrap()
        .join()
        .unwrap();
}
