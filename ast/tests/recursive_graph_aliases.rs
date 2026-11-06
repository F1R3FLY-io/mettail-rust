use mettail_ast::auto_inject::reconstruct_language_def_from_tokens;
use mettail_ast::grammar::{convert_term_context_to_items, TermParam};
use mettail_ast::identity::language_definition_fingerprint;
use mettail_ast::language::{LanguageDef, RuleContextType};
use mettail_ast::types::{CollectionType, TypeExpr};
use mettail_grammar_core::rewrite_family::{RewriteGraphDeclaration, RewriteGraphRegistry};
use proc_macro2::{Ident, Span};
use proptest::prelude::*;

fn id(name: &str) -> Ident {
    Ident::new(name, Span::call_site())
}
fn base(name: &str) -> TypeExpr {
    TypeExpr::Base(id(name))
}
fn alias(ty: TypeExpr) -> TypeExpr {
    TypeExpr::RewriteAlias(Box::new(ty))
}
fn parse(source: &str) -> LanguageDef {
    syn::parse_str(source).unwrap()
}
fn registry<'a>(ordinary: &'a [&'a str]) -> RewriteGraphRegistry<'a> {
    RewriteGraphRegistry::admit(
        ordinary,
        &[
            RewriteGraphDeclaration { name: "H", endpoint: "R" },
            RewriteGraphDeclaration { name: "R", endpoint: "Expr" },
        ],
    )
    .unwrap()
}
fn types() -> impl Strategy<Value = (TypeExpr, TypeExpr)> {
    prop_oneof![
        Just((base("Name"), base("Name"))),
        Just((base("Rewrite"), base("Rewrite"))),
        Just((alias(base("Expr")), base("R"))),
        Just((alias(alias(base("Expr"))), base("H"))),
        Just((alias(base("R")), base("H"))),
    ]
    .prop_recursive(5, 96, 4, |inner| {
        prop_oneof![
            inner.clone().prop_map(|(raw, normalized)| (
                TypeExpr::MultiBinder(Box::new(raw)),
                TypeExpr::MultiBinder(Box::new(normalized))
            )),
            (0u8..5, inner.clone()).prop_map(|(kind, (raw, normalized))| {
                let kind = [
                    CollectionType::Vec,
                    CollectionType::HashBag,
                    CollectionType::HashSet,
                    CollectionType::PathMap,
                    CollectionType::HashMap,
                ][kind as usize]
                    .clone();
                (
                    TypeExpr::Collection {
                        coll_type: kind.clone(),
                        element: Box::new(raw),
                    },
                    TypeExpr::Collection {
                        coll_type: kind,
                        element: Box::new(normalized),
                    },
                )
            }),
            (inner.clone(), inner.clone()).prop_map(|((a, an), (b, bn))| (
                TypeExpr::Arrow {
                    domain: Box::new(a),
                    codomain: Box::new(b)
                },
                TypeExpr::Arrow {
                    domain: Box::new(an),
                    codomain: Box::new(bn)
                }
            )),
            (inner.clone(), inner.clone()).prop_map(|((a, an), (b, bn))| (
                TypeExpr::Map { key: Box::new(a), value: Box::new(b) },
                TypeExpr::Map { key: Box::new(an), value: Box::new(bn) }
            )),
            (inner, "[a-z]{1,8}", ".{0,20}").prop_map(|((raw, normalized), name, predicate)| (
                TypeExpr::Refined {
                    var: id(&name),
                    base: Box::new(raw),
                    predicate_repr: predicate.clone()
                },
                TypeExpr::Refined {
                    var: id(&name),
                    base: Box::new(normalized),
                    predicate_repr: predicate
                }
            )),
        ]
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]
    #[test]
    fn aliases_preserve_recursive_structure_and_metadata((raw, expected) in types()) {
        let ordinary = ["Expr", "Name", "Rewrite"];
        let registry = registry(&ordinary);
        let original = raw.clone();
        let actual = raw.normalize_rewrite_aliases(&registry).unwrap();
        prop_assert_eq!(&actual, &expected);
        prop_assert!(!actual.contains_rewrite_alias());
        prop_assert_eq!(actual.normalize_rewrite_aliases(&registry).unwrap(), expected);
        prop_assert_eq!(raw, original);
    }
    #[test]
    fn aliases_preserve_original_field_positions(levels in prop::collection::vec(1usize..3, 1..12)) {
        let fields = levels.iter().enumerate().map(|(i, level)| format!("p{i}:{}", if *level == 1 { "Rewrite(Expr)" } else { "Rewrite(Rewrite(Expr))" })).collect::<Vec<_>>().join(", ");
        let pattern = (0..levels.len()).map(|i| format!("p{i}")).collect::<Vec<_>>().join(" ");
        let source = format!("name: AliasFields, types {{ Expr Name Rewrite }} terms {{ Pack . {fields} |- \"pack\" {pattern} : Expr; }} rewrites H(R) {{}} rewrites R(Expr) {{}}");
        let mut def = parse(&source);
        let original = def.terms[0].syntax_pattern.clone();
        def.normalize_rewrite_aliases().unwrap();
        let context = def.terms[0].term_context.as_ref().unwrap();
        prop_assert_eq!(context.len(), levels.len());
        for (i, param) in context.iter().enumerate() {
            let TermParam::Simple { name, ty } = param else { return Err(TestCaseError::fail("simple field changed role")); };
            prop_assert_eq!(name.to_string(), format!("p{i}"));
            prop_assert_eq!(ty, &base(if levels[i] == 1 { "R" } else { "H" }));
        }
        let (items, bindings) = convert_term_context_to_items(context);
        prop_assert_eq!(format!("{:?}", def.terms[0].items), format!("{items:?}"));
        prop_assert_eq!(&def.terms[0].bindings, &bindings);
        prop_assert_eq!(format!("{:?}", def.terms[0].syntax_pattern), format!("{original:?}"));
        let rebuilt = reconstruct_language_def_from_tokens(source.parse().unwrap()).unwrap();
        prop_assert_eq!(language_definition_fingerprint(&def), language_definition_fingerprint(&rebuilt));
        let named = source.replace("Rewrite(Rewrite(Expr))", "H").replace("Rewrite(Expr)", "R");
        let named = reconstruct_language_def_from_tokens(named.parse().unwrap()).unwrap();
        prop_assert_eq!(language_definition_fingerprint(&rebuilt), language_definition_fingerprint(&named));
    }
    #[test]
    fn invalid_aliases_do_not_change_input((raw, _) in types(), structural in any::<bool>()) {
        let ordinary = ["Expr", "Name", "Rewrite"];
        let registry = registry(&ordinary);
        let input = if structural { alias(TypeExpr::Collection { coll_type: CollectionType::Vec, element: Box::new(raw) }) } else { alias(base("Name")) };
        let before = input.clone();
        prop_assert!(input.normalize_rewrite_aliases(&registry).is_err());
        prop_assert_eq!(input, before);
    }
    #[test]
    fn registry_order_cannot_change_alias_resolution(reverse in any::<bool>(), (raw, _) in types()) {
        let ordinary = ["Expr", "Name", "Rewrite"];
        let mut declarations = vec![RewriteGraphDeclaration { name: "R", endpoint: "Expr" }, RewriteGraphDeclaration { name: "H", endpoint: "R" }];
        if reverse { declarations.reverse(); }
        let actual = RewriteGraphRegistry::admit(&ordinary, &declarations).unwrap();
        prop_assert_eq!(raw.normalize_rewrite_aliases(&actual).unwrap(), raw.normalize_rewrite_aliases(&registry(&ordinary)).unwrap());
    }
}

#[test]
fn aliases_resolve_after_extends_and_preserve_family_contexts() {
    let parent = "name: AliasParent, types { Expr Name Rewrite } terms {} rewrites R(Expr) {}";
    mettail_ast::registry::register_language("AliasParent", &parent.parse().unwrap()).unwrap();
    let child = "name: AliasChild, extends: [AliasParent], types {} terms { Pack . p:Rewrite(Rewrite(Expr)) |- p : Expr; } equations { Keep . xs:Vec(Rewrite(Expr)) |- xs = xs; } rewrites H(R) {}";
    assert!(parse(child).normalize_rewrite_aliases().is_err());
    let rebuilt = reconstruct_language_def_from_tokens(child.parse().unwrap()).unwrap();
    assert!(
        matches!(&rebuilt.equations[0].type_context[0].ty, RuleContextType::Ordinary(ty) if ty.to_string() == "Vec(R)")
    );
    let mut family = parse("name: Families, types { Expr Name } terms {} rewrites R(Expr) {} rewrites { F . f:[Name -> Rewrite(Expr)], xs:Vec(Rewrite(Expr)) |- xs ~> xs; }");
    family.normalize_rewrite_aliases().unwrap();
    assert!(
        matches!(&family.rewrites[0].type_context[0].ty, RuleContextType::RewriteFamily { domains, result } if domains.len() == 1 && *result == base("Expr"))
    );
    assert!(
        matches!(&family.rewrites[0].type_context[1].ty, RuleContextType::Ordinary(ty) if ty.to_string() == "Vec(R)")
    );
}

#[test]
fn aliases_reject_missing_ambiguous_and_structural_operands() {
    for (ty, declarations) in [
        ("Rewrite(Expr)", ""),
        ("Rewrite(Expr)", "rewrites R(Expr) {} rewrites S(Expr) {}"),
        ("Rewrite(Vec(Expr))", "rewrites R(Expr) {}"),
        ("Rewrite([Expr -> Expr])", "rewrites R(Expr) {}"),
        ("Rewrite(Rewrite(Expr))", "rewrites R(Expr) {}"),
        ("Rewrite(Missing)", "rewrites R(Expr) {}"),
        ("Rewrite(Expr)", "rewrites R(Missing) {}"),
    ] {
        let source = format!("name: InvalidAlias, types {{ Expr }} terms {{ K . p:{ty} |- p : Expr; }} {declarations}");
        assert!(
            reconstruct_language_def_from_tokens(source.parse().unwrap()).is_err(),
            "{source}"
        );
    }
}

#[test]
fn legacy_payloads_and_identity_remain_unchanged() {
    let source = "name: LegacyTypes, types { Expr Name Rewrite } terms { K . a:Rewrite, b:PathMap(Expr), ^x.c:[Name -> Expr] |- a b x c : Expr; }";
    let mut def = parse(source);
    let before = language_definition_fingerprint(&def);
    def.normalize_rewrite_aliases().unwrap();
    assert_eq!(language_definition_fingerprint(&def), before);
}

#[test]
fn deep_alias_lifecycle_and_failure_cleanup_use_bounded_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let ordinary = ["Expr", "Name", "Rewrite"];
            let registry = registry(&ordinary);
            let mut ty = base("Expr");
            for _ in 0..20_000 {
                ty = alias(ty);
            }
            let copy = ty.clone();
            assert_eq!(ty, copy);
            assert!(ty.to_string().starts_with("Rewrite(Rewrite("));
            assert!(format!("{ty:?}").starts_with("RewriteAlias("));
            assert!(ty.normalize_rewrite_aliases(&registry).is_err());
            assert_eq!(ty, copy);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn deeply_nested_alias_tokens_parse_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(|| {
            use proc_macro2::{Delimiter, Group, TokenStream, TokenTree};
            let mut tokens = TokenStream::from(TokenTree::Ident(id("Expr")));
            for _ in 0..512 {
                tokens = [
                    TokenTree::Ident(id("Rewrite")),
                    TokenTree::Group(Group::new(Delimiter::Parenthesis, tokens)),
                ]
                .into_iter()
                .collect();
            }
            let parsed = syn::parse2::<TypeExpr>(tokens).unwrap();
            let mut current = &parsed;
            let mut depth = 0;
            while let TypeExpr::RewriteAlias(inner) = current {
                depth += 1;
                current = inner;
            }
            assert_eq!(depth, 512);
            assert_eq!(*current, base("Expr"));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn alias_resolution_preserves_raw_graph_identifiers() {
    let source = "name: RawGraph, types { Expr } terms { K . p:Rewrite(Expr) |- p : Expr; } rewrites r#type(Expr) {}";
    let explicit = source.replace("p:Rewrite(Expr)", "p:r#type");
    let aliases = reconstruct_language_def_from_tokens(source.parse().unwrap()).unwrap();
    let named = reconstruct_language_def_from_tokens(explicit.parse().unwrap()).unwrap();
    assert_eq!(
        language_definition_fingerprint(&aliases),
        language_definition_fingerprint(&named)
    );
    let TermParam::Simple { ty, .. } = &aliases.terms[0].term_context.as_ref().unwrap()[0] else {
        panic!("simple field");
    };
    assert_eq!(ty.to_string(), "r#type");
}
