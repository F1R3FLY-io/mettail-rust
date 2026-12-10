use super::*;
use mettail_ast::grammar::{GrammarItem, TermParam};
use mettail_ast::types::CollectionType;
use proptest::prelude::*;
use syn::Ident;

fn id(name: &str) -> Ident {
    Ident::new(name, proc_macro2::Span::call_site())
}

fn base() -> TypeExpr {
    TypeExpr::Base(id("Proc"))
}

fn arrow() -> TypeExpr {
    TypeExpr::Arrow {
        domain: Box::new(base()),
        codomain: Box::new(base()),
    }
}

fn oracle(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Base(_) => false,
        TypeExpr::Arrow { .. } => true,
        TypeExpr::RewriteAlias(child) | TypeExpr::MultiBinder(child) => oracle(child),
        TypeExpr::Collection { element, .. } => oracle(element),
        TypeExpr::Refined { base, .. } => oracle(base),
        TypeExpr::Map { key, value } => oracle(key) || oracle(value),
    }
}

fn param_oracle(param: &TermParam) -> bool {
    match param {
        TermParam::Simple { ty, .. }
        | TermParam::Abstraction { ty, .. }
        | TermParam::MultiAbstraction { ty, .. } => oracle(ty),
        TermParam::GuardBody { .. } => false,
        TermParam::Optional { params } => params.iter().any(param_oracle),
    }
}

pub(super) fn source_has_function(language: &LanguageDef) -> bool {
    language
        .terms
        .iter()
        .any(|rule| rule.term_context.iter().flatten().any(param_oracle))
}

fn language() -> LanguageDef {
    syn::parse_str(
        r#"
        name: FunctionField,
        types { Proc Name noadmit Closed data Token }
        terms { Hold . value:Proc |- "hold" value : Proc; }
        equations {} rewrites {}
    "#,
    )
    .unwrap()
}

fn typed(ty: TypeExpr) -> TermParam {
    TermParam::Simple { name: id("value"), ty }
}

fn expected_pairs(language: &LanguageDef) -> BTreeSet<(String, String)> {
    language
        .types
        .iter()
        .filter(|ty| !ty.is_data())
        .flat_map(|result| {
            language
                .types
                .iter()
                .filter(|ty| ty.admits_variables())
                .map(move |domain| (result.name.to_string(), domain.name.to_string()))
        })
        .collect()
}

fn arb_type() -> BoxedStrategy<TypeExpr> {
    prop_oneof![Just(base()), Just(arrow())]
        .prop_recursive(5, 128, 4, |inner| {
            prop_oneof![
                inner
                    .clone()
                    .prop_map(|child| TypeExpr::MultiBinder(Box::new(child))),
                inner
                    .clone()
                    .prop_map(|child| TypeExpr::RewriteAlias(Box::new(child))),
                (0u8..5, inner.clone()).prop_map(|(kind, child)| TypeExpr::Collection {
                    coll_type: match kind {
                        0 => CollectionType::Vec,
                        1 => CollectionType::HashBag,
                        2 => CollectionType::HashSet,
                        3 => CollectionType::HashMap,
                        _ => CollectionType::PathMap,
                    },
                    element: Box::new(child),
                }),
                inner.clone().prop_map(|child| TypeExpr::Refined {
                    var: id("x"),
                    base: Box::new(child),
                    predicate_repr: "true".into(),
                }),
                (inner.clone(), inner).prop_map(|(key, value)| TypeExpr::Map {
                    key: Box::new(key),
                    value: Box::new(value),
                }),
            ]
        })
        .boxed()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn type_scan_matches_independent_recursive_oracle(ty in arb_type()) {
        prop_assert_eq!(contains_function(&ty), oracle(&ty));
    }

    #[test]
    fn optional_parameter_scan_preserves_function_demand(types in prop::collection::vec(arb_type(), 0..8), depth in 0usize..8) {
        let expected = types.iter().any(oracle);
        let mut params: Vec<_> = types.into_iter().map(typed).collect();
        params.insert(0, TermParam::GuardBody { name: id("guard") });
        for _ in 0..depth { params = vec![TermParam::Optional { params }]; }
        let mut language = language();
        language.terms[0].term_context = Some(params);
        prop_assert!(!mettail_ast::grammar_shapes::declares_binder(&language));
        prop_assert_eq!(has_hol_demand(&language), expected);
        let pairs = compute_hol_domain_pairs(&language);
        prop_assert_eq!(pairs, if expected { expected_pairs(&language) } else { BTreeSet::new() });
    }

    #[test]
    fn authored_binders_preserve_pairs_for_every_field_type(ty in arb_type(), positional in any::<bool>()) {
        let mut language = language();
        language.terms[0].term_context = Some(vec![typed(ty)]);
        if positional {
            language.terms[0].items.push(GrammarItem::Binder { category: id("Name") });
        } else {
            language.terms[0].term_context.as_mut().unwrap().push(TermParam::Abstraction {
                binder: id("x"), body: id("body"), ty: arrow(),
            });
        }
        prop_assert_eq!(compute_hol_domain_pairs(&language), expected_pairs(&language));
    }

    #[test]
    fn duplicate_fields_and_rule_labels_do_not_change_demand(ty in arb_type(), copies in 1usize..8, label in "[A-Z][a-z]{0,12}") {
        let mut language = language();
        language.terms[0].label = id(&label);
        language.terms[0].term_context = Some((0..copies).map(|_| typed(ty.clone())).collect());
        prop_assert_eq!(has_hol_demand(&language), oracle(&ty));
    }

    #[test]
    fn consumer_rosters_preserve_source_order_and_demand(shift in 0usize..4, reverse in any::<bool>(), enabled in any::<bool>()) {
        let mut language = language();
        language.types.rotate_left(shift);
        if reverse { language.types.reverse(); }
        language.terms[0].term_context = Some(vec![typed(if enabled { arrow() } else { base() })]);
        assert_consumer_agreement(&language);
    }
}

#[test]
fn every_wrapper_and_both_map_children_retain_demand() {
    for child in [base(), arrow()] {
        let expected = oracle(&child);
        let mut cases = vec![
            TypeExpr::MultiBinder(Box::new(child.clone())),
            TypeExpr::RewriteAlias(Box::new(child.clone())),
            TypeExpr::Refined {
                var: id("x"),
                base: Box::new(child.clone()),
                predicate_repr: "true".into(),
            },
            TypeExpr::Map {
                key: Box::new(child.clone()),
                value: Box::new(base()),
            },
            TypeExpr::Map {
                key: Box::new(base()),
                value: Box::new(child.clone()),
            },
        ];
        for coll_type in [
            CollectionType::Vec,
            CollectionType::HashBag,
            CollectionType::HashSet,
            CollectionType::HashMap,
            CollectionType::PathMap,
        ] {
            cases.push(TypeExpr::Collection {
                coll_type,
                element: Box::new(child.clone()),
            });
        }
        for ty in cases {
            assert_eq!(contains_function(&ty), expected);
        }
    }
}

#[test]
fn sole_transformer_field_supplies_demand_before_carrier_registration() {
    let mut language: LanguageDef = syn::parse_str(r#"
        name: TransformerDemand,
        types { Proc RewriteTransformer }
        terms { MakeXForm . xform: [Rewrite(Proc) -> Rewrite(Proc)] |- "K" "<" xform ">" : RewriteTransformer; }
        rewrites Steps(Proc) {}
    "#).unwrap();
    assert!(!mettail_ast::grammar_shapes::declares_binder(&language));
    assert!(has_hol_demand(&language));
    language.validate_rewrite_graphs().unwrap();
    language.normalize_rewrite_aliases().unwrap();
    assert!(has_hol_demand(&language));
    assert_eq!(compute_hol_domain_pairs(&language), expected_pairs(&language));
    // Before the carrier pass the graph has no generated enum, so the field has no carrier.
    let error = crate::gen::type_expr_walk::validate_function_fields(&language).unwrap_err();
    assert!(error
        .to_string()
        .contains("generated HOL pair (Steps, Steps)"));
    // 12366 (macro part): the carrier pass declares the stored graph as an object category.
    language.declare_graph_carrier_categories();
    let names: Vec<_> = language
        .types
        .iter()
        .map(|ty| ty.name.to_string())
        .collect();
    assert_eq!(names, ["Proc", "RewriteTransformer", "Steps"]);
    assert!(language.types[2].admits_variables());
    let pairs = compute_hol_domain_pairs(&language);
    assert_eq!(pairs, expected_pairs(&language));
    assert!(pairs.contains(&("Steps".to_owned(), "Steps".to_owned())));
    crate::gen::type_expr_walk::validate_function_fields(&language)
        .expect("the stored graph has a generated carrier");
    assert!(!crate::gen::types::enums::generate_ast_enums(&language)
        .to_string()
        .contains("compile_error"));
    assert_consumer_agreement(&language);
}

#[test]
fn carrier_pass_leaves_languages_without_stored_graphs_unchanged() {
    let mut language: LanguageDef = syn::parse_str(
        r#"
        name: UnstoredGraphs,
        types { Proc }
        terms { Zero . |- "0" : Proc; Mark . p:Proc |- "mark" p : Proc; }
        rewrites Steps(Proc) {}
        rewrites Higher(Steps) {}
    "#,
    )
    .unwrap();
    language.validate_rewrite_graphs().unwrap();
    language.normalize_rewrite_aliases().unwrap();
    let before: Vec<_> = language
        .types
        .iter()
        .map(|ty| ty.name.to_string())
        .collect();
    language.declare_graph_carrier_categories();
    let after: Vec<_> = language
        .types
        .iter()
        .map(|ty| ty.name.to_string())
        .collect();
    assert_eq!(before, after);
}

fn assert_consumer_agreement(language: &LanguageDef) {
    let demand =
        mettail_ast::grammar_shapes::declares_binder(language) || source_has_function(language);
    let expected = if demand {
        expected_pairs(language)
    } else {
        BTreeSet::new()
    };
    let emitted = crate::gen::types::enums::generate_ast_enums(language);
    let file: syn::File = syn::parse2(emitted).unwrap();
    let categories: Vec<_> = language
        .types
        .iter()
        .map(|ty| ty.name.to_string())
        .collect();
    let emitted_categories: BTreeSet<_> = file
        .items
        .iter()
        .filter_map(|item| match item {
            syn::Item::Enum(item) => Some(item.ident.to_string()),
            _ => None,
        })
        .collect();
    assert_eq!(emitted_categories, categories.iter().cloned().collect());
    let surface = crate::gen::runtime::wpda_codegen::synthetic::build_per_category_rules(
        language,
        &categories,
    );
    for item in file.items {
        let syn::Item::Enum(item) = item else {
            continue;
        };
        let result = item.ident.to_string();
        let expected_order: Vec<_> = categories
            .iter()
            .filter(|domain| expected.contains(&(result.clone(), (*domain).clone())))
            .flat_map(|domain| {
                ["Lam", "MLam", "Apply", "MApply"].map(|prefix| format!("{prefix}{domain}"))
            })
            .collect();
        let possible: BTreeSet<_> = categories
            .iter()
            .flat_map(|domain| {
                ["Lam", "MLam", "Apply", "MApply"].map(|prefix| format!("{prefix}{domain}"))
            })
            .collect();
        let actual_order: Vec<_> = item
            .variants
            .iter()
            .map(|v| v.ident.to_string())
            .filter(|label| possible.contains(label))
            .collect();
        let consumer_order: Vec<_> =
            crate::gen::term_ops::subst::collect_category_variants(&item.ident, language)
                .iter()
                .map(|v| v.label().to_string())
                .filter(|label| possible.contains(label))
                .collect();
        assert_eq!(actual_order, expected_order);
        assert_eq!(consumer_order, expected_order);
        let variants: BTreeSet<_> = item.variants.iter().map(|v| v.ident.to_string()).collect();
        let consumer: BTreeSet<_> =
            crate::gen::term_ops::subst::collect_category_variants(&item.ident, language)
                .iter()
                .map(|v| v.label().to_string())
                .collect();
        let index = categories.iter().position(|name| name == &result).unwrap();
        let rules: BTreeSet<_> = surface[index]
            .iter()
            .map(|rule| rule.label.to_string())
            .collect();
        let mut expected_surface: Vec<_> = categories
            .iter()
            .filter(|domain| expected.contains(&(result.clone(), (*domain).clone())))
            .flat_map(|domain| ["Apply", "MApply"].map(|prefix| format!("{prefix}{domain}")))
            .collect();
        if demand
            && language
                .types
                .iter()
                .any(|ty| ty.name == item.ident && ty.admits_variables())
        {
            expected_surface.push(format!("Lam{result}"));
            // `59aef7e1` appends `MLam{home}` after every `Lam` row, under the same
            // binder gate (`prattail/src/wpda_rule_analysis/synthetic.rs`,
            // `SynthesisPhase::MultipleLambdas`).
            expected_surface.push(format!("MLam{result}"));
        }
        let actual_surface: Vec<_> = surface[index]
            .iter()
            .map(|rule| rule.label.to_string())
            .filter(|label| possible.contains(label))
            .collect();
        assert_eq!(actual_surface, expected_surface);
        for domain in &categories {
            let enabled = expected.contains(&(result.clone(), domain.clone()));
            for prefix in ["Lam", "MLam", "Apply", "MApply"] {
                let label = format!("{prefix}{domain}");
                assert_eq!(variants.contains(&label), enabled, "enum {result}: {label}");
                assert_eq!(consumer.contains(&label), enabled, "consumer {result}: {label}");
            }
            for prefix in ["Apply", "MApply"] {
                let label = format!("{prefix}{domain}");
                assert_eq!(rules.contains(&label), enabled, "surface {result}: {label}");
            }
        }
        let home = demand
            && language
                .types
                .iter()
                .any(|ty| ty.name == item.ident && ty.admits_variables());
        assert_eq!(rules.contains(&format!("Lam{result}")), home);
        assert_eq!(rules.contains(&format!("MLam{result}")), home);
    }
}

#[test]
fn ordinary_function_fields_use_the_same_consumers_and_capability_filters() {
    let mut language = language();
    language.terms[0].term_context = Some(vec![typed(arrow())]);
    assert_eq!(compute_hol_domain_pairs(&language).len(), 6);
    assert_consumer_agreement(&language);
}

#[test]
fn source_census_ignores_guards_and_nonparameter_text() {
    let mut language = language();
    language.name = id("MakeXForm");
    language.terms[0].term_context = Some(vec![TermParam::GuardBody { name: id("Arrow") }]);
    assert!(!has_hol_demand(&language));
}

#[test]
fn deep_function_scan_uses_a_bounded_call_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            for with_function in [false, true] {
                let mut ty = if with_function { arrow() } else { base() };
                for _ in 0..20_000 {
                    ty = TypeExpr::MultiBinder(Box::new(ty));
                }
                assert_eq!(contains_function(&ty), with_function);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn function_free_sources_keep_all_consumers_empty() {
    let language = language();
    assert!(!has_hol_demand(&language));
    assert_consumer_agreement(&language);
}

#[test]
fn multi_abstractions_and_empty_domain_sets_preserve_capability_policy() {
    let mut language = language();
    language.terms[0].term_context = Some(vec![TermParam::MultiAbstraction {
        binder: id("xs"),
        body: id("body"),
        ty: arrow(),
    }]);
    assert_eq!(compute_hol_domain_pairs(&language), expected_pairs(&language));
    let mut closed: LanguageDef = syn::parse_str(
        r#"
        name: ClosedFunction, types { noadmit Proc }
        terms { Hold . f:[Proc -> Proc] |- "hold" f : Proc; }
    "#,
    )
    .unwrap();
    assert!(has_hol_demand(&closed));
    assert!(compute_hol_domain_pairs(&closed).is_empty());
    closed.terms[0].term_context = Some(vec![typed(base())]);
    assert!(!has_hol_demand(&closed));
}
