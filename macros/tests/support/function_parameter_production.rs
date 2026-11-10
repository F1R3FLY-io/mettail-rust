use super::*;
use crate::gen::runtime::wpda_codegen::binder::{
    field_order_disagreement, MacroBinderSyntaxReader,
};
use mettail_ast::grammar::{AstTermParamReader, GrammarItem};
use mettail_grammar_core::context_items::{
    try_convert_term_context_to_items_with, ContextItemsEvent,
};
use mettail_prattail::wpda_rule_analysis::binder::rule::BinderRuleReader;
use proptest::prelude::*;

fn function(category: &str, depth: usize) -> TypeExpr {
    (0..=depth).fold(base(category), |codomain, _| TypeExpr::Arrow {
        domain: Box::new(base("Name")),
        codomain: Box::new(codomain),
    })
}

fn source(rule: &GrammarRule) -> LanguageDef {
    let mut source: LanguageDef = syn::parse_str(
        "name: FunctionParameter, types { Expr Name } terms {} equations {} rewrites {}",
    )
    .unwrap();
    source.terms.push(rule.clone());
    crate::gen::type_expr_walk::validate_function_fields(&source).unwrap();
    source
}

fn checked_shape(rule: &GrammarRule) -> BinderShape {
    let source = source(rule);
    let shape =
        classify_binder_in(rule, &source).expect("ordinary function parameters construct values");
    let owned = owned_binder_reuse::classify_owned(rule, &source)
        .expect("retained source constructs the same values");
    assert_eq!(format!("{shape:?}"), format!("{owned:?}"));
    assert_eq!(field_order_disagreement(rule, &shape), None);
    shape
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn function_parameter_actions_preserve_capture_order(depth in 0usize..6, reverse in any::<bool>(), optional in any::<bool>()) {
        let params = vec![simple("first", function("Expr", depth)), simple("second", function("Name", depth))];
        let mut ordered = if reverse { vec![param("second"), param("first")] } else { vec![param("first"), param("second")] };
        let mut syntax = vec![literal("hold"), token(Some("raw"))];
        let declarations = if optional {
            ordered.insert(0, literal("("));
            ordered.push(literal(")"));
            syntax.push(SyntaxExpr::Op(PatternOp::Opt { inner: ordered }));
            vec![TermParam::Optional { params }]
        } else {
            syntax.extend(ordered);
            params
        };
        let fixture = rule(declarations, syntax);
        let shape = checked_shape(&fixture);
        let args = if optional {
            match &shape.action_args[1] {
                ActionArgKind::Optional(inner) => inner.as_slice(),
                other => panic!("expected Optional, got {other:?}"),
            }
        } else { &shape.action_args[1..] };
        let cats: Vec<_> = args.iter().map(|arg| match arg {
            ActionArgKind::Term(cat) => cat.as_str(),
            other => panic!("expected category term, got {other:?}"),
        }).collect();
        prop_assert_eq!(cats, if reverse { vec!["Name", "Expr"] } else { vec!["Expr", "Name"] });
        prop_assert!(!shape.has_binder);
        prop_assert_eq!(shape.param_cats, vec!["Expr", "Name"]);
    }

    #[test]
    fn function_parameter_items_keep_occurrences_and_refuse_atomically(depth in 0usize..6, optional in any::<bool>(), reject_at in 0usize..6) {
        let params = vec![simple("a", function("Expr", depth)), simple("b", function("Expr", depth))];
        let params = if optional { vec![TermParam::Optional { params }] } else { params };
        let mut events = Vec::new();
        let (items, bindings) = try_convert_term_context_to_items_with(&AstTermParamReader, params.as_slice(), |event| {
            events.push(event); Ok::<_, ()>(())
        }).unwrap();
        prop_assert_eq!(items.len(), 2);
        prop_assert!(bindings.is_empty());
        prop_assert!(items.iter().all(|item| matches!(item, GrammarItem::NonTerminal { ident, .. } if ident == "Expr")), "each original occurrence emits an Expr item");
        prop_assert_eq!(events.iter().filter(|e| matches!(e, ContextItemsEvent::Nonterminal(_))).count(), 2);
        prop_assert!(!events.iter().any(|e| matches!(e, ContextItemsEvent::Binder(_) | ContextItemsEvent::Binding)));
        let deny = reject_at % events.len();
        let mut visited = 0;
        let result = try_convert_term_context_to_items_with(&AstTermParamReader, params.as_slice(), |_| {
            let allowed = visited != deny; visited += 1;
            if allowed { Ok(()) } else { Err(()) }
        });
        prop_assert!(result.is_err());
        prop_assert_eq!(visited, deny + 1);
    }

    #[test]
    fn function_parameter_collections_use_existing_drain(depth in 0usize..6, kind in 0u8..3) {
        let kind = match kind { 0 => CollectionType::Vec, 1 => CollectionType::HashBag, _ => CollectionType::HashSet };
        let fixture = rule(vec![simple("items", TypeExpr::Collection { coll_type: kind.clone(), element: Box::new(function("Expr", depth)) })],
            vec![literal("hold"), literal("("), sep("items"), literal(")"), literal("end")]);
        let shape = checked_shape(&fixture);
        prop_assert_eq!(format!("{:?}", shape.action_args), format!("{:?}", vec![drain("Expr", kind)]));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
#[test]
fn function_parameter_refinements_retain_source_and_outer_shapes(depth in 0usize..6, predicate in ".{0,40}") {
    for child in [
        function("Expr", depth),
        TypeExpr::Collection {
            coll_type: CollectionType::Vec,
            element: Box::new(function("Expr", depth)),
        },
    ] {
        let ty = TypeExpr::Refined {
            var: id("v"),
            base: Box::new(child),
            predicate_repr: predicate.clone(),
        };
        assert!(matches!(BinderRuleReader::ty(&MacroBinderSyntaxReader, &ty), mettail_prattail::wpda_rule_analysis::binder::rule::BinderTypeObservation::Other(original) if std::ptr::eq(original, &ty)));
        let root = BinderRuleReader::value_type_root(&MacroBinderSyntaxReader, &ty);
        let TypeExpr::Refined { base, .. } = &ty else {
            unreachable!()
        };
        assert!(std::ptr::eq(root, base.as_ref()));
        let syntax = if matches!(root, TypeExpr::Collection { .. }) {
            vec![literal("hold"), literal("("), sep("value"), literal(")"), literal("end")]
        } else {
            vec![literal("hold"), param("value")]
        };
        let fixture = rule(vec![simple("value", ty)], syntax);
        checked_shape(&fixture);
    }
}

#[test]
fn function_parameter_scope_body_keeps_the_original_binder(depth in 0usize..6) {
    let fixture = rule(
        vec![TermParam::Abstraction {
            binder: id("x"),
            body: id("body"),
            ty: TypeExpr::Arrow {
                domain: Box::new(base("Name")),
                codomain: Box::new(function("Expr", depth)),
            },
        }],
        vec![literal("lam"), param("x"), literal("."), param("body")],
    );
    let shape = checked_shape(&fixture);
    assert!(shape.has_binder);
    assert_eq!(shape.body_cat.as_deref(), Some("Expr"));
    let (items, bindings) = try_convert_term_context_to_items_with(
        &AstTermParamReader,
        fixture.term_context.as_deref().unwrap(),
        |_| Ok::<_, ()>(()),
    )
    .unwrap();
    assert_eq!(items.len(), 2);
    assert_eq!(bindings, vec![(0, vec![1])]);
}

}

#[test]
fn function_parameter_sole_collection_reaches_shared_collection_path() {
    use crate::gen::runtime::wpda_codegen::authored_capture::capture_language;
    use crate::gen::runtime::wpda_codegen::collection::classify_collection;
    use mettail_prattail::wpda_rule_analysis::authored::AuthoredRuleReader;
    use mettail_prattail::wpda_rule_analysis::authored_collection::derive_authored_collection;
    let fixture = rule(
        vec![simple(
            "items",
            TypeExpr::Collection {
                coll_type: CollectionType::Vec,
                element: Box::new(function("Expr", 1)),
            },
        )],
        vec![literal("["), sep("items"), literal("]")],
    );
    let source = source(&fixture);
    assert!(classify_binder_in(&fixture, &source).is_none());
    let shape = classify_collection(&fixture, &source).unwrap();
    let capture = capture_language(&source).unwrap();
    let reader = AuthoredRuleReader::new(&capture.store).unwrap();
    let owned = derive_authored_collection(
        &reader,
        mettail_grammar_core::AuthoredRuleId(capture.roots[0]),
        |_, _, _| Ok::<_, ()>(()),
    )
    .unwrap()
    .unwrap();
    assert_eq!(shape.element_cat, "Expr");
    assert_eq!(format!("{shape:?}"), format!("{owned:?}"));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn function_parameter_maps_check_both_source_categories(depth in 0usize..5, same in any::<bool>()) {
        let fixture = rule(vec![simple("items", TypeExpr::Map { key: Box::new(function("Expr", depth)), value: Box::new(function(if same { "Expr" } else { "Name" }, depth + 1)) })],
            vec![literal("hold"), literal("("), sep("items"), literal(")"), literal("end")]);
        if same {
            let shape = checked_shape(&fixture);
            prop_assert_eq!(format!("{:?}", shape.action_args), format!("{:?}", vec![drain("Expr", CollectionType::HashMap)]));
        } else {
            prop_assert!(classify_binder_in(&fixture, &language()).is_none());
            prop_assert!(owned_binder_reuse::classify_owned(&fixture, &language()).is_none());
        }
    }
}

#[test]
fn function_parameter_optional_refined_ident_keeps_text_capture() {
    let fixture = rule(
        vec![TermParam::Optional {
            params: vec![simple(
                "text",
                TypeExpr::Refined {
                    var: id("v"),
                    base: Box::new(base("Ident")),
                    predicate_repr: "p(v)".into(),
                },
            )],
        }],
        vec![
            literal("hold"),
            SyntaxExpr::Op(PatternOp::Opt {
                inner: vec![literal("("), param("text"), literal(")")],
            }),
        ],
    );
    let shape = checked_shape(&fixture);
    match &shape.action_args[..] {
        [ActionArgKind::Optional(inner)] => assert!(
            matches!(&inner[..], [ActionArgKind::IdentText { param_name }] if param_name == "text")
        ),
        other => panic!("expected optional text capture, got {other:?}"),
    }
    assert!(!shape.has_binder);
}
