#![cfg(feature = "rholang")]

use std::sync::Arc;

use mettail_languages::rholang::{
    lex_dag, DdlBinding, DdlEquation, DdlFreshness, DdlFreshnesses, DdlRewrite,
    DdlRewriteContextBinding, DdlRewriteContextType as Ty, DdlRuleAst, DdlTermRule, DdlTheoryExpr,
    Proc,
};
use mettail_prattail::automata::TokenKind;
use proptest::prelude::*;

fn category(name: &str) -> Ty {
    Ty::DdlRewriteContextCategory(name.into())
}

fn variable(name: &str) -> DdlRuleAst {
    DdlRuleAst::DdlRuleAstVar(name.into())
}

fn types() -> BoxedStrategy<(String, Ty)> {
    prop_oneof![
        "Ty[A-Za-z0-9_]{0,6}".prop_map(|name| (name.clone(), category(&name))),
        prop::sample::select(vec![
            "Rewrite", "Map", "PathMap", "HashBag", "List", "Set", "Nil", "new", "Types"
        ])
        .prop_map(|name| (name.into(), category(name))),
    ]
    .prop_recursive(3, 12, 2, |inner| {
        prop_oneof![
            (0u8..5, inner.clone()).prop_map(|(kind, (source, value))| {
                let child = Arc::new(value);
                let (word, value) = match kind {
                    0 => ("HashBag", Ty::DdlRewriteContextHashBag("HashBag".into(), child)),
                    1 => ("Set", Ty::DdlRewriteContextSet("Set".into(), child)),
                    2 => ("List", Ty::DdlRewriteContextList("List".into(), child)),
                    3 => ("Rewrite", Ty::DdlRewriteContextRewrite("Rewrite".into(), child)),
                    _ => return (format!("{source}*"), Ty::DdlRewriteContextMulti(child)),
                };
                (format!("{word}({source})"), value)
            }),
            (0u8..3, inner.clone(), inner).prop_map(|(kind, (a, left), (b, right))| {
                let left = Arc::new(left);
                let right = Arc::new(right);
                match kind {
                    0 => (format!("[{a} -> {b}]"), Ty::DdlRewriteContextArrow(left, right)),
                    1 => (
                        format!("Map({a}, {b})"),
                        Ty::DdlRewriteContextMap("Map".into(), left, right),
                    ),
                    _ => (
                        format!("PathMap({a}, {b})"),
                        Ty::DdlRewriteContextPathMap("PathMap".into(), left, right),
                    ),
                }
            }),
        ]
    })
    .boxed()
}

fn fresh(count: usize) -> Option<DdlFreshnesses> {
    let mut result = None;
    for index in (0..count).rev() {
        let condition =
            Arc::new(DdlFreshness::DdlFreshness(format!("n{index}"), format!("p{index}")));
        result = Some(match result {
            None => DdlFreshnesses::DdlFreshnessOne(condition),
            Some(tail) => DdlFreshnesses::DdlFreshnessMore(condition, Arc::new(tail)),
        });
    }
    result
}

fn freshness_source(count: usize) -> String {
    (0..count)
        .map(|i| format!("if n{i} # p{i} then "))
        .collect()
}

fn assert_binding(source: &str, expected: DdlBinding) {
    let actual =
        DdlBinding::parse_via_wpda(source).unwrap_or_else(|error| panic!("{source}: {error:?}"));
    assert_eq!(actual, expected, "{source}");
    assert_eq!(DdlBinding::parse_via_wpda(&actual.to_string()).unwrap(), actual);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn recursive_types_and_fields_keep_exact_children((source, expected) in types()) {
        let actual = Ty::parse_via_wpda(&source).unwrap();
        prop_assert_eq!(&actual, &expected);
        prop_assert_eq!(Ty::parse_via_wpda(&actual.to_string()).unwrap(), expected.clone());
        assert_binding(&format!("field:{source}"), DdlBinding::DdlBindingPlain("field".into(), Arc::new(expected.clone())));
        assert_binding(&format!("^bound.body:{source}"), DdlBinding::DdlBindingBinder("bound".into(), "body".into(), Arc::new(expected)));
    }

    #[test]
    fn recursive_type_pairs_preserve_distinct_observations(first in types(), second in types()) {
        let a = Ty::parse_via_wpda(&first.0).unwrap();
        let b = Ty::parse_via_wpda(&second.0).unwrap();
        prop_assert_eq!(&a, &first.1);
        prop_assert_eq!(&b, &second.1);
        prop_assert_eq!(a == b, first.1 == second.1);
    }

    #[test]
    fn graph_headers_keep_bases_order_and_duplicates(
        name in "Graph[A-Za-z0-9_]{0,6}",
        endpoint in "Sort[A-Za-z0-9_]{0,6}",
        names in prop::collection::vec(prop::sample::select(vec!["First", "Second"]), 0..4),
    ) {
        let source_rules: String = names.iter().map(|name| format!("{name}: x ~> y; ")).collect();
        let rules: Vec<_> = names.iter().map(|name| DdlRewrite::DdlRewriteDirect(
            (*name).into(), Arc::new(variable("x")), Arc::new(variable("y")),
        )).collect();
        for (source, expected) in [
            (format!("Rewrites {name}({endpoint}) {{ {source_rules} }}"), DdlTheoryExpr::DdlTheoryRewritesNamedImplicit(name.clone(), endpoint.clone(), rules.clone())),
            (format!("Empty Rewrites {name}({endpoint}) {{ {source_rules} }}"), DdlTheoryExpr::DdlTheoryRewritesNamed(Arc::new(DdlTheoryExpr::DdlTheoryEmpty), name.clone(), endpoint.clone(), rules.clone())),
            (format!("Rewrites {{ {source_rules} }}"), DdlTheoryExpr::DdlTheoryRewritesImplicit(rules.clone())),
            (format!("Empty Rewrites {{ {source_rules} }}"), DdlTheoryExpr::DdlTheoryRewrites(Arc::new(DdlTheoryExpr::DdlTheoryEmpty), rules.clone())),
        ] {
            let actual = DdlTheoryExpr::parse_via_wpda(&source).unwrap();
            prop_assert_eq!(&actual, &expected);
            prop_assert_eq!(DdlTheoryExpr::parse_via_wpda(&actual.to_string()).unwrap(), expected);
            prop_assert!(DdlTheoryExpr::parse_via_wpda(source.trim_end_matches('}')).is_err(), "missing graph delimiter");
        }
    }

    #[test]
    fn equations_keep_context_freshness_and_endpoints(
        fields in prop::collection::vec(types(), 0..3),
        clauses in 0usize..3,
    ) {
        let context_source = fields.iter().enumerate().map(|(i, (source, _))| format!("v{i}:{source}")).collect::<Vec<_>>().join(", ");
        let context: Vec<_> = fields.iter().enumerate().map(|(i, (_, value))| DdlRewriteContextBinding::DdlRewriteContextBinding(format!("v{i}"), Arc::new(value.clone()))).collect();
        let left = Arc::new(variable("x"));
        let right = Arc::new(variable("y"));
        let expected = match fresh(clauses) {
            None => DdlEquation::DdlEquationTypedDirect("Equation".into(), context, left.clone(), right.clone()),
            Some(freshness) => DdlEquation::DdlEquationTypedConditional("Equation".into(), context, Arc::new(freshness), left.clone(), right.clone()),
        };
        let source = format!("Equation({context_source}): {}x == y;", freshness_source(clauses));
        let actual = DdlEquation::parse_via_wpda(&source).unwrap();
        prop_assert_eq!(&actual, &expected);
        prop_assert_eq!(DdlEquation::parse_via_wpda(&actual.to_string()).unwrap(), expected);
        prop_assert!(DdlEquation::parse_via_wpda(source.trim_end_matches(';')).is_err());
        let legacy = match fresh(clauses) {
            None => DdlEquation::DdlEquationDirect(left, right),
            Some(freshness) => DdlEquation::DdlEquationConditional(Arc::new(freshness), left, right),
        };
        prop_assert_eq!(DdlEquation::parse_via_wpda(&format!("{}x == y;", freshness_source(clauses))).unwrap(), legacy);
    }

    #[test]
    fn malformed_type_boundaries_do_not_produce_partial_fields((source, _) in types()) {
        for malformed in [format!("[P -> {source}"), format!("Map({source})"), format!("Rewrite({source}"), format!("List({source}, P)"), format!("Unknown({source})")] {
            prop_assert!(Ty::parse_via_wpda(&malformed).is_err(), "{}", malformed);
            prop_assert!(DdlBinding::parse_via_wpda(&format!("x:{malformed}")).is_err(), "malformed field");
        }
    }
}

#[test]
fn all_nine_type_forms_and_legacy_fields_keep_their_constructors() {
    let p = Arc::new(category("P"));
    let q = Arc::new(category("Q"));
    for (source, expected) in [
        ("P", category("P")),
        ("[P -> Q]", Ty::DdlRewriteContextArrow(p.clone(), q.clone())),
        ("P*", Ty::DdlRewriteContextMulti(p.clone())),
        ("HashBag(P)", Ty::DdlRewriteContextHashBag("HashBag".into(), p.clone())),
        ("Set(P)", Ty::DdlRewriteContextSet("Set".into(), p.clone())),
        ("List(P)", Ty::DdlRewriteContextList("List".into(), p.clone())),
        ("Rewrite(P)", Ty::DdlRewriteContextRewrite("Rewrite".into(), p.clone())),
        ("Map(P, Q)", Ty::DdlRewriteContextMap("Map".into(), p.clone(), q.clone())),
        ("PathMap(P, Q)", Ty::DdlRewriteContextPathMap("PathMap".into(), p, q)),
    ] {
        assert_eq!(Ty::parse_via_wpda(source).unwrap(), expected);
        assert_binding(
            &format!("x:{source}"),
            DdlBinding::DdlBindingPlain("x".into(), Arc::new(expected.clone())),
        );
        assert_binding(
            &format!("^x.body:{source}"),
            DdlBinding::DdlBindingBinder("x".into(), "body".into(), Arc::new(expected)),
        );
    }
    for word in ["HashBag", "Set", "List", "Rewrite", "Map", "PathMap"] {
        assert_eq!(Ty::parse_via_wpda(word).unwrap(), category(word));
    }
    assert_ne!(
        Ty::parse_via_wpda("[P -> Q]*").unwrap(),
        Ty::parse_via_wpda("[P -> Q*]").unwrap()
    );
    assert_ne!(Ty::parse_via_wpda("HashBag(P)").unwrap(), Ty::parse_via_wpda("Set(P)").unwrap());
}

#[test]
fn malformed_graph_and_equation_headers_are_rejected() {
    for source in [
        "Rewrites (P) {}",
        "Rewrites R P {}",
        "Rewrites R(P {}",
        "Rewrites R(P) { First: x ~> y }",
        "Rewrites R(Rewrite(P)) {}",
    ] {
        assert!(DdlTheoryExpr::parse_via_wpda(source).is_err(), "{source}");
    }
    for source in [
        "Eq(x:P) x == y;",
        "Eq(x:P: x == y;",
        "Eq(x:P y:Q): x == y;",
        "Eq(): if then x == y;",
        "Eq(): x = y;",
        "Eq(): x == y",
        "Eq(): == y;",
    ] {
        assert!(DdlEquation::parse_via_wpda(source).is_err(), "{source}");
    }
}

#[test]
fn integrated_declarations_keep_transformer_higher_graphs_and_scope_equation() {
    use mettail_languages::rholang::source_profile::{RholangSourceProfile, SourceRole};

    let source = r#"Theory Demo() {
        Types { Proc; Name; RewriteTransformer; }
        Rewrites R(Proc) {
            First(p:Proc): (Mark p) ~> p;
            Second(p:Proc): (Mark p) ~> p;
        }
        Rewrites R2(R) { Prefer(p:Proc): (First p) ~> (Second p); }
        Rewrites R3(R2) {}
        Terms {
            MakeXForm . xform:[Rewrite(Proc) -> Rewrite(Proc)] |- "K" "<" xform ">" : RewriteTransformer;
            New . ^x.body:[Name -> Proc] |- "new" x "." body : Proc;
        }
        Equations {
            Empty(): x == y;
            ScopeExtrusion(p:Proc, q:[Name -> Proc]):
                (Par p (New q)) == (New ^x.(Par p (eval q x)));
        }
    }"#;
    let actual = Proc::parse_via_wpda(source).unwrap();
    assert_eq!(Proc::parse_via_wpda(&actual.to_string()).unwrap(), actual);
    actual
        .try_check_source_profile(SourceRole::Term, &RholangSourceProfile, &mut |_, _| {
            Ok::<(), ()>(())
        })
        .unwrap();
    let Proc::DdlTheory(_, _, body) = &actual else {
        panic!("theory");
    };
    let DdlTheoryExpr::DdlTheoryEquations(base, equations) = body.as_ref() else {
        panic!("equations");
    };
    assert_eq!(equations.len(), 2);
    assert!(
        matches!(&equations[0], DdlEquation::DdlEquationTypedDirect(name, context, _, _) if name == "Empty" && context.is_empty())
    );
    let DdlEquation::DdlEquationTypedDirect(name, context, left, right) = &equations[1] else {
        panic!("typed scope equation");
    };
    assert_eq!(name, "ScopeExtrusion");
    assert_eq!(
        context,
        &vec![
            DdlRewriteContextBinding::DdlRewriteContextBinding(
                "p".into(),
                Arc::new(category("Proc"))
            ),
            DdlRewriteContextBinding::DdlRewriteContextBinding(
                "q".into(),
                Arc::new(Ty::DdlRewriteContextArrow(
                    Arc::new(category("Name")),
                    Arc::new(category("Proc"))
                ))
            ),
        ]
    );
    let app =
        |name: &str, children: Vec<DdlRuleAst>| DdlRuleAst::DdlRuleAstSExp(name.into(), children);
    assert_eq!(left.as_ref(), &app("Par", vec![variable("p"), app("New", vec![variable("q")])]));
    assert_eq!(
        right.as_ref(),
        &app(
            "New",
            vec![DdlRuleAst::DdlRuleAstAbs(
                "x".into(),
                Arc::new(app(
                    "Par",
                    vec![variable("p"), app("eval", vec![variable("q"), variable("x")])]
                ))
            )]
        )
    );
    let DdlTheoryExpr::DdlTheoryTerms(base, terms) = base.as_ref() else {
        panic!("terms");
    };
    let DdlTermRule::DdlTerm(label, bindings, _, result) = &terms[0] else {
        panic!("transformer");
    };
    assert_eq!((label.as_str(), result.as_str()), ("MakeXForm", "RewriteTransformer"));
    let rewrite =
        Arc::new(Ty::DdlRewriteContextRewrite("Rewrite".into(), Arc::new(category("Proc"))));
    assert_eq!(
        bindings,
        &vec![DdlBinding::DdlBindingPlain(
            "xform".into(),
            Arc::new(Ty::DdlRewriteContextArrow(rewrite.clone(), rewrite))
        )]
    );
    let DdlTheoryExpr::DdlTheoryRewritesNamed(base, name, endpoint, rules) = base.as_ref() else {
        panic!("R3");
    };
    assert_eq!((name.as_str(), endpoint.as_str(), rules.len()), ("R3", "R2", 0));
    let DdlTheoryExpr::DdlTheoryRewritesNamed(_, name, endpoint, rules) = base.as_ref() else {
        panic!("R2");
    };
    assert_eq!((name.as_str(), endpoint.as_str(), rules.len()), ("R2", "R", 1));
    let nested = Ty::DdlRewriteContextRewrite(
        "Rewrite".into(),
        Arc::new(Ty::DdlRewriteContextRewrite("Rewrite".into(), Arc::new(category("Proc")))),
    );
    assert_eq!(Ty::parse_via_wpda("Rewrite(Rewrite(Proc))").unwrap(), nested);
}

#[test]
fn context_type_tokens_preserve_host_primary_readings() {
    for word in ["Rewrite", "Map", "PathMap", "HashBag", "Set", "List"] {
        let dag = lex_dag(word).unwrap();
        let primary = match word {
            "Rewrite" | "PathMap" => TokenKind::Ident,
            _ => TokenKind::Fixed(word.into()),
        };
        assert_eq!(dag.nodes[0].edges[0].kind, primary, "{word}");
        assert_eq!(
            dag.nodes[0]
                .edges
                .iter()
                .any(|edge| edge.kind == TokenKind::Ident),
            word != "Map"
        );
        assert!(dag.nodes[0].edges.iter().any(|edge| edge.kind
            == TokenKind::Custom("DdlContextName".into())
            && edge.text == word));
        assert_eq!(Ty::parse_via_wpda(word).unwrap(), category(word));
        assert_eq!(Proc::parse_via_wpda(word).is_ok(), word != "Map", "{word}");
    }
    for source in ["Nil", "new x in { x!(Nil) }", "{ Nil | Nil }", "Map()"] {
        assert!(Proc::parse_via_wpda(source).is_ok(), "{source}");
    }
}
