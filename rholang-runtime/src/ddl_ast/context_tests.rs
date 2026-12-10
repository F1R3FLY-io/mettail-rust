use super::*;
use crate::rholang_ast::constructed_value::ConstructedValue;
use mettail_elab::ast::{Builder, RewriteEntry, TheoryDecl, TheoryExpr};
use mettail_elab::canonical::RhoValue;
use mettail_elab::wire::{decode_ddl_value, ParsedDdl};
use mettail_languages::rholang::{lex_dag, DdlRewriteContextType};
use mettail_prattail::automata::TokenKind;
use proptest::prelude::*;
use prost::Message;
use std::sync::Arc;

fn text(value: &str) -> RhoValue {
    RhoValue::String(value.into())
}

fn node(tag: &str, children: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    RhoValue::List(std::iter::once(text(tag)).chain(children).collect())
}

fn body_source(types: &[String]) -> String {
    let context = types
        .iter()
        .enumerate()
        .map(|(index, ty)| format!("v{index}:{ty}"))
        .collect::<Vec<_>>()
        .join(", ");
    format!("Empty Rewrites {{ Step({context}): x ~> y; }}")
}

fn plan_for(body: &DdlTheoryExpr) -> DdlLowerPlan<'_> {
    DdlLowerPlan::build(DdlRoot::Theory { name: "Context", parameters: &[], body })
}

fn wire_for(body: &DdlTheoryExpr) -> RhoValue {
    plan_for(body)
        .try_finish_with(Vec::new(), &mut |_, _| Ok(()))
        .unwrap()
}

fn context(theory: &TheoryDecl) -> Vec<(String, RhoValue)> {
    let TheoryExpr::Build { builder: Builder::Rewrites(entries), .. } = &theory.body else {
        panic!("expected rewrite builder");
    };
    assert_eq!(entries.len(), 1);
    let RewriteEntry::Ordinary(rule) = &entries[0] else {
        panic!("expected ordinary rewrite");
    };
    rule.context
        .iter()
        .map(|entry| (entry.name.clone(), entry.sort().clone()))
        .collect()
}

fn decoded(wire: RhoValue) -> TheoryDecl {
    let ParsedDdl::Theory(theory) = decode_ddl_value(wire).unwrap() else {
        panic!("expected theory wire");
    };
    theory
}

fn verify_types(types: &[(String, RhoValue)]) {
    let source = body_source(
        &types
            .iter()
            .map(|(source, _)| source.clone())
            .collect::<Vec<_>>(),
    );
    let body = DdlTheoryExpr::parse_via_wpda(&source)
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
    assert_eq!(DdlTheoryExpr::parse_via_wpda(&body.to_string()).unwrap(), body);
    let expected: Vec<_> = types
        .iter()
        .enumerate()
        .map(|(index, (_, value))| (format!("v{index}"), value.clone()))
        .collect();
    assert_eq!(context(&decoded(wire_for(&body))), expected);
    let standalone =
        mettail_elab::parse::parse_theory(&format!("Theory Context() {{ {source} }}")).unwrap();
    assert_eq!(context(&standalone), expected);
    let original = plan_for(&body).finish(Vec::new()).unwrap();
    let measured: ConstructedValue = plan_for(&body)
        .try_finish_with(Vec::new(), &mut |_, _| Ok(()))
        .unwrap();
    assert_eq!(measured.par.encode_to_vec(), original.encode_to_vec());
    assert!(measured.par.locally_free.is_empty());
    assert!(!measured.par.connective_used);
    assert_eq!(measured.receipt.outer_metadata_bytes, 0);
}

fn ordinary_types() -> BoxedStrategy<(String, RhoValue)> {
    prop_oneof![
        "Context[A-Za-z0-9_]{0,10}".prop_map(|name| (name.clone(), text(&name))),
        prop::sample::select(vec![
            "Map", "Nil", "new", "contract", "HashBag", "Set", "List", "PathMap", "Rewrite",
            "Types", "then"
        ])
        .prop_map(|name| (name.to_string(), text(name))),
    ]
    .prop_recursive(3, 12, 2, |inner| {
        prop_oneof![
            (
                prop::sample::select(vec![("HashBag", "bag"), ("Set", "set"), ("List", "vec")]),
                inner.clone()
            )
                .prop_map(|((name, tag), (source, value))| (
                    format!("{name}({source})"),
                    node(tag, [value])
                )),
            inner
                .clone()
                .prop_map(|(source, value)| (format!("{source}*"), node("multi", [value]))),
            (inner.clone(), inner.clone()).prop_map(|((left, a), (right, b))| (
                format!("[{left} -> {right}]"),
                node("arrow", [a, b])
            )),
            (
                prop::sample::select(vec![("Map", "map"), ("PathMap", "pathmap")]),
                inner.clone(),
                inner
            )
                .prop_map(|((name, tag), (left, a), (right, b))| (
                    format!("{name}({left}, {right})"),
                    node(tag, [a, b])
                )),
        ]
    })
    .boxed()
}

fn context_types() -> BoxedStrategy<(String, RhoValue)> {
    let ordinary = ordinary_types();
    prop_oneof![
        ordinary.clone(),
        (prop::collection::vec(ordinary.clone(), 0..3), ordinary).prop_map(
            |(domains, (source, value))| {
                domains.into_iter().rev().fold(
                    (format!("Rewrite({source})"), node("rewrite", [value])),
                    |(codomain, result), (domain, input)| {
                        (format!("[{domain} -> {codomain}]"), node("arrow", [input, result]))
                    },
                )
            }
        )
    ]
    .boxed()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn generated_context_transport_preserves_complete_ordered_types(types in prop::collection::vec(context_types(), 1..3)) {
        verify_types(&types);
    }

    #[test]
    fn named_type_capture_preserves_complete_spelling(name in "Context[A-Za-z0-9_]{0,20}") {
        let parsed = DdlRewriteContextType::parse_via_wpda(&name).unwrap();
        prop_assert!(matches!(&parsed, DdlRewriteContextType::DdlRewriteContextCategory(actual) if actual == &name));
        let dag = lex_dag(&name).unwrap();
        prop_assert_eq!(&dag.nodes[0].edges[0].kind, &TokenKind::Ident);
        prop_assert!(dag.nodes[0].edges.iter().any(|edge| edge.kind == TokenKind::Custom("DdlContextName".into())));
    }
}

#[test]
fn all_context_constructor_words_keep_bare_and_applied_readings() {
    for (word, tag, binary) in [
        ("HashBag", "bag", false),
        ("Set", "set", false),
        ("List", "vec", false),
        ("Map", "map", true),
        ("PathMap", "pathmap", true),
        ("Rewrite", "rewrite", false),
    ] {
        verify_types(&[(word.to_string(), text(word))]);
        let (source, value) = if binary {
            (format!("{word}(A, B)"), node(tag, [text("A"), text("B")]))
        } else {
            (format!("{word}(A)"), node(tag, [text("A")]))
        };
        verify_types(&[(source, value)]);
        let dag = lex_dag(word).unwrap();
        let custom: Vec<_> = dag.nodes[0]
            .edges
            .iter()
            .filter_map(|edge| match &edge.kind {
                TokenKind::Custom(name) => Some(name.as_str()),
                _ => None,
            })
            .collect();
        let mut expected = vec!["DdlContextName".to_string(), format!("DdlContext{word}")];
        expected.sort();
        assert_eq!(custom, expected);
        let mut all_expected = match word {
            "Map" => vec![TokenKind::Fixed(word.into())],
            "PathMap" | "Rewrite" => vec![TokenKind::Ident],
            _ => vec![TokenKind::Fixed(word.into()), TokenKind::Ident],
        };
        all_expected.extend(expected.into_iter().map(TokenKind::Custom));
        let actual: Vec<_> = dag.nodes[0]
            .edges
            .iter()
            .map(|edge| edge.kind.clone())
            .collect();
        assert_eq!(actual, all_expected);
    }
}

#[test]
fn context_tokens_preserve_existing_host_primary_and_reservation() {
    for name in ["Map", "Nil", "new"] {
        let dag = lex_dag(name).unwrap();
        assert_eq!(dag.nodes[0].edges[0].kind, TokenKind::Fixed(name.into()));
        assert!(!dag.nodes[0]
            .edges
            .iter()
            .any(|edge| edge.kind == TokenKind::Ident));
        assert!(dag.nodes[0]
            .edges
            .iter()
            .any(|edge| edge.kind == TokenKind::Custom("DdlContextName".into())));
        verify_types(&[(name.to_string(), text(name))]);
    }
    for name in ["Rewrite", "PathMap", "MapValue_12", "A_0", "contract"] {
        let dag = lex_dag(name).unwrap();
        assert_eq!(dag.nodes[0].edges[0].kind, TokenKind::Ident);
        assert!(dag.nodes[0]
            .edges
            .iter()
            .any(|edge| edge.kind == TokenKind::Custom("DdlContextName".into())));
        verify_types(&[(name.to_string(), text(name))]);
        assert!(matches!(Proc::parse_via_wpda(name).unwrap(), Proc::PVar(_)));
    }
    assert!(matches!(Proc::parse_via_wpda("Nil").unwrap(), Proc::PZero));
    for source in ["Map()", "Pathmap()", "new x in { x }"] {
        assert!(Proc::parse_via_wpda(source).is_ok(), "{source}");
    }
    for source in ["Map", "new"] {
        assert!(Proc::parse_via_wpda(source).is_err(), "{source}");
    }
}

#[test]
fn context_postfix_and_binary_positions_remain_distinct() {
    verify_types(&[
        ("A**".into(), node("multi", [node("multi", [text("A")])])),
        ("[A -> B]*".into(), node("multi", [node("arrow", [text("A"), text("B")])])),
        ("[A -> B*]".into(), node("arrow", [text("A"), node("multi", [text("B")])])),
        (
            "[Map(A, B) -> Rewrite(PathMap(B, A))]".into(),
            node(
                "arrow",
                [
                    node("map", [text("A"), text("B")]),
                    node("rewrite", [node("pathmap", [text("B"), text("A")])]),
                ],
            ),
        ),
    ]);
}

fn expected_wire(sorts: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    node(
        DDL_AST_ENVELOPE_V2,
        [node(
            "theory",
            [
                text("Context"),
                node("sequence", []),
                node(
                    "build",
                    [
                        node("empty", []),
                        node(
                            "rewrites",
                            [node(
                                "sequence",
                                [node(
                                    "rewrite-typed",
                                    [
                                        text("Step"),
                                        node(
                                            "sequence",
                                            sorts.into_iter().enumerate().map(|(index, sort)| {
                                                node(
                                                    "rewrite-binding",
                                                    [text(&format!("v{index}")), sort],
                                                )
                                            }),
                                        ),
                                        node("sequence", []),
                                        node("ast-var", [text("x")]),
                                        node("ast-var", [text("y")]),
                                    ],
                                )],
                            )],
                        ),
                    ],
                ),
            ],
        )],
    )
}

#[test]
fn generated_context_wire_keeps_exact_legacy_payloads() {
    let source = body_source(&["A".into(), "HashBag(B)".into(), "Set(C)".into(), "List(D)".into()]);
    let body = DdlTheoryExpr::parse_via_wpda(&source).unwrap();
    let sorts = [
        node("sort-category", [text("A")]),
        node("sort-bag", [text("B")]),
        node("sort-set", [text("C")]),
        node("sort-list", [text("D")]),
    ];
    let expected = expected_wire(sorts);
    assert_eq!(wire_for(&body), expected);
}

#[test]
fn generated_context_wire_keeps_existing_validation_boundaries() {
    for sort in [
        "[Rewrite(A) -> B]",
        "List(Rewrite(A))",
        "Rewrite(Rewrite(A))",
        "Rewrite(A)*",
        "Map(A, Rewrite(B))",
        "fn",
        "Self",
    ] {
        let source = body_source(&[sort.into()]);
        let body = DdlTheoryExpr::parse_via_wpda(&source).unwrap();
        assert!(decode_ddl_value(wire_for(&body)).is_err(), "{sort}");
    }
    for sort in ["\"A\"", "42", "A-B", "Map(A)", "List(A, B)"] {
        assert!(DdlRewriteContextType::parse_via_wpda(sort).is_err(), "{sort}");
    }
    for output in ["Rewrite(A)", "[A -> B]", "Map(A, B)"] {
        let source = format!("Step: if intrinsic op(x) => (y:{output}) then x ~> y;");
        assert!(DdlRewrite::parse_via_wpda(&source).is_err(), "{output}");
    }
}

fn body_with_type(sort: DdlRewriteContextType) -> DdlTheoryExpr {
    DdlTheoryExpr::DdlTheoryRewrites(
        Arc::new(DdlTheoryExpr::DdlTheoryEmpty),
        vec![DdlRewrite::DdlRewriteTypedDirect(
            "Step".into(),
            vec![DdlRewriteContextBinding::DdlRewriteContextBinding("v0".into(), Arc::new(sort))],
            Arc::new(DdlRuleAst::DdlRuleAstVar("x".into())),
            Arc::new(DdlRuleAst::DdlRuleAstVar("y".into())),
        )],
    )
}

#[test]
fn generated_context_lowering_keeps_wire_depth_admission() {
    for depth in [256, 257] {
        let mut sort = DdlRewriteContextType::DdlRewriteContextCategory("A".into());
        for _ in 1..depth {
            sort = DdlRewriteContextType::DdlRewriteContextList("List".into(), Arc::new(sort));
        }
        let body = body_with_type(sort);
        assert_eq!(decode_ddl_value(wire_for(&body)).is_ok(), depth == 256);
    }
}

#[test]
fn context_build_and_finish_refuse_at_every_paid_cut() {
    for source in ["HashBag(A)", "HashBag(List(A))", "[Map(A, B) -> Rewrite(PathMap(B, A))]"] {
        let body = DdlTheoryExpr::parse_via_wpda(&body_source(&[source.into()])).unwrap();
        let mut trace = Vec::new();
        let root = || DdlRoot::Theory {
            name: "Context",
            parameters: &[],
            body: &body,
        };
        let plan = DdlLowerPlan::try_build(root(), &mut |w, u| {
            trace.push((w, u));
            Ok(())
        })
        .unwrap();
        let _: ConstructedValue = plan
            .try_finish_with(Vec::new(), &mut |w, u| {
                trace.push((w, u));
                Ok(())
            })
            .unwrap();
        for cut in 0..trace.len() {
            let mut seen = Vec::new();
            let mut reserve = |w, u| {
                seen.push((w, u));
                if seen.len() == cut + 1 {
                    Err(RholangAstLowerError::PreparationSizeOverflow)
                } else {
                    Ok(())
                }
            };
            let result = DdlLowerPlan::try_build(root(), &mut reserve).and_then(|plan| {
                plan.try_finish_with::<ConstructedValue>(Vec::new(), &mut reserve)
            });
            assert_eq!(result.err(), Some(RholangAstLowerError::PreparationSizeOverflow));
            assert_eq!(seen, trace[..=cut]);
        }
    }
}

fn extension_wire(builder: RhoValue) -> RhoValue {
    node(
        "mettail-ddl-ast/2",
        [node(
            "theory",
            [
                text("Context"),
                node("sequence", []),
                node("build", [node("empty", []), builder]),
            ],
        )],
    )
}

fn check_extension_wire(source: &str, expected: RhoValue) {
    let body = DdlTheoryExpr::parse_via_wpda(source).unwrap();
    let root = || DdlRoot::Theory {
        name: "Context",
        parameters: &[],
        body: &body,
    };
    let plain = DdlLowerPlan::try_build(root(), &mut |_, _| Ok(()))
        .unwrap()
        .finish(Vec::new())
        .unwrap();
    let measured: ConstructedValue = DdlLowerPlan::try_build(root(), &mut |_, _| Ok(()))
        .unwrap()
        .try_finish_with(Vec::new(), &mut |_, _| Ok(()))
        .unwrap();
    assert_eq!(wire_for(&body), expected);
    assert_eq!(
        crate::language_install::par_to_canonical_value(&plain, Default::default()).unwrap(),
        expected
    );
    assert_eq!(
        crate::language_install::par_to_canonical_value(&measured.par, Default::default()).unwrap(),
        expected
    );
    assert_eq!(plain.encode_to_vec(), measured.par.encode_to_vec());
    assert!(measured.par.locally_free.is_empty() && !measured.par.connective_used);
}

#[test]
fn extension_binders_keep_legacy_bytes_and_complete_recursive_types() {
    for (binding, wire) in [
        (
            "^x.body:[Name -> Proc]",
            node("binder", [text("x"), text("body"), text("Name"), text("Proc")]),
        ),
        (
            "^x.body:[Name -> List(Proc)]",
            node(
                "binder-typed",
                [
                    text("x"),
                    text("body"),
                    node("arrow", [text("Name"), node("vec", [text("Proc")])]),
                ],
            ),
        ),
        (
            "field:[Rewrite(Proc) -> Rewrite(Proc)]",
            node(
                "binding",
                [
                    text("field"),
                    node(
                        "arrow",
                        [node("rewrite", [text("Proc")]), node("rewrite", [text("Proc")])],
                    ),
                ],
            ),
        ),
        (
            "field:HashBag(Proc)",
            node("binding", [text("field"), node("sort-bag", [text("Proc")])]),
        ),
    ] {
        let expected = extension_wire(node(
            "terms",
            [node(
                "sequence",
                [node(
                    "term",
                    [
                        text("K"),
                        node("sequence", [wire]),
                        node("sequence", [node("syntax-terminal", [text("K")])]),
                        text("Proc"),
                    ],
                )],
            )],
        ));
        check_extension_wire(&format!("Terms {{ K . {binding} |- \"K\" : Proc; }}"), expected);
    }
}

#[test]
fn extension_graph_wire_keeps_header_order_and_duplicates() {
    let rule = |name: &str| {
        node(
            "rewrite",
            [
                text(name),
                node("sequence", []),
                node("ast-var", [text("x")]),
                node("ast-var", [text("y")]),
            ],
        )
    };
    let expected = extension_wire(node(
        "rewrites-named",
        [
            text("R2"),
            text("R"),
            node("sequence", [rule("First"), rule("Second"), rule("First")]),
        ],
    ));
    for base in ["", "Empty "] {
        check_extension_wire(
            &format!("{base}Rewrites R2(R) {{ First: x ~> y; Second: x ~> y; First: x ~> y; }}"),
            expected.clone(),
        );
    }
}

#[test]
fn extension_equation_wire_keeps_empty_context_and_freshness() {
    let left = node("ast-var", [text("x")]);
    let right = node("ast-var", [text("y")]);
    let empty = node(
        "equation-typed",
        [
            text("Empty"),
            node("sequence", []),
            node("sequence", []),
            left.clone(),
            right.clone(),
        ],
    );
    let legacy = node("equation", [node("sequence", []), left.clone(), right.clone()]);
    let typed = node(
        "equation-typed",
        [
            text("Full"),
            node(
                "sequence",
                [node(
                    "rewrite-binding",
                    [text("f"), node("arrow", [text("Name"), node("rewrite", [text("Proc")])])],
                )],
            ),
            node(
                "sequence",
                [
                    node("freshness", [text("a"), text("p")]),
                    node("freshness", [text("b"), text("q")]),
                ],
            ),
            left,
            right,
        ],
    );
    check_extension_wire("Equations { Empty(): x == y; x == y; Full(f:[Name -> Rewrite(Proc)]): if a # p then if b # q then x == y; }", extension_wire(node("equations", [node("sequence", [empty, legacy, typed])])));
}

#[test]
fn extension_plan_refusals_do_not_return_a_completed_prefix() {
    let body = DdlTheoryExpr::parse_via_wpda(
        "Rewrites R(P) {} Equations { Eq(f:[P -> Rewrite(P)]): x == y; }",
    )
    .unwrap();
    let root = || DdlRoot::Theory {
        name: "Context",
        parameters: &[],
        body: &body,
    };
    let mut build_calls = 0usize;
    let plan = DdlLowerPlan::try_build(root(), &mut |_, _| {
        build_calls += 1;
        Ok(())
    })
    .unwrap();
    let mut finish_calls = 0usize;
    plan.try_finish_with::<ConstructedValue>(Vec::new(), &mut |_, _| {
        finish_calls += 1;
        Ok(())
    })
    .unwrap();
    let refused = || {
        RholangAstLowerError::Preparation(
            mettail_rholang_codegen::DynamicReflectionError::Cancelled,
        )
    };
    for fail_at in 0..build_calls {
        let mut calls = 0;
        let result = DdlLowerPlan::try_build(root(), &mut |_, _| {
            calls += 1;
            if calls - 1 == fail_at {
                Err(refused())
            } else {
                Ok(())
            }
        });
        assert!(result.is_err());
        assert_eq!(calls, fail_at + 1);
    }
    for fail_at in 0..finish_calls {
        let mut calls = 0;
        let result =
            plan_for(&body).try_finish_with::<ConstructedValue>(Vec::new(), &mut |_, _| {
                calls += 1;
                if calls - 1 == fail_at {
                    Err(refused())
                } else {
                    Ok(())
                }
            });
        assert!(result.is_err());
        assert_eq!(calls, fail_at + 1);
    }
}

fn record(fields: impl IntoIterator<Item = (&'static str, RhoValue)>) -> RhoValue {
    RhoValue::Map(
        fields
            .into_iter()
            .map(|(key, value)| (key.to_owned(), value))
            .collect(),
    )
}

/// The canonical language value of one lowered DDL theory wire value, as
/// `mettail_elab::elaborate_theory_ast` computes it before installation. DDL
/// lowering ends at this value; installation compiles the semantic rules
/// afterwards and has its own tests.
fn canonical_language(wire: RhoValue) -> RhoValue {
    use mettail_elab::ast::{DottedPath, ModuleFile, ModuleItem};
    use mettail_elab::resolve::{MemResolver, ModuleRef, Program};
    let theory = decoded(wire);
    let name = theory.name.clone();
    let span = theory.span;
    let module = ModuleFile {
        imports: Vec::new(),
        name: name.clone(),
        items: vec![
            ModuleItem::TheoryDecl(theory),
            ModuleItem::TheoryEntry(TheoryExpr::Apply {
                head: DottedPath(vec![name.clone()]),
                args: Vec::new(),
                span,
            }),
        ],
        span,
    };
    let entry = ModuleRef::Registry("rho:mettail:ddl-context-tests".into());
    let program = Program::load_from_ast(&entry, module, &MemResolver::new())
        .expect("the lowered theory resolves");
    let presentation = mettail_elab::interp::Interp::new(&program)
        .run()
        .expect("the lowered theory elaborates");
    mettail_elab::canonical::presentation_to_value(&name, &presentation)
        .expect("the presentation has a canonical value")
}

/// Leaf 12347, end to end: typed equations of the Rholang DDL syntax reach the
/// canonical language through every output carrier. The generated grammar
/// parses the theory body. `DdlLowerPlan` finishes it as a wire value, as a
/// plain `Par` and as a measured `ConstructedValue`; each `Par` is read back as
/// its canonical wire value. Each wire value is decoded and elaborated. The
/// equation rows of every canonical language equal records written here from
/// the source alone, in declaration order: the header name, the freshness
/// premises, the complete typed context in declaration order (absent when it
/// is empty) and both sides. An equation without a header keeps its generated
/// `Equation<id>` name and has no context.
#[test]
fn typed_equation_contexts_reach_the_canonical_language_through_both_carriers() {
    let source = r#"Types { Proc; Name; }
        Terms {
          PZero . |- "0" : Proc;
          PPar . p:Proc, q:Proc |- "(" p "|" q ")" : Proc;
          PNew . ^x.p:[Name -> Proc] |- "new" x "." p : Proc;
        }
        Rewrites R(Proc) { Peel(p:Proc): (PPar p (PZero)) ~> p; }
        Equations {
          Swap(b:Proc, a:Proc): (PPar a b) == (PPar b a);
          Scoped(f:[Name -> Rewrite(Proc)], s:HashBag(List(Proc)), t:Map(Name, Proc*), g:[R -> R]):
            if x # a then if y # b then (PPar a b) == (PPar b a);
          Unit(): (PPar a (PZero)) == a;
          (PPar (PZero) u) == u;
          ScopeExtrusion(p:Proc, q:[Name -> Proc]):
            (PPar p (PNew q)) == (PNew ^x.(PPar p (eval q x)));
        }"#;
    let body = DdlTheoryExpr::parse_via_wpda(source).expect("the DDL theory body parses");
    let plain = plan_for(&body)
        .finish(Vec::new())
        .expect("the plain carrier finishes");
    let measured: ConstructedValue = plan_for(&body)
        .try_finish_with(Vec::new(), &mut |_, _| Ok(()))
        .expect("the measured carrier finishes");
    assert_eq!(plain.encode_to_vec(), measured.par.encode_to_vec());
    let read_back = |par: &Par| {
        crate::language_install::par_to_canonical_value(par, Default::default())
            .expect("a lowered DDL value reads back as its canonical wire value")
    };
    let languages =
        [wire_for(&body), read_back(&plain), read_back(&measured.par)].map(canonical_language);
    assert_eq!(languages[1], languages[0], "the plain carrier");
    assert_eq!(languages[2], languages[0], "the measured carrier");

    let typed = |name: &str, ty: RhoValue| node("typed", [text(name), ty]);
    let swap_left = node("PPar", [text("a"), text("b")]);
    let swap_right = node("PPar", [text("b"), text("a")]);
    let extruded = node("PPar", [text("p"), node("eval", [text("q"), text("x")])]);
    let expected = [
        record([
            ("name", text("Swap")),
            ("premises", RhoValue::List(Vec::new())),
            (
                "context",
                RhoValue::List(vec![typed("b", text("Proc")), typed("a", text("Proc"))]),
            ),
            ("left", swap_left.clone()),
            ("right", swap_right.clone()),
        ]),
        record([
            ("name", text("Scoped")),
            (
                "premises",
                RhoValue::List(vec![
                    node("fresh", [text("x"), text("a")]),
                    node("fresh", [text("y"), text("b")]),
                ]),
            ),
            (
                "context",
                RhoValue::List(vec![
                    typed("f", node("arrow", [text("Name"), node("rewrite", [text("Proc")])])),
                    typed("s", node("bag", [node("vec", [text("Proc")])])),
                    typed("t", node("map", [text("Name"), node("multi", [text("Proc")])])),
                    typed("g", node("arrow", [text("R"), text("R")])),
                ]),
            ),
            ("left", swap_left),
            ("right", swap_right),
        ]),
        record([
            ("name", text("Unit")),
            ("premises", RhoValue::List(Vec::new())),
            ("left", node("PPar", [text("a"), node("PZero", [])])),
            ("right", text("a")),
        ]),
        record([
            ("name", text("ScopeExtrusion")),
            ("premises", RhoValue::List(Vec::new())),
            (
                "context",
                RhoValue::List(vec![
                    typed("p", text("Proc")),
                    typed("q", node("arrow", [text("Name"), text("Proc")])),
                ]),
            ),
            ("left", node("PPar", [text("p"), node("PNew", [text("q")])])),
            ("right", node("PNew", [node("^", [text("x"), extruded])])),
        ]),
    ];
    let RhoValue::Map(language) = &languages[0] else {
        panic!("a canonical language is a map");
    };
    let Some(RhoValue::List(equations)) = language.get("equations") else {
        panic!("the canonical language lists its equations");
    };
    let [swap, scoped, unit, legacy, extrusion] = equations.as_slice() else {
        panic!("five equations in declaration order: {equations:?}");
    };
    assert_eq!([swap, scoped, unit, extrusion], expected.each_ref());
    let RhoValue::Map(legacy) = legacy else {
        panic!("an equation record is a map");
    };
    assert_eq!(
        legacy.keys().map(String::as_str).collect::<Vec<_>>(),
        ["left", "name", "premises", "right"],
        "an equation without a header has no context"
    );
    assert!(
        matches!(legacy.get("name"), Some(RhoValue::String(name))
            if name.strip_prefix("Equation").is_some_and(|id| id.parse::<u64>().is_ok())),
        "{legacy:?}"
    );
    assert_eq!(legacy.get("left"), Some(&node("PPar", [node("PZero", []), text("u")])));
    assert_eq!(legacy.get("right"), Some(&text("u")));
}

#[test]
fn nested_legacy_context_tags_are_refused_in_every_canonical_child_position() {
    for legacy_tag in ["sort-category", "sort-bag", "sort-set", "sort-list"] {
        let legacy = node(legacy_tag, [text("A")]);
        for tag in ["multi", "bag", "set", "vec", "rewrite"] {
            let wire = expected_wire([node(tag, [legacy.clone()])]);
            assert!(decode_ddl_value(wire).is_err(), "{tag}: {legacy_tag}");
        }
        for tag in ["arrow", "map", "pathmap"] {
            for children in [[legacy.clone(), text("B")], [text("B"), legacy.clone()]] {
                let wire = expected_wire([node(tag, children)]);
                assert!(decode_ddl_value(wire).is_err(), "{tag}: {legacy_tag}");
            }
        }
    }
}
