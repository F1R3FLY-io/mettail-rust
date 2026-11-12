use super::*;
use crate::gen::capture::{FieldLayout, FieldSlot, FieldSlotSource};
use crate::gen::term_param_walk::TermParamLeaves;
use proptest::prelude::*;

fn name(value: &str) -> Ident {
    format_ident!("{}", value)
}
fn param(value: &str) -> SyntaxExpr {
    SyntaxExpr::Param(name(value))
}
fn literal(value: &str) -> SyntaxExpr {
    SyntaxExpr::Literal(value.into())
}
fn simple(value: &str) -> TermParam {
    TermParam::Simple {
        name: name(value),
        ty: TypeExpr::Base(name("Term")),
    }
}
fn scope(binder: &str, body: &str, multiple: bool) -> TermParam {
    let domain = TypeExpr::Base(name("Term"));
    let ty = TypeExpr::Arrow {
        domain: Box::new(if multiple {
            TypeExpr::MultiBinder(Box::new(domain))
        } else {
            domain
        }),
        codomain: Box::new(TypeExpr::Base(name("Term"))),
    };
    if multiple {
        TermParam::MultiAbstraction {
            binder: name(binder),
            body: name(body),
            ty,
        }
    } else {
        TermParam::Abstraction {
            binder: name(binder),
            body: name(body),
            ty,
        }
    }
}
fn separated(value: &str) -> Vec<SyntaxExpr> {
    vec![
        SyntaxExpr::Op(PatternOp::Sep {
            collection: name(value),
            separator: ",".into(),
            source: None,
        }),
        literal("]"),
    ]
}

fn fixture_language() -> LanguageDef {
    let mut language: LanguageDef = syn::parse_str(r#"name: ScopeActions, types { Term Case }, terms { T . |- "t" : Term; Matrix . |- "m" : Case; }, equations {}, rewrites {}"#).unwrap();
    let template = language.terms[1].clone();
    let mut rules = Vec::new();
    for (index, label) in ["Matrix", "Reverse"].into_iter().enumerate() {
        let mut rule = template.clone();
        rule.label = name(label);
        rule.term_context = Some(vec![
            simple("ordinary"),
            scope("x", "body", false),
            scope("xs", "many", true),
            TermParam::Optional {
                params: vec![scope("y", "optional", false), scope("ys", "optional_many", true)],
            },
        ]);
        let single = vec![param("x"), literal("."), param("body")];
        let mut multiple = separated("xs");
        multiple.push(param("many"));
        let mut optional = vec![param("y"), literal("."), param("optional")];
        optional.extend(separated("ys"));
        optional.push(param("optional_many"));
        let optional = SyntaxExpr::Op(PatternOp::Opt { inner: optional });
        let mut syntax = vec![literal("make")];
        if index == 0 {
            syntax.push(param("ordinary"));
            syntax.extend(single);
            syntax.extend(multiple);
            syntax.push(optional);
        } else {
            syntax.push(optional);
            syntax.extend(multiple);
            syntax.extend(single);
            syntax.push(param("ordinary"));
        }
        rule.syntax_pattern = Some(syntax);
        rules.push(rule);
    }
    let mut nested = template.clone();
    nested.label = name("Nested");
    nested.term_context = Some(vec![
        TermParam::GuardBody { name: name("guard") },
        TermParam::Optional {
            params: vec![TermParam::Optional {
                params: vec![scope("z", "nested", false)],
            }],
        },
    ]);
    nested.syntax_pattern = Some(vec![
        literal("nested"),
        SyntaxExpr::TokenKind {
            name: name("Ident"),
            bind: Some(name("label")),
        },
        param("guard"),
        SyntaxExpr::Op(PatternOp::Opt {
            inner: vec![
                literal("with"),
                SyntaxExpr::Op(PatternOp::Opt {
                    inner: vec![param("z"), literal("."), param("nested")],
                }),
            ],
        }),
    ]);
    rules.push(nested);
    let mut collections = template;
    collections.label = name("Collections");
    collections.term_context = Some(vec![
        TermParam::Simple {
            name: name("left"),
            ty: TypeExpr::Collection {
                coll_type: CollectionType::Vec,
                element: Box::new(TypeExpr::Base(name("Term"))),
            },
        },
        scope("c", "inside", false),
        TermParam::Simple {
            name: name("right"),
            ty: TypeExpr::Collection {
                coll_type: CollectionType::Vec,
                element: Box::new(TypeExpr::Base(name("Term"))),
            },
        },
    ]);
    let mut syntax = vec![literal("collections")];
    syntax.extend(separated("left"));
    syntax.extend([param("c"), literal("."), param("inside")]);
    syntax.extend(separated("right"));
    collections.syntax_pattern = Some(syntax);
    rules.push(collections);
    let mut split = rules[0].clone();
    split.label = name("Split");
    split.term_context = Some(vec![TermParam::Optional {
        params: vec![scope("s", "split_body", false)],
    }]);
    split.syntax_pattern = Some(vec![
        literal("split"),
        SyntaxExpr::Op(PatternOp::Opt { inner: vec![param("s")] }),
        SyntaxExpr::Op(PatternOp::Opt {
            inner: vec![literal("body"), param("split_body")],
        }),
    ]);
    rules.push(split);
    let mut repeated = rules[0].clone();
    repeated.label = name("Repeated");
    repeated.term_context = Some(vec![
        TermParam::Optional { params: vec![simple("a")] },
        simple("b"),
        scope("r", "repeated_body", false),
    ]);
    let occurrence = || {
        SyntaxExpr::Op(PatternOp::Opt {
            inner: vec![SyntaxExpr::Op(PatternOp::Opt { inner: vec![param("a")] })],
        })
    };
    repeated.syntax_pattern = Some(vec![
        literal("repeated"),
        occurrence(),
        param("b"),
        occurrence(),
        param("r"),
        literal("."),
        param("repeated_body"),
    ]);
    rules.push(repeated);
    language.terms = rules;
    language
}

fn layout(rule: &GrammarRule, index: usize) -> FieldLayout<'_> {
    if index == 4 {
        let leaf = TermParamLeaves::new(rule.term_context.as_deref().unwrap(), false)
            .next()
            .unwrap();
        return FieldLayout {
            slots: vec![FieldSlot {
                name: "s".into(),
                source: FieldSlotSource::Param(leaf.kind.param()),
                optional: true,
            }],
        };
    }
    if index == 2 {
        let leaves =
            TermParamLeaves::new(rule.term_context.as_deref().unwrap(), false).collect::<Vec<_>>();
        let SyntaxExpr::TokenKind { name: kind, bind: Some(bind) } =
            &rule.syntax_pattern.as_ref().unwrap()[1]
        else {
            panic!("capture fixture")
        };
        return FieldLayout {
            slots: vec![
                FieldSlot {
                    name: bind.to_string(),
                    source: FieldSlotSource::TokenText { kind },
                    optional: false,
                },
                FieldSlot {
                    name: "guard".into(),
                    source: FieldSlotSource::Param(leaves[0].kind.param()),
                    optional: false,
                },
                FieldSlot {
                    name: "z".into(),
                    source: FieldSlotSource::Param(leaves[1].kind.param()),
                    optional: true,
                },
            ],
        };
    }
    if index >= 3 {
        return crate::gen::capture::field_layout(
            rule.term_context.as_deref().unwrap(),
            rule.syntax_pattern.as_deref(),
        );
    }
    let leaves: Vec<_> =
        TermParamLeaves::new(rule.term_context.as_deref().unwrap(), false).collect();
    let order = if index == 0 {
        [1, 0, 4, 2, 3]
    } else {
        [3, 2, 4, 0, 1]
    };
    FieldLayout {
        slots: order
            .into_iter()
            .map(|index| {
                let leaf = leaves[index];
                let source = leaf.kind.param();
                let field_name = match source {
                    TermParam::Simple { name, .. } => name,
                    TermParam::Abstraction { binder, .. }
                    | TermParam::MultiAbstraction { binder, .. } => binder,
                    _ => unreachable!(),
                };
                FieldSlot {
                    name: field_name.to_string(),
                    source: FieldSlotSource::Param(source),
                    optional: leaf.is_optional,
                }
            })
            .collect(),
    }
}

#[test]
fn indexed_scope_actions_retain_exact_parameter_paths_and_reject_ambiguous_sources() {
    let language = fixture_language();
    let expected = [
        vec![
            ("ordinary", vec![0]),
            ("x", vec![1]),
            ("body", vec![2]),
            ("xs", vec![3]),
            ("many", vec![4]),
            ("y", vec![5, 0]),
            ("optional", vec![5, 1]),
            ("ys", vec![5, 2]),
            ("optional_many", vec![5, 3]),
        ],
        vec![
            ("y", vec![0, 0]),
            ("optional", vec![0, 1]),
            ("ys", vec![0, 2]),
            ("optional_many", vec![0, 3]),
            ("xs", vec![1]),
            ("many", vec![2]),
            ("x", vec![3]),
            ("body", vec![4]),
            ("ordinary", vec![5]),
        ],
    ];
    for (index, rule) in language.terms.iter().enumerate() {
        let shape = classify_binder_in(rule, &language).unwrap();
        let layout = layout(rule, index);
        assert_eq!(
            constructed_field_shapes(rule, &layout, &shape).unwrap(),
            declared_field_shapes(&layout)
        );
        if index < 2 {
            assert_eq!(
                shape
                    .parameter_actions
                    .iter()
                    .map(|entry| (entry.name.as_str(), entry.path.clone()))
                    .collect::<Vec<_>>(),
                expected[index]
            );
            let mut ambiguous = shape.clone();
            ambiguous
                .parameter_actions
                .push(ambiguous.parameter_actions[0].clone());
            assert!(constructed_field_shapes(rule, &layout, &ambiguous).is_err());
            let mut missing = shape.clone();
            missing
                .parameter_actions
                .retain(|entry| entry.name != "body");
            assert!(constructed_field_shapes(rule, &layout, &missing).is_err());
            let mut swapped = shape.clone();
            swapped
                .parameter_actions
                .iter_mut()
                .find(|entry| entry.name == "body")
                .unwrap()
                .name = "ordinary".into();
            assert!(constructed_field_shapes(rule, &layout, &swapped).is_err());
        }
    }
}

#[test]
fn indexed_scope_actions_emit_executable_fixture() {
    let language = fixture_language();
    let categories = vec!["Term".into(), "Case".into()];
    let entries: Vec<_> = language
        .terms
        .iter()
        .enumerate()
        .map(|(index, rule)| {
            let shape = classify_binder_in(rule, &language).unwrap();
            emit_binder_action_entry(
                1,
                index as u16,
                &shape,
                rule,
                &layout(rule, index),
                &name("Case"),
                &categories,
                rule.label.span(),
            )
            .unwrap()
        })
        .collect();
    let behavior: syn::File =
        syn::parse_str(include_str!("../fixtures/indexed_scope_actions.rs")).unwrap();
    let fixture: syn::File = syn::parse2(quote! {
        #![allow(dead_code, unused_variables, unreachable_patterns, non_snake_case)]
        use std::sync::Arc;
        use mettail_runtime::{Binder, Scope, OrdVar, Var};
        use mettail_prattail::wpda_runtime::{ActionArg, ActionEntry, BinderHandle, SemanticBuilder};
        use proptest::prelude::*;
        #[derive(Clone, Debug, PartialEq, Eq, mettail_runtime::BoundTerm)]
        enum Term { Tag(u32), Variable(OrdVar), Pair(Arc<Term>, Arc<Term>) }
        type Single = Scope<Binder<String>, Arc<Term>>;
        type Multiple = Scope<Vec<Binder<String>>, Arc<Term>>;
        #[derive(Clone, Debug, PartialEq, Eq)]
        enum Case {
            Matrix(Single, Arc<Term>, Option<Multiple>, Multiple, Option<Single>),
            Reverse(Option<Single>, Multiple, Option<Multiple>, Arc<Term>, Single),
            Nested(String, mettail_runtime::BehavioralPred, Option<Single>),
            Collections(Vec<Term>, Vec<Term>, Single),
            Split(Option<Single>),
            Repeated(Option<Arc<Term>>, Arc<Term>, Option<Arc<Term>>, Single),
        }
        fn entry(index: u16) -> &'static ActionEntry { match (1u16, index) { #(#entries)* _ => None }.unwrap() }
        #behavior
    }).unwrap();
    if let Some(destination) = std::env::var_os("METTAIL_INDEXED_SCOPE_ACTION_FIXTURE") {
        let destination = std::path::PathBuf::from(destination);
        std::fs::create_dir_all(destination.parent().unwrap()).unwrap();
        std::fs::write(destination, prettyplease::unparse(&fixture)).unwrap();
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn indexed_action_occurrences_keep_exact_order_paths_and_scope(
        count in 1usize..9, depth in 0usize..5, sibling in 0usize..9,
    ) {
        use crate::gen::runtime::wpda_codegen::binder_action_fields::{select_fields, SelectedField};
        let mut language = fixture_language();
        let rule = &mut language.terms[0];
        let sibling = sibling % (count + 1);
        let mut context = vec![simple("a"), simple("b")];
        let mut syntax = (0..count).map(|_| param("a")).collect::<Vec<_>>();
        syntax.insert(sibling, param("b"));
        for _ in 0..depth {
            context = vec![TermParam::Optional { params: context }];
            syntax = vec![SyntaxExpr::Op(PatternOp::Opt { inner: syntax })];
        }
        context.push(scope("x", "body", false));
        rule.term_context = Some(context);
        syntax.insert(0, literal("occurrences"));
        syntax.extend([param("x"), literal("."), param("body")]);
        rule.syntax_pattern = Some(syntax);
        let rule = &language.terms[0];
        let shape = classify_binder_in(rule, &language).unwrap();
        let layout = crate::gen::capture::field_layout(rule.term_context.as_deref().unwrap(), rule.syntax_pattern.as_deref());
        let selected = select_fields(rule, &layout, &shape).unwrap();
        prop_assert_eq!(selected.len(), count + 2);
        for (index, field) in selected[..count + 1].iter().enumerate() {
            let SelectedField::Value { path, shape } = field else { panic!("ordinary field") };
            let mut expected = vec![0; depth]; expected.push(index);
            prop_assert_eq!(path, &expected);
            prop_assert_eq!(shape.optional, depth > 0);
        }
        let SelectedField::Scope { binder, body, multiple, optional } = &selected[count + 1] else { panic!("scope field") };
        let scope_start = if depth == 0 { count + 1 } else { 1 };
        prop_assert_eq!(binder, &vec![scope_start]);
        prop_assert_eq!(body, &vec![scope_start + 1]);
        prop_assert!(!multiple && !optional);
        let mut missing = shape.clone();
        let last = missing.parameter_actions.iter().rposition(|entry| entry.name == "a").unwrap();
        missing.parameter_actions.remove(last);
        prop_assert!(select_fields(rule, &layout, &missing).is_err());
        let mut reused = shape.clone();
        reused.parameter_actions.push(reused.parameter_actions.iter().find(|entry| entry.name == "a").unwrap().clone());
        prop_assert!(select_fields(rule, &layout, &reused).is_err());
        let mut scope_ambiguous = shape.clone();
        scope_ambiguous.parameter_actions.push(scope_ambiguous.parameter_actions.iter().find(|entry| entry.name == "body").unwrap().clone());
        prop_assert!(select_fields(rule, &layout, &scope_ambiguous).is_err());
    }
}
