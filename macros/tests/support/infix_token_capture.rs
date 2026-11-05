mod inline_token_capture {
    use super::*;
    use proptest::prelude::*;

    fn capture(kind: &str, bind: Option<&str>) -> SyntaxExpr {
        SyntaxExpr::TokenKind {
            name: Ident::new(kind, Span::call_site()),
            bind: bind.map(|name| Ident::new(name, Span::call_site())),
        }
    }

    fn kind() -> impl Strategy<Value = String> {
        prop_oneof![Just("Ident".into()), "Kind[A-Za-z]{0,8}"]
    }

    fn binding() -> impl Strategy<Value = Option<String>> {
        prop::option::of("field[A-Za-z]{0,8}")
    }

    fn literals() -> impl Strategy<Value = Vec<String>> {
        prop::collection::vec(prop::sample::select(vec!["(", ")", "[", "]", "{", "}"]), 0..4)
            .prop_map(|items| items.into_iter().map(str::to_owned).collect())
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        #[test]
        fn inline_capture_payload_and_buffer_are_exact(
            kind in kind(), bind in binding(), before in literals(), after in literals(),
        ) {
            let mut rule = postfix_rule("Capture", "Int", "Int", "!");
            let mut syntax = vec![param("a"), lit("!")];
            syntax.extend(before.iter().map(|text| lit(text)));
            syntax.push(capture(&kind, bind.as_deref()));
            syntax.extend(after.iter().map(|text| lit(text)));
            rule.syntax_pattern = Some(syntax);
            let projected = project_infix_rule(&rule);
            prop_assert_eq!(projected.syntax_pattern.as_ref().unwrap()[2 + before.len()].clone(),
                InfixSyntaxShape::TokenKind { name: kind.clone(), bind: bind.clone() });
            let mut expected = projection_baseline_descriptor("Capture", "!");
            expected.is_mixfix = true;
            expected.mixfix_parts = vec![MixfixPart {
                operand_category: kind.clone(),
                param_name: bind.clone().unwrap_or_else(|| format!("__tok_{kind}")),
                preceding_terminals: before,
                following_terminals: after,
                repetition: None,
                capture_kind: Some(kind.clone()),
            }];
            assert_projection_baseline(&rule, expected);
            let original = project_infix_rule(&rule);
            let position = original.syntax_pattern.as_ref().unwrap().iter()
                .position(|item| matches!(item, InfixSyntaxShape::TokenKind { .. })).unwrap();
            rule.syntax_pattern.as_mut().unwrap()[position] = capture(&(kind + "Changed"), bind.as_deref());
            prop_assert_ne!(original, project_infix_rule(&rule));
        }

        #[test]
        fn inline_capture_sequence_preserves_declared_parameters(
            captures in prop::collection::vec((kind(), binding(), literals()), 1..5),
            declared_ident in any::<bool>(), repeated in any::<bool>(),
        ) {
            let mut rule = postfix_rule("Sequence", "Int", "Int", "!");
            let mut context = vec![simple("a", "Int")];
            let mut syntax = vec![param("a"), lit("!"), lit("(")];
            let mut expected = projection_baseline_descriptor("Sequence", "!");
            expected.is_mixfix = true;
            if declared_ident {
                context.push(simple("method", "Ident"));
                syntax.extend([param("method"), lit(":")]);
                expected.mixfix_parts.push(MixfixPart {
                    operand_category: "Ident".into(), param_name: "method".into(),
                    preceding_terminals: vec!["(".into()], following_terminals: vec![":".into()],
                    repetition: None, capture_kind: Some("Ident".into()),
                });
            }
            for (index, (kind, bind, after)) in captures.iter().enumerate() {
                syntax.push(capture(kind, bind.as_deref()));
                syntax.extend(after.iter().map(|text| lit(text)));
                expected.mixfix_parts.push(MixfixPart {
                    operand_category: kind.clone(),
                    param_name: bind.clone().unwrap_or_else(|| format!("__tok_{kind}")),
                    preceding_terminals: if index == 0 && !declared_ident { vec!["(".into()] } else { vec![] },
                    following_terminals: after.clone(), repetition: None, capture_kind: Some(kind.clone()),
                });
            }
            if repeated {
                context.push(TermParam::Simple {
                    name: Ident::new("args", Span::call_site()),
                    ty: TypeExpr::Collection {
                        coll_type: mettail_ast::types::CollectionType::Vec,
                        element: Box::new(TypeExpr::Base(Ident::new("Int", Span::call_site()))),
                    },
                });
                syntax.push(SyntaxExpr::Op(PatternOp::Sep {
                    collection: Ident::new("args", Span::call_site()), separator: ";".into(), source: None,
                }));
            } else {
                context.push(simple("args", "Int"));
                syntax.push(param("args"));
            }
            syntax.extend([lit(")"), lit("end")]);
            expected.mixfix_parts.push(MixfixPart {
                operand_category: "Int".into(), param_name: "args".into(),
                preceding_terminals: vec![],
                following_terminals: if repeated { vec![] } else { vec![")".into(), "end".into()] },
                repetition: repeated.then(|| MixfixRep { separator: ";".into(), min: 0, close: vec![")".into(), "end".into()] }),
                capture_kind: None,
            });
            rule.term_context = Some(context);
            rule.syntax_pattern = Some(syntax);
            assert_projection_baseline(&rule, expected);
            rule.term_context.as_mut().unwrap().swap(0, 1);
            prop_assert!(classify_rule(&rule).is_none());
        }
    }

    #[test]
    fn inline_capture_names_and_legacy_positions() {
        for kind in ["Ident", "Word", "δ"] {
            for bind in [None, Some("value"), Some("λ")] {
                for position in 0..=3 {
                    let mut rule = infix_rule("Position", "Int", "Int", "+");
                    rule.syntax_pattern
                        .as_mut()
                        .unwrap()
                        .insert(position, capture(kind, bind));
                    owned_infix_reuse::assert_owned_projection(&rule);
                    assert_eq!(classify_rule(&rule).is_some(), position >= 2);
                }
            }
        }
    }
}
