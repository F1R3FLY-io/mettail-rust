mod synthetic_token_capture {
    use super::*;
    use mettail_grammar_core::{AuthoredNode, AuthoredRuleStore};
    use mettail_prattail::wpda_rule_analysis::{
        authored::AuthoredRuleReader,
        authored_normalization::{
            AuthoredNormalizationError, AuthoredNormalizationEvent, AuthoredNormalizationSession,
        },
        binder::{
            optional::{BinderSyntaxObservation, BinderSyntaxReader},
            rule::BinderRuleReader,
        },
        synthetic::SyntheticRule,
        InfixSyntaxShape,
    };
    use proptest::prelude::*;

    fn recipe<K>(captures: &[(String, Option<String>)]) -> SyntheticRule<K> {
        let mut syntax = vec![InfixSyntaxShape::Literal("head".into())];
        syntax.extend(
            captures
                .iter()
                .map(|(name, bind)| InfixSyntaxShape::TokenKind {
                    name: name.clone(),
                    bind: bind.clone(),
                }),
        );
        syntax.push(InfixSyntaxShape::Literal("tail".into()));
        SyntheticRule {
            role: None,
            label: "Capture".into(),
            category: "Expr".into(),
            items: vec![],
            term_context: Some(vec![]),
            syntax_pattern: Some(syntax),
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(32))]

        #[test]
        fn synthetic_capture_transport_preserves_names_order_and_admission(
            captures in prop::collection::vec((
                prop_oneof![Just("Ident".to_owned()), Just("Expr".to_owned()), "Kind[A-Za-z]{0,6}"],
                prop::option::of(prop_oneof![Just("Expr".to_owned()), "field[A-Za-z]{0,6}"]),
            ), 1..5),
        ) {
            let static_rule = materialize_synthetic_rule(recipe(&captures));
            let static_syntax = static_rule.syntax_pattern.as_ref().unwrap();
            let mut events = 0usize;
            let mut names = Vec::new();
            let (session, id) = AuthoredNormalizationSession::new(AuthoredRuleStore::new())
                .materialize_synthetic(recipe(&captures), |event| {
                    events += 1;
                    if let AuthoredNormalizationEvent::NameLookup(name) = event {
                        names.push(name.to_owned());
                    }
                    Ok::<_, usize>(())
                }).unwrap();
            let store = session.store();
            store.validate().unwrap();
            let reader = AuthoredRuleReader::new(store).unwrap();
            let syntax = reader.syntax_pattern(id).unwrap();
            prop_assert_eq!(reader.sequence_len(syntax), captures.len() + 2);
            let mut expected_names = vec!["Expr".to_owned(), "Capture".to_owned()];
            for (index, (kind, bind)) in captures.iter().enumerate() {
                expected_names.push(kind.clone());
                expected_names.extend(bind.iter().cloned());
                let SyntaxExpr::TokenKind { name: actual_kind, bind: actual_bind } = &static_syntax[index + 1] else {
                    panic!("static capture is missing");
                };
                prop_assert_eq!(actual_kind.to_string(), kind.clone());
                prop_assert_eq!(actual_bind.as_ref().map(ToString::to_string), bind.clone());
                let Some(BinderSyntaxObservation::TokenKind { name: actual_kind, bind: actual_bind }) = reader.at(syntax, index + 1) else {
                    panic!("owned capture is missing");
                };
                prop_assert_eq!(actual_kind.to_string(), kind.clone());
                prop_assert_eq!(actual_bind.map(|name| name.to_string()), bind.clone());
            }
            prop_assert_eq!(names, expected_names);
            prop_assert!((0..store.len()).all(|index| !matches!(store.get(index as u32), Some(AuthoredNode::Operation(_)))), "capture needs no operation node");
            for stop in 0..events {
                let mut seen = 0usize;
                let result = AuthoredNormalizationSession::new(AuthoredRuleStore::new())
                    .materialize_synthetic(recipe(&captures), |_| {
                        let at = seen;
                        seen += 1;
                        if at == stop { Err(stop) } else { Ok(()) }
                    });
                prop_assert!(matches!(result, Err(AuthoredNormalizationError::Admission(at)) if at == stop), "failure returns no completed session");
                prop_assert_eq!(seen, stop + 1);
            }
        }
    }
}
