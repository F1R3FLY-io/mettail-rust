use std::sync::Arc;

use mettail_grammar_core as core;
use proptest::prelude::*;

use super::tests::{synthesized_provider_grammar, with_authored_action_source};
use super::{OwnedActionProvider, OwnedTerm};
use crate::automata::TokenKind;
use crate::wpda_owned::engine::OwnedEngineActions;
use crate::wpda_runtime::{
    ActionArg, ActionContext, BinderHandle, SemanticBuilder, WpdaTokenSource,
};

fn grammar(optional: bool, fields: Vec<core::FieldSource>, native: bool) -> core::GrammarCoreV1 {
    use core::{AuthoredNode as N, AuthoredSyntax as S};
    let mut grammar = synthesized_provider_grammar();
    let old = grammar.authored.take().unwrap();
    let mut declarations = old.declarations().unwrap().clone();
    let mut store = core::AuthoredRuleStore::from_nodes(
        (0..old.len())
            .map(|i| old.get(i as u32).unwrap().clone())
            .collect(),
    )
    .unwrap();
    let word = core::AuthoredNameId(
        store
            .try_push(N::Name(core::AuthoredName {
                spelling: "Word".into(),
                equality_class: store.len() as u32,
            }))
            .unwrap(),
    );
    let mut rule = match store
        .get(grammar.productions[0].authored.unwrap().0)
        .unwrap()
    {
        N::Rule(rule) => rule.clone(),
        _ => panic!(),
    };
    let mut syntax = match store.get(rule.syntax_pattern.unwrap().0).unwrap() {
        N::Syntax(syntax) => syntax.clone(),
        _ => panic!(),
    };
    syntax.push(S::TokenKind { name: word, bind: None });
    let capture_token = core::TokenId(grammar.tokens.len() as u32);
    grammar.tokens.push(core::TokenDefinition {
        id: capture_token,
        name: "Word".into(),
        pattern: core::TokenPattern::Literal("word".into()),
        category: None,
        evaluation: None,
        priority: 3,
        mode: core::ModeId(0),
        channel: "main".into(),
        transition: core::ModeTransition::default(),
        decoder: core::TokenDecoder::Text,
        reservation: core::Reservation::None,
    });
    grammar.modes[0].token_ids.push(capture_token);
    grammar
        .wpda_token_observations
        .as_mut()
        .unwrap()
        .push(Some(core::WpdaTokenObservation::Custom("Word".into())));
    grammar.productions[0]
        .syntax
        .push(core::SyntaxItem::CaptureToken {
            token: capture_token,
            slot: "__tok_Word".into(),
        });
    if optional {
        let leading = syntax.remove(0);
        let inner = core::AuthoredSyntaxId(store.try_push(N::Syntax(syntax)).unwrap());
        let operation = core::AuthoredOperationId(
            store
                .try_push(N::Operation(core::AuthoredOperation::Opt { inner }))
                .unwrap(),
        );
        syntax = vec![leading, S::Op(operation)];
        let parameter = core::AuthoredParamId(
            store
                .try_push(N::Param(core::AuthoredParam::Optional {
                    params: rule.term_context.unwrap(),
                }))
                .unwrap(),
        );
        rule.term_context =
            Some(core::AuthoredParamsId(store.try_push(N::Params(vec![parameter])).unwrap()));
        let leading = grammar.productions[0].syntax.remove(0);
        let inner = std::mem::take(&mut grammar.productions[0].syntax);
        grammar.productions[0].syntax = vec![leading, core::SyntaxItem::Optional(inner)];
    }
    rule.syntax_pattern = Some(core::AuthoredSyntaxId(store.try_push(N::Syntax(syntax)).unwrap()));
    grammar.productions[0].authored =
        Some(core::AuthoredRuleId(store.try_push(N::Rule(rule)).unwrap()));
    let source_token = declarations.tokens.len() as u32;
    declarations.tokens.push(core::AuthoredTokenDeclaration {
        name: word,
        category: None,
        from_literals: false,
        has_evaluation: false,
        push: None,
    });
    declarations.global_tokens.push(source_token);
    grammar.authored = Some(store.with_declarations(declarations).unwrap());
    grammar
        .authored_bindings
        .as_mut()
        .unwrap()
        .tokens
        .push(core::AuthoredTokenBinding {
            direct: capture_token,
            typed_literal: None,
        });
    grammar.reductions[0].input_arity = 3;
    grammar.reductions[0].fields = fields;
    if native {
        grammar.reductions[0].evaluation =
            Some(core::NativeEvaluation::Handler("owned/native".into()));
        grammar
            .capabilities
            .insert(core::Capability::NativeEvaluator("owned/native".into()));
    }
    grammar.validate().unwrap();
    grammar
}

fn wrapped(value: core::DynamicValue, optional: bool, present: bool) -> core::DynamicValue {
    if optional {
        core::DynamicValue::Sequence(if present { vec![value] } else { vec![] })
    } else {
        value
    }
}

fn check(seed: u32, optional: bool, present: bool, fields: Vec<core::FieldSource>, native: bool) {
    let grammar = grammar(optional, fields, native);
    with_authored_action_source(&grammar, &[0, 1], "word", |source, descriptors| {
        let provider = OwnedActionProvider::new(source, descriptors, |_| Ok(())).unwrap();
        let (category, rule) = descriptors.label_index[&("Expr".into(), "Bind".into())];
        let name = format!("projection{seed}");
        let variable = core::native_variable::get_or_create_var(&name);
        let raw = core::DynamicValue::NativeVariable {
            category: core::CategoryId(0),
            variable: variable.clone(),
        };
        let span = core::SourceSpan { start: 0, end: 4 };
        let body = OwnedTerm {
            source: None,
            category,
            production: None,
            syntax: raw.clone(),
            value: core::DynamicValue::Integer(i128::from(seed)),
            span,
        };
        let capture = format!("capture{seed}");
        let args = vec![
            ActionArg::BinderScope(BinderHandle::single(name, seed as u16)),
            ActionArg::Term {
                value: Arc::new(body.clone()),
                type_name: std::any::type_name::<OwnedTerm>(),
            },
            ActionArg::Token {
                kind: TokenKind::Fixed("word".into()),
                text: capture.clone(),
                pos: 0,
                occurrence: Some(0),
            },
        ];
        let args = if optional {
            vec![ActionArg::Optional(present.then_some(args))]
        } else {
            args
        };
        let captures = if present {
            vec![capture.clone()]
        } else {
            vec![]
        };
        let raw_inputs = |value: bool| {
            vec![
                wrapped(raw.clone(), optional, present),
                wrapped(
                    if value {
                        body.value.clone()
                    } else {
                        body.syntax.clone()
                    },
                    optional,
                    present,
                ),
                wrapped(core::DynamicValue::Text(capture.clone()), optional, present),
            ]
        };
        let plan = &grammar.reductions[0];
        let expected_syntax = plan
            .apply(&raw_inputs(false), &captures, span)
            .map(|term| core::DynamicValue::Term(Box::new(term)));
        let expected_value = plan
            .apply(&raw_inputs(true), &captures, span)
            .map(|term| core::DynamicValue::Term(Box::new(term)));
        let mut builder = SemanticBuilder::new();
        let result = provider.execute_action_with_context(
            category,
            rule,
            &mut builder,
            args,
            ActionContext {
                source_positions: Some((0, source.next_pos(0, 0).unwrap() as u32)),
                result_category: Some(category),
            },
        );
        if expected_value.is_err() {
            assert!(result.is_err());
            assert_eq!(builder.len(), 0);
            return;
        }
        result.unwrap();
        let term = builder.take_result::<OwnedTerm>().unwrap();
        assert_eq!(term.syntax, expected_syntax.unwrap());
        assert_eq!(
            term.value,
            if native {
                core::DynamicValue::Integer(987)
            } else {
                expected_value.unwrap()
            }
        );
        let retained = term.source.as_ref().unwrap();
        let core::DynamicValue::Source { source: syntax_source, projection } = &term.syntax else {
            panic!()
        };
        assert_eq!(*projection, core::RuntimeSourceProjection::ReductionSyntax);
        assert!(std::ptr::eq(retained.node(), syntax_source.node()));
        if !native {
            let core::DynamicValue::Source { source: value_source, projection } = &term.value
            else {
                panic!()
            };
            assert_eq!(*projection, core::RuntimeSourceProjection::ReductionValue);
            assert!(std::ptr::eq(retained.node(), value_source.node()));
        }
        let core::RuntimeSourceKind::Action {
            fields,
            reduction: Some(reduction),
            native_value,
            ..
        } = &retained.node().kind
        else {
            panic!()
        };
        assert_eq!(reduction.fields, plan.fields);
        assert_eq!(
            reduction.input_paths,
            (0..3)
                .map(|index| if optional {
                    vec![0, index]
                } else {
                    vec![index]
                })
                .collect::<Vec<_>>()
        );
        assert_eq!(
            reduction.capture_paths,
            if present {
                vec![if optional { vec![0, 2] } else { vec![2] }]
            } else {
                vec![]
            }
        );
        assert_eq!(native_value.as_ref(), native.then_some(&core::DynamicValue::Integer(987)));
        let expected_fields = if optional {
            vec![
                core::RuntimeSourceField::Scope {
                    binder: vec![0, 0],
                    body: vec![0, 1],
                    multiple: false,
                    optional: true,
                },
                core::RuntimeSourceField::Value { path: vec![0, 2] },
            ]
        } else {
            vec![
                core::RuntimeSourceField::Value { path: vec![2] },
                core::RuntimeSourceField::Scope {
                    binder: vec![0],
                    body: vec![1],
                    multiple: false,
                    optional: false,
                },
            ]
        };
        assert_eq!(fields, &expected_fields);
        let selected: Vec<_> = retained
            .view(core::RuntimeSourceProjection::Syntax)
            .map(|event| match event.unwrap() {
                core::RuntimeSourceViewEvent::End => "end",
                core::RuntimeSourceViewEvent::Value(value) => match value {
                    core::RuntimeSourceViewValue::Term {
                        origin,
                        category,
                        head,
                        span: actual_span,
                        fields,
                    } => {
                        assert!(std::ptr::eq(origin.unwrap(), &retained.node().origin));
                        assert_eq!(category, plan.output_category);
                        assert_eq!(head, core::RuntimeSourceHead::Constructor(plan.constructor));
                        assert_eq!(actual_span, span);
                        assert_eq!(fields, 2);
                        "term"
                    },
                    core::RuntimeSourceViewValue::Scope { variables, multiple } => {
                        assert!(!multiple);
                        assert_eq!(variables, &[variable.clone()]);
                        "scope"
                    },
                    core::RuntimeSourceViewValue::BoundVariable { category, variable } => {
                        assert_eq!(category, core::CategoryId(0));
                        assert_eq!(variable.scope.0, 0);
                        assert_eq!(variable.binder.0, 0);
                        "bound"
                    },
                    core::RuntimeSourceViewValue::Optional(actual_present) => {
                        assert_eq!(actual_present, present);
                        if actual_present {
                            "optional-present"
                        } else {
                            "optional-absent"
                        }
                    },
                    core::RuntimeSourceViewValue::Text(text) => {
                        assert_eq!(text, capture);
                        "text"
                    },
                    other => panic!("unexpected selected observation: {other:?}"),
                },
            })
            .collect();
        let expected_selected = if optional {
            if present {
                vec![
                    "term",
                    "optional-present",
                    "scope",
                    "bound",
                    "end",
                    "end",
                    "end",
                    "optional-present",
                    "text",
                    "end",
                    "end",
                    "end",
                ]
            } else {
                vec!["term", "optional-absent", "end", "optional-absent", "end", "end"]
            }
        } else {
            vec!["term", "text", "end", "scope", "bound", "end", "end", "end"]
        };
        assert_eq!(selected, expected_selected);
    });
}

fn flat_check(seed: u32, fields: Vec<core::FieldSource>, legacy: bool) {
    use core::{AuthoredNode as N, AuthoredParam as P, AuthoredType as T};
    let mut grammar = synthesized_provider_grammar();
    let old = grammar.authored.take().unwrap();
    let declarations = old.declarations().unwrap().clone();
    let mut store = core::AuthoredRuleStore::from_nodes(
        (0..old.len())
            .map(|i| old.get(i as u32).unwrap().clone())
            .collect(),
    )
    .unwrap();
    let mut rule = match store
        .get(grammar.productions[0].authored.unwrap().0)
        .unwrap()
    {
        N::Rule(rule) => rule.clone(),
        _ => panic!(),
    };
    let parameter = match store.get(rule.term_context.unwrap().0).unwrap() {
        N::Params(parameters) => parameters[0],
        _ => panic!(),
    };
    let (binder, body, domain) = match store.get(parameter.0).unwrap() {
        N::Param(P::Abstraction { binder, body, ty }) => {
            let domain = match store.get(ty.0).unwrap() {
                N::Type(T::Arrow { domain, .. }) => *domain,
                _ => panic!(),
            };
            (*binder, *body, domain)
        },
        _ => panic!(),
    };
    if legacy {
        rule.term_context = None;
        rule.syntax_pattern = None;
        rule.items = vec![
            core::AuthoredLegacyItem::Terminal("bind".into()),
            core::AuthoredLegacyItem::NonTerminal {
                ident: rule.category,
                kind: core::AuthoredNonTerminalKind::Category,
            },
            core::AuthoredLegacyItem::Terminal(":".into()),
            core::AuthoredLegacyItem::NonTerminal {
                ident: rule.category,
                kind: core::AuthoredNonTerminalKind::Category,
            },
        ];
    } else {
        let first = core::AuthoredParamId(
            store
                .try_push(N::Param(P::Simple { name: binder, ty: domain }))
                .unwrap(),
        );
        let second = core::AuthoredParamId(
            store
                .try_push(N::Param(P::Simple { name: body, ty: domain }))
                .unwrap(),
        );
        rule.term_context =
            Some(core::AuthoredParamsId(store.try_push(N::Params(vec![first, second])).unwrap()));
    }
    grammar.productions[0].authored =
        Some(core::AuthoredRuleId(store.try_push(N::Rule(rule)).unwrap()));
    grammar.productions[0].syntax[1] = core::SyntaxItem::Category {
        category: core::CategoryId(0),
        slot: "x".into(),
    };
    grammar.authored = Some(store.with_declarations(declarations).unwrap());
    grammar.reductions[0].fields = fields;
    grammar.validate().unwrap();
    with_authored_action_source(&grammar, &[0, 1], "A", |source, descriptors| {
        let mut preparation = Vec::new();
        let provider = OwnedActionProvider::new_with_preparation(source, descriptors, |event| {
            preparation.push(match event {
                super::OwnedActionPreparationEvent::Domain(_) => None,
                super::OwnedActionPreparationEvent::Selection { slots, bytes } => {
                    Some((slots, bytes))
                },
            });
            Ok(())
        })
        .unwrap();
        assert_eq!(preparation.iter().filter(|event| event.is_none()).count(), 1);
        assert_eq!(preparation.first(), Some(&None));
        assert!(preparation.iter().flatten().any(|(slots, _)| *slots > 0));
        let cut = 1 + seed as usize % (preparation.len() - 1);
        let mut attempts = Vec::new();
        let refused = OwnedActionProvider::new_with_preparation(source, descriptors, |event| {
            attempts.push(match event {
                super::OwnedActionPreparationEvent::Domain(_) => None,
                super::OwnedActionPreparationEvent::Selection { slots, bytes } => {
                    Some((slots, bytes))
                },
            });
            if attempts.len() == cut + 1 {
                Err(super::OwnedActionBuildError::Source("selection cut".into()))
            } else {
                Ok(())
            }
        });
        assert!(refused.is_err());
        assert_eq!(attempts, preparation[..=cut]);
        let mut calls = 0;
        let refused = OwnedActionProvider::new_with_preparation(source, descriptors, |_| {
            calls += 1;
            Err(super::OwnedActionBuildError::Source("domain cut".into()))
        });
        assert!(
            matches!(refused, Err(super::OwnedActionBuildError::Source(ref text)) if text == "domain cut")
        );
        assert_eq!(calls, 1);
        let (category, row) = descriptors.label_index[&("Expr".into(), "Bind".into())];
        let span = core::SourceSpan { start: 0, end: 1 };
        let inputs = [i128::from(seed), i128::from(seed) + 1].map(|value| OwnedTerm {
            source: None,
            category,
            production: None,
            span,
            syntax: core::DynamicValue::Integer(value),
            value: core::DynamicValue::Integer(value + 100),
        });
        let args = inputs
            .iter()
            .map(|value| ActionArg::Term {
                value: Arc::new(value.clone()),
                type_name: std::any::type_name::<OwnedTerm>(),
            })
            .collect();
        let mut builder = SemanticBuilder::new();
        provider
            .execute_action_with_context(
                category,
                row,
                &mut builder,
                args,
                ActionContext {
                    source_positions: Some((0, source.next_pos(0, 0).unwrap() as u32)),
                    result_category: Some(category),
                },
            )
            .unwrap();
        let term = builder.take_result::<OwnedTerm>().unwrap();
        let plan = &grammar.reductions[0];
        let syntax = plan
            .apply(
                &inputs
                    .iter()
                    .map(|input| input.syntax.clone())
                    .collect::<Vec<_>>(),
                &[],
                span,
            )
            .unwrap();
        let value = plan
            .apply(
                &inputs
                    .iter()
                    .map(|input| input.value.clone())
                    .collect::<Vec<_>>(),
                &[],
                span,
            )
            .unwrap();
        assert_eq!(term.syntax, core::DynamicValue::Term(Box::new(syntax)));
        assert_eq!(term.value, core::DynamicValue::Term(Box::new(value)));
        let source = term.source.as_ref().unwrap();
        assert_eq!(source.node().origin.authored, grammar.productions[0].authored);
        assert_eq!(source.node().origin.production, Some(grammar.productions[0].id));
        let core::RuntimeSourceKind::Action { fields, reduction: Some(reduction), .. } =
            &source.node().kind
        else {
            panic!()
        };
        assert_eq!(
            fields,
            &vec![
                core::RuntimeSourceField::Value { path: vec![0] },
                core::RuntimeSourceField::Value { path: vec![1] }
            ]
        );
        assert_eq!(reduction.fields, plan.fields);
        let events = source
            .view(core::RuntimeSourceProjection::Syntax)
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        assert_eq!(events.len(), 6);
        assert!(matches!(
            &events[0],
            core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::Term {
                fields: 2,
                ..
            })
        ));
        for (index, expected) in [(1, i128::from(seed)), (3, i128::from(seed) + 1)] {
            assert!(
                matches!(&events[index], core::RuntimeSourceViewEvent::Value(core::RuntimeSourceViewValue::Scalar(core::DynamicValue::Integer(actual))) if *actual == expected)
            );
        }
        assert!(matches!(&events[2], core::RuntimeSourceViewEvent::End));
        assert!(matches!(&events[4], core::RuntimeSourceViewEvent::End));
        assert!(matches!(&events[5], core::RuntimeSourceViewEvent::End));
    });
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_owned_reduction_source_projection(seed in 0u32..1024, optional in any::<bool>(), choices in proptest::collection::vec(0u16..3, 0..7)) {
        flat_check(seed, vec![core::FieldSource::Input(1), core::FieldSource::Input(0), core::FieldSource::Input(1), core::FieldSource::EmptySequence, core::FieldSource::Unit], false);
        flat_check(seed, vec![core::FieldSource::Input(1), core::FieldSource::Unit], true);
        let mut fields: Vec<_> = choices.into_iter().map(core::FieldSource::Input).collect();
        fields.extend([core::FieldSource::Input(1), core::FieldSource::Input(0), core::FieldSource::Input(1), core::FieldSource::Text(0), core::FieldSource::EmptySequence, core::FieldSource::Unit]);
        check(seed, optional, true, fields.clone(), false);
        check(seed, true, false, fields, false);
    }

    #[test]
    fn generated_owned_syntax_value_projection(seed in 0u32..1024, optional in any::<bool>(), present in any::<bool>(), native in any::<bool>()) {
        check(seed, optional, !optional || present, vec![core::FieldSource::Input(1), core::FieldSource::Input(1), core::FieldSource::Unit], native);
    }
}
