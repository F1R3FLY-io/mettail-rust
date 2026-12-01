use super::*;
use crate::{FieldSource, ReductionPlan};
use moniker::{Scope, Var};
use proptest::prelude::*;

#[derive(Debug, PartialEq, Eq)]
enum Observation {
    Term(CategoryId, RuntimeSourceHead, SourceSpan, usize),
    Sequence(usize),
    Collection(CollectionKind, usize),
    Scope(Vec<FreeVar<String>>, bool),
    Optional(bool),
    Variable(CategoryId, Var<String>),
    Scalar(DynamicValue),
    Text(String),
    Unit,
    End,
}

fn observe(view: RuntimeSourceView<'_>) -> Result<Vec<Observation>, RuntimeSourceViewError> {
    view.map(|event| {
        Ok(match event? {
            RuntimeSourceViewEvent::End => Observation::End,
            RuntimeSourceViewEvent::Value(value) => match value {
                RuntimeSourceViewValue::Term { category, head, span, fields, .. } => {
                    Observation::Term(category, head, span, fields)
                },
                RuntimeSourceViewValue::Sequence(length) => Observation::Sequence(length),
                RuntimeSourceViewValue::Collection { kind, length } => {
                    Observation::Collection(kind, length)
                },
                RuntimeSourceViewValue::Scope { variables, multiple } => {
                    Observation::Scope(variables.to_vec(), multiple)
                },
                RuntimeSourceViewValue::Optional(present) => Observation::Optional(present),
                RuntimeSourceViewValue::FreeVariable { category, variable } => {
                    Observation::Variable(category, Var::Free(variable.clone()))
                },
                RuntimeSourceViewValue::BoundVariable { category, variable } => {
                    Observation::Variable(category, Var::Bound(variable))
                },
                RuntimeSourceViewValue::Scalar(value) => Observation::Scalar(value.clone()),
                RuntimeSourceViewValue::Text(value) => Observation::Text(value.to_owned()),
                RuntimeSourceViewValue::Unit => Observation::Unit,
            },
        })
    })
    .collect()
}

fn origin() -> RuntimeSourceOrigin {
    RuntimeSourceOrigin {
        grammar_fingerprint: [7; 32],
        category: CategoryId(2),
        engine_category: 4,
        engine_rule: Some(6),
        production: Some(ProductionId(8)),
        authored: Some(AuthoredRuleId(10)),
        span: SourceSpan { start: 3, end: 9 },
    }
}

fn leaf(syntax: DynamicValue, value: DynamicValue) -> RuntimeSource {
    RuntimeSource::new(RuntimeSourceNode {
        origin: origin(),
        kind: RuntimeSourceKind::Leaf { syntax, value },
    })
}

fn action(
    arguments: Vec<RuntimeSourceArgument>,
    fields: Vec<RuntimeSourceField>,
    native_value: Option<DynamicValue>,
) -> RuntimeSource {
    RuntimeSource::new(RuntimeSourceNode {
        origin: origin(),
        kind: RuntimeSourceKind::Action {
            head: RuntimeSourceHead::Constructor(ConstructorId(11)),
            arguments,
            fields,
            reduction: None,
            native_value,
        },
    })
}

fn scope(variables: Vec<FreeVar<String>>, body: RuntimeSource) -> RuntimeSource {
    action(
        vec![
            RuntimeSourceArgument {
                path: vec![0],
                payload: RuntimeSourcePayload::Binder {
                    names: variables
                        .iter()
                        .map(|v| v.pretty_name.clone().unwrap())
                        .collect(),
                    variables,
                    depth: 0,
                    raw: None,
                },
            },
            RuntimeSourceArgument {
                path: vec![1],
                payload: RuntimeSourcePayload::Term(body),
            },
        ],
        vec![RuntimeSourceField::Scope {
            binder: vec![0],
            body: vec![1],
            multiple: true,
            optional: false,
        }],
        None,
    )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_source_view_closes_original_rosters(
        inner in prop::collection::vec(0usize..4, 0..7),
        outer in prop::collection::vec(0usize..4, 0..7),
        selected in 0usize..5,
    ) {
        let variables = (0..5).map(|_| FreeVar::fresh_named("same".to_owned())).collect::<Vec<_>>();
        let inner = inner.into_iter().map(|i| variables[i].clone()).collect::<Vec<_>>();
        let outer = outer.into_iter().map(|i| variables[i].clone()).collect::<Vec<_>>();
        let variable = variables[selected].clone();
        let raw = DynamicValue::NativeVariable { category: CategoryId(2), variable: variable.clone() };
        let body = leaf(raw.clone(), raw.clone());
        let source = scope(outer.clone(), scope(inner.clone(), body.clone()));
        let expected = Scope::new(
            outer.iter().cloned().map(Binder).collect::<Vec<_>>(),
            Scope::new(inner.iter().cloned().map(Binder).collect::<Vec<_>>(), Var::Free(variable.clone())),
        );
        let observations = observe(source.view(RuntimeSourceProjection::Syntax)).unwrap();
        let actual = observations.iter().filter_map(|event| match event {
            Observation::Variable(_, variable) => Some(variable.clone()),
            _ => None,
        }).collect::<Vec<_>>();
        prop_assert_eq!(actual, vec![expected.unsafe_body.unsafe_body]);
        let patterns = observations.iter().filter_map(|event| match event {
            Observation::Scope(variables, multiple) => Some((variables.clone(), *multiple)),
            _ => None,
        }).collect::<Vec<_>>();
        prop_assert_eq!(patterns, vec![(outer, true), (inner, true)]);
        prop_assert_eq!(
            observe(body.view(RuntimeSourceProjection::Syntax)).unwrap(),
            observe(RuntimeSourceView::dynamic(&raw)).unwrap(),
        );
        let alternate = scope(vec![variable.clone()], body);
        let alternate_observations = observe(alternate.view(RuntimeSourceProjection::Syntax)).unwrap();
        let alternate_bound = alternate_observations.iter().find_map(|event| match event {
            Observation::Variable(_, Var::Bound(bound)) => Some((bound.scope.0, bound.binder.0)),
            _ => None,
        });
        prop_assert_eq!(alternate_bound, Some((0, 0)));
    }

    #[test]
    fn generated_source_view_preserves_reduction_schedule(
        values in prop::collection::vec(-100i16..100, 3),
        selected in prop::collection::vec(0u8..6, 0..12),
        text in "[a-z]{0,8}",
        native in any::<bool>(),
    ) {
        let syntax = values.iter().map(|value| DynamicValue::Integer(i128::from(*value))).collect::<Vec<_>>();
        let value = values.iter().map(|value| DynamicValue::Integer(i128::from(*value) + 101)).collect::<Vec<_>>();
        let mut fields = vec![FieldSource::Input(1), FieldSource::Input(0), FieldSource::Input(1)];
        fields.extend(selected.into_iter().map(|kind| match kind {
            0..=2 => FieldSource::Input(u16::from(kind)),
            3 => FieldSource::Text(0),
            4 => FieldSource::EmptySequence,
            _ => FieldSource::Unit,
        }));
        let plan = ReductionPlan {
            output_category: origin().category,
            constructor: ConstructorId(11),
            input_arity: 3,
            fields,
            evaluation: None,
            evaluation_mode: None,
            tier: None,
        };
        let selected_fields = plan.fields.iter().map(|field| match field {
            FieldSource::Input(index) => RuntimeSourceField::Value { path: vec![usize::from(*index)] },
            FieldSource::Text(index) => RuntimeSourceField::Text { capture: *index, value: text.clone() },
            FieldSource::EmptySequence => RuntimeSourceField::EmptySequence,
            FieldSource::Unit => RuntimeSourceField::Unit,
        }).collect();
        let arguments = syntax.iter().zip(&value).enumerate().map(|(index, (syntax, value))| {
            RuntimeSourceArgument { path: vec![index], payload: RuntimeSourcePayload::Term(leaf(syntax.clone(), value.clone())) }
        }).collect();
        let native_value = DynamicValue::Text(format!("native-{text}"));
        let source = action(arguments, selected_fields, native.then(|| native_value.clone()));
        let syntax_result = DynamicValue::Term(Box::new(plan.apply(&syntax, &[text.clone()], origin().span).unwrap()));
        let value_result = if native {
            native_value
        } else {
            DynamicValue::Term(Box::new(plan.apply(&value, &[text], origin().span).unwrap()))
        };
        prop_assert_eq!(observe(source.view(RuntimeSourceProjection::Syntax)).unwrap(), observe(RuntimeSourceView::dynamic(&syntax_result)).unwrap());
        prop_assert_eq!(observe(source.view(RuntimeSourceProjection::Value)).unwrap(), observe(RuntimeSourceView::dynamic(&value_result)).unwrap());
        let RuntimeSourceKind::Action { arguments, .. } = &source.node().kind else { unreachable!() };
        prop_assert_eq!(arguments.len(), 3);
    }

    #[test]
    fn generated_source_view_keeps_projection_and_collection_order(
        values in prop::collection::vec(0i16..5, 0..12),
        kind in 0u8..5,
    ) {
        let kind = match kind {
            0 => CollectionKind::List,
            1 => CollectionKind::Bag,
            2 => CollectionKind::Set,
            3 => CollectionKind::Map,
            _ => CollectionKind::PathMap,
        };
        let entry = |value: i16, index: usize| {
            let key = DynamicValue::Integer(i128::from(value));
            if matches!(kind, CollectionKind::Map | CollectionKind::PathMap) {
                DynamicValue::Sequence(vec![key, DynamicValue::Integer(index as i128)])
            } else {
                key
            }
        };
        let syntax = values.iter().enumerate().map(|(index, value)| entry(*value, index)).collect::<Vec<_>>();
        let value = values.iter().enumerate().map(|(index, value)| entry(4 - *value, index)).collect::<Vec<_>>();
        let syntax_plain = DynamicValue::collection(kind, syntax.clone());
        let value_plain = DynamicValue::collection(kind, value.clone());
        let syntax_ordered = DynamicValue::collection_with_order(kind, syntax.clone());
        let value_ordered = DynamicValue::collection_with_order(kind, value.clone());
        prop_assert_eq!(format!("{:?}", syntax_plain.as_ref().err()), format!("{:?}", syntax_ordered.as_ref().err()));
        prop_assert_eq!(format!("{:?}", value_plain.as_ref().err()), format!("{:?}", value_ordered.as_ref().err()));
        if let (Ok((syntax_result, syntax_order)), Ok((value_result, value_order))) = (syntax_ordered, value_ordered) {
            prop_assert_eq!(&syntax_result, &syntax_plain.unwrap());
            prop_assert_eq!(&value_result, &value_plain.unwrap());
            let DynamicValue::Collection { entries, .. } = &syntax_result else { unreachable!() };
            prop_assert_eq!(entries, &syntax_order.iter().map(|&i| syntax[i].clone()).collect::<Vec<_>>());
            let DynamicValue::Collection { entries, .. } = &value_result else { unreachable!() };
            prop_assert_eq!(entries, &value_order.iter().map(|&i| value[i].clone()).collect::<Vec<_>>());
            let source = RuntimeSource::new(RuntimeSourceNode {
                origin: origin(),
                kind: RuntimeSourceKind::Collection {
                    kind,
                    items: syntax.iter().zip(&value).map(|(syntax, value)| leaf(syntax.clone(), value.clone())).collect(),
                    syntax_order,
                    value_order,
                },
            });
            prop_assert_eq!(observe(source.view(RuntimeSourceProjection::Syntax)).unwrap(), observe(RuntimeSourceView::dynamic(&syntax_result)).unwrap());
            prop_assert_eq!(observe(source.view(RuntimeSourceProjection::Value)).unwrap(), observe(RuntimeSourceView::dynamic(&value_result)).unwrap());
            let RuntimeSourceKind::Collection { items, .. } = &source.node().kind else { unreachable!() };
            prop_assert_eq!(items.len(), values.len());
            for (index, item) in items.iter().enumerate() {
                prop_assert_eq!(observe(item.view(RuntimeSourceProjection::Syntax)).unwrap(), observe(RuntimeSourceView::dynamic(&syntax[index])).unwrap());
            }
        } else {
            prop_assert!(matches!(kind, CollectionKind::Map | CollectionKind::PathMap));
        }
    }

    #[test]
    fn generated_source_view_refuses_missing_or_mismatched_fields(
        case in 0u8..6,
        native in any::<bool>(),
        value in -100i16..100,
    ) {
        let child = leaf(DynamicValue::Integer(i128::from(value)), DynamicValue::Unit);
        let mut arguments = vec![RuntimeSourceArgument { path: vec![0], payload: RuntimeSourcePayload::Term(child.clone()) }];
        let mut fields = vec![RuntimeSourceField::Value { path: vec![0] }];
        match case {
            0 => fields.push(RuntimeSourceField::Value { path: vec![9] }),
            1 => fields.push(RuntimeSourceField::Scope { binder: vec![0], body: vec![0], multiple: false, optional: false }),
            2 | 3 => {
                let variables = vec![FreeVar::fresh_named("x".to_owned()); if case == 2 { 2 } else { 1 }];
                arguments.push(RuntimeSourceArgument {
                    path: vec![1],
                    payload: RuntimeSourcePayload::Binder { names: if case == 2 { vec!["x".into(); 2] } else { vec![] }, variables, depth: 0, raw: None },
                });
                fields.push(RuntimeSourceField::Scope { binder: vec![1], body: vec![0], multiple: false, optional: false });
            },
            4 => {
                arguments.push(RuntimeSourceArgument { path: vec![1], payload: RuntimeSourcePayload::Optional { present: false } });
                fields.push(RuntimeSourceField::Scope { binder: vec![1, 0], body: vec![0], multiple: true, optional: true });
            },
            _ => {
                arguments.push(RuntimeSourceArgument { path: vec![1], payload: RuntimeSourcePayload::Binder { names: vec![], variables: vec![], depth: 0, raw: None } });
                fields.push(RuntimeSourceField::Value { path: vec![1] });
            },
        }
        let source = action(arguments, fields, native.then_some(DynamicValue::Unit));
        for projection in [RuntimeSourceProjection::Syntax, RuntimeSourceProjection::Value] {
            let mut view = source.view(projection);
            let result = view.by_ref().collect::<Result<Vec<_>, _>>();
            prop_assert!(result.is_err());
            prop_assert!(view.next().is_none());
        }
        let absent = action(
            vec![RuntimeSourceArgument { path: vec![0], payload: RuntimeSourcePayload::Optional { present: false } }],
            vec![RuntimeSourceField::Scope { binder: vec![0, 0], body: vec![0, 1], multiple: true, optional: true }],
            None,
        );
        let observed = observe(absent.view(RuntimeSourceProjection::Syntax)).unwrap();
        prop_assert_eq!(observed.iter().filter(|event| matches!(event, Observation::Optional(false))).count(), 1);
        prop_assert!(!observed.iter().any(|event| matches!(event, Observation::Scope(..) | Observation::Variable(..))));
        let exact = action(
            vec![
                RuntimeSourceArgument { path: vec![0], payload: RuntimeSourcePayload::Optional { present: false } },
                RuntimeSourceArgument { path: vec![0, 0], payload: RuntimeSourcePayload::Term(child.clone()) },
            ],
            vec![RuntimeSourceField::Value { path: vec![0, 0] }],
            None,
        );
        prop_assert!(matches!(exact.argument(&[0, 0]), Some(Some(RuntimeSourcePayload::Term(_)))));
        prop_assert!(observe(exact.view(RuntimeSourceProjection::Syntax)).unwrap().contains(&Observation::Optional(true)));
        let invalid_collection = RuntimeSource::new(RuntimeSourceNode {
            origin: origin(),
            kind: RuntimeSourceKind::Collection {
                kind: CollectionKind::List,
                items: vec![child],
                syntax_order: vec![0, 1],
                value_order: vec![1],
            },
        });
        prop_assert_eq!(observe(invalid_collection.view(RuntimeSourceProjection::Syntax)), Err(RuntimeSourceViewError::MissingCollectionItem));
        prop_assert_eq!(observe(invalid_collection.view(RuntimeSourceProjection::Value)), Err(RuntimeSourceViewError::MissingCollectionItem));
    }
}
