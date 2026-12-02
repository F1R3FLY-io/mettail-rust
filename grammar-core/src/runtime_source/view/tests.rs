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

fn accounted_observation(event: RuntimeSourceViewEvent<'_>) -> Observation {
    match event {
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
    }
}

#[derive(Clone, Copy)]
enum AccountedInput<'a> {
    Source(&'a RuntimeSource, RuntimeSourceProjection),
    Dynamic(&'a DynamicValue),
}

fn run_accounted<E>(
    input: AccountedInput<'_>,
    admit: &mut impl FnMut(RuntimeSourceViewSite) -> Result<(), E>,
) -> Result<Vec<Observation>, RuntimeSourceViewAdmissionError<E>> {
    let mut view = match input {
        AccountedInput::Source(source, projection) => source.try_view(projection, admit)?,
        AccountedInput::Dynamic(value) => RuntimeSourceView::try_dynamic(value, admit)?,
    };
    let mut events = Vec::new();
    loop {
        match view.try_next(admit) {
            Ok(Some(event)) => events.push(accounted_observation(event)),
            Ok(None) => {
                assert!(matches!(
                    view.try_next(&mut |_| -> Result<(), E> {
                        panic!("completed view invoked admission")
                    }),
                    Ok(None)
                ));
                return Ok(events);
            },
            Err(error) => {
                assert!(matches!(
                    view.try_next(&mut |_| -> Result<(), E> {
                        panic!("refused view invoked admission")
                    }),
                    Ok(None)
                ));
                return Err(error);
            },
        }
    }
}

fn expected_leaf(value: &DynamicValue) -> Vec<Observation> {
    vec![
        match value {
            DynamicValue::Text(value) => Observation::Text(value.clone()),
            DynamicValue::Unit => Observation::Unit,
            _ => Observation::Scalar(value.clone()),
        },
        Observation::End,
    ]
}

fn expected_term(children: Vec<Vec<Observation>>) -> Vec<Observation> {
    let mut events = vec![Observation::Term(
        origin().category,
        RuntimeSourceHead::Constructor(ConstructorId(11)),
        origin().span,
        children.len(),
    )];
    for child in children {
        events.extend(child);
    }
    events.push(Observation::End);
    events
}

fn optional_capture_source(text: &str, present: bool) -> RuntimeSource {
    let mut arguments = vec![RuntimeSourceArgument {
        path: vec![0],
        payload: RuntimeSourcePayload::Optional { present },
    }];
    if present {
        arguments.push(RuntimeSourceArgument {
            path: vec![0, 0],
            payload: RuntimeSourcePayload::Text {
                text: text.to_owned(),
                identifier: false,
                position: 3,
                occurrence: Some(2),
            },
        });
    }
    action(arguments, vec![RuntimeSourceField::Value { path: vec![0, 0] }], None)
}

fn reduction_fixture(number: i16, text: &str, native: bool) -> (RuntimeSource, ReductionPlan) {
    let plan = ReductionPlan {
        output_category: origin().category,
        constructor: ConstructorId(11),
        input_arity: 2,
        fields: vec![
            FieldSource::Input(1),
            FieldSource::Input(0),
            FieldSource::Input(1),
            FieldSource::Text(0),
            FieldSource::EmptySequence,
            FieldSource::Unit,
        ],
        evaluation: None,
        evaluation_mode: None,
        tier: None,
    };
    let arguments = (0..2)
        .map(|index| RuntimeSourceArgument {
            path: vec![index],
            payload: RuntimeSourcePayload::Term(leaf(
                DynamicValue::Integer(i128::from(number) + index as i128),
                DynamicValue::Integer(i128::from(number) + index as i128 + 20),
            )),
        })
        .chain(std::iter::once(RuntimeSourceArgument {
            path: vec![2],
            payload: RuntimeSourcePayload::Text {
                text: text.to_owned(),
                identifier: false,
                position: 4,
                occurrence: Some(1),
            },
        }))
        .collect();
    let source = RuntimeSource::new(RuntimeSourceNode {
        origin: origin(),
        kind: RuntimeSourceKind::Action {
            head: RuntimeSourceHead::Constructor(ConstructorId(11)),
            arguments,
            fields: vec![
                RuntimeSourceField::Value { path: vec![0] },
                RuntimeSourceField::Text { capture: 0, value: text.to_owned() },
                RuntimeSourceField::Value { path: vec![0] },
            ],
            reduction: Some(RuntimeSourceReduction {
                input_paths: vec![vec![0], vec![1]],
                capture_paths: vec![vec![2]],
                fields: plan.fields.clone(),
            }),
            native_value: native.then(|| DynamicValue::Text(format!("native-{text}"))),
        },
    });
    (source, plan)
}

fn source_site_cost(site: RuntimeSourceViewSite) -> (usize, usize) {
    use RuntimeSourceViewSite as S;
    match site {
        S::ReserveTasks(count) => (1 + count, count * 64),
        S::ReserveFrames(count) => (1 + count, count * 40),
        S::ReserveBinders(count) => (1 + count, count * 32),
        S::CopyBinder { name_bytes } => (1 + name_bytes, name_bytes),
        S::ComparePath { candidate_len, requested_len } => (1 + candidate_len + requested_len, 0),
        S::CloseVariable { binder_count, source_name_bytes } => {
            (1 + binder_count + source_name_bytes, source_name_bytes)
        },
        S::ReadSource
        | S::ReadDynamic
        | S::ReadField
        | S::ReadArgument
        | S::ReadFrame
        | S::ReadName
        | S::PushTask
        | S::PopTask
        | S::PushFrame
        | S::EmitEvent => (1, 0),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SourceTestRefusal {
    Cut(usize),
    Work,
    Bytes,
    Cancelled,
}

struct SourceTestBudget {
    work: usize,
    bytes: usize,
    work_limit: usize,
    byte_limit: usize,
    cut: Option<usize>,
    cancel_at: Option<usize>,
    attempts: Vec<RuntimeSourceViewSite>,
    accepted: usize,
    refusal: Option<SourceTestRefusal>,
}

impl SourceTestBudget {
    fn new(work: usize, work_limit: usize, byte_limit: usize) -> Self {
        Self {
            work,
            bytes: 0,
            work_limit,
            byte_limit,
            cut: None,
            cancel_at: None,
            attempts: Vec::new(),
            accepted: 0,
            refusal: None,
        }
    }

    fn admit(&mut self, site: RuntimeSourceViewSite) -> Result<(), SourceTestRefusal> {
        let index = self.attempts.len();
        self.attempts.push(site);
        let (work, bytes) = source_site_cost(site);
        let refusal = if self.cancel_at == Some(index) {
            Some(SourceTestRefusal::Cancelled)
        } else if self.cut == Some(index) {
            Some(SourceTestRefusal::Cut(index))
        } else if self
            .work
            .checked_add(work)
            .is_none_or(|total| total > self.work_limit)
        {
            Some(SourceTestRefusal::Work)
        } else if self
            .bytes
            .checked_add(bytes)
            .is_none_or(|total| total > self.byte_limit)
        {
            Some(SourceTestRefusal::Bytes)
        } else {
            None
        };
        if let Some(refusal) = refusal {
            self.refusal = Some(refusal);
            return Err(refusal);
        }
        self.work += work;
        self.bytes += bytes;
        self.accepted += 1;
        Ok(())
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_accounted_source_view_matches_selected_events(
        number in -100i16..100,
        text in "[a-z]{0,12}",
        native in any::<bool>(),
        present in any::<bool>(),
        repeats in 1usize..4,
    ) {
        let (source, plan) = reduction_fixture(number, &text, native);
        for projection in [RuntimeSourceProjection::Syntax, RuntimeSourceProjection::Value] {
            let mut sites = Vec::new();
            let observed = run_accounted(AccountedInput::Source(&source, projection), &mut |site| {
                sites.push(site);
                Ok::<_, SourceTestRefusal>(())
            }).unwrap();
            let integer = DynamicValue::Integer(i128::from(number) + if projection.is_value() { 20 } else { 0 });
            let expected = if native && projection.is_value() {
                expected_leaf(&DynamicValue::Text(format!("native-{text}")))
            } else {
                expected_term(vec![expected_leaf(&integer), expected_leaf(&DynamicValue::Text(text.clone())), expected_leaf(&integer)])
            };
            prop_assert_eq!(&observed, &expected);
            prop_assert_eq!(observed, observe(source.view(projection)).unwrap());
            prop_assert!(sites.contains(&RuntimeSourceViewSite::ReadSource));
            prop_assert!(sites.contains(&RuntimeSourceViewSite::EmitEvent));
        }
        for projection in [RuntimeSourceProjection::ReductionSyntax, RuntimeSourceProjection::ReductionValue] {
            let values = (0..2).map(|index| DynamicValue::Integer(i128::from(number) + index + if projection.is_value() { 20 } else { 0 })).collect::<Vec<_>>();
            let concrete = if native && projection.is_value() {
                DynamicValue::Text(format!("native-{text}"))
            } else {
                DynamicValue::Term(Box::new(plan.apply(&values, &[text.clone()], origin().span).unwrap()))
            };
            let outer = action(vec![RuntimeSourceArgument { path: vec![0], payload: RuntimeSourcePayload::Term(source.clone()) }], vec![RuntimeSourceField::Value { path: vec![0] }], None);
            let outer_plan = ReductionPlan { fields: vec![FieldSource::Input(0)], input_arity: 1, ..plan.clone() };
            let concrete = DynamicValue::Term(Box::new(outer_plan.apply(&[concrete], &[], origin().span).unwrap()));
            let dynamic = DynamicValue::Sequence(vec![DynamicValue::Source { source: outer, projection }]);
            let mut expected = vec![Observation::Sequence(1)];
            expected.extend(observe(RuntimeSourceView::dynamic(&concrete)).unwrap());
            expected.push(Observation::End);
            let observed = run_accounted(AccountedInput::Dynamic(&dynamic), &mut |_| Ok::<_, SourceTestRefusal>(())).unwrap();
            prop_assert_eq!(&observed, &expected);
            prop_assert_eq!(observed, observe(RuntimeSourceView::dynamic(&dynamic)).unwrap());
        }
        let optional = optional_capture_source(&text, present);
        let mut child = vec![Observation::Optional(present)];
        if present { child.extend(expected_leaf(&DynamicValue::Text(text.clone()))); }
        child.push(Observation::End);
        let expected = expected_term(vec![child]);
        for projection in [RuntimeSourceProjection::Syntax, RuntimeSourceProjection::Value] {
            let observed = run_accounted(AccountedInput::Source(&optional, projection), &mut |_| Ok::<_, SourceTestRefusal>(())).unwrap();
            prop_assert_eq!(&observed, &expected);
        }
        let variable = FreeVar::fresh_named(text.clone());
        let direct = Scope::new(vec![Binder(variable.clone())], Var::Free(variable.clone()));
        let mut arguments = vec![RuntimeSourceArgument { path: vec![0], payload: RuntimeSourcePayload::Optional { present } }];
        if present {
            arguments.push(RuntimeSourceArgument { path: vec![0, 0], payload: RuntimeSourcePayload::Binder { names: vec![text.clone()], variables: vec![variable.clone()], depth: 0, raw: None } });
            let raw = DynamicValue::NativeVariable { category: origin().category, variable: variable.clone() };
            arguments.push(RuntimeSourceArgument { path: vec![0, 1], payload: RuntimeSourcePayload::Term(leaf(raw.clone(), raw)) });
        }
        let optional_scope = action(arguments, vec![RuntimeSourceField::Scope { binder: vec![0, 0], body: vec![0, 1], multiple: false, optional: true }], None);
        let mut child = vec![Observation::Optional(present)];
        if present {
            child.extend([Observation::Scope(vec![variable], false), Observation::Variable(origin().category, direct.unsafe_body), Observation::End, Observation::End]);
        }
        child.push(Observation::End);
        let expected = expected_term(vec![child]);
        for projection in [RuntimeSourceProjection::Syntax, RuntimeSourceProjection::Value] {
            let observed = run_accounted(AccountedInput::Source(&optional_scope, projection), &mut |_| Ok::<_, SourceTestRefusal>(())).unwrap();
            prop_assert_eq!(&observed, &expected);
        }
        let first = leaf(DynamicValue::Integer(3), DynamicValue::Integer(8));
        let second = leaf(DynamicValue::Integer(5), DynamicValue::Integer(9));
        let syntax_order = std::iter::once(1).chain(std::iter::repeat_n(0, repeats)).collect::<Vec<_>>();
        let value_order = std::iter::repeat_n(1, repeats).chain(std::iter::once(0)).collect::<Vec<_>>();
        let collection = RuntimeSource::new(RuntimeSourceNode {
            origin: origin(),
            kind: RuntimeSourceKind::Collection { kind: CollectionKind::List, items: vec![first, second], syntax_order, value_order },
        });
        for projection in [RuntimeSourceProjection::Syntax, RuntimeSourceProjection::Value] {
            let values = if projection.is_value() {
                std::iter::repeat_n(9, repeats).chain(std::iter::once(8)).collect::<Vec<_>>()
            } else {
                std::iter::once(5).chain(std::iter::repeat_n(3, repeats)).collect::<Vec<_>>()
            };
            let mut expected = vec![Observation::Collection(CollectionKind::List, values.len())];
            for value in values { expected.extend(expected_leaf(&DynamicValue::Integer(value))); }
            expected.push(Observation::End);
            prop_assert_eq!(run_accounted(AccountedInput::Source(&collection, projection), &mut |_| Ok::<_, SourceTestRefusal>(())).unwrap(), expected);
        }
    }

    #[test]
    fn generated_accounted_source_view_refuses_at_each_boundary(
        name in "[a-z]{1,8}",
        prefix in 0usize..20,
        mode in 0u8..5,
    ) {
        let variable = FreeVar::fresh_named(name.clone());
        let raw = DynamicValue::NativeVariable { category: CategoryId(2), variable: variable.clone() };
        let scoped = scope(vec![variable], leaf(raw.clone(), raw));
        let (reduced, _) = reduction_fixture(7, &name, mode == 4);
        let optional = optional_capture_source(&name, mode == 1);
        let wrapped = DynamicValue::Source { source: reduced, projection: if mode == 3 { RuntimeSourceProjection::ReductionSyntax } else { RuntimeSourceProjection::ReductionValue } };
        let input = match mode {
            0 => AccountedInput::Source(&scoped, RuntimeSourceProjection::Syntax),
            1 => AccountedInput::Source(&optional, RuntimeSourceProjection::Syntax),
            2 => AccountedInput::Source(&optional, RuntimeSourceProjection::Value),
            _ => AccountedInput::Dynamic(&wrapped),
        };
        let mut baseline = SourceTestBudget::new(prefix, usize::MAX, usize::MAX);
        let expected = run_accounted(input, &mut |site| baseline.admit(site)).unwrap();
        prop_assert!(!baseline.attempts.is_empty());
        prop_assert_eq!(baseline.refusal, None);
        let expected_cost = baseline.attempts.iter().map(|site| source_site_cost(*site)).fold((0, 0), |(w, b), (next_w, next_b)| (w + next_w, b + next_b));
        prop_assert_eq!((baseline.work - prefix, baseline.bytes), expected_cost);
        for cut in 0..baseline.attempts.len() {
            let mut budget = SourceTestBudget::new(prefix, usize::MAX, usize::MAX);
            budget.cut = Some(cut);
            let result = run_accounted(input, &mut |site| budget.admit(site));
            prop_assert_eq!(result, Err(RuntimeSourceViewAdmissionError::Admission(SourceTestRefusal::Cut(cut))));
            prop_assert_eq!(budget.refusal, Some(SourceTestRefusal::Cut(cut)));
            prop_assert_eq!(&budget.attempts, &baseline.attempts[..=cut]);
            prop_assert_eq!(budget.accepted, cut);
            let retained = baseline.attempts[..cut].iter().map(|site| source_site_cost(*site)).fold((prefix, 0), |(w, b), (next_w, next_b)| (w + next_w, b + next_b));
            prop_assert_eq!((budget.work, budget.bytes), retained);
        }
        let mut exact = SourceTestBudget::new(prefix, baseline.work, baseline.bytes);
        prop_assert_eq!(run_accounted(input, &mut |site| exact.admit(site)).unwrap(), expected);
        prop_assert_eq!((exact.work, exact.bytes), (baseline.work, baseline.bytes));
        for (work_limit, byte_limit, failure) in [
            (baseline.work - 1, baseline.bytes, SourceTestRefusal::Work),
            (baseline.work, baseline.bytes - 1, SourceTestRefusal::Bytes),
        ] {
            let mut budget = SourceTestBudget::new(prefix, work_limit, byte_limit);
            prop_assert_eq!(run_accounted(input, &mut |site| budget.admit(site)), Err(RuntimeSourceViewAdmissionError::Admission(failure)));
            prop_assert_eq!(budget.refusal, Some(failure));
            prop_assert_eq!(budget.attempts.len(), budget.accepted + 1);
            let retained = budget.attempts[..budget.accepted].iter().map(|site| source_site_cost(*site)).fold((prefix, 0), |(w, b), (next_w, next_b)| (w + next_w, b + next_b));
            prop_assert_eq!((budget.work, budget.bytes), retained);
        }
        let mut cancelled = SourceTestBudget::new(prefix, 0, 0);
        cancelled.cancel_at = Some(0);
        prop_assert_eq!(run_accounted(input, &mut |site| cancelled.admit(site)), Err(RuntimeSourceViewAdmissionError::Admission(SourceTestRefusal::Cancelled)));
        prop_assert_eq!((cancelled.work, cancelled.bytes, cancelled.accepted), (prefix, 0, 0));
        prop_assert_eq!(cancelled.refusal, Some(SourceTestRefusal::Cancelled));
        let malformed = action(Vec::new(), vec![RuntimeSourceField::Unit, RuntimeSourceField::Value { path: vec![99] }], None);
        let mut view = malformed.try_view(RuntimeSourceProjection::Syntax, &mut |_| Ok::<_, SourceTestRefusal>(())).unwrap();
        let mut emitted = Vec::new();
        let error = loop {
            match view.try_next(&mut |_| Ok::<_, SourceTestRefusal>(())) {
                Ok(Some(event)) => emitted.push(accounted_observation(event)),
                Err(error) => break error,
                Ok(None) => panic!("malformed field reached successful completion"),
            }
        };
        prop_assert_eq!(error, RuntimeSourceViewAdmissionError::View(RuntimeSourceViewError::MissingArgument));
        prop_assert_eq!(emitted, vec![Observation::Term(origin().category, RuntimeSourceHead::Constructor(ConstructorId(11)), origin().span, 2), Observation::Unit, Observation::End]);
        prop_assert!(matches!(view.try_next(&mut |_| -> Result<(), SourceTestRefusal> { panic!("malformed view resumed admission") }), Ok(None)), "a malformed view must remain terminal");
        let mut borrowed_costs = Vec::new();
        for text in [String::new(), name.repeat(4)] {
            let value = DynamicValue::Text(text.clone());
            let mut budget = SourceTestBudget::new(0, usize::MAX, usize::MAX);
            prop_assert_eq!(run_accounted(AccountedInput::Dynamic(&value), &mut |site| budget.admit(site)).unwrap(), vec![Observation::Text(text), Observation::End]);
            prop_assert!(!budget.attempts.iter().any(|site| matches!(site, RuntimeSourceViewSite::CopyBinder { .. } | RuntimeSourceViewSite::CloseVariable { .. })), "borrowed text must not charge a binder copy or variable close");
            prop_assert_eq!(&budget.attempts, &vec![RuntimeSourceViewSite::ReserveTasks(1), RuntimeSourceViewSite::PushTask, RuntimeSourceViewSite::PopTask, RuntimeSourceViewSite::ReadDynamic, RuntimeSourceViewSite::ReserveTasks(1), RuntimeSourceViewSite::PushTask, RuntimeSourceViewSite::EmitEvent, RuntimeSourceViewSite::PopTask, RuntimeSourceViewSite::EmitEvent, RuntimeSourceViewSite::PopTask]);
            prop_assert_eq!((budget.work, budget.bytes), (12, 128));
            borrowed_costs.push((budget.work, budget.bytes));
        }
        prop_assert_eq!(borrowed_costs[0], borrowed_costs[1]);
    }

    #[test]
    fn generated_accounted_source_view_preserves_contextual_occurrences(
        spelling in "[a-z]{1,10}",
        prefix in 0usize..4,
        repeats in 1usize..4,
    ) {
        let variable = FreeVar::fresh_named(spelling.clone());
        let different = FreeVar::fresh_named(spelling.clone());
        let raw = DynamicValue::NativeVariable { category: CategoryId(2), variable: variable.clone() };
        let shared = leaf(raw.clone(), raw);
        let body = RuntimeSource::new(RuntimeSourceNode {
            origin: origin(),
            kind: RuntimeSourceKind::Collection {
                kind: CollectionKind::List,
                items: vec![shared],
                syntax_order: vec![0; repeats],
                value_order: vec![0; repeats],
            },
        });
        let mut binder = variable.clone();
        binder.pretty_name = Some(format!("binder-{spelling}"));
        let mut first = vec![different.clone(); prefix];
        first.extend([binder.clone(), binder.clone()]);
        let second = vec![different.clone(), different.clone()];
        let first_direct = Scope::new(first.iter().cloned().map(Binder).collect::<Vec<_>>(), Var::Free(variable.clone()));
        let nested_direct = Scope::new(
            vec![Binder(binder.clone())],
            Scope::new(second.iter().cloned().map(Binder).collect::<Vec<_>>(), Var::Free(variable.clone())),
        );
        let free_direct = Scope::new(vec![Binder(different.clone())], Var::Free(variable.clone()));
        let source = RuntimeSource::new(RuntimeSourceNode {
            origin: origin(),
            kind: RuntimeSourceKind::Collection {
                kind: CollectionKind::List,
                items: vec![
                    scope(first.clone(), body.clone()),
                    scope(vec![binder], scope(second.clone(), body.clone())),
                    scope(vec![different], body.clone()),
                    body,
                ],
                syntax_order: vec![0, 1, 0, 2, 3],
                value_order: vec![0, 1, 0, 2, 3],
            },
        });
        for projection in [RuntimeSourceProjection::Syntax, RuntimeSourceProjection::Value] {
            let mut sites = Vec::new();
            let observed = run_accounted(AccountedInput::Source(&source, projection), &mut |site| {
                sites.push(site);
                Ok::<_, SourceTestRefusal>(())
            }).unwrap();
            prop_assert_eq!(&observed, &observe(source.view(projection)).unwrap());
            let variables = observed.iter().filter_map(|event| match event { Observation::Variable(_, variable) => Some(variable.clone()), _ => None }).collect::<Vec<_>>();
            let expected = [
                first_direct.unsafe_body.clone(),
                nested_direct.unsafe_body.unsafe_body.clone(),
                first_direct.unsafe_body.clone(),
                free_direct.unsafe_body.clone(),
                Var::Free(variable.clone()),
            ].into_iter().flat_map(|variable| std::iter::repeat_n(variable, repeats)).collect::<Vec<_>>();
            prop_assert_eq!(&variables, &expected);
            prop_assert!(matches!(&variables[0], Var::Bound(bound) if bound.scope.0 == 0 && bound.binder.0 == prefix as u32), "the first duplicate identity must win");
            prop_assert!(matches!(&variables[repeats], Var::Bound(bound) if bound.scope.0 == 1 && bound.binder.0 == 0), "the shared body must retain its outer frame");
            prop_assert!(matches!(&variables[3 * repeats], Var::Free(free) if free == &variable), "equal spelling must not close another identity");
            let patterns = observed.iter().filter_map(|event| match event { Observation::Scope(variables, _) => Some(variables.clone()), _ => None }).collect::<Vec<_>>();
            prop_assert_eq!(patterns.len(), 5);
            prop_assert_eq!(&patterns[0], &first);
            prop_assert_eq!(&patterns[2], &second);
            prop_assert!(sites.iter().any(|site| matches!(site, RuntimeSourceViewSite::CopyBinder { name_bytes } if *name_bytes == spelling.len() + 7)), "binder name copies must be admitted");
            prop_assert!(sites.iter().any(|site| matches!(site, RuntimeSourceViewSite::CloseVariable { source_name_bytes, .. } if *source_name_bytes == spelling.len())), "the original variable name must be charged");
            prop_assert!(sites.iter().filter(|site| matches!(site, RuntimeSourceViewSite::ReadFrame)).count() >= 5 * repeats);
        }
    }
}
