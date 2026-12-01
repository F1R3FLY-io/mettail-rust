use mettail_grammar_core as core;
use proptest::prelude::*;

use super::tests::{with_session, Call, RecordingHost};
use super::{reduce, OwnedTerm};
use crate::wpda_runtime::ActionInvocationError;

#[derive(Debug, PartialEq, Eq)]
enum Observation {
    Term(core::CategoryId, core::ConstructorId, core::SourceSpan, usize),
    Sequence(usize),
    Collection(core::CollectionKind, usize),
    Native(core::CategoryId, moniker::FreeVar<String>),
    Scalar(String),
}

fn concrete(value: &core::DynamicValue) -> Vec<Observation> {
    let mut out = Vec::new();
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        match value {
            core::DynamicValue::Source { .. } => panic!("old native input contains a source edge"),
            core::DynamicValue::Term(term) => {
                out.push(Observation::Term(
                    term.category,
                    term.constructor,
                    term.span,
                    term.fields.len(),
                ));
                pending.extend(term.fields.iter().rev());
            },
            core::DynamicValue::Sequence(values) => {
                out.push(Observation::Sequence(values.len()));
                pending.extend(values.iter().rev());
            },
            core::DynamicValue::Collection { kind, entries } => {
                out.push(Observation::Collection(*kind, entries.len()));
                pending.extend(entries.iter().rev());
            },
            core::DynamicValue::NativeVariable { category, variable } => {
                out.push(Observation::Native(*category, variable.clone()));
            },
            value => out.push(Observation::Scalar(format!("{value:?}"))),
        }
    }
    out
}

fn origin(span: core::SourceSpan) -> core::RuntimeSourceOrigin {
    core::RuntimeSourceOrigin {
        grammar_fingerprint: [7; 32],
        category: core::CategoryId(0),
        engine_category: 0,
        engine_rule: Some(0),
        production: Some(core::ProductionId(0)),
        authored: None,
        span,
    }
}

fn original_and_shared(
    value: core::DynamicValue,
    text: &str,
    depth: usize,
    span: core::SourceSpan,
) -> (OwnedTerm, OwnedTerm) {
    let mut syntax = core::DynamicValue::Text(format!("syntax-{text}"));
    let mut value = value;
    let mut source = core::RuntimeSource::new(core::RuntimeSourceNode {
        origin: origin(span),
        kind: core::RuntimeSourceKind::Leaf {
            syntax: syntax.clone(),
            value: value.clone(),
        },
    });
    let plan = core::ReductionPlan {
        output_category: core::CategoryId(0),
        constructor: core::ConstructorId(0),
        input_arity: 1,
        fields: vec![
            core::FieldSource::Input(0),
            core::FieldSource::Text(0),
            core::FieldSource::Input(0),
            core::FieldSource::EmptySequence,
            core::FieldSource::Unit,
        ],
        evaluation: None,
        evaluation_mode: None,
        tier: None,
    };
    for _ in 0..depth {
        syntax = core::DynamicValue::Term(Box::new(
            plan.apply(&[syntax], &[text.to_owned()], span).unwrap(),
        ));
        value = core::DynamicValue::Term(Box::new(
            plan.apply(&[value], &[text.to_owned()], span).unwrap(),
        ));
        source = core::RuntimeSource::new(core::RuntimeSourceNode {
            origin: origin(span),
            kind: core::RuntimeSourceKind::Action {
                head: core::RuntimeSourceHead::Constructor(plan.constructor),
                arguments: vec![core::RuntimeSourceArgument {
                    path: vec![0],
                    payload: core::RuntimeSourcePayload::Term(source),
                }],
                fields: vec![
                    core::RuntimeSourceField::Value { path: vec![0] },
                    core::RuntimeSourceField::Text { capture: 0, value: text.to_owned() },
                    core::RuntimeSourceField::Value { path: vec![0] },
                    core::RuntimeSourceField::EmptySequence,
                    core::RuntimeSourceField::Unit,
                ],
                native_value: None,
                reduction: None,
            },
        });
    }
    let original = OwnedTerm {
        source: None,
        category: 0,
        production: Some(core::ProductionId(0)),
        syntax,
        value,
        span,
    };
    let shared = OwnedTerm {
        source: Some(source.clone()),
        category: 0,
        production: original.production,
        syntax: core::DynamicValue::Source {
            source: source.clone(),
            projection: core::RuntimeSourceProjection::ReductionSyntax,
        },
        value: core::DynamicValue::Source {
            source,
            projection: core::RuntimeSourceProjection::ReductionValue,
        },
        span,
    };
    (original, shared)
}

fn invoke(
    inputs: &[OwnedTerm],
    text: &str,
    mode: u8,
    span: core::SourceSpan,
) -> (Result<OwnedTerm, ActionInvocationError>, Vec<Call>) {
    let host = RecordingHost {
        fail_native: mode == 1,
        revoke_native: mode == 2,
        ..RecordingHost::default()
    };
    let result = with_session(&host, |session, original| {
        let mut plan = original.clone();
        plan.input_arity = inputs.len() as u16;
        plan.fields = if mode == 3 {
            vec![core::FieldSource::Input(9)]
        } else {
            vec![
                core::FieldSource::Input(1),
                core::FieldSource::Input(0),
                core::FieldSource::Input(1),
                core::FieldSource::Text(0),
                core::FieldSource::EmptySequence,
                core::FieldSource::Unit,
            ]
        };
        let result = reduce(session, 0, &plan, inputs, &[text.to_owned()], span);
        if let Ok(value) = &result {
            assert!(matches!(value.value, core::DynamicValue::Integer(987)));
            assert_eq!(
                session.evaluate_native(
                    &core::NativeEvaluation::Operator("add".into()),
                    &[value.value.clone(), core::DynamicValue::Integer(1)],
                    span,
                ),
                Ok(core::DynamicValue::Integer(988)),
            );
        }
        result
    });
    let calls = std::mem::take(&mut *host.calls.lock().unwrap());
    (result, calls)
}

fn check_new_and_invalid(text: &str, span: core::SourceSpan, kind: usize) {
    let variable = moniker::FreeVar::fresh_named(text.to_owned());
    let leaf = core::RuntimeSource::new(core::RuntimeSourceNode {
        origin: origin(span),
        kind: core::RuntimeSourceKind::Leaf {
            syntax: core::DynamicValue::NativeVariable {
                category: core::CategoryId(0),
                variable: variable.clone(),
            },
            value: core::DynamicValue::NativeVariable {
                category: core::CategoryId(0),
                variable: variable.clone(),
            },
        },
    });
    let mut synthetic_origin = origin(span);
    synthetic_origin.production = None;
    synthetic_origin.authored = None;
    let (head, arguments, fields) = if kind == 2 {
        (
            core::RuntimeSourceHead::Lam { domain: core::CategoryId(0) },
            vec![
                core::RuntimeSourceArgument {
                    path: vec![0],
                    payload: core::RuntimeSourcePayload::Binder {
                        names: vec![text.to_owned()],
                        variables: vec![variable],
                        depth: 0,
                        raw: None,
                    },
                },
                core::RuntimeSourceArgument {
                    path: vec![1],
                    payload: core::RuntimeSourcePayload::Term(leaf),
                },
            ],
            vec![core::RuntimeSourceField::Scope {
                binder: vec![0],
                body: vec![1],
                multiple: false,
                optional: false,
            }],
        )
    } else {
        let head = if kind == 0 {
            core::RuntimeSourceHead::Apply { domain: core::CategoryId(0) }
        } else {
            core::RuntimeSourceHead::MApply { domain: core::CategoryId(0) }
        };
        let argument = if kind == 1 {
            core::RuntimeSource::new(core::RuntimeSourceNode {
                origin: origin(span),
                kind: core::RuntimeSourceKind::Collection {
                    kind: core::CollectionKind::List,
                    items: vec![leaf.clone(), leaf.clone()],
                    syntax_order: vec![0, 1],
                    value_order: vec![0, 1],
                },
            })
        } else {
            leaf.clone()
        };
        (
            head,
            vec![
                core::RuntimeSourceArgument {
                    path: vec![0],
                    payload: core::RuntimeSourcePayload::Term(leaf.clone()),
                },
                core::RuntimeSourceArgument {
                    path: vec![1],
                    payload: core::RuntimeSourcePayload::Term(argument),
                },
            ],
            vec![
                core::RuntimeSourceField::Value { path: vec![0] },
                core::RuntimeSourceField::Value { path: vec![1] },
            ],
        )
    };
    let synthetic = core::RuntimeSource::new(core::RuntimeSourceNode {
        origin: synthetic_origin,
        kind: core::RuntimeSourceKind::Action {
            head,
            arguments,
            fields,
            native_value: None,
            reduction: None,
        },
    });
    let parent = core::RuntimeSource::new(core::RuntimeSourceNode {
        origin: origin(span),
        kind: core::RuntimeSourceKind::Action {
            head: core::RuntimeSourceHead::Constructor(core::ConstructorId(0)),
            arguments: vec![core::RuntimeSourceArgument {
                path: vec![0],
                payload: core::RuntimeSourcePayload::Term(synthetic.clone()),
            }],
            fields: vec![core::RuntimeSourceField::Value { path: vec![0] }],
            native_value: None,
            reduction: None,
        },
    });
    let host = RecordingHost::default();
    with_session(&host, |session, original| {
        let input = OwnedTerm {
            source: Some(parent.clone()),
            category: 0,
            production: Some(core::ProductionId(0)),
            syntax: core::DynamicValue::Source {
                source: parent.clone(),
                projection: core::RuntimeSourceProjection::ReductionSyntax,
            },
            value: core::DynamicValue::Source {
                source: parent,
                projection: core::RuntimeSourceProjection::ReductionValue,
            },
            span,
        };
        let result = reduce(session, 0, original, &[input], &[], span).unwrap();
        assert!(matches!(result.value, core::DynamicValue::Integer(987)));
    });
    let calls = host.calls.lock().unwrap();
    let [Call::Evaluate(inputs, _)] = calls.as_slice() else {
        panic!("one native invocation")
    };
    let [core::DynamicValue::Term(parent)] = inputs.as_slice() else {
        panic!("old parent must be concrete")
    };
    let [core::DynamicValue::Source { source, projection }] = parent.fields.as_slice() else {
        panic!("new synthetic child must remain shared")
    };
    assert!(std::ptr::eq(source.node(), synthetic.node()));
    assert_eq!(*projection, core::RuntimeSourceProjection::ReductionValue);
    drop(calls);
    let invalid = core::RuntimeSource::new(core::RuntimeSourceNode {
        origin: origin(span),
        kind: core::RuntimeSourceKind::Action {
            head: core::RuntimeSourceHead::Constructor(core::ConstructorId(0)),
            arguments: Vec::new(),
            fields: vec![core::RuntimeSourceField::Value { path: vec![9] }],
            native_value: None,
            reduction: None,
        },
    });
    let host = RecordingHost::default();
    with_session(&host, |session, original| {
        let input = OwnedTerm {
            source: Some(invalid.clone()),
            category: 0,
            production: None,
            syntax: core::DynamicValue::Unit,
            value: core::DynamicValue::Source {
                source: invalid,
                projection: core::RuntimeSourceProjection::ReductionValue,
            },
            span,
        };
        let result = reduce(session, 0, original, &[input], &[], span);
        assert!(matches!(
            result,
            Err(ActionInvocationError::RuntimeSemantic(core::RuntimeError::Reduction(error)))
                if error == "MissingArgument"
        ));
    });
    assert!(host.calls.lock().unwrap().is_empty());
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_owned_native_input_projection(
        numbers in proptest::collection::vec(any::<i16>(), 0..5),
        text in "[a-z]{0,8}",
        depth in 0usize..5,
        start in 0u32..64,
        mode in 0u8..4,
    ) {
        let span = core::SourceSpan { start, end: start + 3 };
        let variable = moniker::FreeVar::fresh_named(text.clone());
        let value = core::DynamicValue::Sequence(vec![
            core::DynamicValue::Collection {
                kind: core::CollectionKind::List,
                entries: numbers.iter().map(|n| core::DynamicValue::Integer(i128::from(*n))).collect(),
            },
            core::DynamicValue::NativeVariable { category: core::CategoryId(0), variable },
            core::DynamicValue::Term(Box::new(core::DynamicTerm {
                category: core::CategoryId(0),
                constructor: core::ConstructorId(0),
                span,
                fields: vec![core::DynamicValue::Text(text.clone())],
            })),
        ]);
        let (left, shared_left) = original_and_shared(value, &text, depth, span);
        let (right, shared_right) = original_and_shared(
            core::DynamicValue::Boolean(numbers.len() % 2 == 0), &text, depth / 2, span,
        );
        let (original, old_calls) = invoke(&[left, right], &text, mode, span);
        let (shared, new_calls) = invoke(&[shared_left, shared_right], &text, mode, span);
        prop_assert_eq!(old_calls.len(), if mode == 3 { 0 } else { 1 });
        prop_assert_eq!(new_calls.len(), old_calls.len());
        for (old, new) in old_calls.iter().zip(&new_calls) {
            let (Call::Evaluate(old, old_span), Call::Evaluate(new, new_span)) = (old, new) else {
                panic!("native fixture must not decode tokens")
            };
            prop_assert_eq!(old_span, new_span);
            prop_assert_eq!(old.len(), new.len());
            for (old, new) in old.iter().zip(new) {
                prop_assert_eq!(concrete(old), concrete(new));
            }
        }
        match (original, shared) {
            (Ok(original), Ok(shared)) => {
                prop_assert_eq!(original.syntax, shared.syntax);
                prop_assert_eq!(original.value, shared.value);
            },
            (Err(original), Err(shared)) => prop_assert_eq!(format!("{original:?}"), format!("{shared:?}")),
            _ => prop_assert!(false, "shared input changed the original result class"),
        }
        check_new_and_invalid(&text, span, numbers.len() % 3);
    }
}
