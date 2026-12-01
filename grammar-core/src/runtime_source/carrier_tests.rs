use super::*;
use crate::{DynamicTerm, RuntimeSourceViewEvent, RuntimeSourceViewValue};
use proptest::prelude::*;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

fn origin(span: SourceSpan) -> RuntimeSourceOrigin {
    RuntimeSourceOrigin {
        grammar_fingerprint: [3; 32],
        category: CategoryId(1),
        engine_category: 1,
        engine_rule: Some(2),
        production: Some(ProductionId(3)),
        authored: None,
        span,
    }
}

fn leaf(syntax: DynamicValue, value: DynamicValue) -> RuntimeSource {
    RuntimeSource::new(RuntimeSourceNode {
        origin: origin(SourceSpan::default()),
        kind: RuntimeSourceKind::Leaf { syntax, value },
    })
}

fn wrapped(value: DynamicValue) -> DynamicValue {
    DynamicValue::Source {
        source: leaf(value, DynamicValue::Unit),
        projection: RuntimeSourceProjection::Syntax,
    }
}

fn term(value: i64, span: SourceSpan) -> DynamicValue {
    DynamicValue::Term(Box::new(DynamicTerm {
        category: CategoryId(1),
        constructor: ConstructorId(4),
        span,
        fields: vec![DynamicValue::Integer(i128::from(value))],
    }))
}

fn hash(value: &DynamicValue) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

fn node_charge() -> usize {
    std::mem::size_of::<RuntimeSourceNode>() + 2 * std::mem::size_of::<usize>()
}

fn scoped(variable: FreeVar<String>, optional: bool, present: bool) -> DynamicValue {
    let arguments = if present {
        vec![
            RuntimeSourceArgument {
                path: vec![0],
                payload: RuntimeSourcePayload::Binder {
                    names: vec![variable.pretty_name.clone().unwrap()],
                    variables: vec![variable.clone()],
                    depth: 0,
                    raw: None,
                },
            },
            RuntimeSourceArgument {
                path: vec![1],
                payload: RuntimeSourcePayload::Term(leaf(
                    wrapped(DynamicValue::NativeVariable { category: CategoryId(1), variable }),
                    DynamicValue::Unit,
                )),
            },
        ]
    } else {
        vec![RuntimeSourceArgument {
            path: vec![],
            payload: RuntimeSourcePayload::Optional { present: false },
        }]
    };
    DynamicValue::Source {
        source: RuntimeSource::new(RuntimeSourceNode {
            origin: origin(SourceSpan::default()),
            kind: RuntimeSourceKind::Action {
                head: RuntimeSourceHead::Constructor(ConstructorId(5)),
                arguments,
                fields: vec![RuntimeSourceField::Scope {
                    binder: vec![0],
                    body: vec![1],
                    multiple: false,
                    optional,
                }],
                reduction: None,
                native_value: None,
            },
        }),
        projection: RuntimeSourceProjection::Syntax,
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_owned_shared_carrier_lifecycle(value in any::<i64>(), spare in 0usize..32, copies in 1usize..12, start in 0u32..1000) {
        let span = SourceSpan { start, end: start + 2 };
        let plain = term(value, span);
        let value = wrapped(plain.clone());
        prop_assert_eq!(&value, &plain);
        prop_assert_eq!(hash(&value), hash(&plain));
        prop_assert_eq!(value.semantic_key().unwrap(), plain.semantic_key().unwrap());
        let altered = term(match &plain { DynamicValue::Term(t) => match &t.fields[0] { DynamicValue::Integer(n) => *n as i64, _ => unreachable!() }, _ => unreachable!() }, SourceSpan { start: start + 1, end: start + 3 });
        prop_assert_ne!(&value, &altered);
        prop_assert_ne!(&plain, &altered);
        prop_assert_eq!(value.semantic_key().unwrap(), altered.semantic_key().unwrap());
        prop_assert!(postcard::to_allocvec(&value).is_err());
        let DynamicValue::Source { source, .. } = &value else { unreachable!() };
        let cloned = value.clone();
        let DynamicValue::Source { source: clone_source, .. } = &cloned else { unreachable!() };
        prop_assert!(Arc::ptr_eq(source.0.as_ref().unwrap(), clone_source.0.as_ref().unwrap()));
        let weak = Arc::downgrade(source.0.as_ref().unwrap());
        let mut roots = Vec::with_capacity(copies + spare);
        roots.extend((0..copies).map(|_| value.clone()));
        let capacity = roots.capacity();
        let root = DynamicValue::Sequence(roots);
        let expected = capacity * std::mem::size_of::<DynamicValue>() + node_charge()
            + std::mem::size_of::<DynamicTerm>() + std::mem::size_of::<DynamicValue>();
        prop_assert_eq!(root.retained_heap_weight(), expected);
        let mut heap = RetainedHeap::new();
        heap.add_dynamic(&root);
        heap.add_dynamic(&value);
        heap.add_dynamic(&cloned);
        heap.add_source(source);
        prop_assert_eq!(heap.finish(), expected);
        drop(root);
        drop(cloned);
        prop_assert!(weak.upgrade().is_some());
        drop(value);
        prop_assert!(weak.upgrade().is_none());

        let native = FreeVar::fresh_named("native-carrier".to_string());
        let native_value = DynamicValue::NativeVariable { category: CategoryId(1), variable: native.clone() };
        let native_source = leaf(DynamicValue::Unit, native_value.clone());
        let syntax = DynamicValue::Source { source: native_source.clone(), projection: RuntimeSourceProjection::Syntax };
        let selected = DynamicValue::Source { source: native_source.clone(), projection: RuntimeSourceProjection::Value };
        prop_assert_eq!(&selected, &native_value);
        prop_assert_eq!(hash(&selected), hash(&native_value));
        prop_assert_ne!(&syntax, &selected);
        prop_assert_eq!(native_source.retained_heap_weight(), node_charge() + native.pretty_name.as_ref().unwrap().capacity());
        prop_assert!(postcard::to_allocvec(&selected).is_err());
        let left = leaf(DynamicValue::Integer(3), DynamicValue::Unit);
        let mut different_origin = origin(SourceSpan::default());
        different_origin.engine_rule = Some(9);
        let right = RuntimeSource::new(RuntimeSourceNode { origin: different_origin, kind: RuntimeSourceKind::Leaf { syntax: DynamicValue::Integer(3), value: DynamicValue::Unit } });
        let left_value = DynamicValue::Source { source: left, projection: RuntimeSourceProjection::Syntax };
        let right_value = DynamicValue::Source { source: right, projection: RuntimeSourceProjection::Syntax };
        prop_assert_eq!(&left_value, &right_value);
        prop_assert_ne!(leaf(left_value, DynamicValue::Unit), leaf(right_value, DynamicValue::Unit));
    }

    #[test]
    fn generated_owned_closed_collection_normalization(values in prop::collection::vec(-100i64..100, 0..16), reverse in any::<bool>(), start in 0u32..100) {
        let mut values = values;
        if reverse { values.reverse(); }
        for kind in [CollectionKind::List, CollectionKind::Bag, CollectionKind::Set] {
            let plain: Vec<_> = values.iter().map(|n| term(*n, SourceSpan { start, end: start + 1 })).collect();
            let source: Vec<_> = plain.iter().cloned().map(wrapped).collect();
            let (expected, expected_order) = DynamicValue::collection_with_order(kind, plain).unwrap();
            let (actual, actual_order) = DynamicValue::collection_with_order(kind, source).unwrap();
            prop_assert_eq!(&actual, &expected);
            prop_assert_eq!(actual_order, expected_order);
            prop_assert_eq!(actual.semantic_key().unwrap(), expected.semantic_key().unwrap());
        }
        for kind in [CollectionKind::Map, CollectionKind::PathMap] {
            let plain: Vec<_> = values.iter().map(|n| DynamicValue::Sequence(vec![term(*n, SourceSpan { start, end: start + 1 }), DynamicValue::Boolean(true)])).collect();
            let source: Vec<_> = plain.iter().cloned().map(wrapped).collect();
            let expected = DynamicValue::collection_with_order(kind, plain);
            let actual = DynamicValue::collection_with_order(kind, source);
            match (expected, actual) {
                (Ok((expected, eo)), Ok((actual, ao))) => {
                    prop_assert_eq!(&actual, &expected);
                    prop_assert_eq!(ao, eo);
                },
                (Err(crate::DynamicCollectionError::DuplicateMapKey), Err(crate::DynamicCollectionError::DuplicateMapKey)) => {},
                other => prop_assert!(false, "collection result mismatch: {:?}", other),
            }
        }
        let a = scoped(FreeVar::fresh_named("a".to_string()), true, true);
        let b = scoped(FreeVar::fresh_named("b".to_string()), true, true);
        prop_assert_ne!(&a, &b);
        prop_assert_eq!(a.semantic_key().unwrap(), b.semantic_key().unwrap());
        let bound = a.view().any(|event| matches!(event, Ok(RuntimeSourceViewEvent::Value(RuntimeSourceViewValue::BoundVariable { variable, .. })) if variable.scope.0 == 0 && variable.binder.0 == 0));
        prop_assert!(bound);
        let absent = scoped(FreeVar::fresh_named("a".to_string()), true, false);
        prop_assert_ne!(a.semantic_key().unwrap(), absent.semantic_key().unwrap());
        let set = DynamicValue::collection(CollectionKind::Set, vec![a, b]).unwrap();
        prop_assert!(matches!(&set, DynamicValue::Collection { entries, .. } if entries.len() == 1), "the set retains one closed body");
        prop_assert!(postcard::to_allocvec(&set).is_err());
    }
}

#[test]
fn mixed_source_dynamic_chain_uses_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut value = DynamicValue::Integer(9);
            let mut expected = 0usize;
            for _ in 0..20_000 {
                value = wrapped(DynamicValue::Sequence(vec![value]));
                expected += node_charge() + std::mem::size_of::<DynamicValue>();
            }
            let cloned = value.clone();
            assert_eq!(value, cloned);
            assert_eq!(hash(&value), hash(&cloned));
            assert_eq!(value.retained_heap_weight(), expected);
            assert!(!format!("{value:?}").is_empty());
            drop(value);
            assert_eq!(cloned.retained_heap_weight(), expected);
            drop(cloned);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn malformed_source_views_have_total_exact_identity_and_refuse_keys() {
    for late in [false, true] {
        let mut fields = Vec::new();
        if late {
            fields.push(RuntimeSourceField::Text { capture: 0, value: "prefix".into() });
        }
        fields.push(RuntimeSourceField::Value { path: vec![8] });
        let make = || DynamicValue::Source {
            source: RuntimeSource::new(RuntimeSourceNode {
                origin: origin(SourceSpan::default()),
                kind: RuntimeSourceKind::Action {
                    head: RuntimeSourceHead::Constructor(ConstructorId(5)),
                    arguments: vec![],
                    fields: fields.clone(),
                    reduction: None,
                    native_value: None,
                },
            }),
            projection: RuntimeSourceProjection::Syntax,
        };
        let value = make();
        let other = make();
        assert_eq!(value, value);
        assert_eq!(value, other);
        assert_eq!(hash(&value), hash(&other));
        assert!(matches!(
            value.semantic_key(),
            Err(crate::DynamicValueEncodingError::SourceView(
                RuntimeSourceViewError::MissingArgument
            ))
        ));
        assert!(matches!(
            DynamicValue::collection(CollectionKind::List, vec![value.clone()]),
            Err(crate::DynamicCollectionError::SourceView(
                RuntimeSourceViewError::MissingArgument
            ))
        ));
        assert!(matches!(
            DynamicValue::collection(CollectionKind::Bag, vec![value]),
            Err(crate::DynamicCollectionError::SourceView(
                RuntimeSourceViewError::MissingArgument
            ))
        ));
        let valid = DynamicValue::Term(Box::new(DynamicTerm {
            category: CategoryId(1),
            constructor: ConstructorId(5),
            span: SourceSpan::default(),
            fields: if late {
                vec![DynamicValue::Text("prefix".into())]
            } else {
                vec![]
            },
        }));
        assert_ne!(valid, other);
    }
}

#[test]
fn legacy_semantic_bytes_stay_exact_with_source_wrappers() {
    #[derive(serde::Serialize)]
    enum LegacyNode {
        Term {
            category: CategoryId,
            constructor: ConstructorId,
            children: u32,
        },
        TemplateHole {
            id: u32,
            category: CategoryId,
        },
        Sequence(u32),
        Collection {
            kind: CollectionKind,
            children: u32,
        },
        Text(String),
        Integer(i128),
        Boolean(bool),
        Bytes(Vec<u8>),
        Unit,
        BigInt(Vec<u8>),
        BigRat {
            numerator: Vec<u8>,
            denominator: Vec<u8>,
        },
        FixedPoint {
            unscaled: Vec<u8>,
            scale: u32,
        },
    }
    #[derive(serde::Serialize)]
    struct Legacy {
        version: u8,
        nodes: Vec<LegacyNode>,
    }
    let plain = DynamicValue::Sequence(vec![
        term(7, SourceSpan { start: 4, end: 8 }),
        DynamicValue::TemplateHole { id: 2, category: CategoryId(1) },
        DynamicValue::Collection {
            kind: CollectionKind::List,
            entries: vec![],
        },
        DynamicValue::Text("text".into()),
        DynamicValue::Boolean(true),
        DynamicValue::Bytes(vec![1, 3]),
        DynamicValue::Unit,
        DynamicValue::BigInt(vec![2]),
        DynamicValue::BigRat { numerator: vec![1], denominator: vec![2] },
        DynamicValue::FixedPoint { unscaled: vec![3], scale: 4 },
    ]);
    let expected = postcard::to_allocvec(&Legacy {
        version: 1,
        nodes: vec![
            LegacyNode::Sequence(10),
            LegacyNode::Term {
                category: CategoryId(1),
                constructor: ConstructorId(4),
                children: 1,
            },
            LegacyNode::Integer(7),
            LegacyNode::TemplateHole { id: 2, category: CategoryId(1) },
            LegacyNode::Collection { kind: CollectionKind::List, children: 0 },
            LegacyNode::Text("text".into()),
            LegacyNode::Boolean(true),
            LegacyNode::Bytes(vec![1, 3]),
            LegacyNode::Unit,
            LegacyNode::BigInt(vec![2]),
            LegacyNode::BigRat { numerator: vec![1], denominator: vec![2] },
            LegacyNode::FixedPoint { unscaled: vec![3], scale: 4 },
        ],
    })
    .unwrap();
    assert_eq!(plain.semantic_key().unwrap(), expected);
    let source = wrapped(plain.clone());
    assert_eq!(source.semantic_key().unwrap(), expected);
    assert_eq!(source, plain);
    assert_eq!(hash(&source), hash(&plain));
    assert!(postcard::to_allocvec(&plain).is_ok());
    assert!(postcard::to_allocvec(&source).is_err());
}

#[test]
fn mixed_heap_counts_retained_action_storage_and_shared_diamonds_once() {
    let mut text = String::with_capacity(41);
    text.push_str("leaf");
    let mut bytes = Vec::with_capacity(29);
    bytes.extend([1, 2, 3]);
    let leaf_weight = node_charge() + text.capacity() + bytes.capacity();
    let child = leaf(DynamicValue::Text(text), DynamicValue::Bytes(bytes));
    let weak = Arc::downgrade(child.0.as_ref().unwrap());
    let variable = FreeVar::fresh_named("binder".to_owned());
    let mut names = Vec::with_capacity(3);
    names.push("binder".to_owned());
    let mut variables = Vec::with_capacity(4);
    variables.push(variable);
    let mut raw_values = Vec::with_capacity(5);
    raw_values.extend([
        DynamicValue::Source {
            source: child.clone(),
            projection: RuntimeSourceProjection::Syntax,
        },
        DynamicValue::Source {
            source: child.clone(),
            projection: RuntimeSourceProjection::Value,
        },
    ]);
    let raw_weight = raw_values.capacity() * std::mem::size_of::<DynamicValue>();
    let mut first_input = Vec::with_capacity(4);
    first_input.push(0);
    let mut second_input = Vec::with_capacity(6);
    second_input.push(1);
    let mut input_paths = Vec::with_capacity(5);
    input_paths.extend([first_input, second_input]);
    let mut capture = Vec::with_capacity(7);
    capture.push(2);
    let mut capture_paths = Vec::with_capacity(3);
    capture_paths.push(capture);
    let mut reduction_fields = Vec::with_capacity(10);
    reduction_fields.extend([
        FieldSource::Input(1),
        FieldSource::Input(0),
        FieldSource::Input(1),
        FieldSource::Text(0),
        FieldSource::EmptySequence,
        FieldSource::Unit,
    ]);
    let reduction_weight = (input_paths.capacity() + capture_paths.capacity())
        * std::mem::size_of::<Vec<usize>>()
        + input_paths
            .iter()
            .chain(&capture_paths)
            .map(|path| path.capacity())
            .sum::<usize>()
            * std::mem::size_of::<usize>()
        + reduction_fields.capacity() * std::mem::size_of::<FieldSource>();
    let reduction = RuntimeSourceReduction {
        input_paths,
        capture_paths,
        fields: reduction_fields,
    };
    let mut arguments = Vec::with_capacity(7);
    arguments.push(RuntimeSourceArgument {
        path: vec![0],
        payload: RuntimeSourcePayload::Term(child.clone()),
    });
    arguments.push(RuntimeSourceArgument {
        path: vec![1],
        payload: RuntimeSourcePayload::Binder {
            names,
            variables,
            depth: 0,
            raw: Some(DynamicValue::Sequence(raw_values)),
        },
    });
    arguments.push(RuntimeSourceArgument {
        path: vec![2],
        payload: RuntimeSourcePayload::Text {
            text: "token".into(),
            identifier: false,
            position: 7,
            occurrence: None,
        },
    });
    arguments.push(RuntimeSourceArgument {
        path: vec![3],
        payload: RuntimeSourcePayload::Optional { present: false },
    });
    let fields = vec![
        RuntimeSourceField::Value { path: vec![0] },
        RuntimeSourceField::Scope {
            binder: vec![1],
            body: vec![0],
            multiple: false,
            optional: false,
        },
        RuntimeSourceField::Text { capture: 0, value: "capture".into() },
        RuntimeSourceField::EmptySequence,
        RuntimeSourceField::Unit,
    ];
    let mut local_weight = node_charge()
        + raw_weight
        + reduction_weight
        + arguments.capacity() * std::mem::size_of::<RuntimeSourceArgument>()
        + fields.capacity() * std::mem::size_of::<RuntimeSourceField>();
    local_weight += arguments
        .iter()
        .map(|argument| argument.path.capacity() * std::mem::size_of::<usize>())
        .sum::<usize>();
    let RuntimeSourcePayload::Binder { names, variables, .. } = &arguments[1].payload else {
        unreachable!()
    };
    local_weight += names.capacity() * std::mem::size_of::<String>()
        + variables.capacity() * std::mem::size_of::<FreeVar<String>>()
        + names[0].capacity()
        + variables[0].pretty_name.as_ref().unwrap().capacity();
    let RuntimeSourcePayload::Text { text, .. } = &arguments[2].payload else {
        unreachable!()
    };
    local_weight += text.capacity();
    let RuntimeSourceField::Value { path } = &fields[0] else {
        unreachable!()
    };
    local_weight += path.capacity() * std::mem::size_of::<usize>();
    let RuntimeSourceField::Scope { binder, body, .. } = &fields[1] else {
        unreachable!()
    };
    local_weight += (binder.capacity() + body.capacity()) * std::mem::size_of::<usize>();
    let RuntimeSourceField::Text { value, .. } = &fields[2] else {
        unreachable!()
    };
    local_weight += value.capacity();
    let action = RuntimeSource::new(RuntimeSourceNode {
        origin: origin(SourceSpan::default()),
        kind: RuntimeSourceKind::Action {
            head: RuntimeSourceHead::Constructor(ConstructorId(4)),
            arguments,
            fields,
            reduction: Some(reduction),
            native_value: Some(DynamicValue::Source {
                source: child.clone(),
                projection: RuntimeSourceProjection::Value,
            }),
        },
    });
    let mut items = Vec::with_capacity(6);
    items.extend([action.clone(), child.clone(), action.clone()]);
    let syntax_order = vec![0, 1, 2];
    let value_order = vec![2, 0, 1];
    let collection_weight = node_charge()
        + items.capacity() * std::mem::size_of::<RuntimeSource>()
        + (syntax_order.capacity() + value_order.capacity()) * std::mem::size_of::<usize>();
    let collection = RuntimeSource::new(RuntimeSourceNode {
        origin: origin(SourceSpan::default()),
        kind: RuntimeSourceKind::Collection {
            kind: CollectionKind::Bag,
            items,
            syntax_order,
            value_order,
        },
    });
    let expected = leaf_weight + local_weight + collection_weight;
    assert_eq!(collection.retained_heap_weight(), expected);
    let mut heap = RetainedHeap::new();
    heap.add_source(&collection);
    heap.add_source(&action);
    heap.add_source(&child);
    assert_eq!(heap.finish(), expected);
    drop(collection);
    drop(action);
    assert!(weak.upgrade().is_some());
    drop(child);
    assert!(weak.upgrade().is_none());
}
