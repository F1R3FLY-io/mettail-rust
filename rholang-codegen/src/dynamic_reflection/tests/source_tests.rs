use super::super::*;
use crate::reflected_codec::ReflectedCodecBudget;
use mettail_grammar_core::{
    CategoryId, ConstructorId, DynamicTerm, FieldSource, Production, ProductionId, ReductionPlan,
    RuntimeSource, RuntimeSourceArgument, RuntimeSourceField, RuntimeSourceHead, RuntimeSourceKind,
    RuntimeSourceNode, RuntimeSourceOrigin, RuntimeSourcePayload, RuntimeSourceProjection,
    RuntimeSourceReduction, SourceSpan,
};
use proptest::prelude::*;

fn core() -> GrammarCoreV1 {
    let mut core = GrammarCoreV1::new("RawReflection");
    core.productions.push(Production {
        authored: None,
        id: ProductionId(0),
        constructor: ConstructorId(0),
        label: "Node".into(),
        result: CategoryId(0),
        syntax: Vec::new(),
        precedence: Default::default(),
        classification: Default::default(),
        reduction: 0,
        provenance: None,
    });
    core
}

fn origin() -> RuntimeSourceOrigin {
    RuntimeSourceOrigin {
        grammar_fingerprint: [7; 32],
        category: CategoryId(0),
        engine_category: 0,
        engine_rule: Some(0),
        production: Some(ProductionId(0)),
        authored: None,
        span: SourceSpan { start: 3, end: 9 },
    }
}

fn leaf(syntax: DynamicValue, value: DynamicValue) -> RuntimeSource {
    RuntimeSource::new(RuntimeSourceNode {
        origin: origin(),
        kind: RuntimeSourceKind::Leaf { syntax, value },
    })
}

fn plan(input_arity: u16, fields: Vec<FieldSource>) -> ReductionPlan {
    ReductionPlan {
        output_category: CategoryId(0),
        constructor: ConstructorId(0),
        input_arity,
        fields,
        evaluation: None,
        evaluation_mode: None,
        tier: None,
    }
}

fn action(
    arguments: Vec<RuntimeSourceArgument>,
    input_paths: Vec<Vec<usize>>,
    capture_paths: Vec<Vec<usize>>,
    fields: Vec<FieldSource>,
) -> RuntimeSource {
    RuntimeSource::new(RuntimeSourceNode {
        origin: origin(),
        kind: RuntimeSourceKind::Action {
            head: RuntimeSourceHead::Constructor(ConstructorId(0)),
            arguments,
            fields: vec![RuntimeSourceField::Unit],
            native_value: None,
            reduction: Some(RuntimeSourceReduction { input_paths, capture_paths, fields }),
        },
    })
}

fn source_value(source: RuntimeSource, projection: RuntimeSourceProjection) -> DynamicValue {
    DynamicValue::Source { source, projection }
}

fn concrete(plan: &ReductionPlan, inputs: &[DynamicValue], text: &str) -> DynamicValue {
    DynamicValue::Term(Box::new(
        plan.apply(inputs, &[text.to_owned()], origin().span)
            .unwrap(),
    ))
}

fn capture(path: Vec<usize>, text: &str) -> RuntimeSourceArgument {
    RuntimeSourceArgument {
        path,
        payload: RuntimeSourcePayload::Text {
            text: text.to_owned(),
            identifier: false,
            position: 4,
            occurrence: Some(0),
        },
    }
}

fn fixture(
    number: i16,
    text: &str,
    present: bool,
    reverse: bool,
    category: u32,
) -> (RuntimeSource, DynamicValue, DynamicValue) {
    let hole0 = DynamicValue::TemplateHole { id: 0, category: CategoryId(category) };
    let hole1 = DynamicValue::TemplateHole {
        id: 1,
        category: CategoryId(category + 1),
    };
    let syntax_integer = DynamicValue::Integer(i128::from(number));
    let value_integer = DynamicValue::Integer(i128::from(number) + 20);
    let inner_plan = plan(
        2,
        vec![
            FieldSource::Input(1),
            FieldSource::Input(0),
            FieldSource::Input(1),
            FieldSource::Text(0),
        ],
    );
    let inner = action(
        vec![
            RuntimeSourceArgument {
                path: vec![0],
                payload: RuntimeSourcePayload::Term(leaf(hole0.clone(), hole0.clone())),
            },
            RuntimeSourceArgument {
                path: vec![1],
                payload: RuntimeSourcePayload::Term(leaf(
                    syntax_integer.clone(),
                    value_integer.clone(),
                )),
            },
            capture(vec![2], text),
        ],
        vec![vec![0], vec![1]],
        vec![vec![2]],
        inner_plan.fields.clone(),
    );
    let inner_syntax = concrete(&inner_plan, &[hole0.clone(), syntax_integer], text);
    let inner_value = concrete(&inner_plan, &[hole0, value_integer], text);
    let collection = |value| DynamicValue::Collection {
        kind: CollectionKind::List,
        entries: vec![DynamicValue::Boolean(value), DynamicValue::Text(text.to_owned())],
    };
    let mut arguments = vec![
        RuntimeSourceArgument {
            path: vec![0],
            payload: RuntimeSourcePayload::Term(inner),
        },
        RuntimeSourceArgument {
            path: vec![1],
            payload: RuntimeSourcePayload::Term(leaf(hole1.clone(), hole1.clone())),
        },
        RuntimeSourceArgument {
            path: vec![2],
            payload: RuntimeSourcePayload::Optional { present: true },
        },
        RuntimeSourceArgument {
            path: vec![2, 0],
            payload: RuntimeSourcePayload::Optional { present },
        },
        capture(vec![3], text),
    ];
    if present {
        arguments.push(RuntimeSourceArgument {
            path: vec![2, 0, 0],
            payload: RuntimeSourcePayload::Term(leaf(collection(false), collection(true))),
        });
    }
    let optional = |value| {
        DynamicValue::Sequence(vec![DynamicValue::Sequence(if present {
            vec![collection(value)]
        } else {
            Vec::new()
        })])
    };
    let mut fields = vec![
        FieldSource::Input(1),
        FieldSource::Input(0),
        FieldSource::Input(1),
        FieldSource::Input(2),
        FieldSource::Text(0),
        FieldSource::EmptySequence,
        FieldSource::Unit,
    ];
    if reverse {
        fields.reverse();
    }
    let outer_plan = plan(3, fields);
    let syntax = concrete(&outer_plan, &[inner_syntax, hole1.clone(), optional(false)], text);
    let value = concrete(&outer_plan, &[inner_value, hole1, optional(true)], text);
    let source = action(
        arguments,
        vec![vec![0], vec![1], vec![2, 0, 0]],
        vec![vec![3]],
        outer_plan.fields,
    );
    (source, syntax, value)
}

fn wrap(value: DynamicValue, mode: u8) -> DynamicValue {
    match mode {
        0 => value,
        1 => DynamicValue::Sequence(vec![DynamicValue::Unit, value]),
        2 => DynamicValue::Collection {
            kind: CollectionKind::List,
            entries: vec![value],
        },
        _ => DynamicValue::Term(Box::new(DynamicTerm {
            category: CategoryId(0),
            constructor: ConstructorId(0),
            fields: vec![DynamicValue::Text("prefix".into()), value],
            span: origin().span,
        })),
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Output {
    Holes(Vec<CategoryId>),
    Ground(GroundTerm),
}

struct Run {
    result: Result<Output, DynamicReflectionError>,
    work: u64,
    bytes: usize,
    polls: usize,
    requested: bool,
}

fn run(
    value: &DynamicValue,
    core: &GrammarCoreV1,
    names: &BTreeMap<u32, String>,
    holes: bool,
    prefix: u64,
    limit: u64,
    bytes: usize,
    cancel_at: Option<usize>,
) -> Run {
    let mut work = prefix;
    let mut polls = 0;
    let mut requested = false;
    let mut cancel = || {
        let stop = cancel_at.is_some_and(|at| polls >= at);
        polls += 1;
        requested |= stop;
        stop
    };
    let mut budget = ReflectedCodecBudget::new(&mut work, limit, bytes, &mut cancel);
    let result = if holes {
        dynamic_template_hole_categories_with_budget(value, names.len(), &mut budget)
            .map(Output::Holes)
    } else {
        dynamic_syntax_to_ground_term_with_budget(value, core, names, &mut budget)
            .map(Output::Ground)
    };
    let remaining = budget.finish();
    Run {
        result,
        work,
        bytes: bytes - remaining,
        polls,
        requested,
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn generated_raw_source_reflection_preserves_original_fields_and_holes(
        number in -100i16..100,
        text in "[a-z]{1,12}",
        present in any::<bool>(),
        reverse in any::<bool>(),
        category in 1u32..32,
        wrapper in 0u8..4,
    ) {
        let core = core();
        let names = BTreeMap::from([(0, format!("first-{text}")), (1, format!("second-{text}"))]);
        let (source, syntax, value) = fixture(number, &text, present, reverse, category);
        for (projection, expected) in [
            (RuntimeSourceProjection::ReductionSyntax, syntax),
            (RuntimeSourceProjection::ReductionValue, value),
        ] {
            let raw = wrap(source_value(source.clone(), projection), wrapper);
            let expected = wrap(expected, wrapper);
            let categories = dynamic_template_hole_categories(&expected, 2).unwrap();
            prop_assert_eq!(&categories, &vec![CategoryId(category), CategoryId(category + 1)]);
            let ground = dynamic_syntax_to_ground_term(&expected, &core, &names).unwrap();
            for (holes, expected) in [(true, Output::Holes(categories)), (false, Output::Ground(ground))] {
                let result = run(&raw, &core, &names, holes, 7, u64::MAX, usize::MAX, None);
                prop_assert_eq!(result.result, Ok(expected));
                prop_assert!(result.work > 7);
                prop_assert!(result.bytes > 0);
            }
            prop_assert_eq!(dynamic_template_hole_categories(&raw, 2), Err(DynamicReflectionError::SourceValuePublication));
            prop_assert_eq!(dynamic_syntax_to_ground_term(&raw, &core, &names), Err(DynamicReflectionError::SourceValuePublication));
        }
    }

    #[test]
    fn generated_raw_source_reflection_refuses_unpaid_or_malformed_output(
        number in -100i16..100,
        text in "[a-z]{1,12}",
        present in any::<bool>(),
        reverse in any::<bool>(),
        prefix in 0u64..20,
        value_projection in any::<bool>(),
    ) {
        let core = core();
        let names = BTreeMap::from([(0, "first".into()), (1, "second".into())]);
        let (source, syntax, value) = fixture(number, &text, present, reverse, 2);
        let projection = if value_projection { RuntimeSourceProjection::ReductionValue } else { RuntimeSourceProjection::ReductionSyntax };
        let expected = if value_projection { value } else { syntax };
        let raw = source_value(source, projection);
        for holes in [true, false] {
            let expected = if holes {
                Output::Holes(dynamic_template_hole_categories(&expected, 2).unwrap())
            } else {
                Output::Ground(dynamic_syntax_to_ground_term(&expected, &core, &names).unwrap())
            };
            let baseline = run(&raw, &core, &names, holes, prefix, u64::MAX, usize::MAX, None);
            prop_assert_eq!(&baseline.result, &Ok(expected));
            prop_assert!(baseline.work > prefix && baseline.bytes > 0 && baseline.polls > 1);
            let exact = run(&raw, &core, &names, holes, prefix, baseline.work, baseline.bytes, None);
            prop_assert_eq!(&exact.result, &baseline.result);
            prop_assert_eq!((exact.work, exact.bytes), (baseline.work, baseline.bytes));
            let work_cut = run(&raw, &core, &names, holes, prefix, baseline.work - 1, baseline.bytes, None);
            prop_assert_eq!(work_cut.result, Err(DynamicReflectionError::WorkLimit));
            prop_assert!(work_cut.work >= prefix && work_cut.work < baseline.work);
            let bytes_cut = run(&raw, &core, &names, holes, prefix, baseline.work, baseline.bytes - 1, None);
            prop_assert_eq!(bytes_cut.result, Err(DynamicReflectionError::PayloadByteLimit));
            prop_assert!(bytes_cut.bytes < baseline.bytes);
            let first = run(&raw, &core, &names, holes, prefix, u64::MAX, usize::MAX, Some(0));
            prop_assert_eq!(first.result, Err(DynamicReflectionError::Cancelled));
            prop_assert!(first.requested);
            prop_assert_eq!((first.work, first.bytes), (prefix, 0));
            let late = run(&raw, &core, &names, holes, prefix, u64::MAX, usize::MAX, Some(baseline.polls - 1));
            if late.requested {
                prop_assert_eq!(late.result, Err(DynamicReflectionError::Cancelled));
            } else {
                prop_assert_eq!(&late.result, &baseline.result);
            }
        }
        let no_names = BTreeMap::new();
        let bad_path = source_value(action(
            vec![RuntimeSourceArgument { path: vec![0], payload: RuntimeSourcePayload::Term(leaf(DynamicValue::Unit, DynamicValue::Unit)) }],
            vec![vec![99]], Vec::new(), vec![FieldSource::Unit, FieldSource::Input(0)],
        ), projection);
        for holes in [true, false] {
            let failed = run(&bad_path, &core, &no_names, holes, prefix, u64::MAX, usize::MAX, None);
            prop_assert_eq!(failed.result, Err(DynamicReflectionError::SourceValuePublication));
            prop_assert!(failed.work > prefix);
        }
        for selected in [RuntimeSourceProjection::Syntax, RuntimeSourceProjection::Value] {
            let selected = source_value(leaf(DynamicValue::Unit, DynamicValue::Unit), selected);
            let nested = DynamicValue::Sequence(vec![DynamicValue::Integer(i128::from(number)), selected.clone()]);
            let nested_raw = source_value(leaf(nested.clone(), nested.clone()), projection);
            for denied in [selected, nested, nested_raw] {
                for holes in [true, false] {
                    prop_assert_eq!(run(&denied, &core, &no_names, holes, prefix, u64::MAX, usize::MAX, None).result, Err(DynamicReflectionError::SourceValuePublication));
                }
            }
        }
        for head in [RuntimeSourceHead::Apply { domain: CategoryId(0) }, RuntimeSourceHead::MApply { domain: CategoryId(0) }, RuntimeSourceHead::Lam { domain: CategoryId(0) }, RuntimeSourceHead::MLam { domain: CategoryId(0) }] {
            let synthetic = source_value(RuntimeSource::new(RuntimeSourceNode {
                origin: origin(),
                kind: RuntimeSourceKind::Action { head, arguments: Vec::new(), fields: Vec::new(), native_value: None, reduction: None },
            }), projection);
            for holes in [true, false] {
                prop_assert_eq!(run(&synthetic, &core, &no_names, holes, prefix, u64::MAX, usize::MAX, None).result, Err(DynamicReflectionError::SourceValuePublication));
            }
        }
        let native = DynamicValue::NativeVariable { category: CategoryId(0), variable: mettail_grammar_core::native_variable::get_or_create_var(&text) };
        let native = source_value(leaf(native.clone(), native), projection);
        for holes in [true, false] {
            prop_assert_eq!(run(&native, &core, &no_names, holes, prefix, u64::MAX, usize::MAX, None).result, Err(DynamicReflectionError::NativeVariablePublication));
        }
        for (value, expected) in [
            (DynamicValue::Unit, DynamicReflectionError::MissingHole(0)),
            (DynamicValue::TemplateHole { id: 1, category: CategoryId(2) }, DynamicReflectionError::InvalidHoleId(1)),
            (DynamicValue::Sequence(vec![DynamicValue::TemplateHole { id: 0, category: CategoryId(2) }, DynamicValue::TemplateHole { id: 0, category: CategoryId(3) }]), DynamicReflectionError::HoleCategoryConflict(0)),
        ] {
            let raw = source_value(leaf(value.clone(), value), projection);
            let one_name = BTreeMap::from([(0, "hole".into())]);
            prop_assert_eq!(run(&raw, &core, &one_name, true, prefix, u64::MAX, usize::MAX, None).result, Err(expected));
        }
        let unknown = DynamicValue::TemplateHole { id: 0, category: CategoryId(2) };
        let unknown = source_value(leaf(unknown.clone(), unknown), projection);
        prop_assert_eq!(run(&unknown, &core, &no_names, false, prefix, u64::MAX, usize::MAX, None).result, Err(DynamicReflectionError::UnknownHole(0)));
    }
}
