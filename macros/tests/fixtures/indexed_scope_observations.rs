macro_rules! check_scope_source {
    ($emit:ident, $source:expr, $body:expr, $requests:expr) => {{
        let expected: Option<&Term> = $body;
        let expected_requests: &[(usize, usize)] = $requests;
        let mut stack = Vec::new();
        let mut requests = Vec::new();
        $emit(&mut stack, $source, &mut |work, units| {
            requests.push((work, units));
            Ok::<_, usize>(())
        })
        .unwrap();
        prop_assert_eq!(&requests, expected_requests);
        prop_assert_eq!(stack.len(), usize::from(expected.is_some()));
        if let Some(body) = expected {
            let task = stack.pop().unwrap();
            let SourceTask::Term(child, role) = &task else {
                panic!("body category")
            };
            prop_assert!(std::ptr::eq(*child, body));
            prop_assert_eq!(*role, 18);
            let trace = Trace(std::cell::RefCell::new(Vec::new()));
            check_source_worklist(task, &trace, &mut |_, _| Ok::<_, usize>(())).unwrap();
            let mut expected_trace = vec!["S".to_owned(); body.term_depth() as usize];
            expected_trace.push("Z".to_owned());
            prop_assert_eq!(trace.0.into_inner(), expected_trace);
        }
        for denied in 0..expected_requests.len() {
            let mut stack = Vec::new();
            let mut calls = 0usize;
            let result = $emit(&mut stack, $source, &mut |_, _| {
                let current = calls;
                calls += 1;
                if current == denied {
                    Err(denied)
                } else {
                    Ok(())
                }
            });
            prop_assert!(result.is_err());
            prop_assert_eq!(calls, denied + 1);
            prop_assert!(stack.is_empty());
        }
    }};
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn indexed_required_observations_keep_body_distance_and_pattern(
        depth in 0usize..12, distance in 0u32..12, arity in 0usize..6, free in any::<bool>()
    ) {
        let single = single(body(depth, free));
        let multiple = multiple(body(depth, free), arity);
        prop_assert_eq!(depth_required_single(&single, distance), distance + depth as u32);
        prop_assert_eq!(depth_required_multiple(&multiple, distance), distance + depth as u32);
        prop_assert_eq!(ground_required_single(&single), !free);
        prop_assert_eq!(ground_required_multiple(&multiple), !free);
        prop_assert_eq!(format!("{:?}", RequiredSingleDebug(&single)), format!("{:?}", scope_debug(&single)));
        prop_assert_eq!(format!("{:#?}", RequiredSingleDebug(&single)), format!("{:#?}", scope_debug(&single)));
        prop_assert_eq!(format!("{:?}", RequiredMultipleDebug(&multiple)), format!("{:?}", scope_debug(&multiple)));
        prop_assert_eq!(format!("{:#?}", RequiredMultipleDebug(&multiple)), format!("{:#?}", scope_debug(&multiple)));
    }
    #[test]
    fn indexed_source_fields_preserve_roles_charges_and_refusal(
        depth in 0usize..12, arity in 0usize..6, present in any::<bool>()
    ) {
        let single = single(body(depth, false));
        let multiple = multiple(body(depth + 1, false), arity);
        let required = &[(2, 4), (1, 0), (3, 4)];
        check_scope_source!(source_required_single, &single, Some(single.inner().unsafe_body.as_ref()), required);
        check_scope_source!(source_required_multiple, &multiple, Some(multiple.inner().unsafe_body.as_ref()), required);
        let single = present.then_some(single);
        let multiple = present.then_some(multiple);
        let optional: &[(usize, usize)] = if present {
            &[(2, 4), (1, 0), (1, 0), (3, 4)]
        } else {
            &[(2, 4), (1, 0)]
        };
        check_scope_source!(source_optional_single, &single, single.as_ref().map(|s| s.inner().unsafe_body.as_ref()), optional);
        check_scope_source!(source_optional_multiple, &multiple, multiple.as_ref().map(|s| s.inner().unsafe_body.as_ref()), optional);
    }
}
