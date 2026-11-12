proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn indexed_required_normalization_preserves_patterns_and_result_intervals(
        depth in 0usize..12, arity in 0usize..6, offset in 0usize..8, free in any::<bool>()
    ) {
        let single = single(body(depth, free));
        for normalize in [normalize_ordinary_required_single, normalize_tagged_required_single,
            normalize_shared_required_single, normalize_fused_required_single] {
            let normalized = normalize(&single, offset);
            prop_assert_eq!(normalized.as_ref(), Some(&single));
        }
        let multiple = multiple(body(depth, free), arity);
        for normalize in [normalize_ordinary_required_multiple, normalize_tagged_required_multiple,
            normalize_shared_required_multiple, normalize_fused_required_multiple] {
            let normalized = normalize(&multiple, offset);
            prop_assert_eq!(normalized.as_ref(), Some(&multiple));
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn indexed_normalization_retains_bound_coordinates(outer in 0u32..8, arity in 1usize..6, index in 0u32..12) {
        let term = bound_term(outer, index % arity as u32);
        let source = multiple(term, arity);
        for normalize in [normalize_ordinary_required_multiple, normalize_tagged_required_multiple,
            normalize_shared_required_multiple, normalize_fused_required_multiple] {
            let normalized = normalize(&source, 3);
            prop_assert_eq!(normalized.as_ref(), Some(&source));
        }
        let value = Case::Fields(Some(single(bound_term(outer, 0))), Arc::new(Term::Z), Some(source));
        prop_assert_eq!(value.normalize(), value);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn indexed_optional_normalization_uses_exact_distinct_slots(a in any::<bool>(), b in any::<bool>(), offset in 0usize..8, arity in 0usize..6, depth in 0usize..8) {
        let first = a.then(|| single(body(depth, false)));
        let last = b.then(|| multiple(body(depth + 1, true), arity));
        let (new_first, new_last, slots, tasks) = normalize_optional_pair(&first, &last, offset);
        prop_assert_eq!(new_first, first);
        prop_assert_eq!(new_last, last);
        prop_assert_eq!(slots, usize::from(a) + usize::from(b));
        prop_assert_eq!(tasks, slots);
    }
}
