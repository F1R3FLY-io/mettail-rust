macro_rules! check_required_identity {
    ($left:expr, $right:expr, $eq:ident, $cmp:ident, $checked_eq:ident, $checked_cmp:ident, $hash:ident, $checked_hash:ident, $expected_order:expr) => {{
        let left = $left;
        let right = $right;
        prop_assert_eq!($eq(left, right), left == right);
        prop_assert_eq!($cmp(left, right), $expected_order);
        prop_assert_eq!(
            $checked_eq(left, right, &mut |_, _| Ok::<_, ()>(())).unwrap(),
            left == right
        );
        prop_assert_eq!(
            $checked_cmp(left, right, &mut |_, _| Ok::<_, ()>(())).unwrap(),
            $expected_order
        );
        let mut actual = Stream::default();
        $hash(left, &mut actual);
        let mut expected = Stream::default();
        left.hash(&mut expected);
        prop_assert_eq!(actual, expected);
        let mut checked = mettail_runtime::CheckedFxHasher::default();
        $checked_hash(left, &mut checked, &mut |_, _| Ok::<_, ()>(())).unwrap();
        let mut ordinary = mettail_runtime::CheckedFxHasher::default();
        left.hash(&mut ordinary);
        prop_assert_eq!(checked.finish(), ordinary.finish());
        prop_assert!($checked_eq(left, right, &mut |_, _| Err::<(), _>(())).is_err());
        prop_assert!($checked_cmp(left, right, &mut |_, _| Err::<(), _>(())).is_err());
        prop_assert!($checked_hash(left, &mut checked, &mut |_, _| Err::<(), _>(())).is_err());
    }};
}
proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn indexed_required_identity_matches_existing_scope_operations(
        left_depth in 0usize..12, right_depth in 0usize..12,
        left_arity in 0usize..6, right_arity in 0usize..6, same_pattern in any::<bool>()
    ) {
        let left = single(body(left_depth, false));
        let right = Scope::from_parts_unsafe(
            if same_pattern { left.inner().unsafe_pattern.clone() } else { pattern() },
            Arc::new(body(right_depth, false)),
        );
        check_required_identity!(&left, &right, ordinary_eq_required_single, ordinary_cmp_required_single,
            checked_eq_required_single, checked_cmp_required_single, hash_ordinary_required_single, hash_checked_required_single, left.cmp(&right));
        let left = multiple(body(left_depth, false), left_arity);
        let right = Scope::from_parts_unsafe(
            if same_pattern { left.inner().unsafe_pattern.clone() } else { (0..right_arity).map(|_| pattern()).collect() },
            Arc::new(body(right_depth, false)),
        );
        check_required_identity!(&left, &right, ordinary_eq_required_multiple, ordinary_cmp_required_multiple,
            checked_eq_required_multiple, checked_cmp_required_multiple, hash_ordinary_required_multiple, hash_checked_required_multiple, Case::MultiPrefix(None, None, left.clone()).cmp(&Case::MultiPrefix(None, None, right.clone())));
    }
    #[test]
    fn indexed_required_semantic_stream_is_arity_then_body(depth in 0usize..12, arity in 0usize..6, free in any::<bool>()) {
        let single = single(body(depth, free));
        let mut actual = Stream::default();
        semantic_required_single(&single, &mut actual);
        let mut expected = Stream::default();
        1usize.hash(&mut expected);
        single.inner().unsafe_body.semantic_hash(&mut expected);
        prop_assert_eq!(actual, expected);
        let multiple = multiple(body(depth, free), arity);
        let mut actual = Stream::default();
        semantic_required_multiple(&multiple, &mut actual);
        let mut expected = Stream::default();
        arity.hash(&mut expected);
        multiple.inner().unsafe_body.semantic_hash(&mut expected);
        prop_assert_eq!(actual, expected);
    }
    #[test]
    fn indexed_hash_controls_distinguish_presence_from_scope_access(arity in 0usize..6, present in any::<bool>()) {
        let single = single(Term::Z);
        let multiple = multiple(Term::Z, arity);
        let accept = &mut |_, _| Ok::<_, ()>(());
        prop_assert_eq!(hash_controls_required_single(&single, accept).unwrap().base_work(), 3);
        prop_assert_eq!(hash_controls_required_multiple(&multiple, accept).unwrap().base_work(), 3);
        let expected = if present { 4 } else { 2 };
        prop_assert_eq!(hash_controls_optional_single(&present.then_some(single), accept).unwrap().base_work(), expected);
        prop_assert_eq!(hash_controls_optional_multiple(&present.then_some(multiple), accept).unwrap().base_work(), expected);
    }
}
