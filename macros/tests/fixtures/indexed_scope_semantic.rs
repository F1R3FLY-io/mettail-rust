type Node = dovetail::extract::Derivation<ScopeConsumersDovetailOp, rigail::TropicalWeight>;
fn lower(value: &Case) -> std::rc::Rc<Node> {
    let mut graph = dovetail::egraph::EGraph::new();
    let root = __mettail_dovetail_add_case(&mut graph, value);
    let mut extractor =
        dovetail::extract::Extractor::new(&graph, |_| rigail::TropicalWeight::one());
    let mut stream = extractor.derivations(root);
    let dovetail::extract::ExtractionStep::Item(result) = stream.next_checked() else {
        panic!("lowered value has a derivation")
    };
    assert!(matches!(
        stream.next_checked(),
        dovetail::extract::ExtractionStep::Done(
            dovetail::extract::ExtractionCompleteness::Complete
        )
    ));
    result
}
fn changed(
    node: &Node,
    op: ScopeConsumersDovetailOp,
    children: Vec<std::rc::Rc<Node>>,
) -> std::rc::Rc<Node> {
    let key = dovetail::key::ContentKey::tree(
        &op,
        children.iter().map(|child| child.key.clone()).collect(),
    );
    std::rc::Rc::new(Node {
        op,
        children,
        class: node.class,
        weight: node.weight.clone(),
        key,
    })
}
proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn indexed_semantic_round_trip_keeps_scope_segments(a in any::<bool>(), b in any::<bool>(), arity in 0usize..5, depth in 0usize..7) {
        let value = fields(a, b, arity, &body(depth, true));
        let node = lower(&value);
        prop_assert_eq!(node.children.len(), 3 + usize::from(a) + usize::from(b));
        let rebuilt = __mettail_dovetail_build_case_d(&node).unwrap();
        prop_assert_eq!(semantic(&rebuilt), semantic(&value));
        let Case::Fields(first, term, last) = rebuilt else { panic!("field constructor") };
        let Case::Fields(original_first, original_term, original_last) = value else { unreachable!() };
        prop_assert_eq!(term, original_term);
        prop_assert_eq!(first.is_some(), a);
        prop_assert_eq!(last.is_some(), b);
        if let (Some(first), Some(original)) = (first, original_first) {
            prop_assert_eq!(&first.inner().unsafe_body, &original.inner().unsafe_body);
        }
        if let (Some(last), Some(original)) = (last, original_last) {
            prop_assert_eq!(last.inner().unsafe_pattern.len(), arity);
            prop_assert_eq!(&last.inner().unsafe_body, &original.inner().unsafe_body);
        }
    }
    #[test]
    fn indexed_semantic_prefixes_keep_selected_scope_mode(a in any::<bool>(), b in any::<bool>(), arity in 0usize..5) {
        let left = a.then(|| single(Term::Z));
        let right = b.then(|| multiple(Term::S(Arc::new(Term::Z)), arity));
        let selected = single(body(2, true));
        let value = Case::Prefix(left.clone(), right.clone(), selected);
        let rebuilt = __mettail_dovetail_build_case_d(&lower(&value)).unwrap();
        prop_assert_eq!(semantic(&rebuilt), semantic(&value));
        let value = Case::MultiPrefix(left, right, multiple(body(3, true), arity));
        let rebuilt = __mettail_dovetail_build_case_d(&lower(&value)).unwrap();
        prop_assert_eq!(semantic(&rebuilt), semantic(&value));
        let Case::MultiPrefix(_, _, selected) = rebuilt else { panic!("multiple binder constructor") };
        prop_assert_eq!(selected.inner().unsafe_pattern.len(), arity);
    }
}
#[test]
fn indexed_semantic_inverse_rejects_malformed_scope_segments() {
    let node = lower(&Case::Maybe(Some(single(Term::Z))));
    assert_eq!(node.children.len(), 2);
    let marker = &node.children[0];
    let body = &node.children[1];
    let bad_arity = changed(marker, ScopeConsumersDovetailOp::BinderArity(2), vec![]);
    let childful_marker = changed(marker, marker.op.clone(), vec![body.clone()]);
    let wrong_absence = changed(marker, ScopeConsumersDovetailOp::FieldNone(1), vec![]);
    let childful_absence =
        changed(marker, ScopeConsumersDovetailOp::FieldNone(0), vec![body.clone()]);
    let wrong_body = lower(&Case::Empty);
    for children in [
        vec![bad_arity, body.clone()],
        vec![childful_marker, body.clone()],
        vec![wrong_absence],
        vec![childful_absence],
        vec![marker.clone()],
        vec![marker.clone(), body.clone(), body.clone()],
        vec![marker.clone(), wrong_body],
    ] {
        let malformed = changed(&node, node.op.clone(), children);
        assert!(__mettail_dovetail_build_case_d(&malformed).is_none());
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn indexed_required_semantic_segments_preserve_body_and_declared_mode(depth in 0usize..9, arity in 0usize..6) {
        let source = single(body(depth, true));
        let children = lower_required_single(&source);
        prop_assert_eq!(children.len(), 2);
        prop_assert!(matches!(children[0].op, ScopeConsumersDovetailOp::BinderArity(1)));
        let rebuilt = inverse_required_single(&children).unwrap();
        prop_assert_eq!(&rebuilt.inner().unsafe_body, &source.inner().unsafe_body);
        let source = multiple(body(depth, true), arity);
        let children = lower_required_multiple(&source);
        prop_assert_eq!(children.len(), 2);
        prop_assert!(matches!(children[0].op, ScopeConsumersDovetailOp::BinderArity(n) if n as usize == arity));
        let rebuilt = inverse_required_multiple(&children).unwrap();
        prop_assert_eq!(&rebuilt.inner().unsafe_body, &source.inner().unsafe_body);
        prop_assert_eq!(rebuilt.inner().unsafe_pattern.len(), arity);
        let absent = changed(&children[0], ScopeConsumersDovetailOp::FieldNone(2), vec![]);
        prop_assert!(inverse_required_multiple(&[absent]).is_none());
        prop_assert!(inverse_required_multiple(&children[..1]).is_none());
        let mut extra = children.clone();
        extra.push(children[1].clone());
        prop_assert!(inverse_required_multiple(&extra).is_none());
    }
    #[test]
    fn indexed_semantic_sequence_neighbors_keep_their_positions(present in any::<bool>(), length in 0usize..8) {
        let source = Case::ScopeSequence(present.then(|| single(body(2, false))),
            (0..length).map(|depth| body(depth, false)).collect(), single(body(3, true)));
        let rebuilt = __mettail_dovetail_build_case_d(&lower(&source)).unwrap();
        prop_assert_eq!(semantic(&rebuilt), semantic(&source));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn indexed_semantic_readback_retains_bound_coordinates(outer in 0u32..8, arity in 1usize..6, index in 0u32..12) {
        let source = multiple(bound_term(outer, index % arity as u32), arity);
        let rebuilt = inverse_required_multiple(&lower_required_multiple(&source)).unwrap();
        prop_assert_eq!(&rebuilt.inner().unsafe_body, &source.inner().unsafe_body);
        let value = Case::Fields(Some(single(bound_term(outer, 0))), Arc::new(Term::Z), Some(source));
        let rebuilt = __mettail_dovetail_build_case_d(&lower(&value)).unwrap();
        prop_assert_eq!(semantic(&rebuilt), semantic(&value));
    }
}
