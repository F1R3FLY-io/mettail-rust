proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn indexed_string_lowering_keeps_physical_segments(a in any::<bool>(), b in any::<bool>(), arity in 0usize..5) {
        let value = fields(a, b, arity, &Term::Z);
        let mut graph = dovetail::egraph::EGraph::new();
        let root = __mettail_dovetail_add_case(&mut graph, &value);
        let node = &graph.nodes(root)[0];
        prop_assert_eq!(node.children.len(), 3 + usize::from(a) + usize::from(b));
        let first = &graph.nodes(node.children[0])[0];
        prop_assert_eq!(&first.op, if a { "ScopeConsumers::Case::Fields::binder::arity::1" } else { "ScopeConsumers::Case::Fields::field0::None" });
        let last_start = 2 + usize::from(a);
        let last = &graph.nodes(node.children[last_start])[0];
        let expected = if b { format!("ScopeConsumers::Case::Fields::binder::arity::{arity}") } else { "ScopeConsumers::Case::Fields::field2::None".to_owned() };
        prop_assert_eq!(&last.op, &expected);
    }
    #[test]
    fn indexed_string_selected_body_uses_declared_category(a in any::<bool>(), b in any::<bool>(), arity in 0usize..5) {
        let value = Case::Prefix(a.then(|| single(Term::Z)), b.then(|| multiple(Term::Z, arity)), single(Term::S(Arc::new(Term::Z))));
        let mut graph = dovetail::egraph::EGraph::new();
        let root = __mettail_dovetail_add_case(&mut graph, &value);
        let node = &graph.nodes(root)[0];
        prop_assert_eq!(node.children.len(), 4 + usize::from(a) + usize::from(b));
        let selected = &graph.nodes(*node.children.last().unwrap())[0];
        prop_assert_eq!(&selected.op, "ScopeConsumers::Term::S");
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn indexed_string_required_fields_keep_arity_and_body_category(arity in 0usize..6, depth in 0usize..8) {
        let mut graph = dovetail::egraph::EGraph::new();
        let single = string_required_single(&mut graph, &single(body(depth, false)));
        prop_assert_eq!(single.len(), 2);
        prop_assert_eq!(&graph.nodes(single[0])[0].op, "ScopeConsumers::Case::Fields::binder::arity::1");
        let expected_body = if depth == 0 { "ScopeConsumers::Term::Z" } else { "ScopeConsumers::Term::S" };
        prop_assert_eq!(&graph.nodes(single[1])[0].op, expected_body);
        let multiple = string_required_multiple(&mut graph, &multiple(body(depth, false), arity));
        prop_assert_eq!(multiple.len(), 2);
        prop_assert_eq!(&graph.nodes(multiple[0])[0].op, &format!("ScopeConsumers::Case::Fields::binder::arity::{arity}"));
        prop_assert_eq!(&graph.nodes(multiple[1])[0].op, expected_body);
    }
}
