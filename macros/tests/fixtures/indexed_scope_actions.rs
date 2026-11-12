fn term(value: Term) -> ActionArg {
    ActionArg::Term {
        value: Arc::new(value),
        type_name: std::any::type_name::<Term>(),
    }
}

fn binder_arg(names: Vec<String>) -> ActionArg {
    ActionArg::BinderScope(BinderHandle::new(names, 0))
}
fn names(prefix: &str, arity: usize) -> Vec<String> {
    (0..arity).map(|index| format!("{prefix}{index}")).collect()
}
fn body(tag: u32, names: &[String]) -> Term {
    let value = names.last().map_or(Term::Tag(tag), |name| {
        Term::Variable(OrdVar(Var::Free(mettail_runtime::get_or_create_var(name.clone()))))
    });
    Term::Pair(Arc::new(Term::Tag(tag)), Arc::new(value))
}

fn arguments(index: u16, present: bool, arity: usize, tag: u32) -> Vec<ActionArg> {
    let single = vec!["x".to_owned()];
    let many = names("xs", arity);
    let optional_single = vec!["y".to_owned()];
    let optional_many = names("ys", arity);
    let optional = ActionArg::Optional(present.then(|| {
        vec![
            binder_arg(optional_single.clone()),
            term(body(tag + 2, &optional_single)),
            binder_arg(optional_many.clone()),
            term(body(tag + 3, &optional_many)),
        ]
    }));
    if index == 0 {
        vec![
            term(Term::Tag(tag + 4)),
            binder_arg(single.clone()),
            term(body(tag, &single)),
            binder_arg(many.clone()),
            term(body(tag + 1, &many)),
            optional,
        ]
    } else {
        vec![
            optional,
            binder_arg(many.clone()),
            term(body(tag + 1, &many)),
            binder_arg(single.clone()),
            term(body(tag, &single)),
            term(Term::Tag(tag + 4)),
        ]
    }
}

fn invoke(index: u16, args: Vec<ActionArg>, collections: Vec<Vec<ActionArg>>) -> Option<Case> {
    SemanticBuilder::invoke_action(*entry(index), args, collections)
        .unwrap()
        .and_then(|result| result.into_term::<Case>())
}

fn fields(value: &Case) -> (&Single, &Arc<Term>, &Option<Multiple>, &Multiple, &Option<Single>) {
    match value {
        Case::Matrix(a, b, c, d, e) => (a, b, c, d, e),
        Case::Reverse(e, d, c, b, a) => (a, b, c, d, e),
        _ => panic!("matrix"),
    }
}

fn closed_body(value: &Term, tag: u32, arity: usize) {
    let Term::Pair(marker, variable) = value else {
        panic!("body")
    };
    assert_eq!(marker.as_ref(), &Term::Tag(tag));
    if arity == 0 {
        assert_eq!(variable.as_ref(), &Term::Tag(tag));
    } else {
        let Term::Variable(OrdVar(Var::Bound(variable))) = variable.as_ref() else {
            panic!("closed variable")
        };
        assert_eq!(variable.scope, moniker::ScopeOffset(0));
        assert_eq!(variable.binder, moniker::BinderIndex(arity as u32 - 1));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn scope_actions_preserve_source_pairing_and_arbitrary_storage_order(
        present in any::<bool>(), arity in 0usize..5, tag in 0u32..1000,
    ) {
        for index in [0,1] {
            let value = invoke(index, arguments(index, present, arity, tag), vec![]).unwrap();
            let (single, ordinary, optional_many, many, optional_single) = fields(&value);
            prop_assert_eq!(ordinary.as_ref(), &Term::Tag(tag+4));
            closed_body(single.unsafe_body(), tag, 1);
            closed_body(many.unsafe_body(), tag+1, arity);
            prop_assert_eq!(many.unsafe_pattern().len(), arity);
            prop_assert_eq!(optional_many.is_some(), present);
            prop_assert_eq!(optional_single.is_some(), present);
            if let Some(scope) = optional_many { prop_assert_eq!(scope.unsafe_pattern().len(), arity); closed_body(scope.unsafe_body(), tag+3, arity); }
            if let Some(scope) = optional_single { closed_body(scope.unsafe_body(), tag+2, 1); }
        }
    }

    #[test]
    fn nested_optional_scope_retains_capture_and_guard(outer in any::<bool>(), inner in any::<bool>(), tag in 0u32..1000) {
        let names = vec!["z".to_owned()];
        let predicate = mettail_runtime::BehavioralPred::RelationQuery { relation_name: "holds".into(), args: vec![], negated: false };
        let args = vec![ActionArg::Token { kind: mettail_prattail::automata::TokenKind::Ident, text: "label".into(), pos: 0, occurrence: None },
            ActionArg::Predicate(Arc::new(predicate.clone())),
            ActionArg::Optional(outer.then(|| vec![ActionArg::Optional(inner.then(|| vec![binder_arg(names.clone()), term(body(tag, &names))]))]))];
        let value = invoke(2, args, vec![]).unwrap();
        let Case::Nested(label, guard, scope) = value else { panic!("nested") };
        prop_assert_eq!(label, "label"); prop_assert_eq!(guard, predicate);
        prop_assert_eq!(scope.is_some(), outer && inner);
        if let Some(scope) = scope { closed_body(scope.unsafe_body(), tag, 1); }
    }

    #[test]
    fn scope_actions_require_equal_presence_across_independent_optional_groups(binder_present in any::<bool>(), body_present in any::<bool>(), tag in 0u32..1000) {
        let names = vec!["s".to_owned()];
        let args = vec![ActionArg::Optional(binder_present.then(|| vec![binder_arg(names.clone())])),
            ActionArg::Optional(body_present.then(|| vec![term(body(tag, &names))]))];
        let output = invoke(4, args, vec![]);
        prop_assert_eq!(output.is_some(), binder_present == body_present);
        if let Some(Case::Split(scope)) = output {
            prop_assert_eq!(scope.is_some(), binder_present);
            if let Some(scope) = scope { closed_body(scope.unsafe_body(), tag, 1); }
        }
    }

    #[test]
    fn scope_actions_keep_reverse_collection_drain_and_source_field_order(left in proptest::collection::vec(0u32..100, 0..8), right in proptest::collection::vec(100u32..200, 0..8)) {
        let names = vec!["c".to_owned()];
        let args = vec![ActionArg::CollectionId(0), binder_arg(names.clone()), term(body(7, &names)), ActionArg::CollectionId(1)];
        let collections = vec![left.iter().map(|value| term(Term::Tag(*value))).collect(), right.iter().map(|value| term(Term::Tag(*value))).collect()];
        let value = invoke(3, args, collections).unwrap();
        let Case::Collections(actual_left, actual_right, scope) = value else { panic!("collections") };
        prop_assert_eq!(actual_left, left.into_iter().map(Term::Tag).collect::<Vec<_>>());
        prop_assert_eq!(actual_right, right.into_iter().map(Term::Tag).collect::<Vec<_>>());
        closed_body(scope.unsafe_body(), 7, 1);
    }
}

#[test]
fn malformed_present_scope_arguments_never_publish_a_constructor() {
    let mut cases = Vec::new();
    let mut args = arguments(0, true, 0, 0);
    args[1] = binder_arg(vec![]);
    cases.push(args);
    let mut args = arguments(0, true, 0, 0);
    args[1] = binder_arg(vec!["x".into(), "other".into()]);
    cases.push(args);
    let mut args = arguments(0, true, 0, 0);
    args[2] = binder_arg(vec!["x".into()]);
    cases.push(args);
    let mut args = arguments(0, true, 0, 0);
    args[2] = ActionArg::Term {
        value: Arc::new("wrong body type".to_owned()),
        type_name: std::any::type_name::<String>(),
    };
    cases.push(args);
    for inner in [
        vec![],
        vec![binder_arg(vec!["y".into()])],
        vec![binder_arg(vec![]), term(Term::Tag(0)), binder_arg(vec![]), term(Term::Tag(0))],
        vec![
            binder_arg(vec!["y".into()]),
            term(Term::Tag(0)),
            binder_arg(vec![]),
            term(Term::Tag(0)),
            term(Term::Tag(99)),
        ],
    ] {
        let mut args = arguments(0, true, 0, 0);
        args[5] = ActionArg::Optional(Some(inner));
        cases.push(args);
    }
    let mut args = arguments(0, true, 0, 0);
    args[5] = term(Term::Tag(0));
    cases.push(args);
    for args in cases {
        assert!(invoke(0, args, vec![]).is_none());
    }
    let predicate = mettail_runtime::BehavioralPred::RelationQuery {
        relation_name: "holds".into(),
        args: vec![],
        negated: false,
    };
    let args = vec![
        ActionArg::Ident { name: "label".into(), pos: 0 },
        ActionArg::Predicate(Arc::new(predicate)),
        ActionArg::Optional(Some(vec![term(Term::Tag(0))])),
    ];
    assert!(invoke(2, args, vec![]).is_none());
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn repeated_action_occurrences_publish_distinct_values_and_preserve_scope(
        first in any::<bool>(), second in any::<bool>(), tag in 0u32..1000,
    ) {
        let optional = |present: bool, value: u32| ActionArg::Optional(Some(vec![ActionArg::Optional(present.then(|| vec![term(Term::Tag(value))]))]));
        let names = vec!["r".to_owned()];
        let value = invoke(5, vec![optional(first, tag), term(Term::Tag(tag + 1)), optional(second, tag + 2),
            binder_arg(names.clone()), term(body(tag + 3, &names))], vec![]).unwrap();
        let Case::Repeated(a, b, c, scope) = value else { panic!("repeated constructor") };
        prop_assert_eq!(a.as_deref().cloned(), first.then_some(Term::Tag(tag)));
        prop_assert_eq!(b.as_ref(), &Term::Tag(tag + 1));
        prop_assert_eq!(c.as_deref().cloned(), second.then_some(Term::Tag(tag + 2)));
        closed_body(scope.unsafe_body(), tag + 3, 1);
    }
}
