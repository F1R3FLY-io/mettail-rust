use mettail_runtime::{BindingFailure, BindingOperation, CheckedIterativeBinding};

fn bodies(source: &Case) -> Vec<&Arc<Term>> {
    match source {
        Case::Fields(a, b, c, d, e) => {
            let mut bodies = vec![a.unsafe_body(), b, d.unsafe_body()];
            bodies.extend(c.iter().map(Scope::unsafe_body));
            bodies.extend(e.iter().map(Scope::unsafe_body));
            bodies
        },
        Case::Prefix(a, b, c) => {
            let mut bodies = vec![b.unsafe_body(), c.unsafe_body()];
            bodies.extend(a.iter().map(Scope::unsafe_body));
            bodies
        },
        Case::MultiPrefix(a, b, c) => {
            let mut bodies = vec![a.unsafe_body(), c.unsafe_body()];
            bodies.extend(b.iter().map(Scope::unsafe_body));
            bodies
        },
        Case::Absent(scope) => scope.iter().map(Scope::unsafe_body).collect(),
        _ => Vec::new(),
    }
}

fn checked(source: &Case, operation: BindingOperation<'_>) -> Case {
    source
        .try_copy_iterative(operation, &mut |_, _| Ok::<_, ()>(()))
        .unwrap()
}

fn assert_shallow(source: &Case, output: &Case) {
    assert_eq!(source, output);
    let source = bodies(source);
    let output = bodies(output);
    assert_eq!(source.len(), output.len());
    for (source, output) in source.into_iter().zip(output) {
        assert!(Arc::ptr_eq(source, output));
    }
}

fn refusal_prefixes(source: &Case, operation: BindingOperation<'_>) {
    let baseline = source.clone();
    let counts = bodies(source)
        .into_iter()
        .map(Arc::strong_count)
        .collect::<Vec<_>>();
    let mut total = 0;
    let complete = source
        .try_copy_iterative(operation, &mut |_, _| {
            total += 1;
            Ok::<_, usize>(())
        })
        .unwrap();
    drop(complete);
    for stop in 0..total {
        let mut calls = 0;
        let result = source.try_copy_iterative(operation, &mut |_, _| {
            let current = calls;
            calls += 1;
            if current == stop {
                Err(stop)
            } else {
                Ok(())
            }
        });
        assert!(matches!(result, Err(BindingFailure::Reservation(index)) if index == stop));
        assert_eq!(calls, stop + 1);
        assert_eq!(source, &baseline);
        assert_eq!(
            bodies(source)
                .into_iter()
                .map(Arc::strong_count)
                .collect::<Vec<_>>(),
            counts
        );
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn indexed_scope_clone_preserves_patterns_presence_and_shallow_bodies(
        a in any::<bool>(), b in any::<bool>(), arity in 0usize..5, depth in 0usize..5,
    ) {
        let source = matrix(a, b, arity, nested(Term::Z, depth));
        assert_shallow(&source, &source.clone());
        assert_shallow(&source, &checked(&source, BindingOperation::Clone));
    }

    #[test]
    fn indexed_scope_checked_binding_enters_each_frame_once(
        a in any::<bool>(), b in any::<bool>(), arity in 0usize..5,
        nested_count in 0usize..5, depth in 0usize..5,
    ) {
        let name = FreeVar::fresh_named("outer".to_owned());
        let binders = [Binder(name.clone())];
        let source = matrix(a, b, arity, nested(free(&name), nested_count));
        let state = (0..depth).fold(moniker::ScopeState::new(), |state, _| state.incr());
        let closed = checked(&source, BindingOperation::Close { state, binders: &binders });
        check_fields(&source, &closed,
            &nested(bound((depth + nested_count + 1) as u32, 0), nested_count),
            &nested(bound((depth + nested_count) as u32, 0), nested_count));
        let opened = checked(&closed, BindingOperation::Open { state, binders: &binders });
        prop_assert_eq!(&opened, &source);
    }

    #[test]
    fn indexed_scope_reservation_failure_releases_every_partial_copy(
        a in any::<bool>(), b in any::<bool>(), arity in 0usize..3,
    ) {
        let name = FreeVar::fresh_named("outer".to_owned());
        let binders = [Binder(name.clone())];
        let source = matrix(a, b, arity, free(&name));
        let state = moniker::ScopeState::new();
        refusal_prefixes(&source, BindingOperation::Clone);
        refusal_prefixes(&source, BindingOperation::Close { state, binders: &binders });
        let closed = checked(&source, BindingOperation::Close { state, binders: &binders });
        refusal_prefixes(&closed, BindingOperation::Open { state, binders: &binders });
    }

    #[test]
    fn indexed_scope_drop_releases_owned_bodies_and_preserves_shared_bodies(
        a in any::<bool>(), b in any::<bool>(), arity in 0usize..5, depth in 0usize..5,
    ) {
        let source = matrix(a, b, arity, nested(Term::Z, depth));
        let weak = bodies(&source).into_iter().map(Arc::downgrade).collect::<Vec<_>>();
        let shared = Arc::clone(bodies(&source)[0]);
        drop(source);
        prop_assert_eq!(Arc::strong_count(&shared), 1);
        prop_assert!(weak[0].upgrade().is_some());
        prop_assert!(weak.iter().skip(1).all(|body| body.upgrade().is_none()));
        drop(shared);
        prop_assert!(weak.iter().all(|body| body.upgrade().is_none()));
    }

    #[test]
    fn indexed_prefix_scope_lifecycle_preserves_selected_and_nonselected_fields(
        present in any::<bool>(), arity in 0usize..5, selected_multiple in any::<bool>(),
    ) {
        let name = FreeVar::fresh_named("outer".to_owned());
        let binders = [Binder(name.clone())];
        let pattern: Vec<_> = (0..arity).map(|_| binder("local")).collect();
        let source = if selected_multiple {
            Case::MultiPrefix(single(&binder("first"), free(&name)),
                present.then(|| multiple(&pattern, free(&name))), multiple(&pattern, free(&name)))
        } else {
            Case::Prefix(present.then(|| single(&binder("first"), free(&name))),
                multiple(&pattern, free(&name)), single(&binder("last"), free(&name)))
        };
        assert_shallow(&source, &source.clone());
        assert_shallow(&source, &checked(&source, BindingOperation::Clone));
        let state = moniker::ScopeState::new();
        let closed = checked(&source, BindingOperation::Close { state, binders: &binders });
        for body in bodies(&closed) { prop_assert_eq!(body.as_ref(), &bound(1, 0)); }
        prop_assert_eq!(checked(&closed, BindingOperation::Open { state, binders: &binders }), source);
    }
}

#[test]
fn optional_scope_charge_matches_the_checked_local_model() {
    let absent = None;
    let present = Some(single(&binder("local"), Term::Z));
    assert_eq!(scope_charge(&absent, false), (5, 8));
    assert_eq!(scope_charge(&absent, true), (5, 8));
    assert_eq!(scope_charge(&present, false), (9, 16));
    assert_eq!(scope_charge(&present, true), (10, 20));
}

#[test]
fn absent_checked_scope_does_not_require_a_body_or_binder() {
    let source = Case::Absent(None);
    let binders = [];
    let state = moniker::ScopeState::new();
    for operation in [
        BindingOperation::Clone,
        BindingOperation::Open { state, binders: &binders },
        BindingOperation::Close { state, binders: &binders },
    ] {
        assert_eq!(checked(&source, operation), source);
        refusal_prefixes(&source, operation);
    }
}
