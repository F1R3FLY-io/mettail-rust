fn bound(scope: u32, index: u32) -> Term {
    tvar(OrdVar(Var::Bound(BoundVar {
        scope: moniker::ScopeOffset(scope),
        binder: moniker::BinderIndex(index),
        pretty_name: None,
    })))
}

fn free(name: &FreeVar<String>) -> Term {
    tvar(OrdVar(Var::Free(name.clone())))
}

fn binder(name: &str) -> Binder<String> {
    Binder(FreeVar::fresh_named(name.to_owned()))
}

fn single(pattern: &Binder<String>, body: Term) -> Single {
    Scope::from_parts_unsafe(pattern.clone(), Arc::new(body))
}

fn multiple(pattern: &[Binder<String>], body: Term) -> Multiple {
    Scope::from_parts_unsafe(pattern.to_vec(), Arc::new(body))
}

fn nested(body: Term, count: usize) -> Term {
    (0..count).fold(body, |body, i| {
        if i % 2 == 0 {
            Term::Lam(single(&binder("nested"), body))
        } else {
            Term::Many(multiple(&[], body))
        }
    })
}

fn matrix(a: bool, b: bool, arity: usize, body: Term) -> Case {
    let pattern: Vec<_> = (0..arity).map(|_| binder("many")).collect();
    Case::Fields(
        single(&binder("first"), body.clone()),
        Arc::new(body.clone()),
        a.then(|| multiple(&pattern, body.clone())),
        multiple(&pattern, body.clone()),
        b.then(|| single(&binder("last"), body)),
    )
}

fn run(source: &Case, operation: SubstOp) -> (Case, Vec<(usize, u32)>, usize) {
    let mut stack = Vec::new();
    let mut results = vec![None];
    let mut ops = vec![operation];
    subst_visit_case(&mut stack, &mut results, &mut ops, source as *const _, 0, 0);
    let reserved = results.len();
    let mut visits: Vec<_> = stack
        .iter()
        .filter_map(|task| {
            let SubstTask::VisitTerm { slot, op_idx, .. } = task else {
                return None;
            };
            let depth = match &ops[*op_idx] {
                SubstOp::Instantiate { depth, .. } | SubstOp::Shift { depth, .. } => *depth,
                _ => 0,
            };
            Some((*slot, depth))
        })
        .collect();
    visits.sort_unstable();
    subst_iterative(&mut stack, &mut results, &mut ops);
    assert!(results.iter().skip(1).all(Option::is_none));
    let Some(AnySubstTerm::WrapCase(output)) = results[0].take() else {
        panic!("case root")
    };
    (output, visits, reserved)
}

fn shift(depth: u32, amount: u32) -> (SubstOp, std::rc::Rc<std::cell::Cell<bool>>) {
    let failed = std::rc::Rc::new(std::cell::Cell::new(false));
    (SubstOp::Shift { depth, amount, failed: failed.clone() }, failed)
}

fn check_body(source: &Term, output: &Term, expected: &Term) {
    match (source, output, expected) {
        (Term::Lam(source), Term::Lam(output), Term::Lam(expected)) => {
            assert_eq!(source.unsafe_pattern(), output.unsafe_pattern());
            check_body(source.unsafe_body(), output.unsafe_body(), expected.unsafe_body());
        },
        (Term::Many(source), Term::Many(output), Term::Many(expected)) => {
            assert_eq!(source.unsafe_pattern(), output.unsafe_pattern());
            check_body(source.unsafe_body(), output.unsafe_body(), expected.unsafe_body());
        },
        _ => assert_eq!(output, expected),
    }
}

fn check_fields(source: &Case, output: &Case, scoped: &Term, ordinary: &Term) {
    let Case::Fields(sa, sb, sc, sd, se) = source else {
        panic!("source fields")
    };
    let Case::Fields(oa, ob, oc, od, oe) = output else {
        panic!("output fields")
    };
    assert_eq!(sa.unsafe_pattern(), oa.unsafe_pattern());
    check_body(sa.unsafe_body(), oa.unsafe_body(), scoped);
    check_body(sb, ob, ordinary);
    assert_eq!(sd.unsafe_pattern(), od.unsafe_pattern());
    check_body(sd.unsafe_body(), od.unsafe_body(), scoped);
    assert_eq!(sc.is_some(), oc.is_some());
    assert_eq!(se.is_some(), oe.is_some());
    if let (Some(source), Some(output)) = (sc, oc) {
        assert_eq!(source.unsafe_pattern(), output.unsafe_pattern());
        check_body(source.unsafe_body(), output.unsafe_body(), scoped);
    }
    if let (Some(source), Some(output)) = (se, oe) {
        assert_eq!(source.unsafe_pattern(), output.unsafe_pattern());
        check_body(source.unsafe_body(), output.unsafe_body(), scoped);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn indexed_scopes_reserve_exact_distinct_slots_and_independent_depths(
        a in any::<bool>(), b in any::<bool>(), arity in 0usize..5, depth in 0u32..8,
    ) {
        let source = matrix(a, b, arity, Term::Z);
        let (operation, failed) = shift(depth, 0);
        let (output, visits, reserved) = run(&source, operation);
        prop_assert_eq!(&source, &output);
        prop_assert!(!failed.get());
        prop_assert_eq!(reserved, 4 + usize::from(a) + usize::from(b));
        prop_assert_eq!(visits.iter().map(|v| v.0).collect::<Vec<_>>(), (1..reserved).collect::<Vec<_>>());
        for (slot, actual) in visits {
            prop_assert_eq!(actual, if slot == 2 { depth } else { depth + 1 });
        }
    }

    #[test]
    fn indexed_scopes_shift_outer_coordinates_once_per_frame(
        a in any::<bool>(), b in any::<bool>(), arity in 0usize..5,
        nested_count in 0usize..5, scope in 0u32..9, index in 0u32..4, amount in 0u32..5,
    ) {
        let source = matrix(a, b, arity, nested(bound(scope, index), nested_count));
        let (operation, failed) = shift(0, amount);
        let (output, _, _) = run(&source, operation);
        let scoped = nested(bound(scope + if scope > nested_count as u32 { amount } else { 0 }, index), nested_count);
        let ordinary = nested(bound(scope + if scope >= nested_count as u32 { amount } else { 0 }, index), nested_count);
        check_fields(&source, &output, &scoped, &ordinary);
        prop_assert!(!failed.get());
    }

    #[test]
    fn indexed_scopes_instantiate_exact_slots_without_capture(
        a in any::<bool>(), b in any::<bool>(), arity in 0usize..5,
        scope in 0u32..6, index in 0u32..4,
    ) {
        let source = matrix(a, b, arity, bound(scope, index));
        let names: Vec<_> = (0..4).map(|_| FreeVar::fresh_named("replacement".to_owned())).collect();
        let replacements = Arc::new(names.iter().map(|name| AnySubstTerm::WrapTerm(free(name))).collect());
        let failed = std::rc::Rc::new(std::cell::Cell::new(false));
        let (output, _, _) = run(&source, SubstOp::Instantiate { replacements, depth: 0, failed: failed.clone() });
        let scoped = if scope == 1 { free(&names[index as usize]) }
            else { bound(if scope > 1 { scope - 1 } else { scope }, index) };
        let ordinary = if scope == 0 { free(&names[index as usize]) } else { bound(scope - 1, index) };
        check_fields(&source, &output, &scoped, &ordinary);
        prop_assert!(!failed.get());
    }

    #[test]
    fn indexed_prefix_scopes_keep_patterns_presence_and_sibling_depth(
        present in any::<bool>(), arity in 0usize..5, selected_multiple in any::<bool>(), depth in 0u32..6,
    ) {
        let pattern: Vec<_> = (0..arity).map(|_| binder("many")).collect();
        let source = if selected_multiple {
            Case::MultiPrefix(single(&binder("first"), bound(0, 0)),
                present.then(|| multiple(&pattern, bound(0, 0))), multiple(&pattern, bound(0, 0)))
        } else {
            Case::Prefix(present.then(|| single(&binder("first"), bound(0, 0))),
                multiple(&pattern, bound(0, 0)), single(&binder("last"), bound(0, 0)))
        };
        let (operation, failed) = shift(depth, 0);
        let (output, visits, reserved) = run(&source, operation);
        prop_assert_eq!(output, source);
        prop_assert_eq!(reserved, 3 + usize::from(present));
        prop_assert_eq!(visits, (1..reserved).map(|slot| (slot, depth + 1)).collect::<Vec<_>>());
        prop_assert!(!failed.get());
    }
}

#[test]
fn absent_scope_has_no_body_allocation_operation_or_overflow() {
    let (operation, failed) = shift(u32::MAX, 1);
    let (output, visits, reserved) = run(&Case::Absent(None), operation);
    assert_eq!(output, Case::Absent(None));
    assert_eq!(reserved, 1);
    assert!(visits.is_empty());
    assert!(!failed.get());
    let (operation, failed) = shift(u32::MAX, 1);
    run(&Case::Absent(Some(single(&binder("x"), Term::Z))), operation);
    assert!(failed.get());
}

#[test]
fn indexed_scopes_filter_identity_and_environment_without_filtering_siblings() {
    let first = binder("x");
    let second = binder("x");
    let source = Case::Fields(
        single(&first, free(&first.0)),
        Arc::new(free(&first.0)),
        Some(multiple(&[], free(&first.0))),
        multiple(&[second], free(&first.0)),
        None,
    );
    let (identity, _, _) = run(
        &source,
        SubstOp::MatchTerm {
            vars: vec![first.0.clone()],
            repls: vec![Term::Z],
        },
    );
    let Case::Fields(a, b, c, d, _) = &identity else {
        panic!("fields")
    };
    assert_eq!(a.unsafe_body().as_ref(), &free(&first.0));
    assert_eq!(b.as_ref(), &Term::Z);
    assert_eq!(c.as_ref().unwrap().unsafe_body().as_ref(), &Term::Z);
    assert_eq!(d.unsafe_body().as_ref(), &Term::Z);
    let (environment, _, _) = run(
        &source,
        SubstOp::EnvTerm {
            env_map: [("x".to_owned(), Term::Z)].into_iter().collect(),
        },
    );
    let Case::Fields(a, b, c, d, _) = &environment else {
        panic!("fields")
    };
    assert_eq!(a.unsafe_body().as_ref(), &free(&first.0));
    assert_eq!(b.as_ref(), &Term::Z);
    assert_eq!(c.as_ref().unwrap().unsafe_body().as_ref(), &Term::Z);
    assert_eq!(d.unsafe_body().as_ref(), &free(&first.0));
    let (other, _, _) = run(
        &source,
        SubstOp::MatchCase {
            vars: vec![first.0],
            repls: vec![Case::Empty],
        },
    );
    assert_eq!(other, source);
}
