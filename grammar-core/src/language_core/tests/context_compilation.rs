use super::*;
use proptest::prelude::*;

fn local(id: u32) -> TheoryVariableV1 {
    let mut row = binder(id, &format!("local{id}"));
    row.local_binder = true;
    row
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]
    #[test]
    fn generated_local_binder_ownership_matches_scope(depth in 1usize..20, escape in any::<bool>()) {
        let mut variables = Vec::new();
        for id in 0..depth {
            let mut row = local(id as u32);
            row.dependency_scope = (0..id as u32).map(TheoryVariableId).collect();
            variables.push(row);
        }
        let mut terms = vec![variable_term(depth as u32 - 1)];
        for id in (0..depth).rev() {
            terms.push(TheoryTermNodeV1 { sort: "Expr".into(), form: TheoryTermFormV1::Abstraction { binder: TheoryVariableId(id as u32), body: TheoryTermId(terms.len() as u32 - 1) } });
        }
        let root = TheoryTermId(terms.len() as u32 - 1);
        let mut roots = vec![root];
        if escape { roots.push(TheoryTermId(0)); }
        let mut errors = Vec::new();
        let bound = validate_comprehension_scope("generated", &variables, &terms, &roots, TheoryLimitsV1::default(), &mut errors);
        prop_assert_eq!(errors.is_empty(), !escape);
        prop_assert_eq!(bound[0], !escape);
        prop_assert_eq!(variable_occurrences(root, &terms, &bound).is_empty(), !escape);
    }
}

#[test]
fn local_binders_cannot_escape_into_siblings_or_grades() {
    let variables = vec![local(0)];
    let terms = vec![
        variable_term(0),
        TheoryTermNodeV1 {
            sort: "Expr".into(),
            form: TheoryTermFormV1::Abstraction {
                binder: TheoryVariableId(0),
                body: TheoryTermId(0),
            },
        },
    ];
    for roots in [vec![TheoryTermId(1), TheoryTermId(0)], vec![TheoryTermId(0), TheoryTermId(1)]] {
        let mut errors = Vec::new();
        let bound = validate_comprehension_scope(
            "escape",
            &variables,
            &terms,
            &roots,
            TheoryLimitsV1::default(),
            &mut errors,
        );
        assert!(errors
            .iter()
            .any(|error| matches!(error, TheoryValidationError::InvalidVariableContext { .. })));
        assert!(variable_occurrences(TheoryTermId(0), &terms, &bound)
            .contains_key(&TheoryVariableId(0)));
    }
    let mut errors = Vec::new();
    let bound = validate_comprehension_scope(
        "matched",
        &[binder(0, "x")],
        &terms,
        &[TheoryTermId(1)],
        TheoryLimitsV1::default(),
        &mut errors,
    );
    assert!(
        variable_occurrences(TheoryTermId(1), &terms, &bound).contains_key(&TheoryVariableId(0))
    );
}

#[test]
fn local_context_rejects_wrong_role_owner_and_dependency_chain() {
    let mut variables = vec![local(0)];
    let terms = vec![
        variable_term(0),
        TheoryTermNodeV1 {
            sort: "Expr".into(),
            form: TheoryTermFormV1::Abstraction {
                binder: TheoryVariableId(0),
                body: TheoryTermId(0),
            },
        },
    ];
    variables[0].dependency_scope = vec![TheoryVariableId(0)];
    let mut errors = Vec::new();
    validate_comprehension_scope(
        "cycle",
        &variables,
        &terms,
        &[TheoryTermId(1)],
        TheoryLimitsV1::default(),
        &mut errors,
    );
    assert!(!errors.is_empty());
    variables[0].dependency_scope.clear();
    variables[0].role = TheoryVariableRoleV1::Input;
    validate_variables(
        "role",
        &variables,
        &BTreeMap::new(),
        TheoryLimitsV1::default(),
        &mut errors,
    );
    assert!(errors.iter().any(|error| matches!(error, TheoryValidationError::InvalidVariableContext { reason, .. } if reason.contains("inferred ordinary binder"))));
    variables[0].role = TheoryVariableRoleV1::Binder;
    let mut duplicates = terms.clone();
    duplicates.push(terms[1].clone());
    errors.clear();
    validate_comprehension_scope(
        "owners",
        &variables,
        &duplicates,
        &[TheoryTermId(1), TheoryTermId(2)],
        TheoryLimitsV1::default(),
        &mut errors,
    );
    assert!(errors.iter().any(|error| matches!(error, TheoryValidationError::InvalidVariableContext { reason, .. } if reason.contains("exactly one"))));
}

#[test]
fn declared_context_positions_cannot_follow_inferred_slots() {
    let mut variables = vec![binder(0, "inferred"), binder(1, "declared")];
    variables[1].context_index = Some(0);
    let mut errors = Vec::new();
    validate_variables(
        "positions",
        &variables,
        &BTreeMap::new(),
        TheoryLimitsV1::default(),
        &mut errors,
    );
    assert!(errors.iter().any(|error| matches!(error, TheoryValidationError::InvalidVariableContext { reason, .. } if reason.contains("declaration order"))));
}
