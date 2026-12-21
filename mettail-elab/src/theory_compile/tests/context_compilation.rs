use super::*;
use proptest::prelude::*;

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]
    #[test]
    fn generated_context_snapshots_follow_lexical_scope(depth in 1usize..12, salt in any::<u16>()) {
        let theory = theory();
        let signature = Signature::from_theory(&theory);
        let mut compiler = RuleCompiler::new(&signature, theory.limits, "contexts");
        let name = format!("x{salt}");
        let context = list([list([string("typed"), string(&name), string("Expr")])]);
        compiler.decode_context(Some(&context), "context").unwrap();
        let original = compiler.variables.clone();
        let mut entries = Vec::new();
        let mut active = Vec::new();
        for index in 0..depth {
            let entered = compiler.enter_abstraction(&name, "Expr", Side::Right, "binder").unwrap();
            let id = entered.binder;
            prop_assert_eq!(&compiler.variables[id.0 as usize].dependency_scope, &active);
            prop_assert!(compiler.variables[id.0 as usize].local_binder);
            prop_assert_eq!(compiler.variables[id.0 as usize].context_index, None);
            active.push(id);
            prop_assert_eq!(&compiler.active_scope, &active);
            let body_name = format!("body{index}");
            let body = compiler.add_variable(&body_name, "Expr", core::TheoryVariableRoleV1::Input, "body").unwrap();
            prop_assert_eq!(&compiler.variables[body.0 as usize].dependency_scope, &active);
            entries.push(entered);
        }
        let complete = compiler.variables.clone();
        while let Some(entered) = entries.pop() {
            compiler.leave_abstraction(entered);
            active.pop();
            prop_assert_eq!(&compiler.active_scope, &active);
            prop_assert_eq!(compiler.variable_ids[&name], active.last().copied().unwrap_or(core::TheoryVariableId(0)));
            prop_assert_eq!(&compiler.variables, &complete);
        }
        prop_assert_eq!(&compiler.variables[..original.len()], &original);
        prop_assert_eq!(compiler.variables[0].context_index, Some(0));
        for index in 0..depth {
            prop_assert!(compiler.variable_ids.contains_key(&format!("body{index}")), "body declaration lost");
        }
    }

    #[test]
    fn context_scope_limit_refuses_without_partial_output(capacity in 0u32..15) {
        let mut theory = theory();
        theory.limits.max_rule_variables = capacity;
        let signature = Signature::from_theory(&theory);
        let mut compiler = RuleCompiler::new(&signature, theory.limits, "bounded");
        for _ in 0..capacity {
            compiler.enter_abstraction("x", "Expr", Side::Right, "binder").unwrap();
        }
        let before = (compiler.variables.clone(), compiler.variable_ids.clone(), compiler.variable_names.clone(), compiler.active_scope.clone());
        prop_assert!(compiler.enter_abstraction("x", "Expr", Side::Right, "binder").is_err());
        prop_assert_eq!(before, (compiler.variables, compiler.variable_ids, compiler.variable_names, compiler.active_scope));
    }
}

#[test]
fn matched_nominal_binders_retain_lookup_but_map_binders_do_not_become_nominal() {
    let theory = theory();
    let signature = Signature::from_theory(&theory);
    let mut compiler = RuleCompiler::new(&signature, theory.limits, "matched");
    let entered = compiler
        .enter_abstraction("x", "Expr", Side::Left, "binder")
        .unwrap();
    let binder = entered.binder;
    let body = compiler
        .push_term("Expr".into(), core::TheoryTermFormV1::Variable(binder), "body")
        .unwrap();
    compiler
        .push_term(
            "unused-function".into(),
            core::TheoryTermFormV1::Abstraction { binder, body },
            "abstraction",
        )
        .unwrap();
    compiler.leave_abstraction(entered);
    assert_eq!(compiler.variable_ids["x"], binder);
    assert!(compiler.active_scope.is_empty());
    let again = compiler
        .enter_abstraction("x", "Expr", Side::Right, "binder")
        .unwrap();
    assert_eq!(again.binder, binder);
    assert!(!compiler.variables[binder.0 as usize].local_binder);
    compiler.leave_abstraction(again);
    let mapped = compiler.enter_map_binders(&["m".into()], "map").unwrap();
    assert!(compiler.active_scope.is_empty());
    let nominal = compiler
        .enter_abstraction("m", "Expr", Side::Right, "binder")
        .unwrap();
    assert_ne!(nominal.binder, mapped.parameters[0]);
    compiler.leave_abstraction(nominal);
    assert_eq!(compiler.variable_ids["m"], mapped.parameters[0]);
}

#[test]
fn introduced_rhs_binders_compile_without_enlarging_context_rows() {
    let mut compiled = theory();
    compiled.sorts.push(core::TheorySortV1 {
        name: "Function".into(),
        kind: core::TheorySortKindV1::Function {
            domain: "Expr".into(),
            codomain: "Expr".into(),
            multiple: false,
        },
    });
    compiled.constructors.push(core::TheoryConstructorV1 {
        name: "Under".into(),
        domain: vec!["Function".into()],
        codomain: "Expr".into(),
    });
    let rewrite = map([
        ("name", string("introduce")),
        ("context", list([list([string("typed"), string("p"), string("Expr")])])),
        ("left", list([string("Wrap"), string("p")])),
        ("right", list([string("Under"), list([string("^"), string("x"), string("p")])])),
    ]);
    compile_surface_rules(&[], &[rewrite], &mut compiled).unwrap();
    let language = core::LanguageCoreV1 {
        abi: core::LANGUAGE_CORE_ABI_CURRENT,
        grammar: context_grammar(),
        theory: compiled.clone(),
    };
    language.validate().unwrap();
    let arena = &compiled.rewrites[0].arena;
    assert_eq!(arena.variables[0].context_index, Some(0));
    assert!(arena.variables[0].dependency_scope.is_empty());
    assert!(arena.variables[1].local_binder);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]
    #[test]
    fn context_metadata_budget_refuses_before_snapshot_allocation(budget in 0u32..64) {
        let mut theory = theory();
        theory.limits.max_steps = budget;
        let signature = Signature::from_theory(&theory);
        let mut compiler = RuleCompiler::new(&signature, theory.limits, "budget");
        while compiler.scope_references + compiler.active_scope.len() <= budget as usize {
            compiler.enter_abstraction("x", "Expr", Side::Right, "binder").unwrap();
        }
        let before = (compiler.variables.clone(), compiler.variable_ids.clone(), compiler.variable_names.clone(), compiler.active_scope.clone(), compiler.scope_references);
        prop_assert!(compiler.enter_abstraction("x", "Expr", Side::Right, "binder").is_err());
        prop_assert!(compiler.add_variable("p", "Expr", core::TheoryVariableRoleV1::Input, "body").is_err());
        prop_assert!(compiler.enter_map_binders(&["a".into(), "b".into()], "map").is_err());
        prop_assert_eq!(before, (compiler.variables, compiler.variable_ids, compiler.variable_names, compiler.active_scope, compiler.scope_references));
    }
}

#[test]
fn matched_binder_weakening_preserves_earlier_snapshot() {
    let mut compiled = theory();
    compiled.sorts.push(core::TheorySortV1 {
        name: "Function".into(),
        kind: core::TheorySortKindV1::Function {
            domain: "Expr".into(),
            codomain: "Expr".into(),
            multiple: false,
        },
    });
    compiled.constructors.push(core::TheoryConstructorV1 {
        name: "Under".into(),
        domain: vec!["Function".into()],
        codomain: "Expr".into(),
    });
    let under = |name: &str, body| list([string("Under"), list([string("^"), string(name), body])]);
    let rewrite = map([
        ("name", string("weaken")),
        ("context", list([list([string("typed"), string("p"), string("Expr")])])),
        ("left", under("x", string("p"))),
        ("right", under("y", under("x", under("z", string("p"))))),
    ]);
    compile_surface_rules(&[], &[rewrite], &mut compiled).unwrap();
    let language = core::LanguageCoreV1 {
        abi: core::LANGUAGE_CORE_ABI_CURRENT,
        grammar: context_grammar(),
        theory: compiled,
    };
    language.validate().unwrap();
    let variables = &language.theory.rewrites[0].arena.variables;
    assert!(variables[1].dependency_scope.is_empty());
    assert_eq!(
        variables[3].dependency_scope,
        [core::TheoryVariableId(2), core::TheoryVariableId(1)]
    );
}

fn context_grammar() -> core::GrammarCoreV1 {
    let mut grammar = core::GrammarCoreV1::new("Context");
    grammar.categories = vec![
        core::Category {
            id: core::CategoryId(0),
            name: "Expr".into(),
            carrier: core::Carrier::Dynamic,
            primary: true,
            admits_variables: true,
            scalar: None,
        },
        core::Category {
            id: core::CategoryId(1),
            name: "Int".into(),
            carrier: core::Carrier::Builtin(core::BuiltinCarrier::Integer),
            primary: false,
            admits_variables: true,
            scalar: None,
        },
    ];
    grammar
}
