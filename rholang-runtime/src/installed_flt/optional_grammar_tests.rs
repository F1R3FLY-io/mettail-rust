use super::*;
use crate::language_install::tests::{install_binding_core, pair_value};
use mettail_dovetail_runtime::theory_operator_to_machine;
use mettail_elab::canonical::RhoValue;
use mettail_grammar_core::{LanguageCoreV1, TheoryConstructorV1, TheorySortKindV1, TheorySortV1};
use mettail_rholang_codegen::{reflect_ground_term_par, GroundTerm};
use proptest::prelude::*;

fn base() -> LanguageCoreV1 {
    let rights = RhoValue::List(vec![RhoValue::String("Construct".into())]);
    let mut value = pair_value("MixedIndex", rights);
    let RhoValue::Map(fields) = &mut value else {
        unreachable!()
    };
    fields.insert("mettail".into(), RhoValue::String("language/3".into()));
    mettail_elab::canonical::value_to_language_core(&value).unwrap()
}

fn mixed(positions: &[u8], reverse: bool) -> LanguageCoreV1 {
    let mut core = base();
    core.theory.sorts.push(TheorySortV1 {
        name: "Private".into(),
        kind: TheorySortKindV1::Opaque { abi: "private/1".into() },
    });
    for (index, position) in positions.iter().enumerate() {
        let row = TheoryConstructorV1 {
            name: if index == 0 {
                "^dynamic-text:61".into()
            } else {
                format!("Semantic{index}")
            },
            domain: if index % 2 == 0 {
                vec![]
            } else {
                vec!["Expr".into()]
            },
            codomain: if index % 3 == 0 { "Private" } else { "Expr" }.into(),
        };
        let at = usize::from(*position) % (core.theory.constructors.len() + 1);
        core.theory.constructors.insert(at, row);
    }
    if reverse {
        core.theory.sorts.reverse();
    }
    core
}

fn input_limits() -> SemanticInputLimits {
    SemanticInputLimits {
        work: 1_000_000,
        nodes: 10_000,
        bytes: 1_000_000,
    }
}

fn admitted(graph: EGraph<FramedSemanticOperator>, root: EClassId) -> SemanticTransitionInput {
    match SemanticTransitionInput::admit_accounted(graph, root, input_limits(), || false).0 {
        SemanticInputDecision::Proven(input) => input,
        _ => panic!("finite typed fixture admission"),
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn mixed_index_retains_exact_source_rows_and_grammar_inverses(
        positions in prop::collection::vec(any::<u8>(), 1..9),
        reverse in any::<bool>(),
    ) {
        let installed = install_binding_core(&mixed(&positions, reverse));
        let mut work = 7;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
        let bindings = InstalledFltBindings::new(&installed, &mut budget).unwrap();
        for (index, (signature, source)) in bindings.image().constructors.iter()
            .zip(&installed.language_core().theory.constructors).enumerate()
        {
            let row = bindings.constructor_by_id(TheoryConstructorId(index as u32), &mut budget).unwrap().unwrap();
            prop_assert!(std::ptr::eq(row.signature, signature));
            prop_assert_eq!(row.label.as_ptr(), source.name.as_ptr());
            let forward = bindings.constructor(signature.codomain, &source.name, &mut budget).unwrap();
            match signature.grammar {
                Some(grammar) => {
                    prop_assert!(std::ptr::eq(forward.unwrap().signature, signature));
                    prop_assert_eq!(bindings.sort_for_category(grammar.category, &mut budget).unwrap(), Some(signature.codomain));
                }
                None => prop_assert!(forward.is_none()),
            }
        }
        prop_assert!(bindings.constructor_by_id(TheoryConstructorId(bindings.image().constructors.len() as u32), &mut budget).unwrap().is_none());
    }

    #[test]
    fn mixed_index_preserves_complete_reservations_and_cancellation(
        positions in prop::collection::vec(any::<u8>(), 1..9),
        seed in any::<usize>(),
    ) {
        let installed = install_binding_core(&mixed(&positions, true));
        let image = installed.semantic_image().unwrap();
        let index_bytes = 13 * installed.core().categories.len() + 5 * image.sorts.len()
            + 8 * installed.core().productions.len() + 20 * image.constructors.len();
        let constructors: Vec<_> = image.constructors.iter()
            .zip(&installed.language_core().theory.constructors)
            .map(|(signature, source)| InstalledFltConstructor { signature, label: &source.name })
            .collect();
        prop_assert_eq!(constructors.len(), image.constructors.len());
        let mut plan_work = 7;
        let mut plan_cancel = || false;
        let mut plan_budget = ReflectedCodecBudget::new(&mut plan_work, 1_000_000, 1_000_000, &mut plan_cancel);
        let plans = argument_plan::build_plans(&installed, &constructors, &mut plan_budget).unwrap();
        prop_assert_eq!(plans.len(), constructors.len());
        prop_assert!(plans.iter().any(Option::is_some));
        let plan_bytes = 1_000_000 - plan_budget.finish();
        // Changed on 2026-12-09 (F1R3Lang M1 gate G1, cluster A). The installed language retains
        // its argument plans, so an operation reserves only the index. A direct plan construction
        // stays charged. Before this change the plan reservation was part of each operation.
        prop_assert!(plan_bytes > 0);
        let exact = index_bytes;
        let mut work = 7;
        let mut calls = 0;
        let mut cancel = || { calls += 1; false };
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, exact, &mut cancel);
        InstalledFltBindings::new(&installed, &mut budget).unwrap();
        prop_assert_eq!(budget.finish(), 0);
        let complete_work = work;
        let cancel_at = seed % calls + 1;
        let mut work = 7;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, complete_work, exact, &mut cancel);
        InstalledFltBindings::new(&installed, &mut budget).unwrap();
        prop_assert_eq!(budget.work_used(), complete_work);
        prop_assert_eq!(budget.finish(), 0);
        let mut calls = 0;
        let mut cancel = || { calls += 1; calls == cancel_at };
        let mut work = 7;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, exact, &mut cancel);
        prop_assert!(matches!(InstalledFltBindings::new(&installed, &mut budget),
            Err(InstalledFltBindingError::Resource(DynamicReflectionError::Cancelled))));
        prop_assert!(budget.work_used() >= 7 && budget.work_used() <= complete_work);
        let mut cancel = || false;
        for (work_limit, bytes, expected) in [
            (complete_work - 1, exact, DynamicReflectionError::WorkLimit),
            (1_000_000, exact - 1, DynamicReflectionError::PayloadByteLimit),
        ] {
            let mut work = 7;
            let mut budget = ReflectedCodecBudget::new(&mut work, work_limit, bytes, &mut cancel);
            match InstalledFltBindings::new(&installed, &mut budget) {
                Err(InstalledFltBindingError::Resource(actual)) => prop_assert_eq!(actual, expected),
                _ => return Err(TestCaseError::fail("incomplete index must not publish")),
            }
        }
    }

    #[test]
    fn mixed_index_round_trips_grammar_and_refuses_semantic_only_outputs(
        positions in prop::collection::vec(any::<u8>(), 1..9),
        depth in 0usize..5,
    ) {
        let mut core = mixed(&positions, true);
        core.theory.constructors.push(TheoryConstructorV1 {
            name: "Hidden".into(), domain: vec![], codomain: "Expr".into(),
        });
        let installed = install_binding_core(&core);
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 10_000_000, 10_000_000, &mut cancel);
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).unwrap();
        let (category, sort) = adapter.select_category("Expr", &mut budget).unwrap();
        let mut term = GroundTerm::nullary("Zero");
        for _ in 0..depth {
            term = GroundTerm::new("Pair", vec![term, GroundTerm::nullary("One")]);
        }
        let owner = crate::language_install::grammar_fingerprint_label(installed.commitment().language_fingerprint);
        let par = reflect_ground_term_par(&term, &owner);
        let input = adapter.to_kernel(&par, category, input_limits(), &mut budget).unwrap();
        let outputs = adapter.reflect_roots(input.egraph(), std::iter::once((input.root(), sort)), 1, sort, &mut budget).unwrap();
        prop_assert_eq!(outputs, vec![par]);
        prop_assert!(adapter.render_admitted_sexpr(&input, sort, 1_000_000, &mut budget).is_ok());

        let hidden = adapter.bindings.image().constructors.last().unwrap();
        prop_assert!(hidden.grammar.is_none());
        let mut graph = EGraph::with_config(EGraphConfig::default());
        let root = graph.add(ENode::new(
            theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(hidden.id)),
            vec![],
        ));
        let input = admitted(graph, root);
        prop_assert!(matches!(adapter.render_admitted_sexpr(&input, sort, 1_000_000, &mut budget),
            Err(InstalledFltError::UnsupportedOrMalformed("checked display constructor has no label"))));
        prop_assert!(matches!(adapter.reflect_roots(input.egraph(), std::iter::once((input.root(), sort)), 1, sort, &mut budget),
            Err(InstalledFltError::UnsupportedOrMalformed("kernel constructor binding"))));
        let par = reflect_ground_term_par(&GroundTerm::nullary("Hidden"), &owner);
        prop_assert!(adapter.to_kernel(&par, category, input_limits(), &mut budget).is_err());
    }
}

/// The pair language with one registered rewrite, `First(p:Expr): (Pair p Zero) ~> p`, the only
/// member of the rewrite graph `R` over `Expr`. Its derivation constructor is `First : Expr -> R`.
fn registered_first_core() -> LanguageCoreV1 {
    let mut value =
        pair_value("RegisteredIndex", RhoValue::List(vec![RhoValue::String("Construct".into())]));
    let RhoValue::Map(fields) = &mut value else {
        unreachable!()
    };
    let text = |value: &str| RhoValue::String(value.into());
    let map = |values: Vec<(&str, RhoValue)>| {
        RhoValue::Map(
            values
                .into_iter()
                .map(|(key, value)| (key.into(), value))
                .collect(),
        )
    };
    fields.insert("mettail".into(), text("language/3"));
    fields.insert(
        "rewrite_graphs".into(),
        RhoValue::List(vec![map(vec![("name", text("R")), ("endpoint", text("Expr"))])]),
    );
    fields.insert(
        "rewrites".into(),
        RhoValue::List(vec![map(vec![
            ("name", text("First")),
            ("graph", text("R")),
            (
                "context",
                RhoValue::List(vec![RhoValue::List(vec![text("typed"), text("p"), text("Expr")])]),
            ),
            (
                "left",
                RhoValue::List(vec![text("Pair"), text("p"), RhoValue::List(vec![text("Zero")])]),
            ),
            ("right", text("p")),
        ])]),
    );
    mettail_elab::canonical::value_to_language_core(&value)
        .expect("the registered pair language elaborates")
}

#[test]
fn registered_derivations_leave_ordinary_installed_syntax_available() {
    let core = registered_first_core();
    assert_eq!(core.theory.rewrite_registrations.len(), 1);
    let installed = install_binding_core(&core);
    let mut work = 0;
    let mut cancel = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
    let adapter = InstalledFltAdapter::new(&installed, &mut budget).unwrap();
    let registration = &adapter.bindings.image().rewrite_registrations[0];
    let derivation = adapter
        .bindings
        .constructor_by_id(registration.constructor, &mut budget)
        .unwrap()
        .unwrap();
    assert!(derivation.signature.grammar.is_none());
    // The derivation constructor has no grammar production, but it is bound at its graph sort,
    // so that a derivation value converts to the kernel and reflects back (ruling A3).
    let bound = adapter
        .bindings
        .constructor(derivation.signature.codomain, derivation.label, &mut budget)
        .expect("bounded forward lookup")
        .expect("the derivation constructor is bound at its graph sort");
    assert!(std::ptr::eq(bound.signature, derivation.signature));
    let (category, _) = adapter.select_category("Expr", &mut budget).unwrap();
    let owner = crate::language_install::grammar_fingerprint_label(
        installed.commitment().language_fingerprint,
    );
    let par = reflect_ground_term_par(&GroundTerm::nullary("Zero"), &owner);
    adapter
        .to_kernel(&par, category, input_limits(), &mut budget)
        .unwrap();
}

/// Closed `Expr` terms of the pair language: `Zero`, `One` and nested `Pair`s.
fn pair_term() -> impl Strategy<Value = GroundTerm> {
    let leaf = prop_oneof![Just(GroundTerm::nullary("Zero")), Just(GroundTerm::nullary("One"))];
    leaf.prop_recursive(4, 24, 2, |inner| {
        (inner.clone(), inner).prop_map(|(left, right)| GroundTerm::new("Pair", vec![left, right]))
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    /// An R value `(First t)` converts to the kernel at the graph sort `R` and reflects back to
    /// the same value. The oracle is the generated value. The same value is refused at the
    /// endpoint sort `Expr`, and the endpoint value `t` is refused at `R`.
    #[test]
    fn derivation_values_round_trip_at_their_graph_sort(argument in pair_term()) {
        let installed = install_binding_core(&registered_first_core());
        let mut work = 0;
        let mut cancel = || false;
        let mut budget =
            ReflectedCodecBudget::new(&mut work, 10_000_000, 10_000_000, &mut cancel);
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).expect("adapter");
        let graph = adapter.bindings.image().rewrite_registrations[0].graph;
        let (category, endpoint) =
            adapter.select_category("Expr", &mut budget).expect("endpoint category");
        let owner = crate::language_install::grammar_fingerprint_label(
            installed.commitment().language_fingerprint,
        );
        let endpoint_value = reflect_ground_term_par(&argument, &owner);
        let value = reflect_ground_term_par(&GroundTerm::new("First", vec![argument]), &owner);
        let input = adapter
            .to_kernel_at_sort(&value, graph, input_limits(), &mut budget)
            .expect("an R value converts at its graph sort");
        let outputs = adapter
            .reflect_roots(input.egraph(), std::iter::once((input.root(), graph)), 1, graph, &mut budget)
            .expect("an R value reflects at its graph sort");
        prop_assert_eq!(outputs.as_slice(), std::slice::from_ref(&value));
        prop_assert!(adapter.to_kernel_at_sort(&value, endpoint, input_limits(), &mut budget).is_err());
        prop_assert!(adapter.to_kernel_at_sort(&endpoint_value, graph, input_limits(), &mut budget).is_err());
        prop_assert!(adapter.to_kernel(&endpoint_value, category, input_limits(), &mut budget).is_ok());
    }
}
