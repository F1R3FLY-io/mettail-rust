//! Generated properties of the scope bridge (F1R3Lang M1, batch MS3). They
//! replace the proof P-C that report 04 proposed: ruling D9 tests Rust
//! behavior instead of proving it. Each property names the checked theorems
//! it mirrors; `formal/rocq/rewrite_extension/property-maps/ScopeBridge.json`
//! records the same mapping.
//!
//! The oracle is the object language of
//! `formal/rocq/rho_bridge/theories/MonikerScopeInstantiation.v`
//! (`oBound`, `oFree`, `oLam`, `oNode`) with the constructors `Zero`, `Mark`
//! and `Par`, transcribed directly: `instantiate`, `old_open` as `open`, its
//! inverse `close`, the shift `oshift_by`, and the free names. The oracle
//! never calls the bridge. `encode` stores a model term with the installed
//! heads (`Lam` holds a `Scope` of `[P -> P]`), and `decode` reads it back.

use super::scope_bridge::{
    abstraction_term, bound_name, bridge_image, constructor_term, free_name, limits, match_left,
    rule_program, slot_term, term, unary_scope, variable, LAM, MARK, PAR, PROCESS,
    PROCESS_FUNCTION, ZERO,
};
use super::*;
use crate::semantic_transition_kernel::scope_bridge::{
    add_atom, admits_dependencies, apply_stored_scope, close_scope, identity_floor, open_scope,
    output_escapes, CloseScope, DependencyCheck, EscapeScan, OpenScope, StoredApplication,
};
use mettail_grammar_core::{TheoryImagePremiseFormV1, TheoryVariableRoleV1};
use proptest::prelude::*;

/// A term of the oracle language over one process sort.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Obj {
    Bound(u32),
    Free(u64),
    Lam(Box<Obj>),
    Zero,
    Mark(Box<Obj>),
    Par(Box<Obj>, Box<Obj>),
}

/// `oshift_by cutoff amount`.
fn shift(cutoff: u32, amount: u32, term: &Obj) -> Obj {
    match term {
        Obj::Bound(scope) if *scope < cutoff => Obj::Bound(*scope),
        Obj::Bound(scope) => Obj::Bound(scope + amount),
        Obj::Free(name) => Obj::Free(*name),
        Obj::Lam(body) => Obj::Lam(Box::new(shift(cutoff + 1, amount, body))),
        Obj::Zero => Obj::Zero,
        Obj::Mark(inner) => Obj::Mark(Box::new(shift(cutoff, amount, inner))),
        Obj::Par(left, right) => {
            Obj::Par(Box::new(shift(cutoff, amount, left)), Box::new(shift(cutoff, amount, right)))
        },
    }
}

/// `MonikerScopeInstantiation.instantiate depth argument body`.
fn instantiate(depth: u32, argument: &Obj, body: &Obj) -> Obj {
    match body {
        Obj::Bound(scope) => match scope.cmp(&depth) {
            std::cmp::Ordering::Less => Obj::Bound(*scope),
            std::cmp::Ordering::Equal => shift(0, depth, argument),
            std::cmp::Ordering::Greater => Obj::Bound(scope - 1),
        },
        Obj::Free(name) => Obj::Free(*name),
        Obj::Lam(inner) => Obj::Lam(Box::new(instantiate(depth + 1, argument, inner))),
        Obj::Zero => Obj::Zero,
        Obj::Mark(inner) => Obj::Mark(Box::new(instantiate(depth, argument, inner))),
        Obj::Par(left, right) => Obj::Par(
            Box::new(instantiate(depth, argument, left)),
            Box::new(instantiate(depth, argument, right)),
        ),
    }
}

/// `MonikerScopeInstantiation.old_open depth marker`.
fn open(depth: u32, marker: u64, body: &Obj) -> Obj {
    match body {
        Obj::Bound(scope) if *scope == depth => Obj::Free(marker),
        Obj::Bound(scope) => Obj::Bound(*scope),
        Obj::Free(name) => Obj::Free(*name),
        Obj::Lam(inner) => Obj::Lam(Box::new(open(depth + 1, marker, inner))),
        Obj::Zero => Obj::Zero,
        Obj::Mark(inner) => Obj::Mark(Box::new(open(depth, marker, inner))),
        Obj::Par(left, right) => {
            Obj::Par(Box::new(open(depth, marker, left)), Box::new(open(depth, marker, right)))
        },
    }
}

/// The inverse of `open` on a locally closed body: the marker becomes the
/// bound variable of the frame at `depth`.
fn close(depth: u32, marker: u64, body: &Obj) -> Obj {
    match body {
        Obj::Free(name) if *name == marker => Obj::Bound(depth),
        Obj::Free(name) => Obj::Free(*name),
        Obj::Bound(scope) => Obj::Bound(*scope),
        Obj::Lam(inner) => Obj::Lam(Box::new(close(depth + 1, marker, inner))),
        Obj::Zero => Obj::Zero,
        Obj::Mark(inner) => Obj::Mark(Box::new(close(depth, marker, inner))),
        Obj::Par(left, right) => {
            Obj::Par(Box::new(close(depth, marker, left)), Box::new(close(depth, marker, right)))
        },
    }
}

fn free_names(term: &Obj, names: &mut BTreeSet<u64>) {
    match term {
        Obj::Free(name) => {
            names.insert(*name);
        },
        Obj::Lam(inner) | Obj::Mark(inner) => free_names(inner, names),
        Obj::Par(left, right) => {
            free_names(left, names);
            free_names(right, names);
        },
        Obj::Bound(_) | Obj::Zero => {},
    }
}

fn names_of(term: &Obj) -> BTreeSet<u64> {
    let mut names = BTreeSet::new();
    free_names(term, &mut names);
    names
}

/// Make every `Bound` refer to one of `frames` outer frames or to an
/// enclosing `Lam`; with no such frame the leaf becomes `Zero`.
fn fit(term: Obj, frames: u32) -> Obj {
    match term {
        Obj::Bound(_) if frames == 0 => Obj::Zero,
        Obj::Bound(raw) => Obj::Bound(raw % frames),
        Obj::Lam(inner) => Obj::Lam(Box::new(fit(*inner, frames + 1))),
        Obj::Mark(inner) => Obj::Mark(Box::new(fit(*inner, frames))),
        Obj::Par(left, right) => {
            Obj::Par(Box::new(fit(*left, frames)), Box::new(fit(*right, frames)))
        },
        leaf => leaf,
    }
}

fn raw_term() -> impl Strategy<Value = Obj> {
    let leaf = prop_oneof![
        Just(Obj::Zero),
        (0u64..4).prop_map(Obj::Free),
        (0u32..4).prop_map(Obj::Bound),
    ];
    leaf.prop_recursive(5, 32, 2, |inner| {
        prop_oneof![
            inner.clone().prop_map(|body| Obj::Lam(Box::new(body))),
            inner.clone().prop_map(|body| Obj::Mark(Box::new(body))),
            (inner.clone(), inner)
                .prop_map(|(left, right)| Obj::Par(Box::new(left), Box::new(right))),
        ]
    })
}

/// A body under `frames` binders.
fn body_under(frames: u32) -> impl Strategy<Value = Obj> {
    raw_term().prop_map(move |term| fit(term, frames))
}

fn encode(graph: &mut EGraph<FramedSemanticOperator>, model: &Obj) -> EClassId {
    match model {
        Obj::Bound(depth) => bound_name(graph, PROCESS, *depth),
        Obj::Free(identity) => free_name(graph, PROCESS, *identity),
        Obj::Lam(body) => {
            let body = encode(graph, body);
            let scope = unary_scope(graph, PROCESS_FUNCTION, body);
            term(graph, LAM, vec![scope])
        },
        Obj::Zero => term(graph, ZERO, Vec::new()),
        Obj::Mark(inner) => {
            let inner = encode(graph, inner);
            term(graph, MARK, vec![inner])
        },
        Obj::Par(left, right) => {
            let left = encode(graph, left);
            let right = encode(graph, right);
            term(graph, PAR, vec![left, right])
        },
    }
}

fn scalar_identity(graph: &EGraph<FramedSemanticOperator>, class: EClassId) -> u64 {
    let [node] = graph.nodes(graph.find(class)) else {
        panic!("a scalar class has one node")
    };
    match stored_scalar_view(&node.op, &mut 0, u64::MAX, &mut || false) {
        Ok(Some(RuntimeLiteralRef::Integer(value))) => {
            u64::try_from(value).expect("identities are unsigned")
        },
        other => panic!("not an identity scalar: {other:?}"),
    }
}

fn decode(graph: &EGraph<FramedSemanticOperator>, class: EClassId) -> Obj {
    let [node] = graph.nodes(graph.find(class)) else {
        panic!("every class of the bridge has one node")
    };
    match StoredFieldHead::decode(&node.op, node.children.len()) {
        Some(StoredFieldHead::Bound { depth, .. }) => return Obj::Bound(depth),
        Some(StoredFieldHead::Free { .. }) => {
            return Obj::Free(scalar_identity(graph, node.children[0]));
        },
        _ => {},
    }
    let is = |constructor| {
        node.op == theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(constructor))
    };
    if is(ZERO) {
        Obj::Zero
    } else if is(MARK) {
        Obj::Mark(Box::new(decode(graph, node.children[0])))
    } else if is(PAR) {
        Obj::Par(
            Box::new(decode(graph, node.children[0])),
            Box::new(decode(graph, node.children[1])),
        )
    } else if is(LAM) {
        let [scope] = graph.nodes(graph.find(node.children[0])) else {
            panic!("a scope class has one node")
        };
        assert!(matches!(
            StoredFieldHead::decode(&scope.op, scope.children.len()),
            Some(StoredFieldHead::Scope { multiple: false, arity: 1, .. })
        ));
        Obj::Lam(Box::new(decode(graph, scope.children[0])))
    } else {
        panic!("unexpected operator {:?}", node.op)
    }
}

fn never_cancelled() -> bool {
    false
}

fn open_with(
    image: &TheorySemanticImageV1,
    graph: &mut EGraph<FramedSemanticOperator>,
    scope: EClassId,
    replacement: EClassId,
) -> EClassId {
    open_scope(
        OpenScope {
            image,
            scope,
            replacement,
            limits: limits(),
        },
        graph,
        &mut 0,
        &mut never_cancelled,
    )
    .expect("a locally closed scope opens")
}

fn close_with(
    image: &TheorySemanticImageV1,
    graph: &mut EGraph<FramedSemanticOperator>,
    body: EClassId,
    atom: EClassId,
) -> EClassId {
    close_scope(
        CloseScope {
            image,
            body,
            atom,
            function: PROCESS_FUNCTION,
            limits: limits(),
        },
        graph,
        &mut 0,
        &mut never_cancelled,
    )
    .expect("an atom of the domain sort closes")
}

/// A fresh atom for everything reachable from `roots`.
fn fresh_atom(graph: &mut EGraph<FramedSemanticOperator>, roots: &[EClassId]) -> (EClassId, u64) {
    let identity = identity_floor(graph, roots, &mut 0, u64::MAX, &mut never_cancelled)
        .expect("the floor of a finite term");
    (add_atom(graph, PROCESS, identity).expect("atom"), identity)
}

/// `(Lam ^x0.(Lam ^x1.( ... (Mark v) ... )))` with `binders` binders, `v`
/// allowed the binders in `allowance`, and `v` optionally the source of a
/// transition premise.
fn nested_dependency_rule(
    binders: u32,
    allowance: &[bool],
    premise_source: bool,
) -> TheoryRuleProgramV1 {
    use TheoryVariableRoleV1::{Binder, Derived, Input};
    let value = binders;
    let mut variables = Vec::new();
    for binder in 0..binders {
        let enclosing = (0..binder).collect::<Vec<_>>();
        variables.push(variable(binder, PROCESS, Binder, &enclosing));
    }
    let allowed = (0..binders)
        .filter(|binder| allowance[*binder as usize])
        .collect::<Vec<_>>();
    variables.push(variable(value, PROCESS, Input, &allowed));
    let mut premises = Vec::new();
    if premise_source {
        variables.push(variable(value + 1, PROCESS, Derived, &[]));
        premises.push(TheoryImagePremiseFormV1::Transition {
            source: TheoryVariableId(value),
            target: TheoryVariableId(value + 1),
        });
    }
    let mut terms = vec![slot_term(PROCESS, value), constructor_term(MARK, &[0])];
    let mut top = 1;
    for binder in (0..binders).rev() {
        terms.push(abstraction_term(PROCESS_FUNCTION, binder, top));
        terms.push(constructor_term(LAM, &[top + 1]));
        top += 2;
    }
    rule_program(variables, terms, premises, top, top)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// TypedRewriteContext.v: `opening_a_declared_binder_returns_its_selected_identity`,
    /// `closing_a_declared_binder_uses_its_checked_position`,
    /// `closing_and_opening_a_representable_binder_preserves_its_identity`,
    /// `nominal_frame_encoding_refines_existing_moniker_closing`.
    #[test]
    fn generated_open_is_the_moniker_open_and_close_restores_the_scope(body in body_under(1)) {
        let image = bridge_image();
        let mut graph = EGraph::new();
        let encoded = encode(&mut graph, &body);
        let scope = unary_scope(&mut graph, PROCESS_FUNCTION, encoded);
        let (atom, identity) = fresh_atom(&mut graph, &[scope]);
        let opened = open_with(&image, &mut graph, scope, atom);
        prop_assert_eq!(decode(&graph, opened), open(0, identity, &body));
        let closed = close_with(&image, &mut graph, opened, atom);
        prop_assert_eq!(graph.find(closed), graph.find(scope));
        prop_assert_eq!(close(0, identity, &open(0, identity, &body)), body);
    }

    /// TypedRewriteContext.v: `checked_freshness_requires_complete_observation`,
    /// `support_membership_matches_independent_free_dependency`.
    #[test]
    fn generated_freshness_is_exactly_absence_of_the_free_name(
        body in body_under(1),
        probe in 0u64..6,
    ) {
        let image = bridge_image();
        let mut graph = EGraph::new();
        let encoded = encode(&mut graph, &body);
        let scope = unary_scope(&mut graph, PROCESS_FUNCTION, encoded);
        let (atom, identity) = fresh_atom(&mut graph, &[scope]);
        let opened = open_with(&image, &mut graph, scope, atom);
        let names = names_of(&open(0, identity, &body));
        let probe_class = free_name(&mut graph, PROCESS, probe);
        for (needle, name) in [(atom, identity), (probe_class, probe)] {
            let fresh = freshness_holds(&graph, needle, opened, &mut 0, u64::MAX, &mut || false);
            prop_assert_eq!(fresh, Ok(!names.contains(&name)));
        }
    }

    /// TypedRewriteContext.v: `dependency_allowance_check_is_exact`,
    /// `new_binders_cannot_capture_an_existing_allowance`,
    /// `reverse_capture_refuses_the_dependency_assignment`; with MS3 deviation
    /// D2 for a premise source (RewriteFamilyNormalization.v `CoreStep`).
    #[test]
    fn generated_dependency_check_is_check_dependency_bound(
        binders in 1u32..4,
        raw in raw_term(),
        allowance in prop::collection::vec(any::<bool>(), 3),
        premise_source in any::<bool>(),
    ) {
        let mut image = bridge_image();
        image.rules.push(nested_dependency_rule(binders, &allowance, premise_source));
        let body = fit(raw, binders);
        let mut redex_model = Obj::Mark(Box::new(body));
        for _ in 0..binders {
            redex_model = Obj::Lam(Box::new(redex_model));
        }
        let mut graph = EGraph::new();
        let redex = encode(&mut graph, &redex_model);
        let floor = identity_floor(&graph, &[redex], &mut 0, u64::MAX, &mut never_cancelled)
            .expect("floor");

        // Oracle: open the binders outside in with the atoms floor, floor + 1, ...
        let mut opened = redex_model.clone();
        for binder in 0..binders {
            let Obj::Lam(inner) = opened else { panic!("a binder per level") };
            opened = open(0, floor + u64::from(binder), &inner);
        }
        let Obj::Mark(value) = opened else { panic!("the value under the binders") };
        let names = names_of(&value);
        let expected = (0..binders).all(|binder| {
            !names.contains(&(floor + u64::from(binder)))
                || allowance[binder as usize]
                || premise_source
        });

        let (matches, _) = match_left(&image, &mut graph, redex, PROCESS)
            .expect("the bridge matches");
        prop_assert_eq!(matches.len(), 1);
        let substitution = &matches[0];
        prop_assert_eq!(
            action_lookup(substitution, TheoryVariableId(binders)).map(|class| decode(&graph, class)),
            Some(*value)
        );
        let admitted = admits_dependencies(
            DependencyCheck { rule: &image.rules[0], substitution, redex },
            &graph,
            &mut 0,
            u64::MAX,
            &mut never_cancelled,
        );
        prop_assert_eq!(admitted, Ok(expected));
    }

    /// MonikerScopeInstantiation.v: `instantiation_is_debruijn_substitution`;
    /// TypedRewriteContext.v: `nominal_replacement_commutes_with_existing_moniker_instantiation`,
    /// `registered_unary_beta_refines_existing_capture_avoiding_substitution`.
    #[test]
    fn generated_stored_beta_is_moniker_instantiation(
        body in body_under(1),
        argument in body_under(0),
    ) {
        let image = bridge_image();
        let mut graph = EGraph::new();
        let encoded = encode(&mut graph, &body);
        let scope = unary_scope(&mut graph, PROCESS_FUNCTION, encoded);
        let argument_class = encode(&mut graph, &argument);
        let applied = apply_stored_scope(
            StoredApplication {
                image: &image,
                function: PROCESS_FUNCTION,
                children: &[scope, argument_class],
                limits: limits(),
            },
            &mut graph,
            &mut 0,
            &mut never_cancelled,
        )
        .expect("beta decides")
        .expect("a stored scope applies");
        prop_assert_eq!(decode(&graph, applied), instantiate(0, &argument, &body));
    }

    /// TypedRewriteContext.v: `allocated_rhs_binding_has_requested_sort_freshness_and_bound`,
    /// `rhs_allocation_preserves_observed_ambient_values`.
    #[test]
    fn generated_local_binders_are_fresh_and_keep_ambient_names_free(
        ambient in body_under(0),
        nested in any::<bool>(),
    ) {
        use TheoryVariableRoleV1::{Binder, Input};
        // right side (Lam ^z0.(Par p z0)) or (Lam ^z0.(Lam ^z1.(Par (Par p z0) z1)))
        let image = bridge_image();
        let mut variables = vec![variable(0, PROCESS, Input, &[])];
        for local in [1, 2] {
            let mut declaration = variable(local, PROCESS, Binder, &[]);
            declaration.local_binder = true;
            variables.push(declaration);
        }
        let mut terms = vec![slot_term(PROCESS, 0), slot_term(PROCESS, 1), slot_term(PROCESS, 2)];
        terms.push(constructor_term(PAR, &[0, 1]));
        let top = if nested {
            terms.push(constructor_term(PAR, &[3, 2]));
            terms.push(abstraction_term(PROCESS_FUNCTION, 2, 4));
            terms.push(constructor_term(LAM, &[5]));
            terms.push(abstraction_term(PROCESS_FUNCTION, 1, 6));
            terms.push(constructor_term(LAM, &[7]));
            8
        } else {
            terms.push(abstraction_term(PROCESS_FUNCTION, 1, 3));
            terms.push(constructor_term(LAM, &[4]));
            5
        };
        let rule = rule_program(variables, terms, Vec::new(), top, top);
        let mut graph = EGraph::new();
        let ambient_class = encode(&mut graph, &ambient);
        let output = instantiate_rule_term(
            TermInstantiation {
                image: &image,
                terms: &rule.terms,
                variables: &rule.variables,
                substitution: &vec![(TheoryVariableId(0), ambient_class)],
                root: rule.right,
                limits: limits(),
            },
            &mut graph,
            &mut 0,
            &mut never_cancelled,
        )
        .expect("local binders are allocated");
        let expected = if nested {
            Obj::Lam(Box::new(Obj::Lam(Box::new(Obj::Par(
                Box::new(Obj::Par(Box::new(ambient.clone()), Box::new(Obj::Bound(1)))),
                Box::new(Obj::Bound(0)),
            )))))
        } else {
            Obj::Lam(Box::new(Obj::Par(Box::new(ambient.clone()), Box::new(Obj::Bound(0)))))
        };
        prop_assert_eq!(decode(&graph, output), expected);
        prop_assert_eq!(names_of(&decode(&graph, output)), names_of(&ambient));
    }

    /// TypedRewriteContext.v: `scope_extrusion_preserves_dependencies_exactly_when_fresh`,
    /// `checked_scope_extrusion_requires_complete_freshness`.
    #[test]
    fn generated_forward_extrusion_keeps_the_sibling_names_free(
        sibling in body_under(0),
        body in body_under(1),
    ) {
        let image = bridge_image();
        let mut graph = EGraph::new();
        let sibling_class = encode(&mut graph, &sibling);
        let encoded = encode(&mut graph, &body);
        let scope = unary_scope(&mut graph, PROCESS_FUNCTION, encoded);
        let redex = term(&mut graph, LAM, vec![scope]);
        let redex = term(&mut graph, PAR, vec![sibling_class, redex]);
        let (atom, _) = fresh_atom(&mut graph, &[redex]);
        let opened = open_with(&image, &mut graph, scope, atom);
        let moved = term(&mut graph, PAR, vec![sibling_class, opened]);
        let closed = close_with(&image, &mut graph, moved, atom);
        let extruded = term(&mut graph, LAM, vec![closed]);
        let expected = Obj::Lam(Box::new(Obj::Par(
            Box::new(shift(0, 1, &sibling)),
            Box::new(body.clone()),
        )));
        prop_assert_eq!(decode(&graph, extruded), expected);
        let mut names = names_of(&sibling);
        names.extend(names_of(&body));
        prop_assert_eq!(names_of(&decode(&graph, extruded)), names);
    }

    /// RewriteScopedFamilyEvidence.v: `an_escaped_child_dependency_refuses_selected_family_support`;
    /// RewriteFamilyNormalization.v: `accepted_family_has_no_escaped_argument`.
    #[test]
    fn generated_output_escapes_exactly_when_it_keeps_the_frame_atom(body in body_under(1)) {
        use TheoryVariableRoleV1::{Binder, Input};
        let image = bridge_image();
        let rule = rule_program(
            vec![variable(0, PROCESS, Binder, &[]), variable(1, PROCESS, Input, &[0])],
            vec![
                slot_term(PROCESS, 1),
                abstraction_term(PROCESS_FUNCTION, 0, 0),
                constructor_term(LAM, &[1]),
            ],
            Vec::new(),
            2,
            1,
        );
        let mut graph = EGraph::new();
        let encoded = encode(&mut graph, &body);
        let scope = unary_scope(&mut graph, PROCESS_FUNCTION, encoded);
        let redex = term(&mut graph, LAM, vec![scope]);
        let (atom, identity) = fresh_atom(&mut graph, &[redex]);
        let opened = open_with(&image, &mut graph, scope, atom);
        let substitution = vec![(TheoryVariableId(0), atom), (TheoryVariableId(1), opened)];
        let escapes = output_escapes(
            EscapeScan { rule: &rule, substitution: &substitution, redex, output: opened },
            &graph,
            &mut 0,
            u64::MAX,
            &mut never_cancelled,
        );
        prop_assert_eq!(escapes, Ok(names_of(&open(0, identity, &body)).contains(&identity)));
        let closed = close_with(&image, &mut graph, opened, atom);
        let rebuilt = term(&mut graph, LAM, vec![closed]);
        let escapes = output_escapes(
            EscapeScan { rule: &rule, substitution: &substitution, redex, output: rebuilt },
            &graph,
            &mut 0,
            u64::MAX,
            &mut never_cancelled,
        );
        prop_assert_eq!(escapes, Ok(false));
    }
}
