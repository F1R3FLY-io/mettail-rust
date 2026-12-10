//! Unit tests of the scope bridge (F1R3Lang M1, batch MS3).
//!
//! The image is `signature_image` with the names sort `N` (16), the function
//! sort `[N -> P]` (17) and the constructors `Par`, `Lam`, `New` and `Use`.
//! Installed terms are built with stored heads exactly as `publish_source`
//! stores them: a binder is `Scope { sort, false, 1 }[body]`, a bound name is
//! `Bound { sort, depth, 0 }` and a free name is `Free { sort }[identity,
//! Absent]`. Rule programs are written as lowered arenas, as
//! `tests/term_construction.rs` writes them.
//!
//! `match_left` repeats the multi-pass protocol of the transition Horn block:
//! unify, materialize the requests, unify again. The generated properties in
//! `scope_bridge_properties.rs` reuse these helpers.

use super::*;
use crate::semantic_transition_kernel::scope_bridge::{
    admits_dependencies, close_scope, open_scope, output_escapes, CloseScope, DependencyCheck,
    EscapeScan, OpenScope, ScopeOpenings,
};
use mettail_grammar_core::{
    TheoryImagePremiseFormV1, TheoryImagePremiseNodeV1, TheoryImageTermNodeV1,
    TheoryImageVariableV1, TheoryTermId, TheoryVariableRoleV1,
};

pub(super) const PROCESS: TheorySortId = TheorySortId(2);
pub(super) const PROCESS_FUNCTION: TheorySortId = TheorySortId(7);
pub(super) const MULTIPLE_FUNCTION: TheorySortId = TheorySortId(9);
pub(super) const NAME: TheorySortId = TheorySortId(16);
pub(super) const NAME_FUNCTION: TheorySortId = TheorySortId(17);
pub(super) const ZERO: TheoryConstructorId = TheoryConstructorId(0);
pub(super) const ONE: TheoryConstructorId = TheoryConstructorId(1);
pub(super) const MARK: TheoryConstructorId = TheoryConstructorId(2);
pub(super) const PAR: TheoryConstructorId = TheoryConstructorId(3);
pub(super) const LAM: TheoryConstructorId = TheoryConstructorId(4);
pub(super) const NEW: TheoryConstructorId = TheoryConstructorId(5);
pub(super) const USE: TheoryConstructorId = TheoryConstructorId(6);

/// `signature_image` with `N`, `[N -> P]`, `Par : P, P -> P`,
/// `Lam : [P -> P] -> P`, `New : [N -> P] -> P` and `Use : N -> P`.
pub(super) fn bridge_image() -> TheorySemanticImageV1 {
    let mut image = signature_image();
    image
        .sorts
        .push(sort(16, TheorySortKindImageV1::Syntax { literal: None }));
    image.sorts.push(sort(
        17,
        TheorySortKindImageV1::Function {
            domain: NAME,
            codomain: PROCESS,
            multiple: false,
        },
    ));
    let domains = [vec![PROCESS, PROCESS], vec![PROCESS_FUNCTION], vec![NAME_FUNCTION], vec![NAME]];
    image.constructors.reserve_exact(domains.len());
    for domain in domains {
        image.constructors.push(TheoryConstructorImageV1 {
            id: TheoryConstructorId(image.constructors.len() as u32),
            domain,
            codomain: PROCESS,
            grammar: None,
        });
    }
    image
}

pub(super) fn limits() -> TermConstructionLimits {
    TermConstructionLimits {
        work: 1_000_000,
        nodes: 100_000,
        bytes: 1 << 24,
    }
}

pub(super) fn stored_node(
    graph: &mut EGraph<FramedSemanticOperator>,
    head: StoredFieldHead,
    children: Vec<EClassId>,
) -> EClassId {
    graph.add(ENode::new(head.encode().expect("stored head encoding"), children))
}

/// `Free { sort }[identity, Absent]`, the class that `add_atom` also builds.
pub(super) fn free_name(
    graph: &mut EGraph<FramedSemanticOperator>,
    sort: TheorySortId,
    identity: u64,
) -> EClassId {
    let scalar = encode_stored_scalar(&TheoryLiteralV1::Integer(i128::from(identity)))
        .expect("identity scalar encoding");
    let identity = graph.add(ENode::leaf(scalar));
    let absent = stored_node(graph, StoredFieldHead::Payload(StoredPayloadTag::Absent), Vec::new());
    stored_node(graph, StoredFieldHead::Free { sort }, vec![identity, absent])
}

pub(super) fn bound_name(
    graph: &mut EGraph<FramedSemanticOperator>,
    sort: TheorySortId,
    depth: u32,
) -> EClassId {
    stored_node(graph, StoredFieldHead::Bound { sort, depth, slot: 0 }, Vec::new())
}

pub(super) fn unary_scope(
    graph: &mut EGraph<FramedSemanticOperator>,
    function: TheorySortId,
    body: EClassId,
) -> EClassId {
    let head = StoredFieldHead::Scope {
        sort: function,
        multiple: false,
        arity: 1,
    };
    stored_node(graph, head, vec![body])
}

pub(super) fn term(
    graph: &mut EGraph<FramedSemanticOperator>,
    constructor: TheoryConstructorId,
    children: Vec<EClassId>,
) -> EClassId {
    add(graph, TheoryImageOperatorV1::Constructor(constructor), children)
}

pub(super) fn variable(
    id: u32,
    sort: TheorySortId,
    role: TheoryVariableRoleV1,
    dependency_scope: &[u32],
) -> TheoryImageVariableV1 {
    TheoryImageVariableV1 {
        id: TheoryVariableId(id),
        sort,
        role,
        context_index: None,
        binding_role:
            mettail_grammar_core::rewrite_family::binding_roles::BindingRole::OrdinaryValue,
        dependency_scope: dependency_scope
            .iter()
            .copied()
            .map(TheoryVariableId)
            .collect(),
        local_binder: false,
    }
}

pub(super) fn slot_term(sort: TheorySortId, variable: u32) -> TheoryImageTermNodeV1 {
    TheoryImageTermNodeV1 {
        sort,
        form: TheoryImageTermFormV1::Slot(TheoryVariableId(variable)),
    }
}

fn apply_term(
    sort: TheorySortId,
    operator: TheoryImageOperatorV1,
    arguments: &[u32],
    slots: &[u32],
) -> TheoryImageTermNodeV1 {
    TheoryImageTermNodeV1 {
        sort,
        form: TheoryImageTermFormV1::Apply {
            operator,
            arguments: arguments.iter().copied().map(TheoryTermId).collect(),
            slots: slots.iter().copied().map(TheoryVariableId).collect(),
            remainder: None,
            pathmap_mode: None,
        },
    }
}

pub(super) fn constructor_term(
    constructor: TheoryConstructorId,
    arguments: &[u32],
) -> TheoryImageTermNodeV1 {
    apply_term(PROCESS, TheoryImageOperatorV1::Constructor(constructor), arguments, &[])
}

/// `^binder.body` at the function sort `function`.
pub(super) fn abstraction_term(
    function: TheorySortId,
    binder: u32,
    body: u32,
) -> TheoryImageTermNodeV1 {
    apply_term(
        function,
        TheoryImageOperatorV1::Abstraction { sort: function },
        &[body],
        &[binder],
    )
}

/// `(eval abstraction argument)` at the codomain `PROCESS`.
pub(super) fn application_term(
    function: TheorySortId,
    abstraction: u32,
    argument: u32,
) -> TheoryImageTermNodeV1 {
    apply_term(
        PROCESS,
        TheoryImageOperatorV1::Substitution { sort: PROCESS, function },
        &[abstraction, argument],
        &[],
    )
}

pub(super) fn rule_program(
    variables: Vec<TheoryImageVariableV1>,
    terms: Vec<TheoryImageTermNodeV1>,
    premises: Vec<TheoryImagePremiseFormV1>,
    left: u32,
    right: u32,
) -> TheoryRuleProgramV1 {
    let premise_count = u32::try_from(premises.len()).expect("few premises");
    let term_count = u32::try_from(terms.len()).expect("few terms");
    let charge = mettail_grammar_core::TheoryWorkChargeV1 {
        pattern_nodes: term_count,
        template_nodes: term_count,
        premise_nodes: premise_count,
        variable_slots: u32::try_from(variables.len()).expect("few variables"),
    };
    TheoryRuleProgramV1 {
        id: TheoryRuleProgramId(0),
        origin: TheoryRuleOriginV1::Rewrite { source: 0 },
        disposition: TheoryRuleDispositionV1::Executable,
        name: "scope-bridge".into(),
        variables,
        terms,
        premises: premises
            .into_iter()
            .map(|form| TheoryImagePremiseNodeV1 { form })
            .collect(),
        premise_roots: (0..premise_count).collect(),
        left: TheoryTermId(left),
        right: TheoryTermId(right),
        charge,
    }
}

fn never_cancelled() -> bool {
    false
}

fn evaluator<'a>(
    image: &'a TheorySemanticImageV1,
    graph: &'a EGraph<FramedSemanticOperator>,
    scope_openings: ScopeOpenings,
) -> HornEvaluator<'a, fn() -> bool> {
    HornEvaluator {
        image,
        egraph: graph,
        work: 0,
        work_limit: 1_000_000,
        ground_key_nodes: 100_000,
        ground_key_bytes: 1 << 24,
        ground_key_limit_reason: SemanticMatchUndetermined::InputLimitExceeded,
        is_cancelled: never_cancelled,
        synthetic_terms: Vec::new(),
        lexical_scopes: Vec::new(),
        collection_states: Vec::new(),
        comprehension_states: Vec::new(),
        derived_collections: Vec::new(),
        next_activation: 0,
        scope_openings,
    }
}

/// The matches of the left side of `image.rules[0]` against `root`, and the
/// number of passes: the transition Horn block's protocol.
pub(super) fn match_left(
    image: &TheorySemanticImageV1,
    graph: &mut EGraph<FramedSemanticOperator>,
    root: EClassId,
    sort: TheorySortId,
) -> Result<(Vec<ActionSubstitution>, usize), SemanticMatchUndetermined> {
    let rule = &image.rules[0];
    let mut openings = ScopeOpenings::enabled();
    let mut passes = 0;
    loop {
        passes += 1;
        let mut horn = evaluator(image, graph, openings);
        let activation = horn.fresh_activation()?;
        let equation = [(
            HornTermRef::Clause {
                activation,
                rule: HornRuleRef::Transition(rule.id),
                term: rule.left,
                scope: None,
            },
            HornTermRef::Ground { class: root, sort },
        )];
        let solutions = horn.unify_all(&equation, &Vec::new(), 64)?;
        let mut projected = Vec::with_capacity(solutions.len());
        for solution in &solutions {
            projected.push(horn.project_transition_substitution(rule, activation, solution)?);
        }
        let synthetic = std::mem::take(&mut horn.synthetic_terms);
        openings = std::mem::take(&mut horn.scope_openings);
        drop(horn);
        if !openings.has_requests() {
            let mut matches = Vec::with_capacity(projected.len());
            for substitution in &projected {
                matches.push(materialize_horn_substitution(
                    graph,
                    &synthetic,
                    substitution,
                    &mut 0,
                    limits(),
                    &mut never_cancelled,
                )?);
            }
            return Ok((matches, passes));
        }
        openings.materialize(image, graph, root, &mut 0, limits(), &mut never_cancelled)?;
    }
}

/// `(Lam ^x.(Mark x))` with `x : P`.
fn lambda_mark_rule() -> TheoryRuleProgramV1 {
    use TheoryVariableRoleV1::Binder;
    rule_program(
        vec![variable(0, PROCESS, Binder, &[])],
        vec![
            slot_term(PROCESS, 0),
            constructor_term(MARK, &[0]),
            abstraction_term(PROCESS_FUNCTION, 0, 1),
            constructor_term(LAM, &[2]),
        ],
        Vec::new(),
        3,
        3,
    )
}

#[test]
fn an_abstraction_pattern_opens_an_installed_scope_in_two_passes() {
    let mut image = bridge_image();
    image.rules.push(lambda_mark_rule());
    let mut graph = EGraph::new();
    let bound = bound_name(&mut graph, PROCESS, 0);
    let body = term(&mut graph, MARK, vec![bound]);
    let scope = unary_scope(&mut graph, PROCESS_FUNCTION, body);
    let root = term(&mut graph, LAM, vec![scope]);

    let (matches, passes) =
        match_left(&image, &mut graph, root, PROCESS).expect("the bridge matches");
    assert_eq!(passes, 2, "one pass requests the opening and the next one uses it");
    let [substitution] = matches.as_slice() else {
        panic!("exactly one match, got {matches:?}")
    };
    // The redex holds no name, so the first atom has identity 0.
    let atom = free_name(&mut graph, PROCESS, 0);
    assert_eq!(action_lookup(substitution, TheoryVariableId(0)), Some(atom));
}

#[test]
fn the_binder_must_meet_its_atom_in_the_body() {
    let mut image = bridge_image();
    image.rules.push(lambda_mark_rule());
    let mut graph = EGraph::new();
    let other = free_name(&mut graph, PROCESS, 5);
    let body = term(&mut graph, MARK, vec![other]);
    let scope = unary_scope(&mut graph, PROCESS_FUNCTION, body);
    let root = term(&mut graph, LAM, vec![scope]);

    let (matches, passes) =
        match_left(&image, &mut graph, root, PROCESS).expect("the bridge decides");
    assert_eq!(passes, 2);
    assert!(matches.is_empty(), "x is bound to the fresh atom, never to the free name 5");
}

#[test]
fn two_nested_binders_open_over_three_passes_with_distinct_atoms() {
    use TheoryVariableRoleV1::Binder;
    // (Lam ^x.(Lam ^y.(Par x y)))
    let mut image = bridge_image();
    image.rules.push(rule_program(
        vec![variable(0, PROCESS, Binder, &[]), variable(1, PROCESS, Binder, &[0])],
        vec![
            slot_term(PROCESS, 0),
            slot_term(PROCESS, 1),
            constructor_term(PAR, &[0, 1]),
            abstraction_term(PROCESS_FUNCTION, 1, 2),
            constructor_term(LAM, &[3]),
            abstraction_term(PROCESS_FUNCTION, 0, 4),
            constructor_term(LAM, &[5]),
        ],
        Vec::new(),
        6,
        6,
    ));
    let mut graph = EGraph::new();
    let outer_reference = bound_name(&mut graph, PROCESS, 1);
    let inner_reference = bound_name(&mut graph, PROCESS, 0);
    let pair = term(&mut graph, PAR, vec![outer_reference, inner_reference]);
    let inner_scope = unary_scope(&mut graph, PROCESS_FUNCTION, pair);
    let inner = term(&mut graph, LAM, vec![inner_scope]);
    let outer_scope = unary_scope(&mut graph, PROCESS_FUNCTION, inner);
    let root = term(&mut graph, LAM, vec![outer_scope]);

    let (matches, passes) =
        match_left(&image, &mut graph, root, PROCESS).expect("the bridge matches");
    assert_eq!(passes, 3, "the inner scope exists only after the outer opening");
    let [substitution] = matches.as_slice() else {
        panic!("exactly one match, got {matches:?}")
    };
    let first = free_name(&mut graph, PROCESS, 0);
    let second = free_name(&mut graph, PROCESS, 1);
    assert_eq!(action_lookup(substitution, TheoryVariableId(0)), Some(first));
    assert_eq!(action_lookup(substitution, TheoryVariableId(1)), Some(second));
}

#[test]
fn a_disabled_table_keeps_the_operator_mismatch() {
    let mut image = bridge_image();
    image.rules.push(lambda_mark_rule());
    let mut graph = EGraph::new();
    let bound = bound_name(&mut graph, PROCESS, 0);
    let body = term(&mut graph, MARK, vec![bound]);
    let scope = unary_scope(&mut graph, PROCESS_FUNCTION, body);
    let root = term(&mut graph, LAM, vec![scope]);

    let mut horn = evaluator(&image, &graph, ScopeOpenings::default());
    let activation = horn.fresh_activation().expect("activation");
    let equation = [(
        HornTermRef::Clause {
            activation,
            rule: HornRuleRef::Transition(TheoryRuleProgramId(0)),
            term: image.rules[0].left,
            scope: None,
        },
        HornTermRef::Ground { class: root, sort: PROCESS },
    )];
    let solutions = horn
        .unify_all(&equation, &Vec::new(), 64)
        .expect("unification decides");
    assert!(solutions.is_empty());
    assert!(!horn.scope_openings.has_requests());
}

#[test]
fn a_multiple_scope_fails_closed() {
    use TheoryVariableRoleV1::{Binder, Input};
    let mut image = bridge_image();
    image.rules.push(rule_program(
        vec![variable(0, PROCESS, Binder, &[]), variable(1, PROCESS, Input, &[0])],
        vec![slot_term(PROCESS, 1), abstraction_term(MULTIPLE_FUNCTION, 0, 0)],
        Vec::new(),
        1,
        1,
    ));
    let mut graph = EGraph::new();
    let zero = term(&mut graph, ZERO, Vec::new());
    let head = StoredFieldHead::Scope {
        sort: MULTIPLE_FUNCTION,
        multiple: true,
        arity: 2,
    };
    let root = stored_node(&mut graph, head, vec![zero]);
    assert_eq!(
        match_left(&image, &mut graph, root, MULTIPLE_FUNCTION).map(|(matches, _)| matches),
        Err(SemanticMatchUndetermined::PremiseEvaluationUnavailable),
        "`^` is unary, so a multiple scope has no nominal reading"
    );
}

#[test]
fn a_miller_pattern_closes_the_atom_out_of_the_matched_value() {
    use TheoryVariableRoleV1::{Binder, Input};
    // (Lam ^x.(Mark (eval q x))) with q : [P -> P]
    let mut image = bridge_image();
    image.rules.push(rule_program(
        vec![variable(0, PROCESS, Binder, &[]), variable(1, PROCESS_FUNCTION, Input, &[])],
        vec![
            slot_term(PROCESS_FUNCTION, 1),
            slot_term(PROCESS, 0),
            application_term(PROCESS_FUNCTION, 0, 1),
            constructor_term(MARK, &[2]),
            abstraction_term(PROCESS_FUNCTION, 0, 3),
            constructor_term(LAM, &[4]),
        ],
        Vec::new(),
        5,
        5,
    ));
    let mut graph = EGraph::new();
    let bound = bound_name(&mut graph, PROCESS, 0);
    let zero = term(&mut graph, ZERO, Vec::new());
    let pair = term(&mut graph, PAR, vec![bound, zero]);
    let marked = term(&mut graph, MARK, vec![pair]);
    let scope = unary_scope(&mut graph, PROCESS_FUNCTION, marked);
    let root = term(&mut graph, LAM, vec![scope]);

    let (matches, passes) =
        match_left(&image, &mut graph, root, PROCESS).expect("the bridge matches");
    assert_eq!(passes, 3, "open the binder, then close the atom out of the body");
    let [substitution] = matches.as_slice() else {
        panic!("exactly one match, got {matches:?}")
    };
    let expected = unary_scope(&mut graph, PROCESS_FUNCTION, pair);
    assert_eq!(
        action_lookup(substitution, TheoryVariableId(1)),
        Some(expected),
        "q is the scope of Par(x, Zero) over x"
    );
}

/// `(Lam ^x.(Mark p))` with `p : P`, optionally the source of `p ~> target`.
fn dependency_rule(dependency_scope: &[u32], premise_source: bool) -> TheoryRuleProgramV1 {
    use TheoryVariableRoleV1::{Binder, Derived, Input};
    let mut variables =
        vec![variable(0, PROCESS, Binder, &[]), variable(1, PROCESS, Input, dependency_scope)];
    let mut premises = Vec::new();
    if premise_source {
        variables.push(variable(2, PROCESS, Derived, &[]));
        premises.push(TheoryImagePremiseFormV1::Transition {
            source: TheoryVariableId(1),
            target: TheoryVariableId(2),
        });
    }
    rule_program(
        variables,
        vec![
            slot_term(PROCESS, 1),
            constructor_term(MARK, &[0]),
            abstraction_term(PROCESS_FUNCTION, 0, 1),
            constructor_term(LAM, &[2]),
        ],
        premises,
        3,
        3,
    )
}

/// The redex `Lam ^x.(Mark body)` and the substitution `x := atom 0`,
/// `p := body` with `Bound 0` opened to the atom.
fn opened_dependency_case(
    graph: &mut EGraph<FramedSemanticOperator>,
    mentions_binder: bool,
) -> (EClassId, ActionSubstitution) {
    let inner = if mentions_binder {
        bound_name(graph, PROCESS, 0)
    } else {
        term(graph, ZERO, Vec::new())
    };
    let body = term(graph, MARK, vec![inner]);
    let scope = unary_scope(graph, PROCESS_FUNCTION, body);
    let redex = term(graph, LAM, vec![scope]);
    let atom = free_name(graph, PROCESS, 0);
    let value = if mentions_binder {
        atom
    } else {
        term(graph, ZERO, Vec::new())
    };
    (redex, vec![(TheoryVariableId(0), atom), (TheoryVariableId(1), value)])
}

fn admits(rule: &TheoryRuleProgramV1, mentions_binder: bool) -> bool {
    let mut graph = EGraph::new();
    let (redex, substitution) = opened_dependency_case(&mut graph, mentions_binder);
    admits_dependencies(
        DependencyCheck { rule, substitution: &substitution, redex },
        &graph,
        &mut 0,
        1_000_000,
        &mut never_cancelled,
    )
    .expect("the dependency check decides")
}

#[test]
fn an_ambient_context_entry_cannot_depend_on_the_binder() {
    // TypedRewriteContext.v: reverse_capture_refuses_the_dependency_assignment.
    assert!(!admits(&dependency_rule(&[], false), true));
    assert!(admits(&dependency_rule(&[], false), false));
}

#[test]
fn a_pattern_variable_under_the_binder_may_depend_on_it() {
    // dependency_scope [x]: the elaborator's snapshot of a pattern variable.
    assert!(admits(&dependency_rule(&[0], false), true));
}

#[test]
fn a_premise_source_may_depend_on_its_enclosing_binder() {
    // MS3 deviation D2: CoreStep runs the premise in ambient ++ introduced_scope.
    assert!(admits(&dependency_rule(&[], true), true));
}

#[test]
fn an_output_that_keeps_the_frame_atom_escapes() {
    let rule = dependency_rule(&[0], false);
    let mut graph = EGraph::new();
    let (redex, substitution) = opened_dependency_case(&mut graph, true);
    let atom = free_name(&mut graph, PROCESS, 0);
    let escaped = term(&mut graph, MARK, vec![atom]);
    let bound = bound_name(&mut graph, PROCESS, 0);
    let closed_body = term(&mut graph, MARK, vec![bound]);
    let closed_scope = unary_scope(&mut graph, PROCESS_FUNCTION, closed_body);
    let closed = term(&mut graph, LAM, vec![closed_scope]);
    for (output, expected) in [(escaped, true), (closed, false)] {
        let escapes = output_escapes(
            EscapeScan {
                rule: &rule,
                substitution: &substitution,
                redex,
                output,
            },
            &graph,
            &mut 0,
            1_000_000,
            &mut never_cancelled,
        )
        .expect("the escape scan decides");
        assert_eq!(escapes, expected);
    }
}

#[test]
fn freshness_searches_through_stored_heads() {
    let mut graph = EGraph::new();
    let atom = free_name(&mut graph, PROCESS, 4);
    let other = free_name(&mut graph, PROCESS, 9);
    let bound = bound_name(&mut graph, PROCESS, 0);
    let pair = term(&mut graph, PAR, vec![atom, bound]);
    let scope = unary_scope(&mut graph, PROCESS_FUNCTION, pair);
    let root = term(&mut graph, LAM, vec![scope]);
    let fresh = |needle| freshness_holds(&graph, needle, root, &mut 0, 1_000_000, &mut || false);
    assert_eq!(fresh(atom), Ok(false));
    assert_eq!(fresh(other), Ok(true));
}

fn construct(
    image: &TheorySemanticImageV1,
    rule: &TheoryRuleProgramV1,
    substitution: &ActionSubstitution,
    graph: &mut EGraph<FramedSemanticOperator>,
) -> Result<EClassId, SemanticMatchUndetermined> {
    instantiate_rule_term(
        TermInstantiation {
            image,
            terms: &rule.terms,
            variables: &rule.variables,
            substitution,
            root: rule.right,
            limits: limits(),
        },
        graph,
        &mut 0,
        &mut never_cancelled,
    )
}

#[test]
fn a_right_side_local_binder_closes_a_fresh_atom() {
    use TheoryVariableRoleV1::{Binder, Input};
    // right side (Lam ^z.(Par p z)), z a local binder
    let image = bridge_image();
    let mut local = variable(1, PROCESS, Binder, &[]);
    local.local_binder = true;
    let rule = rule_program(
        vec![variable(0, PROCESS, Input, &[]), local],
        vec![
            slot_term(PROCESS, 0),
            slot_term(PROCESS, 1),
            constructor_term(PAR, &[0, 1]),
            abstraction_term(PROCESS_FUNCTION, 1, 2),
            constructor_term(LAM, &[3]),
        ],
        Vec::new(),
        4,
        4,
    );
    let mut graph = EGraph::new();
    let ambient = free_name(&mut graph, PROCESS, 7);
    let output = construct(&image, &rule, &vec![(TheoryVariableId(0), ambient)], &mut graph)
        .expect("a local binder is allocated");
    let bound = bound_name(&mut graph, PROCESS, 0);
    let pair = term(&mut graph, PAR, vec![ambient, bound]);
    let scope = unary_scope(&mut graph, PROCESS_FUNCTION, pair);
    let expected = term(&mut graph, LAM, vec![scope]);
    assert_eq!(output, expected, "the ambient name 7 stays free and z becomes Bound 0");
}

#[test]
fn a_reused_left_binder_closes_its_atom() {
    use TheoryVariableRoleV1::{Binder, Input};
    // right side (Lam ^x.p)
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
        2,
    );
    let mut graph = EGraph::new();
    let atom = free_name(&mut graph, PROCESS, 3);
    let value = term(&mut graph, MARK, vec![atom]);
    let substitution = vec![(TheoryVariableId(0), atom), (TheoryVariableId(1), value)];
    let output = construct(&image, &rule, &substitution, &mut graph).expect("closing succeeds");
    let bound = bound_name(&mut graph, PROCESS, 0);
    let body = term(&mut graph, MARK, vec![bound]);
    let scope = unary_scope(&mut graph, PROCESS_FUNCTION, body);
    assert_eq!(output, term(&mut graph, LAM, vec![scope]));
}

#[test]
fn a_nominal_binder_keeps_the_structural_abstraction() {
    use TheoryVariableRoleV1::{Binder, Input};
    let image = bridge_image();
    let rule = rule_program(
        vec![variable(0, PROCESS, Binder, &[]), variable(1, PROCESS, Input, &[0])],
        vec![slot_term(PROCESS, 1), abstraction_term(PROCESS_FUNCTION, 0, 0)],
        Vec::new(),
        1,
        1,
    );
    let mut graph = EGraph::new();
    let name = term(&mut graph, ONE, Vec::new());
    let value = term(&mut graph, MARK, vec![name]);
    let substitution = vec![(TheoryVariableId(0), name), (TheoryVariableId(1), value)];
    let output = construct(&image, &rule, &substitution, &mut graph).expect("nominal construction");
    let expected = add(
        &mut graph,
        TheoryImageOperatorV1::Abstraction { sort: PROCESS_FUNCTION },
        vec![name, value],
    );
    assert_eq!(output, expected, "the nominal route is unchanged");
}

#[test]
fn stored_beta_opens_the_function_scope_with_the_argument() {
    use TheoryVariableRoleV1::Input;
    // right side (eval q a)
    let image = bridge_image();
    let rule = rule_program(
        vec![variable(0, PROCESS_FUNCTION, Input, &[]), variable(1, PROCESS, Input, &[])],
        vec![
            slot_term(PROCESS_FUNCTION, 0),
            slot_term(PROCESS, 1),
            application_term(PROCESS_FUNCTION, 0, 1),
        ],
        Vec::new(),
        2,
        2,
    );
    let mut graph = EGraph::new();
    let bound = bound_name(&mut graph, PROCESS, 0);
    let zero = term(&mut graph, ZERO, Vec::new());
    let pair = term(&mut graph, PAR, vec![bound, zero]);
    let function = unary_scope(&mut graph, PROCESS_FUNCTION, pair);
    let argument = free_name(&mut graph, PROCESS, 3);
    let substitution = vec![(TheoryVariableId(0), function), (TheoryVariableId(1), argument)];
    let output = construct(&image, &rule, &substitution, &mut graph).expect("beta succeeds");
    assert_eq!(output, term(&mut graph, PAR, vec![argument, zero]));
}

#[test]
fn closing_an_atom_of_another_sort_is_refused() {
    let image = bridge_image();
    let mut graph = EGraph::new();
    let name = free_name(&mut graph, NAME, 0);
    let used = term(&mut graph, USE, vec![name]);
    assert_eq!(
        close_scope(
            CloseScope {
                image: &image,
                body: used,
                atom: name,
                function: PROCESS_FUNCTION,
                limits: limits(),
            },
            &mut graph,
            &mut 0,
            &mut never_cancelled,
        ),
        Err(SemanticMatchUndetermined::InvalidImageEvidence),
        "[P -> P] closes a P atom, not a name"
    );
    let scope = close_scope(
        CloseScope {
            image: &image,
            body: used,
            atom: name,
            function: NAME_FUNCTION,
            limits: limits(),
        },
        &mut graph,
        &mut 0,
        &mut never_cancelled,
    )
    .expect("[N -> P] closes a name");
    let bound = bound_name(&mut graph, NAME, 0);
    let body = term(&mut graph, USE, vec![bound]);
    assert_eq!(scope, unary_scope(&mut graph, NAME_FUNCTION, body));
    // The closed scope is a well-formed field of `New`: the kernel's own
    // validator accepts its `Bound` against the frame of the new scope.
    let root = term(&mut graph, NEW, vec![scope]);
    let (validation, _) = validate_ground_term_accounted(
        &image,
        &graph,
        root,
        PROCESS,
        SemanticInputLimits {
            work: 100_000,
            nodes: 2_000,
            bytes: 1 << 20,
        },
        0,
        never_cancelled,
    );
    assert_eq!(validation, Ok(()));
}

#[test]
fn a_nonzero_slot_of_the_opened_frame_is_refused() {
    // A unary scope has one slot; `Bound { depth: 0, slot: 1 }` under it is
    // not well formed, and opening refuses it instead of guessing.
    let image = bridge_image();
    let mut graph = EGraph::new();
    let wrong = stored_node(
        &mut graph,
        StoredFieldHead::Bound { sort: PROCESS, depth: 0, slot: 1 },
        Vec::new(),
    );
    let scope = unary_scope(&mut graph, PROCESS_FUNCTION, wrong);
    let atom = free_name(&mut graph, PROCESS, 0);
    assert_eq!(
        open_scope(
            OpenScope {
                image: &image,
                scope,
                replacement: atom,
                limits: limits()
            },
            &mut graph,
            &mut 0,
            &mut never_cancelled,
        ),
        Err(SemanticMatchUndetermined::InvalidImageEvidence)
    );
}

#[test]
fn opening_is_bounded_and_cancellable() {
    let image = bridge_image();
    let mut graph = EGraph::new();
    let bound = bound_name(&mut graph, PROCESS, 0);
    let mut body = term(&mut graph, MARK, vec![bound]);
    for _ in 0..16 {
        body = term(&mut graph, MARK, vec![body]);
    }
    let scope = unary_scope(&mut graph, PROCESS_FUNCTION, body);
    let atom = free_name(&mut graph, PROCESS, 0);
    let request = || OpenScope {
        image: &image,
        scope,
        replacement: atom,
        limits: TermConstructionLimits { work: 4, ..limits() },
    };
    assert_eq!(
        open_scope(request(), &mut graph, &mut 0, &mut never_cancelled),
        Err(SemanticMatchUndetermined::WorkBudgetExhausted),
        "the traversal charges the work budget"
    );
    assert_eq!(
        open_scope(OpenScope { limits: limits(), ..request() }, &mut graph, &mut 0, &mut || true,),
        Err(SemanticMatchUndetermined::Cancelled),
        "the traversal observes cancellation"
    );
    let opened = open_scope(
        OpenScope { limits: limits(), ..request() },
        &mut graph,
        &mut 0,
        &mut never_cancelled,
    )
    .expect("within the budget the scope opens");
    let [node] = graph.nodes(opened) else {
        panic!("one node per class")
    };
    assert_eq!(node.op, theory_operator_to_machine(&TheoryImageOperatorV1::Constructor(MARK)));
}
