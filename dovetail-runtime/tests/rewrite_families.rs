use dovetail::egraph::{EClassId, EGraph, ENode};
use dovetail::key::FramedSemanticOperator;
use mettail_dovetail_runtime::{
    compile_theory_semantic_image, theory_operator_to_machine, ProvenSemanticRewriteSteps,
    SemanticActionExecutionRequest, SemanticInputDecision, SemanticInputLimits,
    SemanticMatchRefutation, SemanticPremiseReceipt, SemanticRelationExecutionRequest,
    SemanticTransitionDecision, SemanticTransitionInput, SemanticTransitionLimits,
    SemanticTransitionMatcher, TheoryPatternRestoreError,
};
use mettail_elab::canonical::{
    value_to_language_core, RhoValue, ValueDecodeError, ValueToCoreError,
};
use mettail_grammar_core::{
    LanguageCoreV1, LanguageRight, LanguageRights, PathMapModeV1, TheoryActionId,
    TheoryConstructorId, TheoryImageAdmissionLimits, TheoryImageOperatorV1, TheoryRewriteBindingV1,
    TheoryRuleOriginV1, TheoryRuleProgramId, TheorySemanticImageV1, TheorySortId,
    TheorySortKindImageV1,
};
use proptest::prelude::*;

fn text(value: impl Into<String>) -> RhoValue {
    RhoValue::String(value.into())
}
fn list(values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    RhoValue::List(values.into_iter().collect())
}
fn node(tag: &str, values: impl IntoIterator<Item = RhoValue>) -> RhoValue {
    list(std::iter::once(text(tag)).chain(values))
}
fn map(values: impl IntoIterator<Item = (&'static str, RhoValue)>) -> RhoValue {
    RhoValue::Map(
        values
            .into_iter()
            .map(|(key, value)| (key.into(), value))
            .collect(),
    )
}
fn typed(name: &str, ty: RhoValue) -> RhoValue {
    node("typed", [text(name), ty])
}
fn term(name: &str, category: &str, domains: Vec<RhoValue>) -> RhoValue {
    map([
        ("label", text(name)),
        ("category", text(category)),
        (
            "context",
            list(
                domains
                    .iter()
                    .enumerate()
                    .map(|(index, ty)| node("param", [text(format!("arg{index}")), ty.clone()])),
            ),
        ),
        (
            "syntax",
            list(
                std::iter::once(node("lit", [text(name.to_lowercase())]))
                    .chain((0..domains.len()).map(|index| text(format!("arg{index}")))),
            ),
        ),
    ])
}
fn rule(
    name: &str,
    context: Vec<RhoValue>,
    left: RhoValue,
    right: RhoValue,
    premises: Vec<RhoValue>,
) -> RhoValue {
    map([
        ("name", text(name)),
        ("context", list(context)),
        ("left", left),
        ("right", right),
        ("premises", list(premises)),
    ])
}

#[derive(Clone, Copy, Debug)]
enum Context {
    Binders(usize),
    Collection(usize),
    Pair,
}

impl Context {
    fn depth(self) -> usize {
        if let Self::Binders(depth) = self {
            depth
        } else {
            0
        }
    }
    fn keyed(self) -> bool {
        matches!(self, Self::Collection(3 | 5))
    }
    fn ty(self) -> RhoValue {
        match self {
            Self::Binders(depth) => {
                (0..depth).fold(text("P"), |body, _| node("arrow", [text("N"), body]))
            },
            Self::Collection(0) => node("vec", [text("P")]),
            Self::Collection(1) => node("bag", [text("P")]),
            Self::Collection(2) => node("set", [text("P")]),
            Self::Collection(3) => node("map", [text("N"), text("P")]),
            Self::Collection(4) => node("pathmap", [text("P"), text("N")]),
            Self::Collection(5) => node("pathmap", [text("N"), text("P")]),
            Self::Collection(_) => unreachable!(),
            Self::Pair => text("P"),
        }
    }
    fn names(self) -> Vec<String> {
        (0..self.depth()).map(|index| format!("x{index}")).collect()
    }
    fn wrap(self, first: RhoValue, second: Option<RhoValue>) -> RhoValue {
        let child = match self {
            Self::Binders(_) => self
                .names()
                .iter()
                .rev()
                .fold(first, |body, name| node("^", [text(name), body])),
            Self::Collection(kind) => {
                let first = if self.keyed() {
                    node("product", [text("key"), first])
                } else {
                    first
                };
                let mut fields = vec![list([first]), RhoValue::Nil];
                if kind == 4 {
                    fields.push(text("set"));
                }
                if kind == 5 {
                    fields.push(text("map"));
                }
                node("coll", fields)
            },
            Self::Pair => return node("Outer", [first, second.unwrap()]),
        };
        node("Outer", [child])
    }
}

fn language(context: Context, explicit: bool, salt: u16) -> LanguageCoreV1 {
    let arguments = (0..context.depth().max(1))
        .map(|index| format!("n{index}"))
        .collect::<Vec<_>>();
    let names = context.names();
    let f = format!("family{salt}");
    let g = format!("other{salt}");
    let family_type = || {
        names
            .iter()
            .rev()
            .fold(node("rewrite", [text("P")]), |body, _| node("arrow", [text("N"), body]))
    };
    let projection = |side: &str, family: &str| node(side, [node(family, names.iter().map(text))]);
    let mut bindings = if context.keyed() {
        vec![typed("key", text("N"))]
    } else {
        vec![]
    };
    let pair = matches!(context, Context::Pair);
    let (left, right, premises) = if explicit {
        if pair {
            bindings.push(typed(&g, family_type()));
        }
        bindings.push(typed(&f, family_type()));
        (
            context.wrap(projection("s", &f), pair.then(|| projection("s", &g))),
            context.wrap(projection("t", &f), pair.then(|| projection("t", &g))),
            vec![],
        )
    } else {
        if pair {
            bindings.push(typed("second_source", text("P")));
        }
        bindings.push(typed("first_source", text("P")));
        let mut premises = Vec::new();
        if pair {
            premises.push(node("~>", [text("second_source"), text("second_target")]));
        }
        premises.push(node("~>", [text("first_source"), text("first_target")]));
        (
            context.wrap(text("first_source"), pair.then(|| text("second_source"))),
            context.wrap(text("first_target"), pair.then(|| text("second_target"))),
            premises,
        )
    };
    let child_context = arguments
        .iter()
        .map(|name| typed(name, text("N")))
        .collect::<Vec<_>>();
    let mut rewrites = vec![
        rule(
            "FirstStep",
            child_context.clone(),
            node("Tick", arguments.iter().map(text)),
            node("Done", arguments.iter().map(text)),
            vec![],
        ),
        rule("Under", bindings, left, right, premises),
    ];
    let mut terms = (0..context.depth().max(2))
        .map(|index| term(&format!("Name{index}"), "N", vec![]))
        .collect::<Vec<_>>();
    let domains = vec![text("N"); arguments.len()];
    terms.extend([
        term("Tick", "P", domains.clone()),
        term("Done", "P", domains.clone()),
        term(
            "Outer",
            "P",
            if pair {
                vec![text("P"), text("P")]
            } else {
                vec![context.ty()]
            },
        ),
    ]);
    if pair {
        terms.extend([term("OtherTick", "P", domains.clone()), term("OtherDone", "P", domains)]);
        rewrites.push(rule(
            "SecondStep",
            child_context,
            node("OtherTick", arguments.iter().map(text)),
            node("OtherDone", arguments.iter().map(text)),
            vec![],
        ));
    }
    value_to_language_core(&map([
        ("mettail", text("language/3")),
        ("name", text("FamilyExecution")),
        ("types", list([text("P"), text("N")])),
        ("terms", list(terms)),
        ("rewrites", list(rewrites)),
        ("oslf", map([])),
    ]))
    .expect("canonical family fixture lowers through the public adapter")
}

fn input_limits() -> SemanticInputLimits {
    SemanticInputLimits {
        work: 100_000,
        nodes: 512,
        bytes: 256 * 1024,
    }
}
fn limits() -> SemanticTransitionLimits {
    SemanticTransitionLimits {
        work: 1_000_000,
        normalization_steps: 64,
        outputs: 64,
        frontier: 256,
        proofs: 256,
        proof_nodes: 256,
        term_nodes: 512,
        term_bytes: 256 * 1024,
        output_nodes: 512,
        output_bytes: 256 * 1024,
    }
}
fn constructor_id(language: &LanguageCoreV1, name: &str) -> TheoryConstructorId {
    TheoryConstructorId(
        language
            .theory
            .constructors
            .iter()
            .position(|item| item.name == name)
            .unwrap() as u32,
    )
}
fn add(
    graph: &mut EGraph<FramedSemanticOperator>,
    operator: TheoryImageOperatorV1,
    children: Vec<EClassId>,
) -> EClassId {
    graph.add(ENode::new(theory_operator_to_machine(&operator), children))
}
fn ground(
    language: &LanguageCoreV1,
    image: &TheorySemanticImageV1,
    context: Context,
    reduced: bool,
) -> SemanticTransitionInput {
    let mut graph = EGraph::new();
    let names = (0..context.depth().max(2))
        .map(|index| {
            add(
                &mut graph,
                TheoryImageOperatorV1::Constructor(constructor_id(
                    language,
                    &format!("Name{index}"),
                )),
                vec![],
            )
        })
        .collect::<Vec<_>>();
    let arguments = names[..context.depth().max(1)].to_vec();
    let mut body = add(
        &mut graph,
        TheoryImageOperatorV1::Constructor(constructor_id(
            language,
            if reduced { "Done" } else { "Tick" },
        )),
        arguments,
    );
    let outer = constructor_id(language, "Outer");
    let mut sort = image.constructors[outer.0 as usize].domain[0];
    let children = match context {
        Context::Binders(depth) => {
            let mut functions = Vec::new();
            for _ in 0..depth {
                functions.push(sort);
                let TheorySortKindImageV1::Function { codomain, .. } =
                    image.sorts[sort.0 as usize].kind
                else {
                    panic!("registered function")
                };
                sort = codomain;
            }
            for (function, name) in functions.into_iter().zip(&names).rev() {
                body = add(
                    &mut graph,
                    TheoryImageOperatorV1::Abstraction { sort: function },
                    vec![*name, body],
                );
            }
            vec![body]
        },
        Context::Collection(which) => {
            let TheorySortKindImageV1::Collection { kind, element, .. } =
                image.sorts[sort.0 as usize].kind
            else {
                panic!("registered collection")
            };
            if context.keyed() {
                body = add(
                    &mut graph,
                    TheoryImageOperatorV1::Product { sort: element },
                    vec![names[1], body],
                );
            }
            let mut children = Vec::new();
            if which == 4 || which == 5 {
                children.push(add(
                    &mut graph,
                    TheoryImageOperatorV1::PathMapMode {
                        sort,
                        mode: if which == 4 {
                            PathMapModeV1::Set
                        } else {
                            PathMapModeV1::Map
                        },
                    },
                    vec![],
                ));
            }
            children.push(body);
            vec![add(
                &mut graph,
                TheoryImageOperatorV1::Collection { sort, element, kind },
                children,
            )]
        },
        Context::Pair => {
            let second = add(
                &mut graph,
                TheoryImageOperatorV1::Constructor(constructor_id(
                    language,
                    if reduced { "OtherDone" } else { "OtherTick" },
                )),
                vec![names[1]],
            );
            vec![body, second]
        },
    };
    let root = add(&mut graph, TheoryImageOperatorV1::Constructor(outer), children);
    match SemanticTransitionInput::admit(graph, root, input_limits(), || false) {
        SemanticInputDecision::Proven(input) => input,
        _ => panic!("finite ground family input admits"),
    }
}

fn steps(
    image: &TheorySemanticImageV1,
    relation_sort: TheorySortId,
    input: SemanticTransitionInput,
) -> ProvenSemanticRewriteSteps {
    let matcher =
        SemanticTransitionMatcher::restore(image).expect("restore checked semantic image");
    let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
    let (decision, work) = matcher.execute_rewrite_step_roster_accounted(
        SemanticRelationExecutionRequest {
            image,
            relation_sort,
            granted_rights: &rights,
            input,
            limits: limits(),
        },
        || false,
    );
    match decision {
        SemanticTransitionDecision::ProvenSteps(roster) => {
            assert_eq!(roster.work, work);
            roster
        },
        SemanticTransitionDecision::Undetermined { reason, .. } => {
            panic!("finite family execution was undetermined: {reason:?}")
        },
        SemanticTransitionDecision::Refuted { reason, .. } => {
            panic!("family execution was refused: {reason:?}")
        },
        _ => panic!("relation step must return a complete roster"),
    }
}
fn rule_name(image: &TheorySemanticImageV1, id: TheoryRuleProgramId) -> &str {
    &image.rules.iter().find(|rule| rule.id == id).unwrap().name
}

fn check(context: Context, salt: u16) {
    let mut observations = Vec::new();
    for explicit in [true, false] {
        let language = language(context, explicit, salt);
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile actual lowered family");
        let sort = image.constructors[constructor_id(&language, "Outer").0 as usize].codomain;
        let expected = ground(&language, &image, context, true);
        let before = ground(&language, &image, context, false);
        let before_key = before.exact_key().as_bytes().to_vec();
        let roster = steps(&image, sort, before);
        assert_eq!(roster.occurrences.len(), 1);
        let occurrence = &roster.occurrences[0];
        assert_eq!(occurrence.receipt.before, before_key);
        assert_eq!(occurrence.receipt.after.as_slice(), expected.exact_key().as_bytes());
        assert_eq!(rule_name(&image, occurrence.receipt.rule), "Under");
        let premises = occurrence
            .receipt
            .premises
            .iter()
            .map(|premise| match premise {
                SemanticPremiseReceipt::Transition { rule, premise, child_rule } => {
                    assert_eq!(rule_name(&image, *rule), "Under");
                    (*premise, rule_name(&image, *child_rule).to_owned())
                },
                other => panic!("unexpected family premise receipt: {other:?}"),
            })
            .collect::<Vec<_>>();
        let expected_premises = if matches!(context, Context::Pair) {
            vec![(0, "SecondStep".into()), (1, "FirstStep".into())]
        } else {
            vec![(0, "FirstStep".into())]
        };
        assert_eq!(premises, expected_premises);
        observations.push((occurrence.receipt.after.clone(), premises));
        assert!(steps(&image, sort, expected).occurrences.is_empty());
    }
    assert_eq!(observations[0], observations[1]);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]
    #[test]
    fn families_under_nested_binders_execute_as_ordinary_transition_rules(depth in 1usize..5, salt in any::<u16>()) {
        check(Context::Binders(depth), salt);
    }
    #[test]
    fn families_in_registered_collections_preserve_typed_context_and_exact_keys(which in 0usize..6, salt in any::<u16>()) {
        check(Context::Collection(which), salt);
    }
    #[test]
    fn independent_families_execute_in_declaration_order(salt in any::<u16>()) {
        check(Context::Pair, salt);
    }
}

#[test]
fn ordinary_transition_rule_under_one_binder_preserves_its_binding() {
    let context = Context::Binders(1);
    let language = language(context, false, 0);
    let image =
        compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default()).unwrap();
    let sort = image.constructors[constructor_id(&language, "Outer").0 as usize].codomain;
    let roster = steps(&image, sort, ground(&language, &image, context, false));
    assert_eq!(roster.occurrences.len(), 1);
    let expected = ground(&language, &image, context, true);
    assert_eq!(roster.occurrences[0].receipt.after.as_slice(), expected.exact_key().as_bytes());
}

// Graph selection of family premises.
//
// A family premise whose registration names graph `G` runs exactly the rules
// registered in `G`. A family premise with no registered graph (a legacy
// family) and an authored `S ~> T` premise run exactly the unnamed rules. One
// rule cannot hold both kinds: a family use keeps the surrounding constructor
// context on both sides, so the decoder refuses a rule whose authored premise
// changes a sibling field. The fixture registers child rules
// `Step{j}: Tick ~> Done{j}` in generated graphs, and a parent `Under` reads
// one child per field of `Outer(_, _)`. The oracle is the declaration itself:
// which graph owns each child, and which relation each parent field names.

/// One field of the parent rule `Under`.
#[derive(Clone, Copy, Debug)]
enum Slot {
    /// An ordinary binding `source: P` with the authored premise
    /// `source ~> target`.
    Explicit,
    /// A family `family: G` used only through `s(family)` and `t(family)`.
    /// The value is the 1-based position of `G` in `rewrite_graphs`.
    Named(usize),
}

/// A `language/3` value whose graphs all have the endpoint `P`.
///
/// `owners[j]` registers `Step{j}` in that 1-based graph, and `host` registers
/// `Under` the same way; 0 leaves a rule unnamed. The elaborator refuses an
/// unnamed rule that holds a named family, so the caller passes a nonzero
/// `host` whenever a slot is named. The action `under` selects `Under` by
/// name, so it runs `Under` whether or not a graph holds it.
fn graph_language_value(
    owners: &[usize],
    graphs: &[String],
    slots: [Slot; 2],
    host: usize,
) -> RhoValue {
    let registered = |mut rewrite: RhoValue, owner: usize| {
        if let (RhoValue::Map(fields), Some(graph)) =
            (&mut rewrite, owner.checked_sub(1).map(|index| &graphs[index]))
        {
            fields.insert("graph".into(), text(graph.as_str()));
        }
        rewrite
    };
    let mut context = Vec::with_capacity(slots.len());
    let mut left = Vec::with_capacity(slots.len());
    let mut right = Vec::with_capacity(slots.len());
    let mut premises = Vec::with_capacity(slots.len());
    for (index, slot) in slots.into_iter().enumerate() {
        match slot {
            Slot::Explicit => {
                let source = format!("source{index}");
                let target = format!("target{index}");
                context.push(typed(&source, text("P")));
                premises.push(node("~>", [text(source.as_str()), text(target.as_str())]));
                left.push(text(source));
                right.push(text(target));
            },
            Slot::Named(graph) => {
                let family = format!("family{index}");
                context.push(typed(&family, text(graphs[graph - 1].as_str())));
                left.push(node("s", [list([text(family.as_str())])]));
                right.push(node("t", [list([text(family)])]));
            },
        }
    }
    let mut rewrites = Vec::with_capacity(owners.len() + 1);
    for (index, owner) in owners.iter().enumerate() {
        let step = rule(
            &format!("Step{index}"),
            vec![],
            list([text("Tick")]),
            list([text(format!("Done{index}"))]),
            vec![],
        );
        rewrites.push(registered(step, *owner));
    }
    let parent = rule("Under", context, node("Outer", left), node("Outer", right), premises);
    rewrites.push(registered(parent, host));
    let mut terms = Vec::with_capacity(owners.len() + 2);
    terms.push(term("Tick", "P", vec![]));
    terms.extend((0..owners.len()).map(|index| term(&format!("Done{index}"), "P", vec![])));
    terms.push(term("Outer", "P", vec![text("P"), text("P")]));
    map([
        ("mettail", text("language/3")),
        ("name", text("GraphFamilies")),
        ("types", list([text("P")])),
        (
            "rewrite_graphs",
            list(
                graphs
                    .iter()
                    .map(|name| map([("name", text(name.as_str())), ("endpoint", text("P"))])),
            ),
        ),
        ("terms", list(terms)),
        ("rewrites", list(rewrites)),
        (
            "oslf",
            map([
                ("effects", list([map([("name", text("pure"))])])),
                (
                    "actions",
                    list([map([
                        ("id", text("under")),
                        ("domain", list([text("P")])),
                        ("codomain", text("P")),
                        ("transition", node("rewrite", [text("Under")])),
                        ("effect", text("pure")),
                        ("grade", text("P")),
                        ("execution", text("one_step")),
                    ])]),
                ),
            ]),
        ),
    ])
}

/// The lowered core of [`graph_language_value`].
fn graph_language(
    owners: &[usize],
    graphs: &[String],
    slots: [Slot; 2],
    host: usize,
) -> LanguageCoreV1 {
    value_to_language_core(&graph_language_value(owners, graphs, slots, host))
        .expect("canonical graph-family fixture lowers through the public adapter")
}

/// The admitted ground term `Outer(first, second)` over nullary constructors.
fn outer_input(language: &LanguageCoreV1, first: &str, second: &str) -> SemanticTransitionInput {
    let mut graph = EGraph::new();
    let mut children = Vec::with_capacity(2);
    for name in [first, second] {
        children.push(add(
            &mut graph,
            TheoryImageOperatorV1::Constructor(constructor_id(language, name)),
            vec![],
        ));
    }
    let root = add(
        &mut graph,
        TheoryImageOperatorV1::Constructor(constructor_id(language, "Outer")),
        children,
    );
    match SemanticTransitionInput::admit(graph, root, input_limits(), || false) {
        SemanticInputDecision::Proven(input) => input,
        _ => panic!("finite ground graph-family input admits"),
    }
}

fn rule_id(image: &TheorySemanticImageV1, name: &str) -> TheoryRuleProgramId {
    image
        .rules
        .iter()
        .find(|rule| rule.name == name)
        .expect("the named rule is compiled")
        .id
}

/// The graph whose roster holds each rule program, read from the graph sorts
/// of the image alone.
fn roster_membership(image: &TheorySemanticImageV1) -> Vec<Option<TheorySortId>> {
    let mut membership = vec![None; image.rules.len()];
    for sort in &image.sorts {
        let TheorySortKindImageV1::RewriteGraph { rewrites, .. } = &sort.kind else {
            continue;
        };
        for source in rewrites {
            let program = image
                .rules
                .iter()
                .position(|rule| rule.origin == TheoryRuleOriginV1::Rewrite { source: *source })
                .expect("every roster member is a compiled rewrite");
            assert_eq!(membership[program].replace(sort.id), None, "one graph per rewrite");
        }
    }
    membership
}

/// Run the action `under` once. Each transition becomes its exact output key
/// and its sorted `(premise, child rule)` receipts. A refutation returns its
/// reason.
fn graph_family_transitions(
    image: &TheorySemanticImageV1,
    action: TheoryActionId,
    input: SemanticTransitionInput,
) -> Result<Vec<(Vec<u8>, Vec<(u32, String)>)>, SemanticMatchRefutation> {
    let matcher =
        SemanticTransitionMatcher::restore(image).expect("restore graph-family semantic image");
    let rights = LanguageRights::from_rights([LanguageRight::Reduce]);
    let decision = matcher.execute_action(
        SemanticActionExecutionRequest {
            image,
            action,
            granted_rights: &rights,
            input,
            limits: limits(),
        },
        || false,
    );
    let transitions = match decision {
        SemanticTransitionDecision::Proven(proven) => proven.transitions,
        SemanticTransitionDecision::Refuted { reason, .. } => return Err(reason),
        SemanticTransitionDecision::Undetermined { reason, .. } => {
            panic!("finite graph-family execution was undetermined: {reason:?}")
        },
        _ => panic!("a one-step action returns transitions"),
    };
    let mut fired = Vec::with_capacity(transitions.len());
    for transition in transitions {
        assert_eq!(rule_name(image, transition.receipt.rule), "Under");
        let mut premises = transition
            .receipt
            .premises
            .iter()
            .map(|premise| match premise {
                SemanticPremiseReceipt::Transition { rule, premise, child_rule } => {
                    assert_eq!(rule_name(image, *rule), "Under");
                    (*premise, rule_name(image, *child_rule).to_owned())
                },
                other => panic!("unexpected graph-family premise receipt: {other:?}"),
            })
            .collect::<Vec<_>>();
        premises.sort_unstable();
        fired.push((transition.receipt.output, premises));
    }
    fired.sort_unstable();
    Ok(fired)
}

/// The transitions that the declaration predicts when field `i` runs the
/// relation `relations[i]` (a 1-based graph, or 0 for the unnamed relation).
/// Authored premises come first in the premise arena and family premises
/// after them, each group in field order. `Under` matches every
/// `Outer(Tick, Tick)`, so a relation with no member refutes its premise.
fn expected_graph_family_transitions(
    language: &LanguageCoreV1,
    owners: &[usize],
    slots: [Slot; 2],
    relations: [usize; 2],
) -> Result<Vec<(Vec<u8>, Vec<(u32, String)>)>, SemanticMatchRefutation> {
    let explicit = slots
        .iter()
        .filter(|slot| matches!(slot, Slot::Explicit))
        .count();
    let premise_ids: [u32; 2] = std::array::from_fn(|index| {
        let earlier = &slots[..index];
        let ordinal = match slots[index] {
            Slot::Explicit => earlier
                .iter()
                .filter(|slot| matches!(slot, Slot::Explicit))
                .count(),
            Slot::Named(_) => {
                explicit
                    + earlier
                        .iter()
                        .filter(|slot| matches!(slot, Slot::Named(_)))
                        .count()
            },
        };
        u32::try_from(ordinal).expect("two premises")
    });
    let members = |relation: usize| {
        owners
            .iter()
            .enumerate()
            .filter_map(|(index, owner)| (*owner == relation).then_some(index))
            .collect::<Vec<_>>()
    };
    let (first, second) = (members(relations[0]), members(relations[1]));
    let mut expected = Vec::with_capacity(first.len() * second.len());
    for left in &first {
        for right in &second {
            let mut premises = vec![
                (premise_ids[0], format!("Step{left}")),
                (premise_ids[1], format!("Step{right}")),
            ];
            premises.sort_unstable();
            let output = outer_input(language, &format!("Done{left}"), &format!("Done{right}"));
            expected.push((output.exact_key().as_bytes().to_vec(), premises));
        }
    }
    expected.sort_unstable();
    match expected.is_empty() {
        true => Err(SemanticMatchRefutation::PremiseRefuted),
        false => Ok(expected),
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]
    #[test]
    fn family_premises_fire_exactly_the_rules_registered_in_their_graph(
        owner_seeds in prop::collection::vec(0u8..3, 1..6),
        two_graphs in any::<bool>(),
        authored in any::<bool>(),
        family_seeds in (0u8..2, 0u8..2),
        host_seed in 0u8..3,
        salt in any::<u16>(),
    ) {
        let graph_count = 1 + usize::from(two_graphs);
        let graphs = ["First", "Second"][..graph_count]
            .iter()
            .map(|name| format!("{name}{salt}"))
            .collect::<Vec<_>>();
        let owners = owner_seeds
            .iter()
            .map(|seed| usize::from(*seed) % (graph_count + 1))
            .collect::<Vec<_>>();
        let family = |seed: u8| Slot::Named(1 + usize::from(seed) % graph_count);
        let (slots, host) = if authored {
            ([Slot::Explicit, Slot::Explicit], usize::from(host_seed) % (graph_count + 1))
        } else {
            (
                [family(family_seeds.0), family(family_seeds.1)],
                1 + usize::from(host_seed) % graph_count,
            )
        };

        // (e) A rule that pairs an authored premise with a family is refused
        // while decoding, at the authored field whose variable changes.
        for (mixed, field) in [
            ([Slot::Explicit, Slot::Named(1)], 0),
            ([Slot::Named(1), Slot::Explicit], 1),
        ] {
            let refusal = value_to_language_core(&graph_language_value(&owners, &graphs, mixed, 1))
                .expect_err("a rule that pairs an authored premise with a family is refused");
            let (path, message) = match refusal {
                ValueToCoreError::Decode(ValueDecodeError { path, message }) => (path, message),
                other => panic!("the mixed rule is refused while decoding, not {other:?}"),
            };
            prop_assert_eq!(path, format!("$.rewrites[{}]", owners.len()));
            prop_assert!(
                message.starts_with("rewrite family: Invalid { problem: ContextMismatch"),
                "{}",
                message
            );
            prop_assert!(message.contains(&format!("path: [{field}] }}")), "{}", message);
        }

        let language = graph_language(&owners, &graphs, slots, host);
        let image = compile_theory_semantic_image(&language, TheoryImageAdmissionLimits::default())
            .expect("compile the lowered graph families");
        let action = TheoryActionId(
            u32::try_from(
                language
                    .theory
                    .actions
                    .iter()
                    .position(|action| action.id == "under")
                    .expect("the parent action is declared"),
            )
            .expect("dense action id"),
        );
        let sort_id = |name: &str| {
            TheorySortId(
                u32::try_from(
                    language
                        .theory
                        .sorts
                        .iter()
                        .position(|sort| sort.name == name)
                        .expect("declared sort"),
                )
                .expect("dense sort id"),
            )
        };
        let graph_ids = graphs.iter().map(|name| sort_id(name.as_str())).collect::<Vec<_>>();
        let label = |owner: usize| owner.checked_sub(1).map(|index| graph_ids[index]);

        // (d) The rosters of the graph sorts label exactly the registered
        // rules, each with its registered graph, and agree with the declaration.
        let membership = roster_membership(&image);
        for (index, owner) in owners.iter().enumerate() {
            let step = rule_id(&image, &format!("Step{index}"));
            prop_assert_eq!(membership[step.0 as usize], label(*owner));
        }
        prop_assert_eq!(membership[rule_id(&image, "Under").0 as usize], label(host));
        prop_assert_eq!(image.rewrite_registrations.len(), membership.iter().flatten().count());
        for registration in &image.rewrite_registrations {
            prop_assert_eq!(membership[registration.program.0 as usize], Some(registration.graph));
        }

        // (a), (c) A named family fires exactly the members of its graph, an
        // authored premise fires exactly the unnamed rules, and every receipt
        // names the child rule that produced its output.
        let input = || outer_input(&language, "Tick", "Tick");
        let relations = slots.map(|slot| match slot {
            Slot::Explicit => 0,
            Slot::Named(graph) => graph,
        });
        prop_assert_eq!(
            graph_family_transitions(&image, action, input()),
            expected_graph_family_transitions(&language, &owners, slots, relations)
        );

        // (b) The same families with no registered graph are legacy families
        // and fire exactly the unnamed rules.
        let mut legacy = image.clone();
        for entry in legacy
            .rewrite_registrations
            .iter_mut()
            .flat_map(|registration| registration.context.iter_mut())
        {
            if let TheoryRewriteBindingV1::Family { plan, .. } = &mut entry.binding {
                plan.graph = None;
            }
        }
        prop_assert_eq!(
            graph_family_transitions(&legacy, action, input()),
            expected_graph_family_transitions(&language, &owners, slots, [0, 0])
        );

        // Restoration refuses a registered family that is not the matching
        // `Transition` premise of its rule, a family graph that is not a
        // rewrite graph, and a roster member without a registration.
        let endpoint_sort = sort_id("P");
        for (row, registration) in image.rewrite_registrations.iter().enumerate() {
            for (column, entry) in registration.context.iter().enumerate() {
                let TheoryRewriteBindingV1::Family { .. } = &entry.binding else {
                    continue;
                };
                for forgery in 0..3 {
                    let mut forged = image.clone();
                    let TheoryRewriteBindingV1::Family { source, target, premise_index, plan, .. } =
                        &mut forged.rewrite_registrations[row].context[column].binding
                    else {
                        unreachable!("the forged entry is the family selected above");
                    };
                    match forgery {
                        0 => *premise_index += 1,
                        1 => std::mem::swap(source, target),
                        _ => plan.graph = Some(endpoint_sort),
                    }
                    prop_assert!(matches!(
                        SemanticTransitionMatcher::restore(&forged),
                        Err(TheoryPatternRestoreError::GraphMembership)
                    ));
                }
            }
        }
        let mut unregistered = image.clone();
        if let Some(_removed) = unregistered.rewrite_registrations.pop() {
            prop_assert!(matches!(
                SemanticTransitionMatcher::restore(&unregistered),
                Err(TheoryPatternRestoreError::GraphMembership)
            ));
        }
    }
}
