//! Exit tests of tranche O-4: verdicts and costs on examples worked by hand.
//!
//! The prices used here are the test's own: Boolean and 2, Boolean or 2, a
//! match step 1, a substitution one unit per node of the reduct. On the node
//! the prices are the node's. Every expected verdict and cost below was
//! worked by hand from the two hand-written images before the checker was
//! run; the working is in the comment beside each case.

use mettail_elab::canonical::RhoValue;
use mettail_oslf_image::{
    generate, sort_condition, Cause, Checker, Collection, Condition as C, CostSchedule,
    LogicDeclaration, LogicImage, Observes, Sort, SyntacticEngine, Term, TypedVariable, Verdict,
};
use std::collections::BTreeMap;

struct TestPrices;

fn nodes(term: &Term) -> u64 {
    match term {
        Term::Apply(_, arguments) => 1 + arguments.iter().map(nodes).sum::<u64>(),
        _ => 1,
    }
}

impl CostSchedule for TestPrices {
    fn boolean_and(&self) -> u64 {
        2
    }
    fn boolean_or(&self) -> u64 {
        2
    }
    fn match_steps(&self, steps: u64) -> u64 {
        steps
    }
    fn substitution(&self, reduct: &Term) -> u64 {
        nodes(reduct)
    }
    fn comparison(&self, _: mettail_oslf_image::Comparator, _: &Term, _: &Term) -> u64 {
        0
    }
}

fn image(theory: &str) -> LogicImage {
    let value = mettail_elab::elaborate_theory_language(theory)
        .expect("elaborates")
        .canonical_value;
    generate(
        &value,
        &LogicDeclaration {
            collection: Collection::Set,
            observes: Observes::All,
        },
    )
    .expect("image")
}

fn handshake() -> LogicImage {
    image(include_str!("fixtures/two_position.theory"))
}

fn regex() -> LogicImage {
    image(include_str!("fixtures/regex_nullable.theory"))
}

fn capture(name: &str, sort: &str) -> TypedVariable {
    TypedVariable {
        name: name.into(),
        sort: Sort::Named(sort.into()),
    }
}

fn t(text: &str) -> Term {
    Term::parse(text).unwrap()
}

fn pat(text: &str) -> C {
    C::pattern(text).unwrap()
}

fn dia(context: &str, body: C) -> C {
    C::diamond(context, body).unwrap()
}

/// Check `condition` at `sort` on `term`.
fn run(
    image: &LogicImage,
    declared: &[TypedVariable],
    values: &[(&str, &str)],
    condition: &C,
    sort: &str,
    term: &str,
    budget: u64,
) -> (Verdict, u64) {
    let sorted = sort_condition(image, declared, condition, &Sort::Named(sort.into()))
        .unwrap_or_else(|error| panic!("{condition}: {error}"));
    let captures: Vec<(String, Term)> = values
        .iter()
        .map(|(name, value)| (name.to_string(), t(value)))
        .collect();
    let checker = Checker {
        schedule: &TestPrices,
        engine: &SyntacticEngine,
    };
    let first = checker.check(image, &sorted, &t(term), &captures, budget);
    // Pure: the same inputs give the same verdict and cost.
    assert_eq!(checker.check(image, &sorted, &t(term), &captures, budget), first);
    assert!(first.1 <= budget, "the cost never exceeds the budget");
    first
}

const AMPLE: u64 = 1_000;

/// The receive's variables in the Handshake examples, and their values: the
/// name is the channel, the process is the stopped one.
fn nq() -> Vec<TypedVariable> {
    vec![capture("n", "Name"), capture("q", "Proc")]
}
const NQ: [(&str, &str); 2] = [("n", "(Chan)"), ("q", "(Stop)")];

const HANDSHAKE: &str = "(Par (Out (Chan) (Stop)) (In (Chan) (Stop)))";

#[test]
fn propositional_and_structural_conditions() {
    let hs = handshake();
    let par = |a: C, b: C| C::construct("Par", vec![a, b]);
    let cases: Vec<(C, &str, Verdict, u64)> = vec![
        // true: nothing to do.
        (C::True, "(Stop)", Verdict::Holds, 0),
        // Par 1, X bound 1, X compared 1.
        (pat("(Par X X)"), "(Par (Stop) (Stop))", Verdict::Holds, 3),
        // The same three steps; the comparison fails.
        (pat("(Par X X)"), "(Par (Stop) (Out (Chan) (Stop)))", Verdict::DoesNotHold, 3),
        // The decomposition is one pattern level, 1; (Stop) against (Stop), 1; true, 0.
        (par(pat("(Stop)"), C::True), "(Par (Stop) (Stop))", Verdict::Holds, 2),
        // Not this constructor: the one level, then no.
        (par(C::True, C::True), "(Stop)", Verdict::DoesNotHold, 1),
        // and 2, left 1, right 1.
        (pat("(Stop)").and(pat("(Stop)")), "(Stop)", Verdict::Holds, 4),
        // and 2, left fails at its root, 1; the right is not looked at.
        (pat("(Par X Y)").and(pat("(Stop)")), "(Stop)", Verdict::DoesNotHold, 3),
        // or 2, left holds, 1; the right is not looked at.
        (pat("(Stop)").or(pat("(Par X Y)")), "(Stop)", Verdict::Holds, 3),
        // not is not charged: 1 for the pattern.
        (pat("(Stop)").not(), "(Stop)", Verdict::DoesNotHold, 1),
        // implies is priced as or, 2; left holds, 1; right fails at its root, 1.
        (pat("(Stop)").implies(pat("(Par X Y)")), "(Stop)", Verdict::DoesNotHold, 4),
        // implies 2; left fails, 1; the right is not looked at.
        (pat("(Par X Y)").implies(pat("(Par X Y)")), "(Stop)", Verdict::Holds, 3),
        // A capture in a pattern stands for its value: Out 1, n compared 1, _ 1.
        (pat("(Out n _)"), "(Out (Chan) (Stop))", Verdict::Holds, 3),
    ];
    for (condition, term, verdict, cost) in &cases {
        assert_eq!(
            run(&hs, &nq(), &NQ, condition, "Proc", term, AMPLE),
            (*verdict, *cost),
            "{condition} on {term}"
        );
    }
}

#[test]
fn a_modality_over_a_context_is_one_match_and_one_substitution() {
    let hs = handshake();
    let send_meets_receive = dia("(Par [] (In n q))", C::True);
    // The context is Comm @0, with N := (Chan) and Q := (Stop). The term is
    // matched against (Out N P): Out 1, N compared 1, P bound 1 = 3. The
    // reduct (Par P Q) = (Par (Stop) (Stop)) has 3 nodes. true costs nothing.
    assert_eq!(
        run(&hs, &nq(), &NQ, &send_meets_receive, "Proc", "(Out (Chan) (Stop))", AMPLE),
        (Verdict::Holds, 6)
    );
    // A receive is not a send: the match fails at its root, 1. No derivation.
    assert_eq!(
        run(&hs, &nq(), &NQ, &send_meets_receive, "Proc", "(In (Chan) (Stop))", AMPLE),
        (Verdict::DoesNotHold, 1)
    );

    let both_stop =
        dia("(Par [] (In n q))", C::construct("Par", vec![pat("(Stop)"), pat("(Stop)")]));
    // 3 to match, 3 to build (Par (Stop) (Stop)); then on the reduct: the Par
    // level 1, (Stop) 1, (Stop) 1.
    assert_eq!(
        run(&hs, &nq(), &NQ, &both_stop, "Proc", "(Out (Chan) (Stop))", AMPLE),
        (Verdict::Holds, 9)
    );
    // With q a send, the reduct is (Par (Stop) (Out (Chan) (Stop))): 5 nodes.
    // On it: the Par level 1, (Stop) 1, then (Stop) against a send 1, no.
    // The one derivation is spent, so the condition does not hold.
    let q_sends = [("n", "(Chan)"), ("q", "(Out (Chan) (Stop))")];
    assert_eq!(
        run(&hs, &nq(), &q_sends, &both_stop, "Proc", "(Out (Chan) (Stop))", AMPLE),
        (Verdict::DoesNotHold, 11)
    );
}

#[test]
fn a_context_that_is_an_instance_of_several_schemata() {
    let rx = regex();
    let declared = vec![capture("k", "NFrames")];
    let values = [("k", "(NNil)")];
    // <|(NEval [] k)|> is seven schemata, tried in table order. On a starred
    // pattern: PFail 1, PEpsilon 1, PLiteral 1, PAny 1, each failing at the
    // root; (PStar P) matches in 2. The reduct (NReturn (BTrue) (NNil)) has 3
    // nodes. The body (NReturn (BTrue) X) matches it in 3. It holds; the two
    // remaining schemata are not tried.
    let returns_true = dia("(NEval [] k)", pat("(NReturn (BTrue) X)"));
    assert_eq!(
        run(&rx, &declared, &values, &returns_true, "Pattern", "(PStar (PAny))", AMPLE),
        (Verdict::Holds, 12)
    );
    // With (BFalse) in the body: the same 4 + 2 + 3, then the body fails in
    // 2 (NReturn, then BFalse against BTrue); PAlt 1 and PConcat 1 fail.
    let returns_false = dia("(NEval [] k)", pat("(NReturn (BFalse) X)"));
    assert_eq!(
        run(&rx, &declared, &values, &returns_false, "Pattern", "(PStar (PAny))", AMPLE),
        (Verdict::DoesNotHold, 13)
    );
}

#[test]
fn tau_tries_every_rule_at_every_reactive_position() {
    let hs = handshake();
    // At the root, Comm matches in 7: Par, Out, N, P, In, N again, Q. The
    // reduct (Par (Stop) (Stop)) has 3 nodes and replaces the root. The body
    // matches it in 3.
    let steps_to_stop = C::tau(pat("(Par (Stop) (Stop))"));
    assert_eq!(
        run(&hs, &nq(), &NQ, &steps_to_stop, "Proc", HANDSHAKE, AMPLE),
        (Verdict::Holds, 13)
    );
    // A stopped process: Comm fails at the root, 1. Stop has no arguments.
    assert_eq!(
        run(&hs, &nq(), &NQ, &C::tau(C::True), "Proc", "(Stop)", AMPLE),
        (Verdict::DoesNotHold, 1)
    );
    // The redex is the second argument of a Par, which is a reactive
    // position. Root: Par 1, then (Out N P) against (Stop) 1, fails. First
    // argument (Stop): 1. Second argument: 7, and 3 for the reduct.
    let deeper = format!("(Par (Stop) {HANDSHAKE})");
    assert_eq!(
        run(&hs, &nq(), &NQ, &C::tau(C::True), "Proc", &deeper, AMPLE),
        (Verdict::Holds, 13)
    );

    let rx = regex();
    // Two rules with equal sides. Rules in table order against (TwinYes):
    // ForkYesDirect 1, ForkYesThroughNullable 1, TwinYesFirst matches in 1.
    // Reduct (DoneBool (BTrue)), 2 nodes; the body matches it in 2.
    assert_eq!(
        run(
            &rx,
            &[],
            &[],
            &C::tau(pat("(DoneBool (BTrue))")),
            "Computation",
            "(TwinYes)",
            AMPLE
        ),
        (Verdict::Holds, 7)
    );
    // (ForkYes) has two different steps. ForkYesDirect: 1 to match, 2 for
    // (DoneBool (BTrue)), and the body fails on it at the root, 1.
    // ForkYesThroughNullable: 1 to match, 4 nodes for (CallNullable (POptional
    // (PLiteral "a"))), and the body matches in 2.
    assert_eq!(
        run(
            &rx,
            &[],
            &[],
            &C::tau(pat("(CallNullable X)")),
            "Computation",
            "(ForkYes)",
            AMPLE
        ),
        (Verdict::Holds, 11)
    );
    // A step under NullableCore, whose argument is reactive.
    // At the root, 19 rules: four with a nullary left side, 1 each = 4;
    // NullableCoreDone gets one level down, 2; seven NEval rules 1 each = 7;
    // seven NReturn rules 1 each = 7. Root total 20, no match.
    // At the argument (NReturn (BTrue) (NNil)): the first four 4;
    // NullableCoreDone 1; seven NEval rules 7; NullableReturn matches in 3.
    // 15. Reduct (NDone (BTrue)), 2 nodes. The body matches the target
    // (NullableCore (NDone (BTrue))) in 3.
    assert_eq!(
        run(
            &rx,
            &[],
            &[],
            &C::tau(pat("(NullableCore (NDone B))")),
            "Computation",
            "(NullableCore (NReturn (BTrue) (NNil)))",
            AMPLE
        ),
        (Verdict::Holds, 40)
    );
}

#[test]
fn undecided_when_the_budget_runs_out_with_the_cost_so_far() {
    let hs = handshake();
    let steps_to_stop = C::tau(pat("(Par (Stop) (Stop))"));
    // The whole check costs 13. With 9: the match is given 9 steps, takes
    // its 7 and is charged; the reduct's 3 would make 10, so it is not
    // charged and the check stops.
    assert_eq!(
        run(&hs, &nq(), &NQ, &steps_to_stop, "Proc", HANDSHAKE, 9),
        (Verdict::Undecided(Cause::Budget), 7)
    );
    // With 5: the match is given 5 steps, stops after them and is charged 5.
    assert_eq!(
        run(&hs, &nq(), &NQ, &steps_to_stop, "Proc", HANDSHAKE, 5),
        (Verdict::Undecided(Cause::Budget), 5)
    );
    // With 12: match 7, reduct 3; the body's match needs 3 and is given the
    // 2 that are left, takes them and stops.
    assert_eq!(
        run(&hs, &nq(), &NQ, &steps_to_stop, "Proc", HANDSHAKE, 12),
        (Verdict::Undecided(Cause::Budget), 12)
    );
    // With exactly 13 it is decided.
    assert_eq!(
        run(&hs, &nq(), &NQ, &steps_to_stop, "Proc", HANDSHAKE, 13),
        (Verdict::Holds, 13)
    );
    // With nothing: no step may be taken.
    assert_eq!(
        run(&hs, &nq(), &NQ, &steps_to_stop, "Proc", HANDSHAKE, 0),
        (Verdict::Undecided(Cause::Budget), 0)
    );

    // A verdict reached before the budget runs out stands: and 2, the left
    // conjunct fails in 1, and the tau, which would not fit, is never begun.
    let stopped_and_steps = pat("(Stop)").and(C::tau(C::True));
    assert_eq!(
        run(&hs, &nq(), &NQ, &stopped_and_steps, "Proc", HANDSHAKE, 3),
        (Verdict::DoesNotHold, 3)
    );
    // or 2, the left disjunct fails in 1; the tau's first match needs 7 and
    // is given the 2 that are left: undecided at 5.
    let stopped_or_steps = pat("(Stop)").or(C::tau(C::True));
    assert_eq!(
        run(&hs, &nq(), &NQ, &stopped_or_steps, "Proc", HANDSHAKE, 5),
        (Verdict::Undecided(Cause::Budget), 5)
    );
    // With room for the match and the reduct, 3 + 7 + 3, it holds.
    assert_eq!(
        run(&hs, &nq(), &NQ, &stopped_or_steps, "Proc", HANDSHAKE, 13),
        (Verdict::Holds, 13)
    );
}

/// An engine that records the largest number of steps it was ever allowed
/// and asserts it never takes more than it is allowed.
struct Watched(std::cell::Cell<u64>);

impl mettail_oslf_image::Engine for Watched {
    fn match_term(
        &self,
        pattern: &Term,
        subject: &Term,
        bindings: &mut Vec<(String, Term)>,
        step_limit: u64,
    ) -> (mettail_oslf_image::Matching, u64) {
        self.0.set(self.0.get().max(step_limit));
        let (outcome, steps) = SyntacticEngine.match_term(pattern, subject, bindings, step_limit);
        assert!(steps <= step_limit);
        (outcome, steps)
    }
    fn substitute(&self, template: &Term, bindings: &[(String, Term)]) -> Option<Term> {
        SyntacticEngine.substitute(template, bindings)
    }
}

#[test]
fn a_match_is_never_allowed_more_steps_than_the_budget_pays_for() {
    use mettail_oslf_image::Engine as _;
    let hs = handshake();
    let condition = C::tau(pat("(Par (Stop) (Stop))"));
    let sorted = sort_condition(&hs, &nq(), &condition, &Sort::Named("Proc".into())).unwrap();
    let captures: Vec<(String, Term)> = NQ.iter().map(|(n, v)| (n.to_string(), t(v))).collect();
    for budget in 0..=14 {
        let engine = Watched(std::cell::Cell::new(0));
        let checker = Checker { schedule: &TestPrices, engine: &engine };
        let (verdict, cost) = checker.check(&hs, &sorted, &t(HANDSHAKE), &captures, budget);
        // With a price of one per step, the allowance is what is left.
        assert!(engine.0.get() <= budget, "budget {budget}");
        assert!(cost <= budget);
        assert_eq!(verdict == Verdict::Holds, budget >= 13, "budget {budget}");
    }
    // The limit is found from the node's price, whatever it is: at three
    // units a step, ten units pay for three steps.
    struct Triple;
    impl CostSchedule for Triple {
        fn boolean_and(&self) -> u64 {
            2
        }
        fn boolean_or(&self) -> u64 {
            2
        }
        fn match_steps(&self, steps: u64) -> u64 {
            3 * steps
        }
        fn substitution(&self, reduct: &Term) -> u64 {
            nodes(reduct)
        }
        fn comparison(&self, _: mettail_oslf_image::Comparator, _: &Term, _: &Term) -> u64 {
            0
        }
    }
    let engine = Watched(std::cell::Cell::new(0));
    let checker = Checker { schedule: &Triple, engine: &engine };
    // The first match needs 7 steps and is allowed 3; it is charged 9.
    assert_eq!(
        checker.check(&hs, &sorted, &t(HANDSHAKE), &captures, 10),
        (Verdict::Undecided(Cause::Budget), 9)
    );
    assert_eq!(engine.0.get(), 3);
    let _ = SyntacticEngine.substitute(&t("(Stop)"), &[]);
}

fn s(text: &str) -> RhoValue {
    RhoValue::String(text.into())
}
fn l(items: Vec<RhoValue>) -> RhoValue {
    RhoValue::List(items)
}
fn m(entries: Vec<(&str, RhoValue)>) -> RhoValue {
    RhoValue::Map(
        entries
            .into_iter()
            .map(|(k, v)| (k.to_string(), v))
            .collect::<BTreeMap<_, _>>(),
    )
}

/// `FullReadEnd(p, t, i): if intrinsic utf8_at_end(t, i) => (b:Flag) then
/// (FullScan p t i) ~> (FullAtEnd b p t i)`, from the shipped regex theory,
/// as a value.
fn intrinsic_theory() -> LogicImage {
    let typed = |n: &str, t: &str| l(vec![s("typed"), s(n), s(t)]);
    let term = |label: &str, category: &str, context: Vec<(&str, &str)>| {
        m(vec![
            ("label", s(label)),
            ("category", s(category)),
            (
                "context",
                l(context
                    .into_iter()
                    .map(|(n, t)| l(vec![s("param"), s(n), s(t)]))
                    .collect()),
            ),
        ])
    };
    let value = m(vec![
        ("mettail", s("language/4")),
        ("name", s("RegexFull")),
        (
            "types",
            l(["Pattern", "Computation", "Text", "Flag", "Nat"]
                .iter()
                .map(|n| m(vec![("name", s(n))]))
                .collect()),
        ),
        (
            "terms",
            l(vec![
                term("PAny", "Pattern", vec![]),
                term(
                    "FullScan",
                    "Computation",
                    vec![("p", "Pattern"), ("t", "Text"), ("i", "Nat")],
                ),
                term(
                    "FullAtEnd",
                    "Computation",
                    vec![("b", "Flag"), ("p", "Pattern"), ("t", "Text"), ("i", "Nat")],
                ),
            ]),
        ),
        (
            "rewrites",
            l(vec![m(vec![
                ("name", s("FullReadEnd")),
                ("context", l(vec![typed("p", "Pattern"), typed("t", "Text"), typed("i", "Nat")])),
                (
                    "premises",
                    l(vec![l(vec![
                        s("intrinsic"),
                        m(vec![
                            ("op", s("utf8_at_end")),
                            ("inputs", l(vec![s("t"), s("i")])),
                            ("outputs", l(vec![typed("b", "Flag")])),
                        ]),
                    ])]),
                ),
                ("left", l(vec![s("FullScan"), s("p"), s("t"), s("i")])),
                ("right", l(vec![s("FullAtEnd"), s("b"), s("p"), s("t"), s("i")])),
            ])]),
        ),
    ]);
    generate(&value, &LogicDeclaration::default()).expect("image")
}

#[test]
fn undecided_without_any_shortage_of_budget() {
    // A rule with an intrinsic premise: the term matches the schema's
    // pattern, the variable p, in 1 step, but the target needs the
    // intrinsic's output. The derivation is undecided, and so is the
    // condition.
    let full = intrinsic_theory();
    let declared = vec![capture("t", "Text"), capture("i", "Nat")];
    let values = [("t", "\"abc\""), ("i", "3")];
    assert_eq!(
        run(
            &full,
            &declared,
            &values,
            &dia("(FullScan [] t i)", C::True),
            "Pattern",
            "(PAny)",
            AMPLE
        ),
        (Verdict::Undecided(Cause::IntrinsicPremise), 1)
    );

    // A capture the condition mentions and the caller did not supply, and a
    // term that is not closed: undecided, at no cost, and no failure.
    let hs = handshake();
    let condition = dia("(Par [] (In n q))", C::True);
    assert_eq!(
        run(&hs, &nq(), &[("n", "(Chan)")], &condition, "Proc", "(Out (Chan) (Stop))", AMPLE),
        (Verdict::Undecided(Cause::Input), 0)
    );
    assert_eq!(
        run(&hs, &nq(), &NQ, &condition, "Proc", "(Out (Chan) x)", AMPLE),
        (Verdict::Undecided(Cause::Input), 0)
    );
}

/// The checker agrees with the compiled pattern on tier E: `<|K|> true` holds
/// of a term exactly when the term matches the pattern it compiles to.
#[test]
fn tier_e_patterns_agree_with_the_checker() {
    use mettail_oslf_image::{compile, Engine, Lowered, Pattern};
    let hs = handshake();
    let condition = dia("(Par [] (In n q))", C::True);
    let sorted = sort_condition(&hs, &nq(), &condition, &Sort::Named("Proc".into())).unwrap();
    let Lowered::Pattern(compiled) = compile(&hs, &sorted) else {
        panic!("tier E")
    };
    let Pattern::Term(pattern) = &compiled.pattern else {
        panic!("one term")
    };
    let captures: Vec<(String, Term)> = NQ.iter().map(|(n, v)| (n.to_string(), t(v))).collect();
    let checker = Checker {
        schedule: &TestPrices,
        engine: &SyntacticEngine,
    };
    for term in [
        "(Out (Chan) (Stop))",
        "(In (Chan) (Stop))",
        "(Stop)",
        "(Out (Chan) (Par (Stop) (Stop)))",
    ] {
        let by_pattern = SyntacticEngine
            .match_term(pattern, &t(term), &mut captures.clone(), u64::MAX)
            .0
            == mettail_oslf_image::Matching::Matched;
        let by_checker = checker.check(&hs, &sorted, &t(term), &captures, AMPLE).0;
        assert_eq!(by_checker == Verdict::Holds, by_pattern, "{term}");
        assert!(!by_checker.is_undecided(), "{term}");
    }
}

#[test]
fn undecided_names_its_cause() {
    let source = include_str!("fixtures/withheld.theory");
    let language = mettail_elab::elaborate_theory_language(source).expect("the theory elaborates");
    let image = generate(&language.canonical_value, &LogicDeclaration::default()).expect("image");
    assert_eq!(
        image
            .rules
            .iter()
            .map(|rule| rule.withheld.is_some())
            .collect::<Vec<_>>(),
        [false, true]
    );
    let none: [TypedVariable; 0] = [];
    let no_captures: [(&str, &str); 0] = [];

    // A witness decides the condition whatever was withheld: match 1, the
    // reduct `(Stop)` 1, the body 1.
    let stops = C::tau(pat("(Stop)"));
    assert_eq!(
        run(&image, &none, &no_captures, &stops, "Proc", "(Go)", AMPLE),
        (Verdict::Holds, 3)
    );
    // With no witness, the withheld rule might still fire: undecided, far
    // below the budget, and the cause is the rule, not the budget.
    let wraps = C::tau(pat("(Wrap (Stop))"));
    assert_eq!(
        run(&image, &none, &no_captures, &wraps, "Proc", "(Go)", AMPLE),
        (Verdict::Undecided(Cause::WithheldRule), 3)
    );
    // The same condition stopped by the budget names the budget: the match
    // and the reduct are paid, and nothing is left for the body.
    assert_eq!(
        run(&image, &none, &no_captures, &wraps, "Proc", "(Go)", 2),
        (Verdict::Undecided(Cause::Budget), 2)
    );
    // Under a connective the budget wins over an earlier cause, and an
    // earlier cause stays when the later part is decided.
    let both = wraps.clone().and(wraps.clone());
    let (verdict, cost) = run(&image, &none, &no_captures, &both, "Proc", "(Go)", AMPLE);
    assert_eq!(verdict, Verdict::Undecided(Cause::WithheldRule));
    assert_eq!(
        run(&image, &none, &no_captures, &both, "Proc", "(Go)", cost - 1).0,
        Verdict::Undecided(Cause::Budget)
    );
    assert_eq!(
        run(
            &image,
            &none,
            &no_captures,
            &wraps.clone().and(pat("(Go)")),
            "Proc",
            "(Go)",
            AMPLE
        )
        .0,
        Verdict::Undecided(Cause::WithheldRule)
    );
    assert_eq!(
        run(&image, &none, &no_captures, &wraps.and(pat("(Stop)")), "Proc", "(Go)", AMPLE).0,
        Verdict::DoesNotHold
    );
}
