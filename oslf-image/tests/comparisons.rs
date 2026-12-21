//! Two scalars compared in a condition: sorted here, priced by the
//! schedule, decided by the engine.
//!
//!     cargo test -p mettail-oslf-image --test comparisons
//!
//! The reference engine compares nothing. The stub engine of these tests
//! reads the string of a `^scalar/Int` leaf as a decimal number, which no
//! node does: it only stands for an engine that answers. The prices are
//! the test's own: a comparison 3 and one more for each character of the
//! two strings, a conjunction 2.

use mettail_oslf_image::{
    classify, compile, generate, sort_condition, Cause, Checker, Collection, Comparator,
    Comparison, Condition as C, CostSchedule, Engine, Literal, LogicDeclaration, LogicImage,
    Lowered, Matching, Observes, Order, Sort, SyntacticEngine, Term, Tier, TypedVariable, Verdict,
    Written, ORDER,
};
use std::cell::{Cell, RefCell};

const THEORY: &str = r#"Theory Cmp() { Types { T; El; } Terms {
    ENil . |- "Nil" : El;
    Wrap . x:El |- "w" x : T;
  }
  Rewrites { RW : (Wrap X) ~> (Wrap (ENil)); }
}"#;

fn image() -> LogicImage {
    let language = mettail_elab::elaborate_theory_language(THEORY)
        .unwrap_or_else(|diagnostic| panic!("elaborates: {diagnostic}"));
    generate(
        &language.canonical_value,
        &LogicDeclaration {
            collection: Collection::Set,
            observes: Observes::All,
        },
    )
    .expect("an image")
}

struct Prices;

impl CostSchedule for Prices {
    fn boolean_and(&self) -> u64 {
        2
    }
    fn boolean_or(&self) -> u64 {
        2
    }
    fn match_steps(&self, steps: u64) -> u64 {
        steps
    }
    fn substitution(&self, _: &Term) -> u64 {
        1
    }
    fn comparison(&self, _: Comparator, left: &Term, right: &Term) -> u64 {
        let length = |side: &Term| match side {
            Term::Apply(_, arguments) => match arguments.as_slice() {
                [Term::Literal(Literal::String(text))] => text.len() as u64,
                _ => 0,
            },
            _ => 0,
        };
        3 + length(left) + length(right)
    }
}

/// An engine that answers: it matches as the reference does and compares
/// `^scalar/Int` leaves and integer literals as numbers. Two sides of
/// different shapes are an error, as a comparison rholang cannot make.
struct Answers {
    asked: Cell<u32>,
    /// The left side of each comparison asked, in the order asked.
    order: RefCell<Vec<String>>,
}

impl Answers {
    fn new() -> Answers {
        Answers {
            asked: Cell::new(0),
            order: RefCell::new(Vec::new()),
        }
    }

    /// The comparisons asked since the last call, by their left sides.
    fn taken(&self) -> Vec<String> {
        std::mem::take(&mut *self.order.borrow_mut())
    }

    fn number(side: &Term) -> Option<i128> {
        match side {
            Term::Literal(Literal::Integer(number)) => Some(*number),
            Term::Apply(label, arguments) if label == "^scalar/Int" => match arguments.as_slice() {
                [Term::Literal(Literal::String(text))] => text.parse().ok(),
                _ => None,
            },
            _ => None,
        }
    }
}

impl Engine for Answers {
    fn match_term(
        &self,
        pattern: &Term,
        subject: &Term,
        bindings: &mut Vec<(String, Term)>,
        step_limit: u64,
    ) -> (Matching, u64) {
        SyntacticEngine.match_term(pattern, subject, bindings, step_limit)
    }

    fn substitute(&self, template: &Term, bindings: &[(String, Term)]) -> Option<Term> {
        SyntacticEngine.substitute(template, bindings)
    }

    fn compare(&self, comparator: Comparator, left: &Term, right: &Term) -> Comparison {
        self.asked.set(self.asked.get() + 1);
        self.order.borrow_mut().push(left.to_string());
        let (Some(left), Some(right)) = (Self::number(left), Self::number(right)) else {
            return Comparison::Error;
        };
        let holds = match comparator {
            Comparator::Equal => left == right,
            Comparator::NotEqual => left != right,
            Comparator::Less => left < right,
            Comparator::LessOrEqual => left <= right,
            Comparator::Greater => left > right,
            Comparator::GreaterOrEqual => left >= right,
        };
        if holds {
            Comparison::Holds
        } else {
            Comparison::DoesNotHold
        }
    }
}

fn int(number: i128) -> String {
    format!("(^scalar/Int \"{number}\")")
}

fn captures() -> Vec<TypedVariable> {
    vec![TypedVariable {
        name: "n".into(),
        sort: Sort::Named("El".into()),
    }]
}

const SUBJECT: &str = "(Wrap (ENil))";

/// Sort at `T` with the capture `n` declared, and check with `n` bound to
/// `bound`, on a term the comparison never looks at.
fn run(engine: &dyn Engine, condition: &C, bound: &str, budget: u64) -> String {
    run_in(Order::StopWhenDecided, engine, condition, bound, budget)
}

fn run_in(order: Order, engine: &dyn Engine, condition: &C, bound: &str, budget: u64) -> String {
    let image = image();
    match sort_condition(&image, &captures(), condition, &Sort::Named("T".into())) {
        Err(error) => format!("REFUSED {error}"),
        Ok(sorted) => {
            let checker = Checker { schedule: &Prices, engine };
            let bindings = [("n".to_string(), Term::parse(bound).expect("a term"))];
            let (verdict, cost) = checker.check_in(
                order,
                &image,
                &sorted,
                &Term::parse(SUBJECT).expect("a term"),
                &bindings,
                budget,
            );
            format!("{verdict:?} cost {cost}")
        },
    }
}

fn compare(comparator: Comparator, left: &str, right: &str) -> C {
    C::compare(comparator, left, right).expect("two terms")
}

/// The reference engine carries a comparison and decides none, not even an
/// equality of two leaves that are the same. The price is charged first.
#[test]
fn the_reference_engine_decides_no_comparison() {
    for comparator in Comparator::ALL {
        let condition = compare(comparator, &int(7), &int(7));
        assert_eq!(
            run(&SyntacticEngine, &condition, &int(0), 1000),
            "Undecided(Unserved) cost 5",
            "{comparator:?}"
        );
    }
}

/// An engine that answers decides each of the six, and its answer is the
/// verdict.
#[test]
fn an_engine_that_answers_decides_each_comparator() {
    let engine = Answers::new();
    let verdicts = |left: i128, right: i128| {
        Comparator::ALL
            .into_iter()
            .map(|comparator| {
                let condition = compare(comparator, &int(left), &int(right));
                let answer = run(&engine, &condition, &int(0), 1000);
                format!("{} {}", comparator.name(), answer.replace(" cost 5", ""))
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        verdicts(3, 5),
        [
            "eq DoesNotHold",
            "neq Holds",
            "lt Holds",
            "lte Holds",
            "gt DoesNotHold",
            "gte DoesNotHold"
        ]
    );
    assert_eq!(
        verdicts(5, 5),
        [
            "eq Holds",
            "neq DoesNotHold",
            "lt DoesNotHold",
            "lte Holds",
            "gt DoesNotHold",
            "gte Holds"
        ]
    );
    assert_eq!(
        verdicts(5, 3),
        [
            "eq DoesNotHold",
            "neq Holds",
            "lt DoesNotHold",
            "lte DoesNotHold",
            "gt Holds",
            "gte Holds"
        ]
    );
    assert_eq!(engine.asked.get(), 18);
}

/// A side is a scalar leaf, a literal or a variable the receive binds. The
/// variable is replaced by its value before the price and the engine see
/// it. Kinds are not compared here.
#[test]
fn a_side_is_a_leaf_a_literal_or_a_capture() {
    let engine = Answers::new();
    let less = |left: &str, right: &str| compare(Comparator::Less, left, right);
    assert_eq!(run(&engine, &less("n", &int(5)), &int(3), 1000), "Holds cost 5");
    assert_eq!(run(&engine, &less("n", &int(5)), &int(12), 1000), "DoesNotHold cost 6");
    assert_eq!(run(&engine, &less("n", "5"), &int(3), 1000), "Holds cost 4");
    assert_eq!(run(&engine, &less("3", "5"), &int(0), 1000), "Holds cost 3");
    assert_eq!(run(&engine, &less("n", "n"), &int(3), 1000), "DoesNotHold cost 5");
    assert_eq!(
        run(&SyntacticEngine, &less("true", "\"a\""), &int(0), 1000),
        "Undecided(Unserved) cost 3"
    );
    assert_eq!(
        run(&SyntacticEngine, &less(&int(1), "(^scalar/Uri \"61\")"), &int(0), 1000),
        "Undecided(Unserved) cost 6"
    );
    let refused = "REFUSED R-SYN-2: a side of a comparison is a scalar literal, a scalar leaf or a variable the receive binds; ";
    for (side, shown) in [
        ("(ENil)", "`(ENil)` is none of these"),
        ("(Wrap n)", "`(Wrap n)` is none of these"),
        ("(^process \"ab\")", "`(^process \"ab\")` is none of these"),
        ("(^dynamic-list)", "`(^dynamic-list)` is none of these"),
        ("(^scalar/Int n)", "`(^scalar/Int n)` is none of these"),
        ("(^scalar/Int \"1\" \"2\")", "`(^scalar/Int \"1\" \"2\")` is none of these"),
        ("[]", "`[]` is none of these"),
    ] {
        assert_eq!(run(&engine, &less(side, "5"), &int(0), 1000), format!("{refused}{shown}"));
        assert_eq!(run(&engine, &less("5", side), &int(0), 1000), format!("{refused}{shown}"));
    }
    assert_eq!(
        run(&engine, &less("m", "5"), &int(0), 1000),
        "REFUSED R-SYN-2: `m` in a comparison is not bound by the receive"
    );
    for sort in [
        Sort::Collection { kind: "vec".into(), of: "El".into() },
        Sort::Map {
            kind: "map".into(),
            key: "El".into(),
            value: "El".into(),
        },
    ] {
        let declared = [TypedVariable { name: "xs".into(), sort: sort.clone() }];
        let refusal =
            sort_condition(&image(), &declared, &less("xs", "5"), &Sort::Named("T".into()))
                .map(|_| ())
                .map_err(|error| error.to_string());
        assert_eq!(
            refusal,
            Err(format!(
                "R-SYN-2: `xs` in a comparison is bound at sort {sort}, which holds no scalar"
            ))
        );
    }
    let local = C::pattern("(Wrap X)")
        .expect("a pattern")
        .and(less("X", "5"));
    assert_eq!(
        run(&engine, &local, &int(0), 1000),
        "REFUSED R-SYN-2: `X` in a comparison is not bound by the receive"
    );
}

/// A negation costs nothing, a conjunction its own price, and a
/// disjunction written by de Morgan is one conjunction. The conjunction
/// stops at a side that does not hold.
#[test]
fn connectives_over_comparisons_are_charged_as_before() {
    let engine = Answers::new();
    let less = compare(Comparator::Less, "n", &int(5));
    let more = compare(Comparator::Greater, "n", &int(1));
    assert_eq!(run(&engine, &less.clone().not(), &int(3), 1000), "DoesNotHold cost 5");
    assert_eq!(run(&engine, &less.clone().and(more.clone()), &int(3), 1000), "Holds cost 12");
    assert_eq!(engine.asked.get(), 3);
    assert_eq!(
        run(&engine, &less.clone().and(more.clone()), &int(7), 1000),
        "DoesNotHold cost 7"
    );
    assert_eq!(engine.asked.get(), 4);
    let either = less.clone().not().and(more.clone().not()).not();
    assert_eq!(run(&engine, &either, &int(7), 1000), "Holds cost 12");
    assert_eq!(run(&engine, &either, &int(3), 1000), "Holds cost 7");
    let with_term = C::pattern("(Wrap _)").expect("a pattern").and(less);
    assert_eq!(run(&engine, &with_term, &int(3), 1000), "Holds cost 9");
}

/// The price is charged before the engine is asked: with too small a
/// budget nothing is charged and the engine is not asked.
#[test]
fn a_comparison_the_budget_does_not_pay_for_is_not_made() {
    let engine = Answers::new();
    let less = compare(Comparator::Less, "n", &int(5));
    assert_eq!(run(&engine, &less, &int(3), 4), "Undecided(Budget) cost 0");
    assert_eq!(engine.asked.get(), 0);
    assert_eq!(run(&engine, &less, &int(3), 5), "Holds cost 5");
    assert_eq!(engine.asked.get(), 1);
}

/// TD-51 (21 Dec): a guard whose comparison errors does not hold. How
/// the checker says so is not wired yet. The engine's answer is distinct,
/// and until the wiring the comparison is undecided with a cause of its
/// own, which a negation does not turn into "holds". A plain "does not
/// hold" here would: `not` flips it. This test pins the interim answer,
/// its negation, and that the engine answers an error for a side that is
/// no scalar, which sorting cannot refuse when the receive binds the
/// variable at a sort of the theory.
#[test]
fn an_error_of_the_engine_is_a_distinct_answer_interim() {
    let engine = Answers::new();
    let mixed = compare(Comparator::Less, "n", "true");
    assert_eq!(
        engine.compare(
            Comparator::Less,
            &Term::parse(&int(3)).unwrap(),
            &Term::parse("true").unwrap()
        ),
        Comparison::Error
    );
    assert_eq!(run(&engine, &mixed, &int(3), 1000), "Undecided(ComparisonError) cost 4");
    let negated = mixed.clone().not();
    assert_eq!(run(&engine, &negated, &int(3), 1000), "Undecided(ComparisonError) cost 4");
    assert_ne!(run(&engine, &negated, &int(3), 1000), "Holds cost 4");
    assert_eq!(run(&engine, &negated.not(), &int(3), 1000), "Undecided(ComparisonError) cost 4");
    assert_ne!(Verdict::Undecided(Cause::ComparisonError), Verdict::Undecided(Cause::Unserved));
    let less = compare(Comparator::Less, "n", "5");
    assert_eq!(run(&engine, &less, "(ENil)", 1000), "Undecided(ComparisonError) cost 3");
    assert_eq!(run(&engine, &less.not(), "(ENil)", 1000), "Undecided(ComparisonError) cost 3");
}

/// A condition with a comparison is no pattern: it is tier M and lowers to
/// a descriptor for the checker, with the comparison under its own tag.
#[test]
fn a_comparison_goes_to_the_checker_and_has_a_written_form() {
    let image = image();
    let condition = compare(Comparator::NotEqual, "n", &int(5));
    assert_eq!(condition.to_string(), "(n =\\= (^scalar/Int \"5\"))");
    let sorted = sort_condition(&image, &captures(), &condition, &Sort::Named("T".into()))
        .expect("it sorts");
    assert_eq!(classify(&image, &sorted), Tier::M);
    let Lowered::Descriptor(descriptor) = compile(&image, &sorted) else {
        panic!("a comparison is not compiled to a pattern");
    };
    assert!(format!("{:?}", descriptor.to_value()).contains(
        r#"List([String("cmp"), String("neq"), String("n"), List([String("^scalar/Int"), "#
    ));
    for comparator in Comparator::ALL {
        assert_eq!(Comparator::of_name(comparator.name()), Some(comparator));
        let written = Written {
            sort: Sort::Named("T".into()),
            captures: captures(),
            condition: compare(comparator, "n", &int(5)).and(C::True.not()),
        };
        let bytes = written.canonical_bytes();
        let read = Written::from_canonical_bytes(&bytes).expect("read back");
        assert_eq!(read, written);
        assert_eq!(read.canonical_bytes(), bytes);
    }
    assert_eq!(
        Comparator::ALL.map(|comparator| (comparator.name(), comparator.symbol())),
        [
            ("eq", "=="),
            ("neq", "=\\="),
            ("lt", "<"),
            ("lte", "<="),
            ("gt", ">"),
            ("gte", ">=")
        ]
    );
    assert!(format!(
        "{:?}",
        Written {
            sort: Sort::Named("T".into()),
            captures: captures(),
            condition: compare(Comparator::Less, "n", "5"),
        }
        .to_value()
    )
    .contains(r#"List([String("compare"), String("lt"), String("n"), "#));
}

/// The order of evaluation, which is consensus: it decides what is charged
/// and which comparisons the engine is asked. Left to right; a conjunction
/// is charged before its sides and stops at a left side that does not
/// hold; a negation is free; a disjunction, written by de Morgan or as
/// `or`, therefore stops at a left side that holds; an undecided left side
/// does not stop it. Each comparison below has a different left side, by
/// which the engine's calls are told apart.
fn shapes(order: Order) -> Vec<String> {
    let engine = Answers::new();
    let holds = |left: i128| compare(Comparator::Less, &left.to_string(), "100");
    let fails = |left: i128| compare(Comparator::Greater, &left.to_string(), "100");
    let errors = |left: i128| compare(Comparator::Less, &left.to_string(), "true");
    let mut seen = Vec::new();
    let mut check = |name: &str, condition: C, budget: u64| {
        let answer = run_in(order, &engine, &condition, &int(0), budget);
        seen.push(format!("{name}: {answer}, asked {:?}", engine.taken()));
    };
    check("t1 & t2", holds(1).and(holds(2)), 1000);
    check("t1 & f2", holds(1).and(fails(2)), 1000);
    check("f1 & t2", fails(1).and(holds(2)), 1000);
    check("f1 & f2", fails(1).and(fails(2)), 1000);
    check("(t1 & t2) & t3", holds(1).and(holds(2)).and(holds(3)), 1000);
    check("(t1 & f2) & t3", holds(1).and(fails(2)).and(holds(3)), 1000);
    check("t1 & (f2 & t3)", holds(1).and(fails(2).and(holds(3))), 1000);
    check("f1 & (t2 & t3)", fails(1).and(holds(2).and(holds(3))), 1000);
    check("~t1", holds(1).not(), 1000);
    check("~~t1", holds(1).not().not(), 1000);
    check("~f1 & t2", fails(1).not().and(holds(2)), 1000);
    check("~t1 & t2", holds(1).not().and(holds(2)), 1000);
    check("~(~t1 & ~t2)", holds(1).not().and(holds(2).not()).not(), 1000);
    check("~(~f1 & ~t2)", fails(1).not().and(holds(2).not()).not(), 1000);
    check("~(~f1 & ~f2)", fails(1).not().and(fails(2).not()).not(), 1000);
    check("t1 or t2", holds(1).or(holds(2)), 1000);
    check("f1 or t2", fails(1).or(holds(2)), 1000);
    check("e1 & t2", errors(1).and(holds(2)), 1000);
    check("e1 & f2", errors(1).and(fails(2)), 1000);
    check("t1 & t2, budget 2", holds(1).and(holds(2)), 2);
    check("t1 & t2, budget 5", holds(1).and(holds(2)), 5);
    check("t1 & t2, budget 7", holds(1).and(holds(2)), 7);
    let pattern = || C::pattern("(Wrap _)").expect("a pattern");
    let no_pattern = || C::pattern("(Wrap (^scalar/Int \"1\"))").expect("a pattern");
    check("pattern & t1", pattern().and(holds(1)), 1000);
    check("no-pattern & t1", no_pattern().and(holds(1)), 1000);
    check("pattern & no-pattern", pattern().and(no_pattern()), 1000);
    check("no-pattern & pattern", no_pattern().and(pattern()), 1000);
    seen
}

#[test]
fn a_formula_is_evaluated_left_to_right_and_stops_at_a_false_conjunct() {
    assert_eq!(ORDER, Order::StopWhenDecided, "the switch");
    let seen = shapes(Order::StopWhenDecided);
    // The two `e1` rows show an undecided left side: the right side is
    // still asked. Their verdicts follow the interim answer for an error
    // and are to change with its ruling; the calls and costs are not.
    assert_eq!(
        seen,
        [
            r#"t1 & t2: Holds cost 8, asked ["1", "2"]"#,
            r#"t1 & f2: DoesNotHold cost 8, asked ["1", "2"]"#,
            r#"f1 & t2: DoesNotHold cost 5, asked ["1"]"#,
            r#"f1 & f2: DoesNotHold cost 5, asked ["1"]"#,
            r#"(t1 & t2) & t3: Holds cost 13, asked ["1", "2", "3"]"#,
            r#"(t1 & f2) & t3: DoesNotHold cost 10, asked ["1", "2"]"#,
            r#"t1 & (f2 & t3): DoesNotHold cost 10, asked ["1", "2"]"#,
            r#"f1 & (t2 & t3): DoesNotHold cost 5, asked ["1"]"#,
            r#"~t1: DoesNotHold cost 3, asked ["1"]"#,
            r#"~~t1: Holds cost 3, asked ["1"]"#,
            r#"~f1 & t2: Holds cost 8, asked ["1", "2"]"#,
            r#"~t1 & t2: DoesNotHold cost 5, asked ["1"]"#,
            r#"~(~t1 & ~t2): Holds cost 5, asked ["1"]"#,
            r#"~(~f1 & ~t2): Holds cost 8, asked ["1", "2"]"#,
            r#"~(~f1 & ~f2): DoesNotHold cost 8, asked ["1", "2"]"#,
            r#"t1 or t2: Holds cost 5, asked ["1"]"#,
            r#"f1 or t2: Holds cost 8, asked ["1", "2"]"#,
            r#"e1 & t2: Undecided(ComparisonError) cost 8, asked ["1", "2"]"#,
            r#"e1 & f2: DoesNotHold cost 8, asked ["1", "2"]"#,
            r#"t1 & t2, budget 2: Undecided(Budget) cost 2, asked []"#,
            r#"t1 & t2, budget 5: Undecided(Budget) cost 5, asked ["1"]"#,
            r#"t1 & t2, budget 7: Undecided(Budget) cost 5, asked ["1"]"#,
            r#"pattern & t1: Holds cost 7, asked ["1"]"#,
            r#"no-pattern & t1: DoesNotHold cost 4, asked []"#,
            r#"pattern & no-pattern: DoesNotHold cost 6, asked []"#,
            r#"no-pattern & pattern: DoesNotHold cost 4, asked []"#,
        ]
    );
}

/// The same shapes in the other order, as rholang evaluates its own `and`
/// and `or`: a connective that holds a comparison asks and charges both
/// sides, and is charged after them. A connective that holds none is as
/// before, which the last two rows show.
#[test]
fn the_same_formulas_with_both_sides_evaluated() {
    let seen = shapes(Order::BothSides);
    assert_eq!(
        seen,
        [
            r#"t1 & t2: Holds cost 8, asked ["1", "2"]"#,
            r#"t1 & f2: DoesNotHold cost 8, asked ["1", "2"]"#,
            r#"f1 & t2: DoesNotHold cost 8, asked ["1", "2"]"#,
            r#"f1 & f2: DoesNotHold cost 8, asked ["1", "2"]"#,
            r#"(t1 & t2) & t3: Holds cost 13, asked ["1", "2", "3"]"#,
            r#"(t1 & f2) & t3: DoesNotHold cost 13, asked ["1", "2", "3"]"#,
            r#"t1 & (f2 & t3): DoesNotHold cost 13, asked ["1", "2", "3"]"#,
            r#"f1 & (t2 & t3): DoesNotHold cost 13, asked ["1", "2", "3"]"#,
            r#"~t1: DoesNotHold cost 3, asked ["1"]"#,
            r#"~~t1: Holds cost 3, asked ["1"]"#,
            r#"~f1 & t2: Holds cost 8, asked ["1", "2"]"#,
            r#"~t1 & t2: DoesNotHold cost 8, asked ["1", "2"]"#,
            r#"~(~t1 & ~t2): Holds cost 8, asked ["1", "2"]"#,
            r#"~(~f1 & ~t2): Holds cost 8, asked ["1", "2"]"#,
            r#"~(~f1 & ~f2): DoesNotHold cost 8, asked ["1", "2"]"#,
            r#"t1 or t2: Holds cost 8, asked ["1", "2"]"#,
            r#"f1 or t2: Holds cost 8, asked ["1", "2"]"#,
            r#"e1 & t2: Undecided(ComparisonError) cost 8, asked ["1", "2"]"#,
            r#"e1 & f2: DoesNotHold cost 8, asked ["1", "2"]"#,
            r#"t1 & t2, budget 2: Undecided(Budget) cost 0, asked []"#,
            r#"t1 & t2, budget 5: Undecided(Budget) cost 3, asked ["1"]"#,
            r#"t1 & t2, budget 7: Undecided(Budget) cost 6, asked ["1", "2"]"#,
            r#"pattern & t1: Holds cost 7, asked ["1"]"#,
            r#"no-pattern & t1: DoesNotHold cost 7, asked ["1"]"#,
            r#"pattern & no-pattern: DoesNotHold cost 6, asked []"#,
            r#"no-pattern & pattern: DoesNotHold cost 4, asked []"#,
        ]
    );
}
