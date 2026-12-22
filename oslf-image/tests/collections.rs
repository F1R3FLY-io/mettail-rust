//! A collection spelled out in a term, and the leaves the checker does not
//! look inside, on the reference matcher.
//!
//!     cargo test -p mettail-oslf-image --test collections
//!
//! The prices are the test's own: a match step 1.

use mettail_elab::canonical::RhoValue;
use mettail_oslf_image::{
    generate, sort_condition, Checker, Collection, Condition as C, ConstructorSignature,
    CostSchedule, LogicDeclaration, LogicImage, ObservedConstructor, Observes, Sort,
    SyntacticEngine, Term,
};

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
    fn comparison(&self, _: mettail_oslf_image::Comparator, _: &Term, _: &Term) -> u64 {
        0
    }
}

const THEORY: &str = r#"Theory Coll() { Types { T; El; } Terms {
    ENil . |- "Nil" : El;
    EOne . |- "One" : El;
    Wrap . x:El |- "w" x : T;
    UseL . xs:List(El) |- "l" "[" xs.*sep(",") "]" : T;
    UseS . xs:Set(El) |- "s" "(" xs.*sep(",") ")" : T;
    UseB . xs:HashBag(El) |- "b" "(" xs.*sep(",") ")" : T;
    Tup . x:El, xs:List(El) |- "(" x "," xs.*sep(",") ")" : T;
  }
  Rewrites { RW : (Wrap X) ~> (Wrap (ENil)); RL : (UseL XS) ~> (UseL XS); }
}"#;

fn value() -> RhoValue {
    mettail_elab::elaborate_theory_language(THEORY)
        .unwrap_or_else(|d| panic!("elaborates: {d}"))
        .canonical_value
}

fn image_of(value: &RhoValue) -> Result<LogicImage, String> {
    generate(
        value,
        &LogicDeclaration {
            collection: Collection::Set,
            observes: Observes::All,
        },
    )
    .map_err(|e| format!("{e:?}"))
}

fn replace(value: &RhoValue, from: &RhoValue, to: &RhoValue) -> RhoValue {
    if value == from {
        return to.clone();
    }
    match value {
        RhoValue::List(items) => {
            RhoValue::List(items.iter().map(|i| replace(i, from, to)).collect())
        },
        RhoValue::Map(fields) => RhoValue::Map(
            fields
                .iter()
                .map(|(k, v)| (k.clone(), replace(v, from, to)))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn s(text: &str) -> RhoValue {
    RhoValue::String(text.into())
}

fn show(image: &LogicImage, condition: &C, subject: &str) -> String {
    match sort_condition(image, &[], condition, &Sort::Named("T".into())) {
        Err(e) => format!("REFUSED {e}"),
        Ok(sorted) => {
            let checker = Checker {
                schedule: &Prices,
                engine: &SyntacticEngine,
            };
            let (v, cost) =
                checker.check(image, &sorted, &Term::parse(subject).unwrap(), &[], 1000);
            format!("{v:?} cost {cost}")
        },
    }
}

fn map_sort(kind: &str) -> Sort {
    Sort::Map {
        kind: kind.into(),
        key: "El".into(),
        value: "El".into(),
    }
}

/// The image of the theory, with two constructors added by hand: theory
/// text cannot give a constructor a map or a path map argument yet.
fn image() -> LogicImage {
    let mut image = image_of(&value()).expect("an image");
    for (label, kind) in [("UseM", "map"), ("UseP", "pathmap")] {
        image.signature.push(ConstructorSignature {
            label: label.into(),
            result: "T".into(),
            arguments: vec![Some(map_sort(kind))],
        });
        image.observed.push(ObservedConstructor {
            label: label.into(),
            result: "T".into(),
            arguments: vec![map_sort(kind)],
        });
    }
    image
}

fn check(cases: &[(&str, &str, &str)]) {
    let image = image();
    for (pattern, subject, expected) in cases {
        let condition = C::pattern(pattern).expect("a pattern");
        assert_eq!(show(&image, &condition, subject), *expected, "{pattern} on {subject}");
    }
}

/// A pattern may spell out a collection at a position of its sort. Each
/// element is sorted at the element sort, so its variables are locals of
/// that sort, and it is matched node by node in order.
#[test]
fn a_pattern_spells_out_a_list_a_set_a_bag_a_map_entry_and_a_tuple() {
    check(&[
        (
            "(UseL (^dynamic-list X Y))",
            "(UseL (^dynamic-list (ENil) (EOne)))",
            "Holds cost 4",
        ),
        (
            "(UseL (^dynamic-list X Y))",
            "(UseL (^dynamic-list (ENil)))",
            "DoesNotHold cost 2",
        ),
        (
            "(UseL (^dynamic-list X X))",
            "(UseL (^dynamic-list (ENil) (EOne)))",
            "DoesNotHold cost 4",
        ),
        (
            "(UseL (^dynamic-list X X))",
            "(UseL (^dynamic-list (ENil) (ENil)))",
            "Holds cost 4",
        ),
        (
            "(UseL (^dynamic-list (ENil) _))",
            "(UseL (^dynamic-list (ENil) (EOne)))",
            "Holds cost 4",
        ),
        ("(UseL (^dynamic-list))", "(UseL (^dynamic-list))", "Holds cost 2"),
        ("(UseS (^dynamic-set X))", "(UseS (^dynamic-set (EOne)))", "Holds cost 3"),
        (
            "(UseB (^dynamic-bag X X))",
            "(UseB (^dynamic-bag (EOne) (EOne)))",
            "Holds cost 4",
        ),
        (
            "(UseM (^dynamic-map (^kv K V)))",
            "(UseM (^dynamic-map (^kv (ENil) (EOne))))",
            "Holds cost 5",
        ),
        (
            "(UseM (^dynamic-map (^kv (EOne) V)))",
            "(UseM (^dynamic-map (^kv (ENil) (EOne))))",
            "DoesNotHold cost 4",
        ),
        ("(UseM M)", "(UseM (^dynamic-map (^kv (ENil) (EOne))))", "Holds cost 2"),
        (
            "(Tup X (^dynamic-list Y))",
            "(Tup (ENil) (^dynamic-list (EOne)))",
            "Holds cost 4",
        ),
        (
            "(Tup X (^dynamic-list))",
            "(Tup (ENil) (^dynamic-list (EOne)))",
            "DoesNotHold cost 3",
        ),
        ("(UseP M)", "(UseP (^dynamic-pathmap (ENil)))", "Holds cost 2"),
    ]);
}

/// The label must be the label of the position's sort, an entry stands
/// only in a map, and a map holds only entries.
#[test]
fn a_wrong_label_at_a_position_is_refused() {
    let any = "(UseL (^dynamic-list))";
    check(&[
        (
            "(UseL (^dynamic-set X))",
            any,
            "REFUSED R-SYN-2: `(^dynamic-set ...)` is a set and is used at sort vec(El)",
        ),
        (
            "(UseS (^dynamic-list X))",
            any,
            "REFUSED R-SYN-2: `(^dynamic-list ...)` is a list and is used at sort set(El)",
        ),
        (
            "(UseL (^dynamic-map (^kv X Y)))",
            any,
            "REFUSED R-SYN-2: `(^dynamic-map ...)` is a map and is used at sort vec(El)",
        ),
        (
            "(UseM (^dynamic-list X))",
            any,
            "REFUSED R-SYN-2: `(^dynamic-list ...)` is a list and is used at sort map(El, El)",
        ),
        (
            "(Wrap (^dynamic-list X))",
            any,
            "REFUSED R-SYN-2: `(^dynamic-list ...)` is a list and is used at sort El",
        ),
        (
            "(^dynamic-list X)",
            any,
            "REFUSED R-SYN-2: `(^dynamic-list ...)` is a list and is used at sort T",
        ),
        (
            "(UseL (^kv X Y))",
            any,
            "REFUSED R-SYN-2: `(^kv ...)` is an entry of a map and stands only in one",
        ),
        (
            "(UseL (^dynamic-list (^kv X Y)))",
            any,
            "REFUSED R-SYN-2: `(^kv ...)` is an entry of a map and stands only in one",
        ),
        (
            "(UseM (^dynamic-map X))",
            any,
            "REFUSED R-SYN-2: `X` stands in a map, where an entry `(^kv key value)` is required",
        ),
        (
            "(UseM (^dynamic-map (^kv X)))",
            any,
            "REFUSED R-SYN-2: `(^kv X)` stands in a map, where an entry `(^kv key value)` is required",
        ),
        (
            "(UseL (^dynamic-list (Wrap X)))",
            any,
            "REFUSED R-SYN-2: `(Wrap ...)` has sort T and is used at sort El",
        ),
        (
            "(UseP (^dynamic-pathmap X))",
            any,
            "REFUSED R-SYN-2: `(^dynamic-pathmap ...)` at sort pathmap(El, El): the entries of a path map are not read in a term",
        ),
    ]);
}

/// A scalar or a process the checker does not look inside is a leaf with
/// a reserved label over one string. It is closed, a variable binds it,
/// and two leaves are equal only when label and string are the same.
#[test]
fn an_opaque_leaf_is_closed_binds_and_differs_by_its_string() {
    check(&[
        ("(Wrap X)", "(Wrap (^process \"ab\"))", "Holds cost 2"),
        ("(Wrap X)", "(Wrap (^scalar/Int \"07\"))", "Holds cost 2"),
        (
            "(UseL (^dynamic-list X X))",
            "(UseL (^dynamic-list (^process \"ab\") (^process \"ab\")))",
            "Holds cost 4",
        ),
        (
            "(UseL (^dynamic-list X X))",
            "(UseL (^dynamic-list (^process \"ab\") (^process \"cd\")))",
            "DoesNotHold cost 4",
        ),
        (
            "(UseL (^dynamic-list X X))",
            "(UseL (^dynamic-list (^scalar/Int \"07\") (^scalar/Int \"07\")))",
            "Holds cost 4",
        ),
        (
            "(UseL (^dynamic-list X X))",
            "(UseL (^dynamic-list (^scalar/Int \"07\") (^scalar/Int \"08\")))",
            "DoesNotHold cost 4",
        ),
        (
            "(UseL (^dynamic-list X X))",
            "(UseL (^dynamic-list (^scalar/Int \"07\") (^scalar/UInt8 \"07\")))",
            "DoesNotHold cost 4",
        ),
    ]);
}

/// A pattern may write such a leaf. Like a literal it is accepted at any
/// sort of the theory, and it is refused at a collection sort and when it
/// is not one string.
#[test]
fn a_pattern_writes_an_opaque_leaf() {
    check(&[
        ("(Wrap (^process \"ab\"))", "(Wrap (^process \"ab\"))", "Holds cost 3"),
        ("(Wrap (^process \"ab\"))", "(Wrap (^process \"cd\"))", "DoesNotHold cost 3"),
        ("(Wrap (^scalar/Int \"07\"))", "(Wrap (^scalar/Int \"07\"))", "Holds cost 3"),
        (
            "(Wrap (^scalar/Int \"07\"))",
            "(Wrap (^scalar/Int \"08\"))",
            "DoesNotHold cost 3",
        ),
        (
            "(Wrap (^scalar/Int \"07\"))",
            "(Wrap (^scalar/UInt8 \"07\"))",
            "DoesNotHold cost 2",
        ),
        (
            "(Wrap (^scalar/Int X))",
            "(Wrap (ENil))",
            "REFUSED R-SYN-2: `(^scalar/Int ...)` is a scalar and holds one string, nothing else",
        ),
        (
            "(Wrap (^scalar/Int \"07\" \"08\"))",
            "(Wrap (ENil))",
            "REFUSED R-SYN-2: `(^scalar/Int ...)` is a scalar and holds one string, nothing else",
        ),
        (
            "(Wrap (^process))",
            "(Wrap (ENil))",
            "REFUSED R-SYN-2: `(^process ...)` is a process and holds one string, nothing else",
        ),
        (
            "(UseL (^process \"ab\"))",
            "(Wrap (ENil))",
            "REFUSED R-SYN-2: `(^process ...)` is a process and is used at sort vec(El)",
        ),
        (
            "(Wrap (^scalar/ \"07\"))",
            "(Wrap (ENil))",
            "REFUSED R-SYN-2: `^scalar/` is not a constructor of theory Coll",
        ),
        (
            "(Wrap (^other \"ab\"))",
            "(Wrap (ENil))",
            "REFUSED R-SYN-2: `^other` is not a constructor of theory Coll",
        ),
    ]);
}

/// A context whose hole stands at a collection position has the sort of
/// that position. It sorts there and nowhere else; no change was needed.
#[test]
fn a_context_with_its_hole_at_a_collection_position_sorts_at_that_sort() {
    let image = image();
    let context = C::diamond("(UseL [])", C::True).expect("a context");
    let list = Sort::Collection { kind: "vec".into(), of: "El".into() };
    assert!(sort_condition(&image, &[], &context, &list).is_ok());
    assert_eq!(
        sort_condition(&image, &[], &context, &Sort::Named("T".into()))
            .map(|_| ())
            .map_err(|error| error.to_string()),
        Err(
            "R-SYN-2: <|(UseL [])|> has the sort of its hole, vec(El), and is used at sort T"
                .to_string()
        )
    );
}

/// A behavioural test at a collection sort is decided by this checker: the
/// list, put into the context, takes a step by rule `RL`. The node refuses
/// such a test before it reaches the checker (TD-37); this pins what the
/// checker answers if that refusal is lifted.
#[test]
fn a_behavioural_test_at_a_collection_sort_gets_a_verdict_here() {
    let image = image();
    let step = C::construct("UseL", vec![C::diamond("(UseL [])", C::True).expect("a context")]);
    assert_eq!(show(&image, &step, "(UseL (^dynamic-list (ENil)))"), "Holds cost 3");
    assert_eq!(show(&image, &step, "(UseL (^dynamic-list))"), "Holds cost 3");
    assert_eq!(show(&image, &step, "(UseS (^dynamic-set (ENil)))"), "DoesNotHold cost 1");
    let none = C::construct("UseS", vec![C::diamond("(UseL [])", C::True).expect("a context")]);
    assert_eq!(
        show(&image, &none, "(UseS (^dynamic-set (ENil)))"),
        "REFUSED R-SYN-2: <|(UseL [])|> has the sort of its hole, vec(El), and is used at sort set(El)"
    );
}

/// A rule may spell a collection out too: its elements are sorted, its
/// variables get the element sort, and each element is a position with a
/// label schema.
#[test]
fn a_rule_side_spells_out_a_collection() {
    let spelled =
        replace(&value(), &s("XS"), &RhoValue::List(vec![s("^dynamic-list"), s("X"), s("Y")]));
    let image = image_of(&spelled).expect("an image");
    let rule = &image.rules[1];
    assert_eq!(rule.left.to_string(), "(UseL (^dynamic-list X Y))");
    assert_eq!(rule.withheld, None);
    assert_eq!(
        rule.variables
            .iter()
            .map(|variable| format!("{}: {}", variable.name, variable.sort))
            .collect::<Vec<_>>(),
        ["X: El", "Y: El"]
    );
    assert_eq!(
        image
            .schemata
            .iter()
            .filter(|schema| schema.rule == 1)
            .map(|schema| format!(
                "{:?} {} : {}",
                schema.position, schema.context, schema.hole_sort
            ))
            .collect::<Vec<_>>(),
        [
            "[0] (UseL []) : vec(El)",
            "[0, 0] (UseL (^dynamic-list [] Y)) : El",
            "[0, 1] (UseL (^dynamic-list X [])) : El",
        ]
    );
    let wrong = replace(&value(), &s("XS"), &RhoValue::List(vec![s("^dynamic-set"), s("X")]));
    assert_eq!(
        image_of(&wrong).map(|_| ()),
        Err("IllTyped { rule: \"RL\", message: \"`(^dynamic-set ...)` is a set and is used at sort vec(El)\" }".to_string())
    );
}

/// A sort written as a kind and two types is a map or a path map.
#[test]
fn a_keyed_collection_sort_is_read_from_the_language_value() {
    for kind in ["map", "pathmap"] {
        let keyed = replace(
            &value(),
            &RhoValue::List(vec![s("set"), s("El")]),
            &RhoValue::List(vec![s(kind), s("El"), s("El")]),
        );
        let image = image_of(&keyed).expect("an image");
        let uses = image
            .signature
            .iter()
            .find(|constructor| constructor.label == "UseS")
            .expect("UseS");
        assert_eq!(uses.arguments, [Some(map_sort(kind))]);
        assert_eq!(map_sort(kind).to_string(), format!("{kind}(El, El)"));
    }
}
