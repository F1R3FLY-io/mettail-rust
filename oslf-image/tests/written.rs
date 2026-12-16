//! The canonical bytes of a written condition.

use mettail_elab::canonical::RhoValue;
use mettail_oslf_image::{
    generate, Condition, Label, LogicDeclaration, Sort, Term, TypedVariable, Written,
};

fn named(name: &str) -> Sort {
    Sort::Named(name.to_string())
}

fn samples() -> Vec<Written> {
    let hole_context = Term::parse("(NEval [] K)").unwrap();
    vec![
        Written {
            sort: named("Computation"),
            captures: vec![],
            condition: Condition::True,
        },
        Written {
            sort: named("Computation"),
            captures: vec![TypedVariable { name: "K".into(), sort: named("NFrames") }],
            condition: Condition::pattern("(NEval (PLiteral \"a\") K)")
                .unwrap()
                .and(Condition::tau(Condition::True).not()),
        },
        Written {
            sort: named("Pattern"),
            captures: vec![TypedVariable { name: "K".into(), sort: named("NFrames") }],
            condition: Condition::Diamond(
                Label::Context(hole_context.clone()),
                Box::new(Condition::tau(Condition::pattern("(NDone B)").unwrap())),
            )
            .or(Condition::construct("PStar", vec![Condition::True]))
            .implies(Condition::Graded(
                Label::Context(hole_context),
                "1/2".into(),
                Box::new(Condition::True),
            )),
        },
        Written {
            sort: Sort::Collection { kind: "bag".into(), of: "Pattern".into() },
            captures: vec![],
            condition: Condition::pattern("7")
                .unwrap()
                .or(Condition::pattern("true").unwrap()),
        },
    ]
}

#[test]
fn bytes_round_trip() {
    for written in samples() {
        let bytes = written.canonical_bytes();
        let read = Written::from_canonical_bytes(&bytes).expect("canonical bytes are read back");
        assert_eq!(read, written);
        assert_eq!(read.canonical_bytes(), bytes);
    }
}

#[test]
fn distinct_conditions_have_distinct_bytes() {
    let all: Vec<Vec<u8>> = samples().iter().map(Written::canonical_bytes).collect();
    for (i, a) in all.iter().enumerate() {
        for b in &all[i + 1..] {
            assert_ne!(a, b);
        }
    }
}

#[test]
fn bytes_that_are_not_a_written_condition_are_refused() {
    assert!(Written::from_canonical_bytes(b"").is_err());
    assert!(Written::from_canonical_bytes(b"not canonical bytes").is_err());
    // A well-formed canonical value of another shape.
    let other = RhoValue::String("mettail-oslf-written/1".into()).canonical_bytes();
    assert!(Written::from_canonical_bytes(&other).is_err());
    // The right shape with one more entry: it would read, but its bytes are
    // not those of what was read.
    let value = samples()[0].to_value();
    let RhoValue::Map(entries) = &value else {
        panic!("a map")
    };
    let mut entries = entries.clone();
    entries.insert("extra".into(), RhoValue::Integer(1));
    assert!(Written::from_canonical_bytes(&RhoValue::Map(entries).canonical_bytes()).is_err());
    // A truncation.
    let bytes = samples()[1].canonical_bytes();
    assert!(Written::from_canonical_bytes(&bytes[..bytes.len() - 1]).is_err());
}

#[test]
fn a_read_condition_sorts_as_the_written_one_does() {
    let source = include_str!("fixtures/regex_nullable.theory");
    let language = mettail_elab::elaborate_theory_language(source).expect("the excerpt elaborates");
    let image = generate(&language.canonical_value, &LogicDeclaration::default()).expect("image");
    let written = &samples()[1];
    let read = Written::from_canonical_bytes(&written.canonical_bytes()).unwrap();
    assert_eq!(read.sorted(&image).expect("sorts"), written.sorted(&image).expect("sorts"));
    // The graded sample is refused under Set, read or written.
    let graded = &samples()[2];
    let read = Written::from_canonical_bytes(&graded.canonical_bytes()).unwrap();
    assert_eq!(read.sorted(&image).unwrap_err(), graded.sorted(&image).unwrap_err());
}

#[test]
fn repeated_variables_are_found() {
    assert_eq!(Term::parse("(PAlt P P)").unwrap().repeated_variable(), Some("P"));
    assert_eq!(
        Term::parse("(PAlt P (PStar Q))")
            .unwrap()
            .repeated_variable(),
        None
    );
    assert_eq!(Term::parse("(PAlt _ _)").unwrap().repeated_variable(), None);
}
