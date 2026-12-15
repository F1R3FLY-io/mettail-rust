//! Exit tests of tranche O-1.
//!
//! The three files under `tests/expected` were written by hand from the
//! theory texts under `tests/fixtures`, before the generator was first run.
//! The digests recorded at the end of this file were not: they were printed
//! by the generator and copied here, so that a change of the image's bytes is
//! noticed.

use mettail_elab::canonical::RhoValue;
use mettail_oslf_image::{
    generate, Collection, GenerationError, LogicDeclaration, LogicImage, Observes, Term,
};
use std::collections::BTreeMap;

const REGEX_NULLABLE: &str = include_str!("fixtures/regex_nullable.theory");
const TWO_POSITION: &str = include_str!("fixtures/two_position.theory");
const WEAK_MONOID: &str = include_str!("fixtures/weak_monoid.theory");
const SHIPPED_REGEX: &str = include_str!("../../rholang-runtime/tests/fixtures/regex_gslt.rho");

fn value_of(theory: &str) -> RhoValue {
    mettail_elab::elaborate_theory_language(theory)
        .unwrap_or_else(|error| panic!("the theory elaborates: {error}"))
        .canonical_value
}

fn image_of(theory: &str, declaration: &LogicDeclaration) -> LogicImage {
    generate(&value_of(theory), declaration).expect("the image is generated")
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn assert_rendering(image: &LogicImage, expected: &str) {
    let actual = image.render();
    if actual != expected {
        for (index, (a, e)) in actual.lines().zip(expected.lines()).enumerate() {
            assert_eq!(a, e, "line {} of the rendering differs", index + 1);
        }
        assert_eq!(
            actual.lines().count(),
            expected.lines().count(),
            "the rendering's length differs"
        );
        panic!("the rendering differs in line endings");
    }
}

#[test]
fn regex_theory_image_matches_the_hand_written_one() {
    let image = image_of(REGEX_NULLABLE, &LogicDeclaration::default());
    assert_rendering(&image, include_str!("expected/regex_nullable.image"));
}

#[test]
fn two_position_left_side_image_matches_the_hand_written_one() {
    let image = image_of(TWO_POSITION, &LogicDeclaration::default());
    assert_rendering(&image, include_str!("expected/two_position.image"));
}

#[test]
fn worked_example_of_the_specification_matches_the_hand_written_image() {
    let declaration = LogicDeclaration {
        collection: Collection::Set,
        observes: Observes::All,
    };
    let image = image_of(WEAK_MONOID, &declaration);
    assert_rendering(&image, include_str!("expected/weak_monoid.image"));
}

/// The excerpt used as "the regex theory" must be the shipped theory's own
/// text: every declaration line of the excerpt occurs, as a line, in the
/// shipped fixture.
#[test]
fn regex_excerpt_is_copied_from_the_shipped_theory() {
    let shipped: Vec<&str> = SHIPPED_REGEX.lines().map(str::trim).collect();
    let mut checked = 0;
    for line in REGEX_NULLABLE.lines().map(str::trim) {
        let declaration = line.ends_with(';') && !line.starts_with("--");
        if declaration {
            assert!(shipped.contains(&line), "not a line of the shipped theory: {line}");
            checked += 1;
        }
    }
    // 5 types, 23 terms, 10 equations, 20 rewrites.
    assert_eq!(checked, 58);
}

/// Every schema reassembles: its context with the pattern in the hole is the
/// rule's left-hand side, and its position is where the pattern sits.
#[test]
fn every_schema_reassembles_its_left_hand_side() {
    fn plug(context: &Term, pattern: &Term) -> Term {
        match context {
            Term::Hole => pattern.clone(),
            Term::Apply(label, arguments) => Term::Apply(
                label.clone(),
                arguments
                    .iter()
                    .map(|argument| plug(argument, pattern))
                    .collect(),
            ),
            other => other.clone(),
        }
    }
    fn holes(term: &Term) -> usize {
        match term {
            Term::Hole => 1,
            Term::Apply(_, arguments) => arguments.iter().map(holes).sum(),
            _ => 0,
        }
    }
    for theory in [REGEX_NULLABLE, TWO_POSITION, WEAK_MONOID] {
        let image = image_of(theory, &LogicDeclaration::default());
        assert!(!image.schemata.is_empty());
        for schema in &image.schemata {
            let rule = &image.rules[schema.rule];
            assert_eq!(holes(&schema.context), 1);
            assert_eq!(plug(&schema.context, &schema.pattern), rule.left);
            assert_eq!(rule.left.at(&schema.position), Some(&schema.pattern));
            assert!(!schema.position.is_empty(), "the left-hand side itself is not an occurrence");
        }
    }
}

fn strip_comments_and_layout(theory: &str) -> String {
    theory
        .lines()
        .filter(|line| !line.trim_start().starts_with("--"))
        .flat_map(str::split_whitespace)
        .collect::<Vec<_>>()
        .join(" ")
}

fn add_comments_and_layout(theory: &str) -> String {
    let mut out = String::from("-- a comment before the theory\n\n\n");
    for line in theory.lines() {
        out.push_str("      ");
        out.push_str(line);
        out.push_str("\n\n  -- a comment between lines\n");
    }
    out
}

#[test]
fn digest_is_stable_under_comments_and_layout() {
    for theory in [REGEX_NULLABLE, TWO_POSITION, WEAK_MONOID] {
        let declaration = LogicDeclaration::default();
        let reference = image_of(theory, &declaration);
        for variant in [strip_comments_and_layout(theory), add_comments_and_layout(theory)] {
            assert_ne!(variant, theory);
            let image = image_of(&variant, &declaration);
            assert_eq!(image.canonical_bytes(), reference.canonical_bytes());
            assert_eq!(image.digest(), reference.digest());
        }
    }
}

#[test]
fn digest_is_blake3_of_the_canonical_bytes_and_moves_with_the_image() {
    let declaration = LogicDeclaration::default();
    let image = image_of(TWO_POSITION, &declaration);
    assert_eq!(image.digest(), *blake3::hash(&image.to_value().canonical_bytes()).as_bytes());
    // The value decodes from its bytes to itself.
    assert_eq!(
        RhoValue::from_canonical_bytes(&image.canonical_bytes()).unwrap(),
        image.to_value()
    );

    // A different rule gives a different digest.
    let changed = TWO_POSITION.replace("~> (Par P Q);", "~> (Par Q P);");
    assert_ne!(changed, TWO_POSITION);
    assert_ne!(image_of(&changed, &declaration).digest(), image.digest());

    // A different declaration gives a different digest for the same theory.
    let all = LogicDeclaration {
        collection: Collection::Set,
        observes: Observes::All,
    };
    assert_ne!(image_of(TWO_POSITION, &all).digest(), image.digest());

    // The order in which observes lists constructors is not part of the image.
    let one = LogicDeclaration {
        collection: Collection::Set,
        observes: Observes::Listed(vec!["Par".into(), "Out".into()]),
    };
    let other = LogicDeclaration {
        collection: Collection::Set,
        observes: Observes::Listed(vec!["Out".into(), "Par".into()]),
    };
    let first = image_of(TWO_POSITION, &one);
    assert_eq!(
        first
            .observed
            .iter()
            .map(|c| c.label.as_str())
            .collect::<Vec<_>>(),
        ["Out", "Par"]
    );
    assert_eq!(first.observed, image_of(TWO_POSITION, &other).observed);
}

#[test]
fn bag_and_dist_are_refused_with_a_clear_error() {
    for collection in [Collection::Bag, Collection::Dist] {
        let declaration = LogicDeclaration { collection, observes: Observes::None };
        let error = generate(&value_of(WEAK_MONOID), &declaration).unwrap_err();
        assert_eq!(error, GenerationError::UnsupportedCollection(collection));
        let message = error.to_string();
        assert!(message.contains(collection.spelling()), "{message}");
        assert!(message.contains("collection = Set only"), "{message}");
    }
}

#[test]
fn report_says_equations_are_not_interpreted_and_adequacy_is_not_claimed() {
    for theory in [REGEX_NULLABLE, TWO_POSITION, WEAK_MONOID] {
        let image = image_of(theory, &LogicDeclaration::default());
        assert!(!image.report.equations_interpreted);
        assert!(!image.report.adequacy_claimed);
        assert!(image.report.equation_count > 0);
        let rendering = image.render();
        assert!(rendering.contains("  equations-interpreted no\n"));
        assert!(rendering.contains("  adequacy-claimed no\n"));
        // The same two facts are in the bytes the digest covers.
        let value = image.to_value();
        let RhoValue::Map(fields) = &value else {
            panic!("a map")
        };
        let Some(RhoValue::Map(report)) = fields.get("report") else {
            panic!("a report")
        };
        assert_eq!(report.get("equations_interpreted"), Some(&RhoValue::Boolean(false)));
        assert_eq!(report.get("adequacy_claimed"), Some(&RhoValue::Boolean(false)));
    }
}

#[test]
fn observes_refuses_an_unknown_and_a_binding_constructor() {
    let binding = r#"Theory Lambda() {
      Types { Tm; }
      Terms {
        Unit . |- "u" : Tm;
        App . f:Tm, a:Tm |- "(" f a ")" : Tm;
        Lam . ^x.b:[Tm -> Tm] |- "\\" x "." b : Tm;
      }
    }"#;
    let value = value_of(binding);
    let listed = |label: &str| LogicDeclaration {
        collection: Collection::Set,
        observes: Observes::Listed(vec![label.into()]),
    };
    assert_eq!(
        generate(&value, &listed("Nope")).unwrap_err(),
        GenerationError::UnknownObservedConstructor("Nope".into())
    );
    assert_eq!(
        generate(&value, &listed("Lam")).unwrap_err(),
        GenerationError::ObservedConstructorBinds("Lam".into())
    );
    // `all` means all first-order constructors (R-IN-4).
    let all = LogicDeclaration {
        collection: Collection::Set,
        observes: Observes::All,
    };
    let image = generate(&value, &all).unwrap();
    assert_eq!(
        image
            .observed
            .iter()
            .map(|c| c.label.as_str())
            .collect::<Vec<_>>(),
        ["Unit", "App"]
    );
}

// ---------------------------------------------------------------------------
// Forms the text frontend does not read are exercised on values built by hand,
// in the shape `mettail-elab` writes them (canonical.rs, the `rewrites` event
// and `rewrite_premise_to_value`).
// ---------------------------------------------------------------------------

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
fn term(label: &str, context: Vec<(&str, &str)>, category: &str) -> RhoValue {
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
        ("syntax", l(vec![])),
    ])
}

/// Two rules of the shipped regex theory that carry what the text frontend
/// does not read, a conditional rule that is not a congruence, and limits.
fn hand_built_value() -> RhoValue {
    let typed = |n: &str, t: &str| l(vec![s("typed"), s(n), s(t)]);
    m(vec![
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
                term("PAny", vec![], "Pattern"),
                term(
                    "FullScan",
                    vec![("p", "Pattern"), ("t", "Text"), ("i", "Nat")],
                    "Computation",
                ),
                term(
                    "FullAtEnd",
                    vec![("b", "Flag"), ("p", "Pattern"), ("t", "Text"), ("i", "Nat")],
                    "Computation",
                ),
                term("FullNullable", vec![("sub", "Computation")], "Computation"),
            ]),
        ),
        ("equations", l(vec![])),
        (
            "rewrites",
            l(vec![
                // FullReadEnd(p:Pattern, t:Text, i:Nat):
                //   if intrinsic utf8_at_end(t, i) => (b:Flag) then
                //   (FullScan p t i) ~> (FullAtEnd b p t i);
                m(vec![
                    ("name", s("FullReadEnd")),
                    (
                        "context",
                        l(vec![typed("p", "Pattern"), typed("t", "Text"), typed("i", "Nat")]),
                    ),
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
                ]),
                // A literal on the left: (FullAtEnd true p t i) ~> (FullNullable (FullScan p t i))
                m(vec![
                    ("name", s("LiteralLeft")),
                    (
                        "left",
                        l(vec![
                            s("FullAtEnd"),
                            l(vec![s("lit"), s("bool"), RhoValue::Boolean(true)]),
                            s("p"),
                            s("t"),
                            s("i"),
                        ]),
                    ),
                    (
                        "right",
                        l(vec![s("FullNullable"), l(vec![s("FullScan"), s("p"), s("t"), s("i")])]),
                    ),
                ]),
                // A congruence.
                m(vec![
                    ("name", s("FullNullableStep")),
                    ("premises", l(vec![l(vec![s("~>"), s("S"), s("U")])])),
                    ("left", l(vec![s("FullNullable"), s("S")])),
                    ("right", l(vec![s("FullNullable"), s("U")])),
                ]),
                // Conditional, and not a congruence: the premise's source is
                // below a second constructor.
                m(vec![
                    ("name", s("Deep")),
                    ("premises", l(vec![l(vec![s("~>"), s("S"), s("U")])])),
                    ("left", l(vec![s("FullNullable"), l(vec![s("FullNullable"), s("S")])])),
                    ("right", l(vec![s("FullNullable"), l(vec![s("FullNullable"), s("U")])])),
                ]),
            ]),
        ),
        (
            "oslf",
            m(vec![(
                "limits",
                m(vec![
                    ("max_frontier", RhoValue::Integer(256)),
                    ("max_term_nodes", RhoValue::Integer(16384)),
                ]),
            )]),
        ),
    ])
}

#[test]
fn intrinsic_premises_literals_and_limits_are_carried() {
    let image = generate(&hand_built_value(), &LogicDeclaration::default()).unwrap();
    let expected = "\
logic image f1r3lang-logic-image/2
theory RegexFull
collection Set
observes none
sorts Pattern Computation Text Flag Nat
signature
  PAny : - -> Pattern
  FullScan : Pattern Text Nat -> Computation
  FullAtEnd : Flag Pattern Text Nat -> Computation
  FullNullable : Computation -> Computation
observed
rules
  0 FullReadEnd : Computation | (FullScan p t i) ~> (FullAtEnd b p t i) | p:Pattern t:Text i:Nat
    intrinsic utf8_at_end(t i) => b:Flag
  1 LiteralLeft : Computation | (FullAtEnd true p t i) ~> (FullNullable (FullScan p t i)) | p:Pattern t:Text i:Nat
schemata
  FullReadEnd @0 | (FullScan [] t i) | hole Pattern | parameters t:Text i:Nat | shared - | pattern p
  FullReadEnd @1 | (FullScan p [] i) | hole Text | parameters p:Pattern i:Nat | shared - | pattern t
  FullReadEnd @2 | (FullScan p t []) | hole Nat | parameters p:Pattern t:Text | shared - | pattern i
  LiteralLeft @0 | (FullAtEnd [] p t i) | hole Flag | parameters p:Pattern t:Text i:Nat | shared - | pattern true
  LiteralLeft @1 | (FullAtEnd true [] t i) | hole Pattern | parameters t:Text i:Nat | shared - | pattern p
  LiteralLeft @2 | (FullAtEnd true p [] i) | hole Text | parameters p:Pattern i:Nat | shared - | pattern t
  LiteralLeft @3 | (FullAtEnd true p t []) | hole Nat | parameters p:Pattern t:Text | shared - | pattern i
tau Pattern Computation Text Flag Nat
reactive
  Computation : FullNullable 0
limits max_frontier=256 max_term_nodes=16384
report
  equations-interpreted no
  equations 0
  adequacy-claimed no
  hypothesis declared-cut not-checked: the theory language has no declaration of a cut
  hypothesis equations-finitary established: the theory has no equations
  hypothesis observation-first-order established: a binding constructor is refused in observes
  congruence-rules FullNullableStep
  unrecognised-conditional-rules
    Deep: its left-hand side is deeper than one constructor
  rules-with-intrinsics FullReadEnd
  twin-rules -
";
    assert_rendering(&image, expected);
}

#[test]
fn malformed_and_open_values_are_refused_without_a_panic() {
    let declaration = LogicDeclaration::default();
    assert!(matches!(
        generate(&RhoValue::Nil, &declaration),
        Err(GenerationError::Malformed { .. })
    ));
    let mut open = hand_built_value();
    if let RhoValue::Map(fields) = &mut open {
        fields.insert("extends".into(), l(vec![s("Other")]));
    }
    let error = generate(&open, &declaration).unwrap_err();
    assert!(error.to_string().contains("closed value"), "{error}");

    // A rule that does not type against the constructor table.
    let mut ill = hand_built_value();
    if let RhoValue::Map(fields) = &mut ill {
        fields.insert(
            "rewrites".into(),
            l(vec![m(vec![
                ("name", s("Bad")),
                ("left", l(vec![s("FullNullable"), s("S"), s("T")])),
                ("right", s("S")),
            ])]),
        );
    }
    assert!(matches!(generate(&ill, &declaration), Err(GenerationError::IllTyped { .. })));
}

/// Recorded digests. Printed by the generator, not computed by hand.
#[test]
fn recorded_digests() {
    let declaration = LogicDeclaration::default();
    let recorded = [
        (
            "RegexNullable",
            REGEX_NULLABLE,
            "ea1323270d8c0489ef54f06c0cd97ad320601d4496bb0472fa5fb696b85d86f1",
        ),
        (
            "Handshake",
            TWO_POSITION,
            "3e730322b610d54591455be32ec5c32f8fee3b658bdfda7ac6fafe0584cdadd3",
        ),
        (
            "WeakMonoid",
            WEAK_MONOID,
            "ef296ecd1e4fc248b6d006bda46cbfb92a4883f6bdc1d18bb7008b3546eca8c9",
        ),
    ];
    let mut mismatches = Vec::new();
    for (name, theory, digest) in recorded {
        let image = image_of(theory, &declaration);
        println!(
            "{name}: digest {} bytes {} theory commitment {} schemata {}",
            hex(&image.digest()),
            image.canonical_bytes().len(),
            hex(&image.theory_commitment),
            image.schemata.len()
        );
        if hex(&image.digest()) != digest {
            mismatches.push(name);
        }
    }
    assert!(mismatches.is_empty(), "digests changed for {mismatches:?}");
}
