//! The ground sorts and the element sort's constructors in the image of a
//! theory that mentions them without declaring them.
//!
//!     cargo test -p mettail-oslf-image --test ground_sorts

use mettail_grammar_core::{GrammarCoreV1, ELEMENT_SORT};
use mettail_oslf_image::{
    generate, sort_condition, Checker, Collection, Comparator, Condition as C, CostSchedule,
    LogicDeclaration, LogicImage, Observes, Sort, SyntacticEngine, Term,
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
    fn comparison(&self, _: Comparator, _: &Term, _: &Term) -> u64 {
        3
    }
}

/// Mentions the element sort and declares no ground sort.
const MENTIONS: &str = r#"Theory G() { Types { T; } Exports { T; } Terms {
    Z . |- "z" : T;
    Use . x:F1r3langTerm |- "use(" x ")" : T; } }"#;

/// Mentions one scalar and not the element sort.
const ONE_SCALAR: &str = r#"Theory S() { Types { T; } Exports { T; } Terms {
    Z . |- "z" : T;
    I . n:Int |- "i(" n ")" : T; } }"#;

/// Mentions no ground sort.
const MENTIONS_NONE: &str = r#"Theory N() { Types { T; El; } Exports { T; } Terms {
    Z . |- "z" : T;
    ENil . |- "Nil" : El;
    Use . x:El |- "use(" x ")" : T; } }"#;

fn built(theory: &str) -> (LogicImage, GrammarCoreV1) {
    let language = mettail_elab::elaborate_theory_language(theory)
        .unwrap_or_else(|diagnostic| panic!("elaborates: {}", diagnostic.msg));
    let image = generate(
        &language.canonical_value,
        &LogicDeclaration {
            collection: Collection::Set,
            observes: Observes::All,
        },
    )
    .expect("an image");
    (image, language.grammar_core)
}

fn show(image: &LogicImage, pattern: &str, subject: &str) -> String {
    let condition = C::pattern(pattern).expect("a pattern");
    match sort_condition(image, &[], &condition, &Sort::Named("T".into())) {
        Err(error) => format!("REFUSED {error}"),
        Ok(sorted) => {
            let checker = Checker {
                schedule: &Prices,
                engine: &SyntacticEngine,
            };
            let subject = Term::parse(subject).expect("a term");
            let (verdict, _) = checker.check(image, &sorted, &subject, &[], 1000);
            format!("{verdict:?}")
        },
    }
}

/// The image has the sorts and the constructors the grammar core has, by
/// the same names in the same order, so the two resolutions cannot drift
/// apart unseen. The stored theory has none of them.
#[test]
fn the_image_resolves_what_the_grammar_core_resolves() {
    for theory in [MENTIONS, ONE_SCALAR, MENTIONS_NONE] {
        let (image, core) = built(theory);
        let sorts: Vec<&str> = core.categories.iter().map(|c| c.name.as_str()).collect();
        // The one difference: the image of a theory with the element sort
        // has `ByteArray` and its cast, which the grammar core has not,
        // since a byte array has no written form.
        let image_sorts: Vec<&str> = image
            .sorts
            .iter()
            .map(String::as_str)
            .filter(|sort| *sort != "ByteArray" || sorts.contains(sort))
            .collect();
        assert_eq!(image_sorts, sorts, "{theory}");
        assert_eq!(image.sorts.len() - sorts.len(), usize::from(theory == MENTIONS), "{theory}");
        let name = |id| {
            core.categories
                .iter()
                .find(|category| category.id == id)
                .map(|category| category.name.clone())
                .expect("a category")
        };
        let productions: Vec<(String, String)> = core
            .productions
            .iter()
            .map(|production| (production.label.clone(), name(production.result)))
            .collect();
        let signature: Vec<(String, String)> = image
            .signature
            .iter()
            .map(|constructor| (constructor.label.clone(), constructor.result.clone()))
            .filter(|(label, _)| label != "F1r3langByteArray")
            .collect();
        assert_eq!(
            image.signature.len() - signature.len(),
            usize::from(theory == MENTIONS),
            "{theory}"
        );
        assert_eq!(signature, productions, "{theory}");
    }
    let (image, _) = built(MENTIONS);
    assert_eq!(
        image.sorts.join(" "),
        "T Bool Int String Uri ByteArray Int32 UInt8 UInt16 UInt32 UInt64 BigInt BigRat FixedPoint Float64 Float32 F1r3langTerm"
    );
    assert_eq!(image.tau, ["T"]);
    assert_eq!(
        image
            .signature
            .iter()
            .map(|c| {
                let arguments: Vec<String> = c
                    .arguments
                    .iter()
                    .map(|a| a.as_ref().map_or("-".to_string(), Sort::to_string))
                    .collect();
                format!("{}({}): {}", c.label, arguments.join(", "), c.result)
            })
            .collect::<Vec<_>>(),
        [
            r#"Z(): T"#,
            r#"Use(F1r3langTerm): T"#,
            r#"F1r3langBool(Bool): F1r3langTerm"#,
            r#"F1r3langInt(Int): F1r3langTerm"#,
            r#"F1r3langString(String): F1r3langTerm"#,
            r#"F1r3langUri(Uri): F1r3langTerm"#,
            r#"F1r3langByteArray(ByteArray): F1r3langTerm"#,
            r#"F1r3langInt32(Int32): F1r3langTerm"#,
            r#"F1r3langUInt8(UInt8): F1r3langTerm"#,
            r#"F1r3langUInt16(UInt16): F1r3langTerm"#,
            r#"F1r3langUInt32(UInt32): F1r3langTerm"#,
            r#"F1r3langUInt64(UInt64): F1r3langTerm"#,
            r#"F1r3langBigInt(BigInt): F1r3langTerm"#,
            r#"F1r3langBigRat(BigRat): F1r3langTerm"#,
            r#"F1r3langFixedPoint(FixedPoint): F1r3langTerm"#,
            r#"F1r3langFloat64(Float64): F1r3langTerm"#,
            r#"F1r3langFloat32(Float32): F1r3langTerm"#,
            r#"F1r3langList(vec(F1r3langTerm)): F1r3langTerm"#,
            r#"F1r3langTuple(F1r3langTerm, vec(F1r3langTerm)): F1r3langTerm"#,
            r#"F1r3langSet(set(F1r3langTerm)): F1r3langTerm"#,
            r#"F1r3langMap(map(F1r3langTerm, F1r3langTerm)): F1r3langTerm"#,
            r#"F1r3langPathMap(vec(F1r3langTerm)): F1r3langTerm"#,
        ]
    );
    let (image, _) = built(ONE_SCALAR);
    assert_eq!(image.sorts, ["T", "Int"]);
    assert_eq!(image.signature.len(), 2);
}

/// A pattern may name the reserved constructors and a scalar under its
/// cast, and spell the collection out under them.
#[test]
fn a_pattern_names_the_reserved_constructors() {
    let (image, _) = built(MENTIONS);
    let seen: Vec<String> = [
        ("(Use (F1r3langList (^dynamic-list X Y)))", "(Use (F1r3langList (^dynamic-list (F1r3langInt (^scalar/Int \"01\")) (F1r3langInt (^scalar/Int \"02\")))))"),
        ("(Use (F1r3langList (^dynamic-list X X)))", "(Use (F1r3langList (^dynamic-list (F1r3langInt (^scalar/Int \"01\")) (F1r3langInt (^scalar/Int \"02\")))))"),
        ("(Use (F1r3langTuple X (^dynamic-list Y)))", "(Use (F1r3langTuple (F1r3langBool (^scalar/Bool \"01\")) (^dynamic-list (^process \"ab\"))))"),
        ("(Use (F1r3langTuple X (^dynamic-list)))", "(Use (F1r3langTuple (^process \"ab\") (^dynamic-list)))"),
        ("(Use (F1r3langSet (^dynamic-set X)))", "(Use (F1r3langSet (^dynamic-set (^process \"ab\"))))"),
        ("(Use (F1r3langMap (^dynamic-map (^kv K V))))", "(Use (F1r3langMap (^dynamic-map (^kv (F1r3langString (^scalar/String \"61\")) (F1r3langList (^dynamic-list))))))"),
        ("(Use (F1r3langPathMap (^dynamic-list X)))", "(Use (F1r3langPathMap (^dynamic-list (^process \"ab\"))))"),
        ("(Use (F1r3langInt (^scalar/Int \"07\")))", "(Use (F1r3langInt (^scalar/Int \"07\")))"),
        ("(Use (F1r3langInt (^scalar/Int \"07\")))", "(Use (F1r3langInt (^scalar/Int \"08\")))"),
        ("(Use (F1r3langInt N))", "(Use (F1r3langInt (^scalar/Int \"07\")))"),
        ("(Use (F1r3langInt 7))", "(Use (F1r3langInt (^scalar/Int \"07\")))"),
        ("(Use (F1r3langList (^dynamic-list (F1r3langList (^dynamic-list (F1r3langUri U))))))", "(Use (F1r3langList (^dynamic-list (F1r3langList (^dynamic-list (F1r3langUri (^scalar/Uri \"61\")))))))"),
        ("(Use (^process \"ab\"))", "(Use (^process \"ab\"))"),
        ("(Use X)", "(Use (F1r3langList (^dynamic-list)))"),
        ("(Use (^dynamic-list X))", "(Use (F1r3langList (^dynamic-list)))"),
        ("(Use (F1r3langList (^dynamic-set X)))", "(Use (F1r3langList (^dynamic-list)))"),
        ("(Use (F1r3langList X Y))", "(Use (F1r3langList (^dynamic-list)))"),
        ("(Use (F1r3langInt (F1r3langBool B)))", "(Use (F1r3langList (^dynamic-list)))"),
        ("(Use (F1r3langByteArray B))", "(Use (F1r3langList (^dynamic-list)))"),
        (
            "(Use (F1r3langByteArray B))",
            "(Use (F1r3langByteArray (^scalar/ByteArray \"6162\")))",
        ),
        (
            "(Use (F1r3langByteArray (^scalar/ByteArray \"6162\")))",
            "(Use (F1r3langByteArray (^scalar/ByteArray \"6162\")))",
        ),
        ("(Use (F1r3langZipper Z))", "(Use (F1r3langList (^dynamic-list)))"),
        ("(Use (Z))", "(Use (F1r3langList (^dynamic-list)))"),
    ]
    .iter()
    .map(|(pattern, subject)| format!("{pattern} => {}", show(&image, pattern, subject)))
    .collect();
    assert_eq!(
        seen,
        [
            r#"(Use (F1r3langList (^dynamic-list X Y))) => Holds"#,
            r#"(Use (F1r3langList (^dynamic-list X X))) => DoesNotHold"#,
            r#"(Use (F1r3langTuple X (^dynamic-list Y))) => Holds"#,
            r#"(Use (F1r3langTuple X (^dynamic-list))) => Holds"#,
            r#"(Use (F1r3langSet (^dynamic-set X))) => Holds"#,
            r#"(Use (F1r3langMap (^dynamic-map (^kv K V)))) => Holds"#,
            r#"(Use (F1r3langPathMap (^dynamic-list X))) => Holds"#,
            r#"(Use (F1r3langInt (^scalar/Int "07"))) => Holds"#,
            r#"(Use (F1r3langInt (^scalar/Int "07"))) => DoesNotHold"#,
            r#"(Use (F1r3langInt N)) => Holds"#,
            r#"(Use (F1r3langInt 7)) => DoesNotHold"#,
            r#"(Use (F1r3langList (^dynamic-list (F1r3langList (^dynamic-list (F1r3langUri U)))))) => Holds"#,
            r#"(Use (^process "ab")) => Holds"#,
            r#"(Use X) => Holds"#,
            r#"(Use (^dynamic-list X)) => REFUSED R-SYN-2: `(^dynamic-list ...)` is a list and is used at sort F1r3langTerm"#,
            r#"(Use (F1r3langList (^dynamic-set X))) => REFUSED R-SYN-2: `(^dynamic-set ...)` is a set and is used at sort vec(F1r3langTerm)"#,
            r#"(Use (F1r3langList X Y)) => REFUSED R-SYN-2: `F1r3langList` takes 1 arguments and is given 2"#,
            r#"(Use (F1r3langInt (F1r3langBool B))) => REFUSED R-SYN-2: `(F1r3langBool ...)` has sort F1r3langTerm and is used at sort Int"#,
            r#"(Use (F1r3langByteArray B)) => DoesNotHold"#,
            r#"(Use (F1r3langByteArray B)) => Holds"#,
            r#"(Use (F1r3langByteArray (^scalar/ByteArray "6162"))) => Holds"#,
            r#"(Use (F1r3langZipper Z)) => REFUSED R-SYN-2: `F1r3langZipper` is not a constructor of theory G"#,
            r#"(Use (Z)) => REFUSED R-SYN-2: `(Z ...)` has sort T and is used at sort F1r3langTerm"#,
        ]
    );
    let element = Sort::Named(ELEMENT_SORT.into());
    let listed = C::construct("F1r3langList", vec![C::True]);
    assert!(sort_condition(&image, &[], &listed, &element).is_ok());
}

/// A theory that does not mention them does not have them: the same names
/// are refused, in a theory with no ground sort and in one with a scalar
/// and no element sort.
#[test]
fn the_reserved_names_are_refused_where_the_theory_does_not_mention_them() {
    let mut seen = Vec::new();
    let cases: [(&str, &[&str]); 2] = [
        (
            MENTIONS_NONE,
            &[
                "(Use (F1r3langList (^dynamic-list)))",
                "(Use (F1r3langTuple X (^dynamic-list)))",
                "(Use (F1r3langMap (^dynamic-map)))",
                "(Use (F1r3langInt 7))",
                "(Use (^dynamic-list))",
            ],
        ),
        (
            ONE_SCALAR,
            &["(I (F1r3langInt 7))", "(I (F1r3langList (^dynamic-list)))", "(I 7)"],
        ),
    ];
    for (theory, patterns) in cases {
        let (image, _) = built(theory);
        for pattern in patterns {
            seen.push(format!("{}: {pattern} => {}", image.theory, show(&image, pattern, "(Z)")));
        }
        let at_element = sort_condition(&image, &[], &C::True, &Sort::Named(ELEMENT_SORT.into()))
            .map(|_| ())
            .map_err(|error| error.to_string());
        seen.push(format!("{}: at {ELEMENT_SORT} => {at_element:?}", image.theory));
    }
    assert_eq!(
        seen,
        [
            r#"N: (Use (F1r3langList (^dynamic-list))) => REFUSED R-SYN-2: `F1r3langList` is not a constructor of theory N"#,
            r#"N: (Use (F1r3langTuple X (^dynamic-list))) => REFUSED R-SYN-2: `F1r3langTuple` is not a constructor of theory N"#,
            r#"N: (Use (F1r3langMap (^dynamic-map))) => REFUSED R-SYN-2: `F1r3langMap` is not a constructor of theory N"#,
            r#"N: (Use (F1r3langInt 7)) => REFUSED R-SYN-2: `F1r3langInt` is not a constructor of theory N"#,
            r#"N: (Use (^dynamic-list)) => REFUSED R-SYN-2: `(^dynamic-list ...)` is a list and is used at sort El"#,
            r#"N: at F1r3langTerm => Err("R-SYN-2: `F1r3langTerm` is not a sort of theory N")"#,
            r#"S: (I (F1r3langInt 7)) => REFUSED R-SYN-2: `F1r3langInt` is not a constructor of theory S"#,
            r#"S: (I (F1r3langList (^dynamic-list))) => REFUSED R-SYN-2: `F1r3langList` is not a constructor of theory S"#,
            r#"S: (I 7) => DoesNotHold"#,
            r#"S: at F1r3langTerm => Err("R-SYN-2: `F1r3langTerm` is not a sort of theory S")"#,
        ]
    );
}

fn grouped(mark: &str) -> String {
    format!(
        "Theory P() {{ Types {{ E; }} Exports {{ E; }} Terms {{\n    N . |- \"n\" : E;\n    Add . x:E, y:E |- x \"+\" y : E left prefix(10);\n    Group . e:E |- \"(\" e \")\" : E{mark};\n }} }}"
    )
}

/// A production marked `grouping` leaves no node in a term, so the image
/// has no constructor for it and a pattern cannot name it. The grammar
/// core keeps the production: it is how the group is read.
#[test]
fn a_grouping_production_is_no_constructor_of_the_image() {
    let labels = |image: &LogicImage| -> Vec<String> {
        image
            .signature
            .iter()
            .map(|constructor| constructor.label.clone())
            .collect()
    };
    let at_e = |image: &LogicImage, pattern: &str, subject: &str| {
        let condition = C::pattern(pattern).expect("a pattern");
        match sort_condition(image, &[], &condition, &Sort::Named("E".into())) {
            Err(error) => format!("REFUSED {error}"),
            Ok(sorted) => {
                let checker = Checker {
                    schedule: &Prices,
                    engine: &SyntacticEngine,
                };
                let subject = Term::parse(subject).expect("a term");
                format!("{:?}", checker.check(image, &sorted, &subject, &[], 1000).0)
            },
        }
    };
    let (image, core) = built(&grouped(" grouping"));
    assert_eq!(labels(&image), ["N", "Add"]);
    assert_eq!(
        image
            .observed
            .iter()
            .map(|constructor| constructor.label.as_str())
            .collect::<Vec<_>>(),
        ["N", "Add"]
    );
    assert_eq!(
        core.productions
            .iter()
            .map(|production| production.label.as_str())
            .collect::<Vec<_>>(),
        ["N", "Add", "Group"]
    );
    assert_eq!(
        at_e(&image, "(Group X)", "(N)"),
        "REFUSED R-SYN-2: `Group` is not a constructor of theory P"
    );
    assert_eq!(
        at_e(&image, "(Add (Group X) Y)", "(Add (N) (N))"),
        "REFUSED R-SYN-2: `Group` is not a constructor of theory P"
    );
    assert_eq!(at_e(&image, "(Add X Y)", "(Add (N) (N))"), "Holds");
    let constructed = C::construct("Group", vec![C::True]);
    assert_eq!(
        sort_condition(&image, &[], &constructed, &Sort::Named("E".into()))
            .map(|_| ())
            .map_err(|error| error.to_string()),
        Err("R-SYN-2: `Group` is not a constructor of theory P".to_string())
    );

    let (image, _) = built(&grouped(""));
    assert_eq!(labels(&image), ["N", "Add", "Group"]);
    assert_eq!(at_e(&image, "(Group X)", "(Group (N))"), "Holds");
}
