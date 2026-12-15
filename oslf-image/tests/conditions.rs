//! Exit tests of tranches O-2 and O-3: sorting, resolution of contexts, tiers
//! and compilation, on the regex excerpt and the two-position theory.
//!
//! Every expected pattern, schema list and diagnostic below was written by
//! hand from the two hand-written images under `tests/expected`, before the
//! code was run.

use mettail_elab::canonical::RhoValue;
use mettail_oslf_image::{
    classify, compile, generate, resolve_context, sort_condition, Collection, Condition as C,
    LogicDeclaration, LogicImage, Lowered, Observes, ResolveError, Sort, SortError, Term, Tier,
    TypedVariable, DESCRIPTOR_SCHEMA,
};
use std::collections::BTreeMap;

const REGEX_NULLABLE: &str = include_str!("fixtures/regex_nullable.theory");
const TWO_POSITION: &str = include_str!("fixtures/two_position.theory");

fn image(theory: &str, observes: Observes) -> LogicImage {
    let value = mettail_elab::elaborate_theory_language(theory)
        .expect("elaborates")
        .canonical_value;
    generate(&value, &LogicDeclaration { collection: Collection::Set, observes }).expect("image")
}

fn handshake() -> LogicImage {
    image(TWO_POSITION, Observes::All)
}

fn regex() -> LogicImage {
    image(REGEX_NULLABLE, Observes::All)
}

fn named(sort: &str) -> Sort {
    Sort::Named(sort.into())
}

fn capture(name: &str, sort: &str) -> TypedVariable {
    TypedVariable { name: name.into(), sort: named(sort) }
}

/// The receive's variables in the Handshake tests: a name and a process.
fn nq() -> Vec<TypedVariable> {
    vec![capture("n", "Name"), capture("q", "Proc")]
}

fn pat(text: &str) -> C {
    C::pattern(text).unwrap()
}

fn dia(context: &str, body: C) -> C {
    C::diamond(context, body).unwrap()
}

fn con(label: &str, arguments: Vec<C>) -> C {
    C::construct(label, arguments)
}

fn refusal(image: &LogicImage, captures: &[TypedVariable], condition: &C, sort: &str) -> SortError {
    sort_condition(image, captures, condition, &named(sort)).expect_err("the condition is refused")
}

// ---------------------------------------------------------------------------
// Sorting
// ---------------------------------------------------------------------------

#[test]
fn well_sorted_conditions_are_accepted() {
    let image = handshake();
    let at_proc = [
        C::True,
        con("Par", vec![C::True, pat("(Stop)")]),
        con("Par", vec![con("Out", vec![pat("n"), C::True]), pat("q")]),
        pat("(Par X X)"),
        con("Par", vec![C::True, C::True]).not(),
        pat("(Stop)")
            .or(pat("(Out n X)"))
            .and(C::True)
            .implies(pat("q")),
        dia("(Par [] (In n q))", C::True),
        dia("(Par [] (In (Chan) (Stop)))", con("Par", vec![C::True, C::True])),
        C::tau(C::True),
        con("Par", vec![C::tau(pat("(Stop)")), C::True]),
    ];
    for condition in &at_proc {
        let sorted = sort_condition(&image, &nq(), condition, &named("Proc"));
        assert!(sorted.is_ok(), "{condition}: {:?}", sorted.err());
    }
    // A modality has the sort of its hole: this one is a condition on names.
    assert!(sort_condition(
        &image,
        &nq(),
        &dia("(Par (Out [] q) (In n q))", C::True),
        &named("Name")
    )
    .is_ok());
    assert!(sort_condition(&image, &nq(), &con("Chan", vec![]), &named("Name")).is_ok());
}

#[test]
fn ill_sorted_conditions_are_refused_with_the_rule_they_break() {
    let image = handshake();
    let graded = C::Graded(
        mettail_oslf_image::Label::Context(Term::parse("(Par [] (In n q))").unwrap()),
        "2".into(),
        Box::new(C::True),
    );
    // (condition, sort it is used at, rule, a phrase of the message)
    let cases: Vec<(C, &str, &str, &str)> = vec![
        (con("Par", vec![C::True]), "Proc", "R-SYN-2", "`Par` takes 2 arguments and is given 1"),
        (con("Chan", vec![]), "Proc", "R-SYN-2", "`Chan(...)` has sort Name and is used at sort Proc"),
        (con("Foo", vec![]), "Proc", "R-SYN-2", "`Foo` is not a constructor of theory Handshake"),
        (pat("(Out (Stop) (Stop))"), "Proc", "R-SYN-2", "`(Stop ...)` has sort Proc and is used at sort Name"),
        (pat("(Par n (Stop))"), "Proc", "R-SYN-2", "variable `n` has sort Name and is used at sort Proc"),
        (pat("(Out X X)"), "Proc", "R-SYN-2", "variable `X` is used at sort Name and at sort Proc"),
        (C::True, "Nope", "R-SYN-2", "`Nope` is not a sort of theory Handshake"),
        (
            dia("(Par [] (In n q))", C::True),
            "Name",
            "R-SYN-2",
            "<|(Par [] (In n q))|> has the sort of its hole, Proc, and is used at sort Name",
        ),
        (
            dia("(Par [] (In n q))", con("Chan", vec![])),
            "Proc",
            "R-SYN-2",
            "`Chan(...)` has sort Name and is used at sort Proc",
        ),
        (
            dia("(Par [] (In m q))", C::True),
            "Proc",
            "R-SYN-5",
            "`m` in a context is neither a closed term nor a variable bound by the receive",
        ),
        (
            dia("(Par [] (In q q))", C::True),
            "Proc",
            "R-SYN-5",
            "variable `q` has sort Proc and is used at sort Name",
        ),
        (
            dia("(Par (Stop) [])", C::True),
            "Proc",
            "R-SYN-5",
            "the context (Par (Stop) []) is an instance of no label schema; nearest: Comm @1 (Par (Out N P) [])",
        ),
        (dia("(Par [] [])", C::True), "Proc", "R-SYN-7", "exactly once; this one has 2"),
        (dia("(Par (Stop) (Stop))", C::True), "Proc", "R-SYN-7", "exactly once; this one has 0"),
        (dia("(Par [] (In _ q))", C::True), "Proc", "R-SYN-7", "the wildcard `_` may not occur in a context"),
        (pat("(Par [] (Stop))"), "Proc", "R-SYN-7", "the hole `[]` occurs in the term pattern"),
        (graded, "Proc", "R-SYN-6", "collection = Set has no thresholds"),
    ];
    for (condition, sort, rule, phrase) in &cases {
        let error = refusal(&image, &nq(), condition, sort);
        assert_eq!(error.rule, *rule, "{condition}: {error}");
        assert!(error.message.contains(phrase), "{condition}: {error}");
        assert!(error.to_string().starts_with(rule));
    }
}

#[test]
fn a_constructor_outside_the_observation_signature_is_refused_by_name() {
    let only_par = image(TWO_POSITION, Observes::Listed(vec!["Par".into()]));
    let condition = con("Par", vec![con("Out", vec![pat("n"), C::True]), C::True]);
    let error = refusal(&only_par, &nq(), &condition, "Proc");
    assert_eq!(error.rule, "R-SYN-6");
    assert_eq!(
        error.message,
        "constructor `Out` is outside the observation signature; its arguments may not be described by conditions"
    );
    // The same structure as a term pattern is permitted (R-SYN-3).
    let as_pattern = con("Par", vec![pat("(Out n X)"), C::True]);
    assert!(sort_condition(&only_par, &nq(), &as_pattern, &named("Proc")).is_ok());
    // With nothing observed, every constructor condition is refused.
    let none = image(TWO_POSITION, Observes::None);
    let error = refusal(&none, &nq(), &con("Par", vec![C::True, C::True]), "Proc");
    assert_eq!(error.rule, "R-SYN-6");
    assert!(error.message.contains("`Par`"));
}

// ---------------------------------------------------------------------------
// Resolution of contexts (O-3)
// ---------------------------------------------------------------------------

/// Schema indices and bindings, as text: `index params [X:=t ...] shared [...]`.
fn resolved(image: &LogicImage, context: &str) -> Vec<String> {
    let instances = resolve_context(image, &Term::parse(context).unwrap()).expect("resolves");
    instances
        .iter()
        .map(|instance| {
            let show = |pairs: &[(TypedVariable, Term)]| {
                pairs
                    .iter()
                    .map(|(v, t)| format!("{}:={t}", v.name))
                    .collect::<Vec<_>>()
                    .join(" ")
            };
            format!(
                "{} params [{}] shared [{}]",
                instance.schema,
                show(&instance.parameters),
                show(&instance.shared)
            )
        })
        .collect()
}

#[test]
fn contexts_resolve_to_the_expected_schemata() {
    let hs = handshake();
    // Indices are rows of tests/expected/two_position.image, from 0.
    assert_eq!(resolved(&hs, "(Par [] (In n q))"), ["0 params [Q:=q] shared [N:=n]"]);
    assert_eq!(
        resolved(&hs, "(Par (Out [] q) (In n q))"),
        ["1 params [P:=q Q:=q] shared [N:=n]"]
    );
    assert_eq!(resolved(&hs, "(Par (Out n []) (In n q))"), ["2 params [N:=n Q:=q] shared []"]);
    assert_eq!(resolved(&hs, "(Par (Out n q) [])"), ["3 params [P:=q] shared [N:=n]"]);
    assert_eq!(
        resolved(&hs, "(Par [] (In (Chan) (Par (Stop) (Stop))))"),
        ["0 params [Q:=(Par (Stop) (Stop))] shared [N:=(Chan)]"]
    );
    // The two occurrences of N must be given the same term.
    assert!(matches!(
        resolve_context(&hs, &Term::parse("(Par (Out n []) (In m q))").unwrap()),
        Err(ResolveError::NoSchema { .. })
    ));

    let rx = regex();
    // Rows of tests/expected/regex_nullable.image. One written context, seven
    // schemata: every rule that evaluates a pattern.
    assert_eq!(
        resolved(&rx, "(NEval [] k)"),
        [
            "2 params [K:=k] shared []",
            "4 params [K:=k] shared []",
            "6 params [K:=k] shared []",
            "9 params [K:=k] shared []",
            "11 params [K:=k] shared []",
            "14 params [K:=k] shared []",
            "18 params [K:=k] shared []",
        ]
    );
    assert_eq!(
        resolved(&rx, "(NReturn b [])"),
        [
            "23 params [B:=b] shared []",
            "25 params [B:=b] shared []",
            "29 params [B:=b] shared []",
            "33 params [B:=b] shared []",
            "37 params [B:=b] shared []",
            "41 params [B:=b] shared []",
            "45 params [B:=b] shared []",
        ]
    );
    assert_eq!(resolved(&rx, "(NullableCore [])"), ["0 params [] shared []"]);
    assert_eq!(
        resolved(&rx, "(NReturn b (NAltRight [] k))"),
        ["30 params [B:=b K:=k] shared []", "34 params [B:=b K:=k] shared []"]
    );
}

#[test]
fn a_context_with_no_schema_names_the_nearest_schemata() {
    let hs = handshake();
    let error = resolve_context(&hs, &Term::parse("(Par (Stop) [])").unwrap()).unwrap_err();
    assert_eq!(
        error.to_string(),
        "the context (Par (Stop) []) is an instance of no label schema; nearest: Comm @1 (Par (Out N P) [])"
    );
    let ResolveError::NoSchema { nearest, .. } = error else {
        panic!("no schema")
    };
    assert_eq!(nearest, [3]);

    // In the regex excerpt nothing evaluates under DoneBool. Every schema
    // differs in one place at least; the first three at that distance are
    // named.
    let rx = regex();
    let error = resolve_context(&rx, &Term::parse("(DoneBool [])").unwrap()).unwrap_err();
    let ResolveError::NoSchema { nearest, rendered, .. } = &error else {
        panic!("no schema")
    };
    assert_eq!(nearest, &[0, 1, 2]);
    assert_eq!(rendered[0], "NullableCoreDone @0 (NullableCore [])");
}

// ---------------------------------------------------------------------------
// Tiers and compilation
// ---------------------------------------------------------------------------

fn lowered(image: &LogicImage, captures: &[TypedVariable], condition: &C, sort: &str) -> Lowered {
    let sorted = sort_condition(image, captures, condition, &named(sort))
        .unwrap_or_else(|error| panic!("{condition}: {error}"));
    compile(image, &sorted)
}

/// `(tier, pattern, captures mentioned)` of a condition that compiles.
fn compiled(
    image: &LogicImage,
    captures: &[TypedVariable],
    condition: &C,
    sort: &str,
) -> (Tier, String, String) {
    match lowered(image, captures, condition, sort) {
        Lowered::Pattern(compiled) => (
            compiled.tier,
            compiled.pattern.to_string(),
            compiled
                .captures
                .iter()
                .map(|c| c.name.clone())
                .collect::<Vec<_>>()
                .join(" "),
        ),
        Lowered::Descriptor(_) => panic!("{condition} is tier M"),
    }
}

#[test]
fn tier_s_conditions_compile_to_the_hand_written_patterns() {
    let hs = handshake();
    let cases: Vec<(C, &str, &str)> = vec![
        (C::True, "_", ""),
        (con("Par", vec![C::True, pat("(Stop)")]), "(Par _ (Stop))", ""),
        (
            con("Par", vec![con("Out", vec![pat("n"), C::True]), pat("q")]),
            "(Par (Out n _) q)",
            "n q",
        ),
        (pat("(Par X X)"), "(Par _1 _1)", ""),
        (pat("(Par X Y)"), "(Par _ _)", ""),
        (con("Par", vec![C::True, C::True]).not(), "~(Par _ _)", ""),
        (
            con("Par", vec![pat("(Stop)").or(pat("(Out n X)")), C::True]),
            "((Par _ _) /\\ ((Par (Stop) _) \\/ (Par (Out n _) _)))",
            "n",
        ),
        (
            con("Par", vec![pat("(Stop)").not(), pat("(Stop)")]),
            "((Par _ (Stop)) /\\ ~(Par (Stop) _))",
            "",
        ),
        (pat("(Stop)").implies(C::True), "(~(Stop) \\/ _)", ""),
        (pat("(Stop)").and(pat("q")).and(C::True), "((Stop) /\\ q /\\ _)", "q"),
        (
            con("Par", vec![pat("(Par X X)"), pat("(Par Y Y)")]),
            "(Par (Par _1 _1) (Par _2 _2))",
            "",
        ),
    ];
    for (condition, pattern, captures) in &cases {
        let (tier, actual, mentioned) = compiled(&hs, &nq(), condition, "Proc");
        assert_eq!(tier, Tier::S, "{condition}");
        assert_eq!(actual, *pattern, "{condition}");
        assert_eq!(mentioned, *captures, "{condition}");
    }
    // A condition of pure structure is one term, the form the node reflects.
    let Lowered::Pattern(one) = lowered(
        &hs,
        &nq(),
        &con("Par", vec![con("Out", vec![pat("n"), C::True]), pat("q")]),
        "Proc",
    ) else {
        panic!("compiles")
    };
    assert_eq!(one.pattern.as_term(), Some(&Term::parse("(Par (Out n _) q)").unwrap()));
    // And its value is in the shape mettail-elab writes rule terms.
    assert_eq!(
        one.pattern.to_value(),
        RhoValue::List(vec![
            RhoValue::String("Par".into()),
            RhoValue::List(vec![
                RhoValue::String("Out".into()),
                RhoValue::String("n".into()),
                RhoValue::String("_".into()),
            ]),
            RhoValue::String("q".into()),
        ])
    );
}

#[test]
fn tier_e_conditions_compile_to_the_hand_written_patterns() {
    let hs = handshake();
    let cases: Vec<(C, &str, &str, &str)> = vec![
        // A send on n can meet the receive (In n q): the term must be a send on n.
        (dia("(Par [] (In n q))", C::True), "Proc", "(Out n _)", "n"),
        (dia("(Par (Out n q) [])", C::True), "Proc", "(In n _)", "n"),
        (dia("(Par [] (In (Chan) (Stop)))", C::True), "Proc", "(Out (Chan) _)", ""),
        // A hole at the name itself: the term must be that name.
        (dia("(Par (Out [] q) (In n q))", C::True), "Name", "n", "n"),
        // A hole at the continuation: any term will do.
        (dia("(Par (Out n []) (In n q))", C::True), "Proc", "_", ""),
        // Structure around an enabledness condition is still one term.
        (
            con("Par", vec![dia("(Par [] (In n q))", C::True), C::True]),
            "Proc",
            "(Par (Out n _) _)",
            "n",
        ),
        (dia("(Par [] (In n q))", C::True).not(), "Proc", "~(Out n _)", "n"),
    ];
    for (condition, sort, pattern, captures) in &cases {
        let (tier, actual, mentioned) = compiled(&hs, &nq(), condition, sort);
        assert_eq!(tier, Tier::E, "{condition}");
        assert_eq!(actual, *pattern, "{condition}");
        assert_eq!(mentioned, *captures, "{condition}");
    }

    let rx = regex();
    let k = vec![capture("k", "NFrames"), capture("b", "Bool")];
    let cases: Vec<(C, &str, &str)> = vec![
        (
            dia("(NEval [] k)", C::True),
            "Pattern",
            "((PFail) \\/ (PEpsilon) \\/ (PLiteral _) \\/ (PAny) \\/ (PStar _) \\/ (PAlt _ _) \\/ (PConcat _ _))",
        ),
        (
            dia("(NReturn b [])", C::True),
            "NFrames",
            "((NNil) \\/ (NAltLeft _ _) \\/ (NAltRight (BFalse) _) \\/ (NAltRight (BTrue) _) \\/ (NConcatLeft _ _) \\/ (NConcatRight (BFalse) _) \\/ (NConcatRight (BTrue) _))",
        ),
        (
            con("NullableCore", vec![dia("(NullableCore [])", C::True)]),
            "Computation",
            "(NullableCore (NDone _))",
        ),
        (dia("(NReturn b (NAltRight [] k))", C::True), "Bool", "((BFalse) \\/ (BTrue))"),
    ];
    for (condition, sort, pattern) in &cases {
        let (tier, actual, mentioned) = compiled(&rx, &k, condition, sort);
        assert_eq!(tier, Tier::E, "{condition}");
        assert_eq!(actual, *pattern, "{condition}");
        // The parameters k and b do not occur in any schema's pattern.
        assert_eq!(mentioned, "", "{condition}");
    }
}

/// A capture with the name of a schema's own variable is not taken for it.
#[test]
fn a_capture_named_like_a_schema_variable_is_kept_apart() {
    let hs = handshake();
    let captures = vec![capture("P", "Name"), capture("q", "Proc")];
    // Comm @0 has pattern (Out N P), with N shared and P its own. Here the
    // receive's P is the name given to N.
    let (tier, pattern, mentioned) =
        compiled(&hs, &captures, &dia("(Par [] (In P q))", C::True), "Proc");
    assert_eq!(tier, Tier::E);
    assert_eq!(pattern, "(Out P _)");
    assert_eq!(mentioned, "P");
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

/// One rule of the shipped regex theory with an intrinsic premise, as a
/// value: `FullReadEnd(p, t, i): if intrinsic utf8_at_end(t, i) => (b:Flag)
/// then (FullScan p t i) ~> (FullAtEnd b p t i)`.
fn intrinsic_theory() -> LogicImage {
    let typed = |n: &str, t: &str| l(vec![s("typed"), s(n), s(t)]);
    let term = |label: &str, context: Vec<(&str, &str)>| {
        m(vec![
            ("label", s(label)),
            ("category", s("Computation")),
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
                term("FullScan", vec![("p", "Pattern"), ("t", "Text"), ("i", "Nat")]),
                term(
                    "FullAtEnd",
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
fn tier_m_conditions_are_classified_and_not_compiled() {
    let hs = handshake();
    let cases = [
        // A modality whose body is not `true`.
        (dia("(Par [] (In n q))", con("Par", vec![C::True, C::True])), "Proc"),
        // tau.
        (C::tau(C::True), "Proc"),
        // Tier M anywhere makes the whole condition tier M.
        (con("Par", vec![C::tau(C::True), C::True]), "Proc"),
        (dia("(Par [] (In n q))", C::True).and(C::tau(pat("(Stop)"))), "Proc"),
        // A modality under a modality.
        (dia("(Par [] (In n q))", dia("(Par [] (In n q))", C::True)), "Proc"),
    ];
    for (condition, sort) in &cases {
        let sorted = sort_condition(&hs, &nq(), condition, &named(sort)).unwrap();
        assert_eq!(classify(&hs, &sorted), Tier::M, "{condition}");
        let Lowered::Descriptor(descriptor) = compile(&hs, &sorted) else {
            panic!("{condition} was compiled")
        };
        assert_eq!(descriptor.image_digest, hs.digest());
        assert_eq!(descriptor.theory_commitment, hs.theory_commitment);
        assert_eq!(descriptor.condition, sorted);
        let value = descriptor.to_value();
        let RhoValue::Map(fields) = &value else {
            panic!("a map")
        };
        assert_eq!(fields.get("schema"), Some(&RhoValue::String(DESCRIPTOR_SCHEMA.into())));
        // The descriptor's bytes are a function of the condition.
        assert_eq!(
            descriptor.canonical_bytes(),
            match compile(&hs, &sort_condition(&hs, &nq(), condition, &named(sort)).unwrap()) {
                Lowered::Descriptor(again) => again.canonical_bytes(),
                Lowered::Pattern(_) => unreachable!(),
            }
        );
    }

    // Enabledness under a rule with an intrinsic premise is not a pattern: a
    // match does not establish that the premise holds.
    let full = intrinsic_theory();
    let captures = vec![capture("t", "Text"), capture("i", "Nat")];
    let condition = dia("(FullScan [] t i)", C::True);
    let sorted = sort_condition(&full, &captures, &condition, &named("Pattern")).unwrap();
    assert_eq!(classify(&full, &sorted), Tier::M);
    assert!(matches!(compile(&full, &sorted), Lowered::Descriptor(_)));
}
