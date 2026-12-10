//! Executable contract of one named rewrite graph declared in inline Rholang
//! DDL (F1R3Lang M1, rewrite syntax design: batches 1b and 1d for the
//! frontend, batch 1c for the kernel).
//!
//! `fixtures/rewrite_graph_slice.rho` installs a language whose block
//! `Rewrites R(Proc) { First; Second; Fst; Snd }` declares the graph `R` and
//! whose unnamed block declares `UnnamedLift` and `Peel`. The application
//! constructs three terms and calls the reduce service with the action `fst`
//! (bound to the graph member `Fst`) and the action `unnamed-lift` (bound to
//! the unnamed rule `UnnamedLift`), both with one-step execution. It also
//! calls the graph step endpoint `rho:mettail:flt:step` with the graph `R`
//! (batch 2d) on the input and on the control input.
//!
//! Every expected value comes from [`SliceRule::root_steps`], a direct Rust
//! transcription of the six authored rules over the four constructors of the
//! fixture. The oracle calls neither the elaborator nor the kernel. Expected
//! terms are reflected by the public ground reflector under the owner label of
//! the installed language. The test reads that label from a receipt, because
//! the language fingerprint is a hash of the installed artifact, not a result
//! of the rewrite semantics.
#![cfg(feature = "rholang-runtime")]

use mettail_dovetail_runtime::{
    SemanticNormalizationStepReceiptV1, SemanticPremiseReceipt, SemanticTransitionReceipt,
};
use mettail_grammar_core::{TheoryActionId, TheoryRuleProgramId};
use mettail_languages::rholang::Proc;
use mettail_rholang_codegen::{reflect_ground_term_par, GroundTerm, ReflectedCodecBudget};
use mettail_rholang_runtime::semantic_wire::{decode_receipt_v1, decode_step_results_v1};
use mettail_rholang_runtime::{
    lower_rholang_proc, run_normalized_par_with_language_runtime_and_read_par_channels,
    EmptyRegistrySnapshot, LanguageInstallPolicy, LanguageInstallService, RholangLanguageRuntime,
};
use models::rhoapi::expr::ExprInstance;
use models::rhoapi::Par;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::sync::Arc;

const APPLICATION: &str = include_str!("fixtures/rewrite_graph_slice.rho");

const CONSTRUCT_INPUT: &str = "construct app(mark(0),z)";
const CONSTRUCT_OUTPUT: &str = "construct app(0,z)";
const CONSTRUCT_CONTROL: &str = "construct app(mark(mark(0)),z)";
const FST_REPLY: &str = "fst app(mark(0),z)";
const UNNAMED_REPLY: &str = "unnamed-lift app(mark(0),z)";
const CONTROL_REPLY: &str = "unnamed-lift app(mark(mark(0)),z)";
const STEP_REPLY: &str = "step R app(mark(0),z)";
const STEP_CONTROL_REPLY: &str = "step R app(mark(mark(0)),z)";

/// Every OUT label of the fixture, in the order of a `BTreeMap<String, _>`.
const OUT_LABELS: [&str; 8] = [
    CONSTRUCT_OUTPUT,
    CONSTRUCT_INPUT,
    CONSTRUCT_CONTROL,
    FST_REPLY,
    STEP_REPLY,
    STEP_CONTROL_REPLY,
    UNNAMED_REPLY,
    CONTROL_REPLY,
];

/// Reply fields of the semantic wire. They mirror the crate-private
/// `ReplyBody::status` (`src/semantic_wire/completion.rs`, `Proven` is 0 and
/// `Refuted` is 1), `DiagnosticDomain::tag` (`Kernel` is 3) and the refutation
/// codes of `src/semantic_service/wire.rs` (`PremiseRefuted` is 2).
const REPLY_VERSION: i64 = 1;
const STATUS_PROVEN: i64 = 0;
const STATUS_REFUTED: i64 = 1;
const DOMAIN_KERNEL: i64 = 3;
const REFUTED_PREMISE: i64 = 2;

/// Prefix of the owner label of an installed language. It mirrors the
/// crate-private `language_install::grammar_fingerprint_label`.
const OWNER_LABEL_PREFIX: &str = "mettail-grammar-core-v1:";

// ------------------------------------------------------------------ oracle

/// A term of the slice language. The variants are the `Terms` labels of the
/// fixture.
#[derive(Clone, Debug, PartialEq, Eq)]
enum SliceTerm {
    Zero,
    Zed,
    Mark(Box<SliceTerm>),
    App(Box<SliceTerm>, Box<SliceTerm>),
}

fn zero() -> SliceTerm {
    SliceTerm::Zero
}

fn zed() -> SliceTerm {
    SliceTerm::Zed
}

fn mark(inner: SliceTerm) -> SliceTerm {
    SliceTerm::Mark(Box::new(inner))
}

fn app(left: SliceTerm, right: SliceTerm) -> SliceTerm {
    SliceTerm::App(Box::new(left), Box::new(right))
}

impl SliceTerm {
    /// The ground term of the reflector, with the constructor labels of the
    /// fixture.
    fn ground(&self) -> GroundTerm {
        match self {
            SliceTerm::Zero => GroundTerm::nullary("Zero"),
            SliceTerm::Zed => GroundTerm::nullary("Zed"),
            SliceTerm::Mark(inner) => GroundTerm::new("Mark", vec![inner.ground()]),
            SliceTerm::App(left, right) => {
                GroundTerm::new("App", vec![left.ground(), right.ground()])
            },
        }
    }
}

/// The relation that discharges a transition premise.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Relation {
    /// The steps of the members of graph `R`.
    GraphR,
    /// The steps of the rules outside every graph.
    Unnamed,
}

/// The six rewrites of the fixture.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SliceRule {
    First,
    Second,
    Fst,
    Snd,
    UnnamedLift,
    Peel,
}

/// One derivation of one step: the rule at the root, the rule that discharged
/// its transition premise when it has one, and the result.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Derivation {
    rule: SliceRule,
    premise_child: Option<SliceRule>,
    result: SliceTerm,
}

impl SliceRule {
    /// Every rewrite in authored order. The theory has no equations, so the
    /// kernel program id of a rule is its position in this list.
    const AUTHORED: [SliceRule; 6] = [
        SliceRule::First,
        SliceRule::Second,
        SliceRule::Fst,
        SliceRule::Snd,
        SliceRule::UnnamedLift,
        SliceRule::Peel,
    ];

    fn program(self) -> TheoryRuleProgramId {
        let position = Self::AUTHORED
            .iter()
            .position(|rule| *rule == self)
            .expect("every rule is authored exactly once");
        TheoryRuleProgramId(u32::try_from(position).expect("six positions fit in u32"))
    }

    /// The relation whose steps this rule makes.
    fn relation(self) -> Relation {
        match self {
            SliceRule::First | SliceRule::Second | SliceRule::Fst | SliceRule::Snd => {
                Relation::GraphR
            },
            SliceRule::UnnamedLift | SliceRule::Peel => Relation::Unnamed,
        }
    }

    /// Whether the left side of this rule matches `term` at the root.
    fn matches_root(self, term: &SliceTerm) -> bool {
        match (self, term) {
            (SliceRule::First | SliceRule::Second, SliceTerm::Mark(_)) => true,
            (SliceRule::Fst | SliceRule::Snd | SliceRule::UnnamedLift, SliceTerm::App(..)) => true,
            (SliceRule::Peel, SliceTerm::Mark(inner)) => matches!(**inner, SliceTerm::Mark(_)),
            _ => false,
        }
    }

    /// Every derivation of one step of this rule at the root of `term`.
    /// `Fst` and `Snd` discharge their family premise with a step of graph
    /// `R`; `UnnamedLift` discharges its premise with a step of the unnamed
    /// relation.
    fn root_steps(self, term: &SliceTerm) -> Vec<Derivation> {
        match (self, term) {
            (SliceRule::First | SliceRule::Second, SliceTerm::Mark(p)) => {
                vec![Derivation {
                    rule: self,
                    premise_child: None,
                    result: (**p).clone(),
                }]
            },
            (SliceRule::Fst, SliceTerm::App(source, q)) => {
                lift(self, Relation::GraphR, source, |target| app(target, (**q).clone()))
            },
            (SliceRule::Snd, SliceTerm::App(p, source)) => {
                lift(self, Relation::GraphR, source, |target| app((**p).clone(), target))
            },
            (SliceRule::UnnamedLift, SliceTerm::App(source, q)) => {
                lift(self, Relation::Unnamed, source, |target| app(target, (**q).clone()))
            },
            (SliceRule::Peel, SliceTerm::Mark(inner)) => match inner.as_ref() {
                SliceTerm::Mark(p) => {
                    vec![Derivation {
                        rule: self,
                        premise_child: None,
                        result: mark((**p).clone()),
                    }]
                },
                _ => Vec::new(),
            },
            _ => Vec::new(),
        }
    }
}

/// The steps of `relation` from `source`, each rebuilt by `rebuild` into one
/// step of `rule`.
fn lift(
    rule: SliceRule,
    relation: Relation,
    source: &SliceTerm,
    rebuild: impl Fn(SliceTerm) -> SliceTerm,
) -> Vec<Derivation> {
    relation_steps(relation, source)
        .into_iter()
        .map(|child| Derivation {
            rule,
            premise_child: Some(child.rule),
            result: rebuild(child.result),
        })
        .collect()
}

/// Every one-step derivation of `relation` at the root of `term`, in authored
/// rule order.
fn relation_steps(relation: Relation, term: &SliceTerm) -> Vec<Derivation> {
    SliceRule::AUTHORED
        .iter()
        .filter(|rule| rule.relation() == relation)
        .flat_map(|rule| rule.root_steps(term))
        .collect()
}

/// The actions of the fixture in declaration order. The id of an action is its
/// position.
const ACTIONS: [(&str, SliceRule); 2] =
    [("fst", SliceRule::Fst), ("unnamed-lift", SliceRule::UnnamedLift)];

fn action(name: &str) -> (TheoryActionId, SliceRule) {
    let position = ACTIONS
        .iter()
        .position(|(declared, _)| *declared == name)
        .unwrap_or_else(|| panic!("the fixture declares no action `{name}`"));
    (
        TheoryActionId(u32::try_from(position).expect("two positions fit in u32")),
        ACTIONS[position].1,
    )
}

/// The reply the oracle predicts for one call of a one-step action.
#[derive(Debug, PartialEq, Eq)]
enum ExpectedReply {
    Proven(Vec<Derivation>),
    /// The left side matched and no derivation discharged the premise.
    PremiseRefuted,
}

fn expected_reply(rule: SliceRule, input: &SliceTerm) -> ExpectedReply {
    assert!(
        rule.matches_root(input),
        "the slice calls an action only where its left side matches"
    );
    let derivations = rule.root_steps(input);
    match derivations.as_slice() {
        [] => ExpectedReply::PremiseRefuted,
        _ => ExpectedReply::Proven(derivations),
    }
}

/// One result of a proven reply: the receipt's action, rule and premises, and
/// the result term.
type ResultRow = (TheoryActionId, TheoryRuleProgramId, Vec<SemanticPremiseReceipt>, Par);

/// One result of a proven graph step reply: the step receipt's rule and
/// premises, and the result term. A step receipt names no action.
type StepRow = (TheoryRuleProgramId, Vec<SemanticPremiseReceipt>, Par);

/// The step row the kernel must report for `derivation`, with the term
/// reflected under `owner`. Each lifting rule has exactly one transition
/// premise, so its index is 0: the premise that `Fst` and `Snd` derive from
/// their family binding, and the authored premise of `UnnamedLift`.
fn expected_step_row(derivation: &Derivation, owner: &str) -> StepRow {
    let rule = derivation.rule.program();
    let premises = match derivation.premise_child {
        Some(child) => vec![SemanticPremiseReceipt::Transition {
            rule,
            premise: 0,
            child_rule: child.program(),
        }],
        None => Vec::new(),
    };
    (rule, premises, reflect_ground_term_par(&derivation.result.ground(), owner))
}

/// The result row the kernel must report for `derivation` of action `action`:
/// the step row of [`expected_step_row`] under the action.
fn expected_row(action: TheoryActionId, derivation: &Derivation, owner: &str) -> ResultRow {
    let (rule, premises, term) = expected_step_row(derivation, owner);
    (action, rule, premises, term)
}

/// Order rows by their receipt fields, so that two multisets of rows compare
/// as sorted lists.
fn sort_rows(rows: &mut [ResultRow]) {
    rows.sort_by(|left, right| (left.0, left.1, &left.2).cmp(&(right.0, right.1, &right.2)));
}

/// Order step rows by their receipt fields, as [`sort_rows`] does.
fn sort_step_rows(rows: &mut [StepRow]) {
    rows.sort_by(|left, right| (left.0, &left.1).cmp(&(right.0, &right.1)));
}

// ------------------------------------------------------------- transport

fn exact_expr(value: &Par) -> Option<&ExprInstance> {
    if !value.sends.is_empty()
        || !value.receives.is_empty()
        || !value.news.is_empty()
        || !value.matches.is_empty()
        || !value.unforgeables.is_empty()
        || !value.bundles.is_empty()
        || !value.connectives.is_empty()
        || !value.conditionals.is_empty()
    {
        return None;
    }
    let [expr] = value.exprs.as_slice() else {
        return None;
    };
    expr.expr_instance.as_ref()
}

fn exact_list(value: &Par) -> Option<&[Par]> {
    let ExprInstance::EListBody(list) = exact_expr(value)? else {
        return None;
    };
    list.remainder.is_none().then_some(list.ps.as_slice())
}

fn exact_string(value: &Par) -> Option<&str> {
    let ExprInstance::GString(value) = exact_expr(value)? else {
        return None;
    };
    Some(value)
}

fn exact_int(value: &Par) -> Option<i64> {
    let ExprInstance::GInt(value) = exact_expr(value)? else {
        return None;
    };
    Some(*value)
}

fn slice_program() -> Par {
    mettail_runtime::clear_var_cache();
    let parsed = Proc::parse_via_wpda(APPLICATION)
        .expect("the slice application parses through nouveau Rholang");
    lower_rholang_proc(&parsed).expect("the slice application lowers without source reconstruction")
}

/// Run the application once on a fresh installer and return its OUT data by
/// label.
async fn run_slice(program: &Par) -> BTreeMap<String, Par> {
    let service = Arc::new(LanguageInstallService::new(
        Arc::new(EmptyRegistrySnapshot),
        LanguageInstallPolicy::default(),
    ));
    let runtime = Arc::new(RholangLanguageRuntime::new(service));
    let mut outputs =
        run_normalized_par_with_language_runtime_and_read_par_channels(program, runtime, &["OUT"])
            .await
            .expect("the slice application runs on the real Rholang evaluator");
    let data = outputs.remove("OUT").expect("OUT was requested");
    let mut labelled = BTreeMap::new();
    for datum in &data {
        let [label, value] = exact_list(datum).expect("an OUT datum is a list") else {
            panic!("an OUT datum is [label, value]")
        };
        let label = exact_string(label)
            .expect("an OUT label is a string")
            .to_string();
        assert!(
            labelled.insert(label.clone(), value.clone()).is_none(),
            "duplicate OUT label `{label}`"
        );
    }
    labelled
}

fn out<'a>(labelled: &'a BTreeMap<String, Par>, label: &str) -> &'a Par {
    labelled
        .get(label)
        .unwrap_or_else(|| panic!("the application sends `{label}` to OUT"))
}

#[derive(Debug)]
struct DecodedResult {
    term: Par,
    receipt: SemanticTransitionReceipt,
}

#[derive(Debug)]
enum DecodedReply {
    Proven(Vec<DecodedResult>),
    Refuted { domain: i64, code: i64 },
}

fn decode_receipt(receipt: &Par) -> SemanticTransitionReceipt {
    let mut work = 0_u64;
    let mut is_cancelled = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut is_cancelled);
    decode_receipt_v1(receipt, &mut budget).expect("the reply carries a well-formed v1 receipt")
}

fn decode_reply(reply: &Par) -> DecodedReply {
    let [version, status, body, _usage] = exact_list(reply).expect("a reduce reply is a list")
    else {
        panic!("a reduce reply is [version, status, body, usage]")
    };
    assert_eq!(exact_int(version), Some(REPLY_VERSION), "reply wire version");
    match exact_int(status).expect("the reply status is an integer") {
        STATUS_PROVEN => {
            let results = exact_list(body).expect("a proven body is a list of results");
            let mut decoded = Vec::with_capacity(results.len());
            for result in results {
                let [term, receipt] = exact_list(result).expect("a result is a list") else {
                    panic!("a result is [term, receipt]")
                };
                decoded.push(DecodedResult {
                    term: term.clone(),
                    receipt: decode_receipt(receipt),
                });
            }
            DecodedReply::Proven(decoded)
        },
        STATUS_REFUTED => {
            let [domain, code] = exact_list(body).expect("a refuted body is a list") else {
                panic!("a refuted body is [domain, code]")
            };
            DecodedReply::Refuted {
                domain: exact_int(domain).expect("the diagnostic domain is an integer"),
                code: exact_int(code).expect("the diagnostic code is an integer"),
            }
        },
        other => panic!("reply status {other} is neither proven nor refuted"),
    }
}

/// Decode a graph step reply. The step endpoint reuses the version-1 request
/// and reply envelope of the reduce endpoint; only its proven body differs
/// (ABI `mettail-language-semantic/4`): `[term, step-receipt]` pairs in kernel
/// ordinal order, decoded by the public `decode_step_results_v1`.
fn decode_step_reply(reply: &Par) -> Vec<(Par, SemanticNormalizationStepReceiptV1)> {
    let [version, status, body, _usage] = exact_list(reply).expect("a step reply is a list") else {
        panic!("a step reply is [version, status, body, usage]")
    };
    assert_eq!(exact_int(version), Some(REPLY_VERSION), "reply wire version");
    assert_eq!(exact_int(status), Some(STATUS_PROVEN), "a graph step roster is proven");
    let mut work = 0_u64;
    let mut is_cancelled = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut is_cancelled);
    decode_step_results_v1(body, &mut budget)
        .expect("a proven step body is a list of [term, step-receipt] pairs")
        .into_iter()
        .map(|result| (result.term.clone(), result.receipt))
        .collect()
}

/// The language fingerprint named by the receipt of the positive control.
/// The control steps through unnamed rules only, so it does not depend on the
/// graph relation of batch 1c.
fn installed_language_fingerprint(labelled: &BTreeMap<String, Par>) -> [u8; 32] {
    let DecodedReply::Proven(results) = decode_reply(out(labelled, CONTROL_REPLY)) else {
        panic!("the positive control `{CONTROL_REPLY}` is proven")
    };
    let [first, ..] = results.as_slice() else {
        panic!("the positive control `{CONTROL_REPLY}` has a result")
    };
    first.receipt.language_fingerprint
}

fn owner_label(language_fingerprint: [u8; 32]) -> String {
    let mut label =
        String::with_capacity(OWNER_LABEL_PREFIX.len() + 2 * language_fingerprint.len());
    label.push_str(OWNER_LABEL_PREFIX);
    for byte in language_fingerprint {
        write!(label, "{byte:02x}").expect("writing to a String cannot fail");
    }
    label
}

/// Compare one reply with the oracle: the exact reflected result terms and
/// the exact action, rule and premise receipts, as multisets.
fn assert_reply(
    label: &str,
    reply: &Par,
    action_name: &str,
    input: &SliceTerm,
    language_fingerprint: [u8; 32],
) {
    let (action_id, rule) = action(action_name);
    let owner = owner_label(language_fingerprint);
    match (decode_reply(reply), expected_reply(rule, input)) {
        (DecodedReply::Proven(results), ExpectedReply::Proven(derivations)) => {
            let mut actual: Vec<ResultRow> = Vec::with_capacity(results.len());
            for result in results {
                assert_eq!(
                    result.receipt.language_fingerprint, language_fingerprint,
                    "{label}: every receipt names the installed language"
                );
                actual.push((
                    result.receipt.action,
                    result.receipt.rule,
                    result.receipt.premises,
                    result.term,
                ));
            }
            let mut predicted: Vec<ResultRow> = derivations
                .iter()
                .map(|derivation| expected_row(action_id, derivation, &owner))
                .collect();
            sort_rows(&mut actual);
            sort_rows(&mut predicted);
            assert_eq!(actual, predicted, "{label}");
        },
        (DecodedReply::Refuted { domain, code }, ExpectedReply::PremiseRefuted) => {
            assert_eq!((domain, code), (DOMAIN_KERNEL, REFUTED_PREMISE), "{label}");
        },
        (actual, expected) => {
            panic!("{label}: the reply {actual:?} is not the oracle's {expected:?}")
        },
    }
}

// ------------------------------------------------------------------- tests

#[tokio::test]
async fn slice_constructs_the_oracle_terms_and_replays_exactly() {
    let program = slice_program();
    let labelled = run_slice(&program).await;
    let replay = run_slice(&program).await;
    assert_eq!(labelled, replay, "fresh executions produce the same transcript");
    assert_eq!(labelled.keys().map(String::as_str).collect::<Vec<_>>(), OUT_LABELS);

    let owner = owner_label(installed_language_fingerprint(&labelled));
    for (label, term) in [
        (CONSTRUCT_INPUT, app(mark(zero()), zed())),
        (CONSTRUCT_OUTPUT, app(zero(), zed())),
        (CONSTRUCT_CONTROL, app(mark(mark(zero())), zed())),
    ] {
        assert_eq!(
            *out(&labelled, label),
            reflect_ground_term_par(&term.ground(), &owner),
            "{label}"
        );
    }
}

#[tokio::test]
async fn family_action_fst_lifts_each_step_of_graph_r_once() {
    let input = app(mark(zero()), zed());
    assert_eq!(
        expected_reply(SliceRule::Fst, &input),
        ExpectedReply::Proven(vec![
            Derivation {
                rule: SliceRule::Fst,
                premise_child: Some(SliceRule::First),
                result: app(zero(), zed()),
            },
            Derivation {
                rule: SliceRule::Fst,
                premise_child: Some(SliceRule::Second),
                result: app(zero(), zed()),
            },
        ]),
        "the oracle restates the design: app(0,z) twice, through First and through Second"
    );

    let labelled = run_slice(&slice_program()).await;
    let language_fingerprint = installed_language_fingerprint(&labelled);
    assert_reply(FST_REPLY, out(&labelled, FST_REPLY), "fst", &input, language_fingerprint);
    // Both results are the constructed term `app(0,z)` of the same run.
    let DecodedReply::Proven(results) = decode_reply(out(&labelled, FST_REPLY)) else {
        panic!("{FST_REPLY} is proven")
    };
    for result in &results {
        assert_eq!(result.term, *out(&labelled, CONSTRUCT_OUTPUT), "{FST_REPLY}");
    }
}

#[tokio::test]
async fn unnamed_action_steps_only_through_rules_outside_the_graph() {
    let refuted_input = app(mark(zero()), zed());
    let control_input = app(mark(mark(zero())), zed());
    assert_eq!(
        expected_reply(SliceRule::UnnamedLift, &refuted_input),
        ExpectedReply::PremiseRefuted,
        "the oracle restates the design: First and Second are not unnamed steps of mark(0)"
    );
    assert_eq!(
        expected_reply(SliceRule::UnnamedLift, &control_input),
        ExpectedReply::Proven(vec![Derivation {
            rule: SliceRule::UnnamedLift,
            premise_child: Some(SliceRule::Peel),
            result: app(mark(zero()), zed()),
        }]),
        "the oracle restates the control: Peel is the one unnamed step of mark(mark(0))"
    );

    let labelled = run_slice(&slice_program()).await;
    let language_fingerprint = installed_language_fingerprint(&labelled);
    assert_reply(
        UNNAMED_REPLY,
        out(&labelled, UNNAMED_REPLY),
        "unnamed-lift",
        &refuted_input,
        language_fingerprint,
    );
    assert_reply(
        CONTROL_REPLY,
        out(&labelled, CONTROL_REPLY),
        "unnamed-lift",
        &control_input,
        language_fingerprint,
    );
}

/// Leaf 12368 through the public wire: one step of the graph `R` is every
/// one-step derivation of a member of `R` at the root, and nothing else. On
/// the control input the unnamed rules `UnnamedLift` and `Peel` step, but they
/// are not members of `R`, so the step roster holds only `Fst` over `First`
/// and over `Second`. Equal result terms with distinct premises stay distinct.
#[tokio::test]
async fn graph_step_endpoint_returns_every_step_of_graph_r_and_no_unnamed_step() {
    let input = app(mark(zero()), zed());
    let control_input = app(mark(mark(zero())), zed());
    let lifted = |child: SliceRule, result: SliceTerm| Derivation {
        rule: SliceRule::Fst,
        premise_child: Some(child),
        result,
    };
    assert_eq!(
        relation_steps(Relation::GraphR, &input),
        vec![
            lifted(SliceRule::First, app(zero(), zed())),
            lifted(SliceRule::Second, app(zero(), zed())),
        ],
        "the oracle restates the design: Fst lifts First and Second; Snd has no step of z"
    );
    assert_eq!(
        relation_steps(Relation::GraphR, &control_input),
        vec![
            lifted(SliceRule::First, app(mark(zero()), zed())),
            lifted(SliceRule::Second, app(mark(zero()), zed())),
        ],
        "the oracle restates the control: Peel is no step of R, so Fst never lifts it"
    );

    let labelled = run_slice(&slice_program()).await;
    let owner = owner_label(installed_language_fingerprint(&labelled));
    for (label, source) in [(STEP_REPLY, &input), (STEP_CONTROL_REPLY, &control_input)] {
        let mut actual: Vec<StepRow> = decode_step_reply(out(&labelled, label))
            .into_iter()
            .map(|(term, receipt)| (receipt.rule, receipt.premises, term))
            .collect();
        let mut predicted: Vec<StepRow> = relation_steps(Relation::GraphR, source)
            .iter()
            .map(|derivation| expected_step_row(derivation, &owner))
            .collect();
        sort_step_rows(&mut actual);
        sort_step_rows(&mut predicted);
        assert_eq!(actual, predicted, "{label}");
    }

    // The same derivations through the action `fst`: each step receipt carries
    // the rule, the premises and the exact input and output keys of the action
    // receipt of the same derivation.
    let DecodedReply::Proven(action_results) = decode_reply(out(&labelled, FST_REPLY)) else {
        panic!("{FST_REPLY} is proven")
    };
    let mut from_action: Vec<_> = action_results
        .into_iter()
        .map(|result| {
            let receipt = result.receipt;
            (receipt.rule, receipt.premises, receipt.input, receipt.output)
        })
        .collect();
    let mut from_step: Vec<_> = decode_step_reply(out(&labelled, STEP_REPLY))
        .into_iter()
        .map(|(_, receipt)| (receipt.rule, receipt.premises, receipt.before, receipt.after))
        .collect();
    from_action.sort();
    from_step.sort();
    assert_eq!(from_step, from_action, "{STEP_REPLY} and {FST_REPLY} prove the same steps");
}
