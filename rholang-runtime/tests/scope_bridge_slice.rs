//! Executable contract of the scope bridge on the installed route (F1R3Lang
//! M1, batch MS3: leaves 12357, 12359 and 12365).
//!
//! `fixtures/scope_bridge_slice.rho` installs a language with the name binder
//! `New` and the process binder `Lam` through inline Rholang DDL, then calls
//! the reduce service with one-step actions and the graph step endpoint with
//! the graph `R`. Every input is a closed template: the installed term stores
//! each binder as a locally nameless `Scope` and each bound name as `Bound`.
//!
//! Every expected value comes from [`BridgeRule::root_steps`], an independent
//! transcription of the ten authored rules over a locally nameless model with
//! its own `open` and `close`. The oracle calls neither the elaborator nor the
//! kernel, and it picks its fresh names without the kernel's identity floor.
//! Each expected result is the term that the application constructs from the
//! oracle's rendering of it (`BridgeTerm::render`), so a kernel result must
//! read back exactly as the published template of the same term.
//!
//! The replies show the four MS3 cases: `Scope` and `Body` under one and two
//! binders, forward scope extrusion (also under an outer binder, where a
//! wrong atom would capture), the capture refusal of `Narrow` and the escape
//! refusal of `Leak`, each beside a control that succeeds.
#![cfg(feature = "rholang-runtime")]

use mettail_dovetail_runtime::{
    SemanticNormalizationStepReceiptV1, SemanticPremiseReceipt, SemanticTransitionReceipt,
};
use mettail_grammar_core::{TheoryActionId, TheoryRuleProgramId};
use mettail_languages::rholang::Proc;
use mettail_rholang_codegen::ReflectedCodecBudget;
use mettail_rholang_runtime::semantic_wire::{decode_receipt_v1, decode_step_results_v1};
use mettail_rholang_runtime::{
    lower_rholang_proc, run_normalized_par_with_language_runtime_and_read_par_channels,
    EmptyRegistrySnapshot, LanguageInstallPolicy, LanguageInstallService, RholangLanguageRuntime,
};
use models::rhoapi::expr::ExprInstance;
use models::rhoapi::Par;
use std::collections::BTreeMap;
use std::sync::Arc;

const APPLICATION: &str = include_str!("fixtures/scope_bridge_slice.rho");

const SCOPE_ONE: &str = "scope new x.mark(use(x))";
const SCOPE_TWO: &str = "scope new x.new y.mark(par(use(x),use(y)))";
const SCOPE_AMBIENT: &str = "scope new a.par(use(a),new x.use(x))";
const SCOPE_UNRELATED: &str = "scope new x.use(x)";
const SCOPE_TWIN: &str = "scope-twin new x.mark(use(x))";
const BODY: &str = "body lam x.mark(x)";
const EXTRUDE: &str = "extrude par(0,new x.use(x))";
const SWAP: &str = "swap new x.new y.par(use(x),use(y))";
const NARROW_REFUSED: &str = "narrow new x.par(use(x),use(x))";
const NARROW_CONTROL: &str = "narrow new x.par(0,use(x))";
const LEAK_REFUSED: &str = "leak new x.mark(use(x))";
const LEAK_CONTROL: &str = "leak new x.mark(0)";
const SPAWN: &str = "spawn mark(mark(0))";
const STEP: &str = "step R new x.mark(use(x))";

/// The constructed expected results, one per distinct oracle result.
const CONSTRUCTED: [&str; 7] = [
    "construct 0",
    "construct lam a . a",
    "construct new a . new b . par(use(a), use(b))",
    "construct new a . new b . par(use(b), use(a))",
    "construct new a . par(0, use(a))",
    "construct new a . use(a)",
    "construct par(0, new a . use(a))",
];

/// Reply fields of the semantic wire, as in `rewrite_graph_slice.rs`: the
/// crate-private `ReplyBody::status` (`Proven` 0, `Refuted` 1), the
/// diagnostic domain `Kernel` (3), and the refutation codes of
/// `src/semantic_service/wire.rs` (`NoTransition` 1, `PremiseRefuted` 2).
const REPLY_VERSION: i64 = 1;
const STATUS_PROVEN: i64 = 0;
const STATUS_REFUTED: i64 = 1;
const DOMAIN_KERNEL: i64 = 3;
const REFUTED_NO_TRANSITION: i64 = 1;
const REFUTED_PREMISE: i64 = 2;

// ------------------------------------------------------------------ oracle

/// A term of the fixture language, locally nameless. `New` and `Lam` hold
/// the body of their scope; `Bound(depth)` counts the scopes between an
/// occurrence and its binder. `Free` exists only inside the oracle, for an
/// opened body.
#[derive(Clone, Debug, PartialEq, Eq)]
enum BridgeTerm {
    Zero,
    Mark(Box<BridgeTerm>),
    Use(Box<BridgeTerm>),
    Par(Box<BridgeTerm>, Box<BridgeTerm>),
    New(Box<BridgeTerm>),
    Lam(Box<BridgeTerm>),
    Bound(u32),
    Free(u64),
}

use BridgeTerm::{Bound, Free, Zero};

fn mark(inner: BridgeTerm) -> BridgeTerm {
    BridgeTerm::Mark(Box::new(inner))
}

fn uses(name: BridgeTerm) -> BridgeTerm {
    BridgeTerm::Use(Box::new(name))
}

fn par(left: BridgeTerm, right: BridgeTerm) -> BridgeTerm {
    BridgeTerm::Par(Box::new(left), Box::new(right))
}

fn new(body: BridgeTerm) -> BridgeTerm {
    BridgeTerm::New(Box::new(body))
}

fn lam(body: BridgeTerm) -> BridgeTerm {
    BridgeTerm::Lam(Box::new(body))
}

impl BridgeTerm {
    /// Replace the bound variable of the frame at `depth` by `Free(name)`.
    fn open(&self, depth: u32, name: u64) -> BridgeTerm {
        match self {
            Bound(scope) if *scope == depth => Free(name),
            Bound(scope) => Bound(*scope),
            Free(other) => Free(*other),
            Zero => Zero,
            BridgeTerm::Mark(inner) => mark(inner.open(depth, name)),
            BridgeTerm::Use(inner) => uses(inner.open(depth, name)),
            BridgeTerm::Par(left, right) => par(left.open(depth, name), right.open(depth, name)),
            BridgeTerm::New(body) => new(body.open(depth + 1, name)),
            BridgeTerm::Lam(body) => lam(body.open(depth + 1, name)),
        }
    }

    /// Replace `Free(name)` by the bound variable of the frame at `depth`.
    fn close(&self, depth: u32, name: u64) -> BridgeTerm {
        match self {
            Free(other) if *other == name => Bound(depth),
            Free(other) => Free(*other),
            Bound(scope) => Bound(*scope),
            Zero => Zero,
            BridgeTerm::Mark(inner) => mark(inner.close(depth, name)),
            BridgeTerm::Use(inner) => uses(inner.close(depth, name)),
            BridgeTerm::Par(left, right) => par(left.close(depth, name), right.close(depth, name)),
            BridgeTerm::New(body) => new(body.close(depth + 1, name)),
            BridgeTerm::Lam(body) => lam(body.close(depth + 1, name)),
        }
    }

    fn mentions(&self, name: u64) -> bool {
        match self {
            Free(other) => *other == name,
            Bound(_) | Zero => false,
            BridgeTerm::Mark(inner)
            | BridgeTerm::Use(inner)
            | BridgeTerm::New(inner)
            | BridgeTerm::Lam(inner) => inner.mentions(name),
            BridgeTerm::Par(left, right) => left.mentions(name) || right.mentions(name),
        }
    }

    /// A name that the term does not mention. The oracle starts above 1000
    /// to stay independent of the kernel's floor.
    fn fresh(&self) -> u64 {
        (1000..)
            .find(|name| !self.mentions(*name))
            .expect("a term is finite")
    }

    /// The template text of a closed term, naming the binders `a`, `b`, … by
    /// their depth. The fixture constructs every expected result from this
    /// text under the label `construct <text>`.
    fn render(&self) -> String {
        fn name(depth: u32) -> char {
            char::from(b'a' + u8::try_from(depth).expect("few binders"))
        }
        fn render_at(term: &BridgeTerm, depth: u32, text: &mut String) {
            match term {
                Zero => text.push('0'),
                BridgeTerm::Mark(inner) => {
                    text.push_str("mark(");
                    render_at(inner, depth, text);
                    text.push(')');
                },
                BridgeTerm::Use(inner) => {
                    text.push_str("use(");
                    render_at(inner, depth, text);
                    text.push(')');
                },
                BridgeTerm::Par(left, right) => {
                    text.push_str("par(");
                    render_at(left, depth, text);
                    text.push_str(", ");
                    render_at(right, depth, text);
                    text.push(')');
                },
                BridgeTerm::New(body) | BridgeTerm::Lam(body) => {
                    text.push_str(if matches!(term, BridgeTerm::New(_)) {
                        "new "
                    } else {
                        "lam "
                    });
                    text.push(name(depth));
                    text.push_str(" . ");
                    render_at(body, depth + 1, text);
                },
                Bound(index) => text.push(name(depth - 1 - index)),
                Free(identity) => panic!("the oracle never renders the opened name {identity}"),
            }
        }
        let mut text = String::new();
        render_at(self, 0, &mut text);
        text
    }
}

/// The relation that discharges a transition premise.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Relation {
    GraphR,
    Unnamed,
}

/// The eleven rewrites of the fixture, in authored order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum BridgeRule {
    First,
    Second,
    Scope,
    Body,
    Extrude,
    Swap,
    Narrow,
    Leak,
    Peel,
    Spawn,
    ScopeTwin,
}

/// One derivation of one step: the rule at the root, the premise receipts in
/// completion order (innermost first) as `(rule, child rule)` pairs, and the
/// result.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Derivation {
    rule: BridgeRule,
    premises: Vec<(BridgeRule, BridgeRule)>,
    result: BridgeTerm,
}

/// What one rule does at the root of one term.
#[derive(Debug, PartialEq, Eq)]
enum Outcome {
    /// The left side does not match, or the dependency check refuses the
    /// match.
    NoMatch,
    /// The left side matches; the vector holds every complete derivation.
    Matched(Vec<Derivation>),
}

impl BridgeRule {
    /// Every rewrite in authored order. The theory has no equations, so the
    /// kernel program id of a rule is its position in this list.
    const AUTHORED: [BridgeRule; 11] = [
        BridgeRule::First,
        BridgeRule::Second,
        BridgeRule::Scope,
        BridgeRule::Body,
        BridgeRule::Extrude,
        BridgeRule::Swap,
        BridgeRule::Narrow,
        BridgeRule::Leak,
        BridgeRule::Peel,
        BridgeRule::Spawn,
        BridgeRule::ScopeTwin,
    ];

    fn program(self) -> TheoryRuleProgramId {
        let position = Self::AUTHORED
            .iter()
            .position(|rule| *rule == self)
            .expect("every rule is authored exactly once");
        TheoryRuleProgramId(u32::try_from(position).expect("eleven positions fit in u32"))
    }

    fn relation(self) -> Relation {
        match self {
            BridgeRule::First
            | BridgeRule::Second
            | BridgeRule::Scope
            | BridgeRule::Body
            | BridgeRule::Extrude => Relation::GraphR,
            BridgeRule::Swap
            | BridgeRule::Narrow
            | BridgeRule::Leak
            | BridgeRule::Peel
            | BridgeRule::Spawn
            | BridgeRule::ScopeTwin => Relation::Unnamed,
        }
    }

    fn leaf(self, result: BridgeTerm) -> Outcome {
        Outcome::Matched(vec![Derivation { rule: self, premises: Vec::new(), result }])
    }

    /// Lift every step of `relation` on the opened body `body` back under
    /// the binder: `rebuild` receives the child's result.
    fn lift(
        self,
        relation: Relation,
        body: &BridgeTerm,
        rebuild: impl Fn(&BridgeTerm) -> Option<BridgeTerm>,
    ) -> Outcome {
        let derivations = relation_steps(relation, body)
            .into_iter()
            .filter_map(|child| {
                let result = rebuild(&child.result)?;
                let mut premises = child.premises;
                premises.push((self, child.rule));
                Some(Derivation { rule: self, premises, result })
            })
            .collect();
        Outcome::Matched(derivations)
    }

    fn root_steps(self, term: &BridgeTerm) -> Outcome {
        match (self, term) {
            (BridgeRule::First | BridgeRule::Second | BridgeRule::Peel, BridgeTerm::Mark(p)) => {
                self.leaf((**p).clone())
            },
            (BridgeRule::Scope, BridgeTerm::New(body))
            | (BridgeRule::Body, BridgeTerm::Lam(body)) => {
                let name = term.fresh();
                let rebuild_new = matches!(self, BridgeRule::Scope);
                self.lift(Relation::GraphR, &body.open(0, name), |child| {
                    let closed = child.close(0, name);
                    Some(if rebuild_new {
                        new(closed)
                    } else {
                        lam(closed)
                    })
                })
            },
            (BridgeRule::Extrude, BridgeTerm::Par(p, scoped)) => match scoped.as_ref() {
                // (Par p (New q)) ~> (New ^x.(Par p (eval q x))): applying q to the
                // new name gives its body back. p is closed, so moving it under
                // the binder needs no shift.
                BridgeTerm::New(q) => self.leaf(new(par((**p).clone(), (**q).clone()))),
                _ => Outcome::NoMatch,
            },
            (BridgeRule::Swap, BridgeTerm::New(outer)) => match outer.as_ref() {
                BridgeTerm::New(_) => {
                    let x = term.fresh();
                    let BridgeTerm::New(inner) = outer.open(0, x) else {
                        unreachable!("opening keeps the inner binder")
                    };
                    let y = (x + 1..)
                        .find(|name| !inner.mentions(*name))
                        .expect("finite");
                    let p = inner.open(0, y);
                    self.leaf(new(new(p.close(0, x)).close(0, y)))
                },
                _ => Outcome::NoMatch,
            },
            (BridgeRule::Narrow, BridgeTerm::New(body)) => match body.as_ref() {
                BridgeTerm::Par(..) => {
                    let x = term.fresh();
                    let BridgeTerm::Par(p, q) = body.open(0, x) else {
                        unreachable!("opening keeps the pair")
                    };
                    // p is a context entry: ambient only (check_dependency_bound).
                    if p.mentions(x) {
                        Outcome::NoMatch
                    } else {
                        self.leaf(par(*p, new(q.close(0, x))))
                    }
                },
                _ => Outcome::NoMatch,
            },
            (BridgeRule::ScopeTwin, BridgeTerm::New(body)) => {
                // The authored twin of Scope: its premise runs the unnamed
                // relation.
                let x = term.fresh();
                self.lift(Relation::Unnamed, &body.open(0, x), |child| Some(new(child.close(0, x))))
            },
            (BridgeRule::Leak, BridgeTerm::New(body)) => {
                let x = term.fresh();
                // The target leaves the binder: an output that keeps x escapes.
                self.lift(Relation::Unnamed, &body.open(0, x), |child| {
                    (!child.mentions(x)).then(|| child.clone())
                })
            },
            (BridgeRule::Spawn, BridgeTerm::Mark(inner)) => match inner.as_ref() {
                // p is closed, so the new binder captures nothing.
                BridgeTerm::Mark(p) => self.leaf(new(par((**p).clone(), uses(Bound(0))))),
                _ => Outcome::NoMatch,
            },
            _ => Outcome::NoMatch,
        }
    }
}

/// Every one-step derivation of `relation` at the root of `term`, in
/// authored rule order.
fn relation_steps(relation: Relation, term: &BridgeTerm) -> Vec<Derivation> {
    BridgeRule::AUTHORED
        .iter()
        .filter(|rule| rule.relation() == relation)
        .flat_map(|rule| match rule.root_steps(term) {
            Outcome::Matched(derivations) => derivations,
            Outcome::NoMatch => Vec::new(),
        })
        .collect()
}

/// The actions of the fixture in declaration order; the id of an action is
/// its position.
const ACTIONS: [(&str, BridgeRule); 8] = [
    ("scope", BridgeRule::Scope),
    ("body", BridgeRule::Body),
    ("extrude", BridgeRule::Extrude),
    ("swap", BridgeRule::Swap),
    ("narrow", BridgeRule::Narrow),
    ("leak", BridgeRule::Leak),
    ("spawn", BridgeRule::Spawn),
    ("scope-twin", BridgeRule::ScopeTwin),
];

fn action(name: &str) -> (TheoryActionId, BridgeRule) {
    let position = ACTIONS
        .iter()
        .position(|(declared, _)| *declared == name)
        .unwrap_or_else(|| panic!("the fixture declares no action `{name}`"));
    (
        TheoryActionId(u32::try_from(position).expect("eight positions fit in u32")),
        ACTIONS[position].1,
    )
}

/// The reply the oracle predicts for one call of a one-step action.
#[derive(Debug, PartialEq, Eq)]
enum ExpectedReply {
    Proven(Vec<Derivation>),
    /// No match survives the left side and the dependency check.
    NoTransition,
    /// A match exists and no derivation completes.
    PremiseRefuted,
}

fn expected_reply(rule: BridgeRule, input: &BridgeTerm) -> ExpectedReply {
    match rule.root_steps(input) {
        Outcome::NoMatch => ExpectedReply::NoTransition,
        Outcome::Matched(derivations) if derivations.is_empty() => ExpectedReply::PremiseRefuted,
        Outcome::Matched(derivations) => ExpectedReply::Proven(derivations),
    }
}

/// `(rule, premises, term)` of one result.
type StepRow = (TheoryRuleProgramId, Vec<SemanticPremiseReceipt>, Par);

fn expected_row(derivation: &Derivation, labelled: &BTreeMap<String, Par>) -> StepRow {
    let premises = derivation
        .premises
        .iter()
        .map(|(rule, child)| SemanticPremiseReceipt::Transition {
            rule: rule.program(),
            premise: 0,
            child_rule: child.program(),
        })
        .collect();
    (
        derivation.rule.program(),
        premises,
        out(labelled, &format!("construct {}", derivation.result.render())).clone(),
    )
}

fn sort_rows(rows: &mut [StepRow]) {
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

fn bridge_program() -> Par {
    mettail_runtime::clear_var_cache();
    let parsed = Proc::parse_via_wpda(APPLICATION)
        .expect("the scope bridge application parses through nouveau Rholang");
    lower_rholang_proc(&parsed).expect("the application lowers without source reconstruction")
}

/// Run the application once on a fresh installer and return its OUT data by
/// label.
async fn run_bridge(program: &Par) -> BTreeMap<String, Par> {
    let service = Arc::new(LanguageInstallService::new(
        Arc::new(EmptyRegistrySnapshot),
        LanguageInstallPolicy::default(),
    ));
    let runtime = Arc::new(RholangLanguageRuntime::new(service));
    let mut outputs =
        run_normalized_par_with_language_runtime_and_read_par_channels(program, runtime, &["OUT"])
            .await
            .expect("the application runs on the real Rholang evaluator");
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
enum DecodedReply {
    Proven(Vec<(SemanticTransitionReceipt, Par)>),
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
                decoded.push((decode_receipt(receipt), term.clone()));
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

/// The language fingerprint named by the receipts of the extrusion reply,
/// which the oracle predicts to be proven.
fn installed_language_fingerprint(labelled: &BTreeMap<String, Par>) -> [u8; 32] {
    let DecodedReply::Proven(results) = decode_reply(out(labelled, EXTRUDE)) else {
        panic!("`{EXTRUDE}` is proven")
    };
    let [(receipt, _), ..] = results.as_slice() else {
        panic!("`{EXTRUDE}` has a result")
    };
    receipt.language_fingerprint
}

/// Compare one reply with the oracle: the exact reflected results and the
/// exact action, rule and premise receipts, as multisets.
fn assert_reply(
    labelled: &BTreeMap<String, Par>,
    label: &str,
    action_name: &str,
    input: &BridgeTerm,
    language_fingerprint: [u8; 32],
) {
    let (action_id, rule) = action(action_name);
    match (decode_reply(out(labelled, label)), expected_reply(rule, input)) {
        (DecodedReply::Proven(results), ExpectedReply::Proven(derivations)) => {
            let mut actual = Vec::with_capacity(results.len());
            for (receipt, term) in results {
                assert_eq!(receipt.language_fingerprint, language_fingerprint, "{label}");
                assert_eq!(receipt.action, action_id, "{label}: the receipt names the action");
                actual.push((receipt.rule, receipt.premises, term));
            }
            let mut predicted = derivations
                .iter()
                .map(|derivation| expected_row(derivation, labelled))
                .collect::<Vec<_>>();
            sort_rows(&mut actual);
            sort_rows(&mut predicted);
            assert_eq!(actual, predicted, "{label}");
        },
        (DecodedReply::Refuted { domain, code }, ExpectedReply::NoTransition) => {
            assert_eq!((domain, code), (DOMAIN_KERNEL, REFUTED_NO_TRANSITION), "{label}");
        },
        (DecodedReply::Refuted { domain, code }, ExpectedReply::PremiseRefuted) => {
            assert_eq!((domain, code), (DOMAIN_KERNEL, REFUTED_PREMISE), "{label}");
        },
        (actual, expected) => {
            panic!("{label}: the reply {actual:?} is not the oracle's {expected:?}")
        },
    }
}

/// `new x . mark(use(x))`
fn scope_one_input() -> BridgeTerm {
    new(mark(uses(Bound(0))))
}

// ------------------------------------------------------------------- tests

#[tokio::test]
async fn scope_and_body_step_a_child_under_one_and_two_binders() {
    let one = scope_one_input();
    let two = new(new(mark(par(uses(Bound(1)), uses(Bound(0))))));
    let body = lam(mark(Bound(0)));
    let lifted = |rule, premises: &[(BridgeRule, BridgeRule)], result| Derivation {
        rule,
        premises: premises.to_vec(),
        result,
    };
    use BridgeRule::{Body, First, Scope, Second};
    assert_eq!(
        expected_reply(Scope, &one),
        ExpectedReply::Proven(vec![
            lifted(Scope, &[(Scope, First)], new(uses(Bound(0)))),
            lifted(Scope, &[(Scope, Second)], new(uses(Bound(0)))),
        ]),
        "report 04: two occurrences with the target new x.use(x) and distinct child rules"
    );
    let two_target = new(new(par(uses(Bound(1)), uses(Bound(0)))));
    assert_eq!(
        expected_reply(Scope, &two),
        ExpectedReply::Proven(vec![
            lifted(Scope, &[(Scope, First), (Scope, Scope)], two_target.clone()),
            lifted(Scope, &[(Scope, Second), (Scope, Scope)], two_target),
        ]),
        "the inner Scope frame opens y with an atom fresh for x"
    );
    assert_eq!(
        expected_reply(Body, &body),
        ExpectedReply::Proven(vec![
            lifted(Body, &[(Body, First)], lam(Bound(0))),
            lifted(Body, &[(Body, Second)], lam(Bound(0))),
        ]),
    );

    let labelled = run_bridge(&bridge_program()).await;
    let fingerprint = installed_language_fingerprint(&labelled);
    assert_reply(&labelled, SCOPE_ONE, "scope", &one, fingerprint);
    assert_reply(&labelled, SCOPE_TWO, "scope", &two, fingerprint);
    assert_reply(&labelled, BODY, "body", &body, fingerprint);
}

#[tokio::test]
async fn forward_extrusion_moves_the_sibling_without_capture() {
    let direct = par(Zero, new(uses(Bound(0))));
    let under_binder = new(par(uses(Bound(0)), new(uses(Bound(0)))));
    use BridgeRule::{Extrude, Scope};
    assert_eq!(
        expected_reply(Extrude, &direct),
        ExpectedReply::Proven(vec![Derivation {
            rule: Extrude,
            premises: Vec::new(),
            result: new(par(Zero, uses(Bound(0)))),
        }]),
    );
    assert_eq!(
        expected_reply(Scope, &under_binder),
        ExpectedReply::Proven(vec![Derivation {
            rule: Scope,
            premises: vec![(Scope, Extrude)],
            result: new(new(par(uses(Bound(1)), uses(Bound(0))))),
        }]),
        "the outer name stays bound to the outer binder: no capture by x"
    );

    let labelled = run_bridge(&bridge_program()).await;
    let fingerprint = installed_language_fingerprint(&labelled);
    assert_reply(&labelled, EXTRUDE, "extrude", &direct, fingerprint);
    assert_reply(&labelled, SCOPE_AMBIENT, "scope", &under_binder, fingerprint);
}

#[tokio::test]
async fn two_binders_in_one_rule_and_a_right_side_binder_are_closed_exactly() {
    let swap_input = new(new(par(uses(Bound(1)), uses(Bound(0)))));
    let spawn_input = mark(mark(Zero));
    use BridgeRule::{Spawn, Swap};
    assert_eq!(
        expected_reply(Swap, &swap_input),
        ExpectedReply::Proven(vec![Derivation {
            rule: Swap,
            premises: Vec::new(),
            result: new(new(par(uses(Bound(0)), uses(Bound(1))))),
        }]),
        "x moves inside y, so its references become Bound 0 and y's become Bound 1"
    );
    assert_eq!(
        expected_reply(Spawn, &spawn_input),
        ExpectedReply::Proven(vec![Derivation {
            rule: Spawn,
            premises: Vec::new(),
            result: new(par(Zero, uses(Bound(0)))),
        }]),
    );

    let labelled = run_bridge(&bridge_program()).await;
    let fingerprint = installed_language_fingerprint(&labelled);
    assert_reply(&labelled, SWAP, "swap", &swap_input, fingerprint);
    assert_reply(&labelled, SPAWN, "spawn", &spawn_input, fingerprint);
}

#[tokio::test]
async fn capture_and_escape_are_refused_and_their_controls_step() {
    let captured = new(par(uses(Bound(0)), uses(Bound(0))));
    let narrow_control = new(par(Zero, uses(Bound(0))));
    let escaped = new(mark(uses(Bound(0))));
    let leak_control = new(mark(Zero));
    use BridgeRule::{Leak, Narrow, Peel};
    assert_eq!(
        expected_reply(Narrow, &captured),
        ExpectedReply::NoTransition,
        "p is ambient only, and its value mentions the bound name"
    );
    assert_eq!(
        expected_reply(Narrow, &narrow_control),
        ExpectedReply::Proven(vec![Derivation {
            rule: Narrow,
            premises: Vec::new(),
            result: par(Zero, new(uses(Bound(0)))),
        }]),
    );
    assert_eq!(
        expected_reply(Leak, &escaped),
        ExpectedReply::PremiseRefuted,
        "the child step keeps the bound name, and the target leaves its binder"
    );
    assert_eq!(
        expected_reply(Leak, &leak_control),
        ExpectedReply::Proven(vec![Derivation {
            rule: Leak,
            premises: vec![(Leak, Peel)],
            result: Zero,
        }]),
    );

    let labelled = run_bridge(&bridge_program()).await;
    let fingerprint = installed_language_fingerprint(&labelled);
    assert_reply(&labelled, NARROW_REFUSED, "narrow", &captured, fingerprint);
    assert_reply(&labelled, NARROW_CONTROL, "narrow", &narrow_control, fingerprint);
    assert_reply(&labelled, LEAK_REFUSED, "leak", &escaped, fingerprint);
    assert_reply(&labelled, LEAK_CONTROL, "leak", &leak_control, fingerprint);
}

/// One step of the graph `R` on `new x . mark(use(x))` is every derivation of
/// a member at the root, with the same receipts as the action `scope`.
#[tokio::test]
async fn the_graph_step_of_r_opens_the_scope_like_the_action() {
    let input = scope_one_input();
    let labelled = run_bridge(&bridge_program()).await;
    let mut actual = decode_step_reply(out(&labelled, STEP))
        .into_iter()
        .map(|(term, receipt)| (receipt.rule, receipt.premises, term))
        .collect::<Vec<_>>();
    let mut predicted = relation_steps(Relation::GraphR, &input)
        .iter()
        .map(|derivation| expected_row(derivation, &labelled))
        .collect::<Vec<_>>();
    sort_rows(&mut actual);
    sort_rows(&mut predicted);
    assert_eq!(actual, predicted, "{STEP}");

    let DecodedReply::Proven(action_results) = decode_reply(out(&labelled, SCOPE_ONE)) else {
        panic!("`{SCOPE_ONE}` is proven")
    };
    let mut from_action = action_results
        .into_iter()
        .map(|(receipt, _)| (receipt.rule, receipt.premises, receipt.input, receipt.output))
        .collect::<Vec<_>>();
    let mut from_step = decode_step_reply(out(&labelled, STEP))
        .into_iter()
        .map(|(_, receipt)| (receipt.rule, receipt.premises, receipt.before, receipt.after))
        .collect::<Vec<_>>();
    from_action.sort();
    from_step.sort();
    assert_eq!(from_step, from_action, "{STEP} and {SCOPE_ONE} prove the same steps");
}

/// The family rule against its independently authored ordinary twin, and a
/// child with no step of `R` (an unrelated transition).
#[tokio::test]
async fn the_family_rule_equals_its_authored_twin_and_refuses_an_unrelated_child() {
    let input = scope_one_input();
    let unrelated = new(uses(Bound(0)));
    use BridgeRule::{Peel, Scope, ScopeTwin};
    assert_eq!(
        expected_reply(ScopeTwin, &input),
        ExpectedReply::Proven(vec![Derivation {
            rule: ScopeTwin,
            premises: vec![(ScopeTwin, Peel)],
            result: new(uses(Bound(0))),
        }]),
    );
    assert_eq!(
        expected_reply(Scope, &unrelated),
        ExpectedReply::PremiseRefuted,
        "use(x) has no step of R"
    );

    let labelled = run_bridge(&bridge_program()).await;
    let fingerprint = installed_language_fingerprint(&labelled);
    assert_reply(&labelled, SCOPE_TWIN, "scope-twin", &input, fingerprint);
    assert_reply(&labelled, SCOPE_UNRELATED, "scope", &unrelated, fingerprint);
    // The family and its twin reach the same term; only the receipts differ.
    let terms = |label| match decode_reply(out(&labelled, label)) {
        DecodedReply::Proven(results) => results
            .into_iter()
            .map(|(_, term)| term)
            .collect::<Vec<_>>(),
        refuted => panic!("{label} is proven, got {refuted:?}"),
    };
    let family = terms(SCOPE_ONE);
    let twin = terms(SCOPE_TWIN);
    assert_eq!(twin.len(), 1);
    assert!(family.iter().all(|term| *term == twin[0]), "{SCOPE_ONE} and {SCOPE_TWIN}");
}

#[tokio::test]
async fn the_application_replays_exactly() {
    let program = bridge_program();
    let first = run_bridge(&program).await;
    let second = run_bridge(&program).await;
    assert_eq!(first, second, "fresh executions produce the same transcript");
    assert_eq!(
        first.keys().map(String::as_str).collect::<Vec<_>>(),
        {
            let labels = [
                SCOPE_ONE,
                SCOPE_TWO,
                SCOPE_AMBIENT,
                SCOPE_UNRELATED,
                SCOPE_TWIN,
                BODY,
                EXTRUDE,
                SWAP,
                NARROW_REFUSED,
                NARROW_CONTROL,
                LEAK_REFUSED,
                LEAK_CONTROL,
                SPAWN,
                STEP,
            ];
            let mut labels = labels.to_vec();
            labels.extend(CONSTRUCTED);
            labels.sort_unstable();
            labels
        },
        "every reply is sent once"
    );
}
