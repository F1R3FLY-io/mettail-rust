//! Generated laws of the bounded lookahead and of its continuation.
//!
//! `formal/rocq/runtime_grammar/theories/LookaheadBoundedTraces.v` states the
//! laws of `x!(P)[n]` over an abstract step relation. The properties here carry
//! them to [`Explorer`] and to the FIPS reply that
//! [`deliver`](crate::speculation::delivery::deliver) builds from an
//! exploration: the `success` name, which holds the finished and the running
//! branches, and the `failure` name.
//!
//! | property | law of the model |
//! |---|---|
//! | [`unsaturable_subject_is_one_failure_for_every_bound`] | law 2, `unsaturable_subject_is_one_failure`: a subject that administrative reduction aborts gives the one failure `[P]` for every bound |
//! | [`generated_host_continuation_composes`] | law 7, `continuation_law`: `[n + k]` is `[n]`, then `[k]` from the last node of each `success` trace, spliced as `t ++ u[2..]`; failures pass through |
//! | [`generated_host_continuation_composes_up_to_fresh_names`] | law 7 when receive bodies run `new` after the cut |
//! | [`generated_reified_state_reroots_to_itself`] | the re-rooting hypothesis of law 7: `[0]` on a returned state `s` gives `[s, s]` |
//! | [`continuation_matches_handle_resume_up_to_fresh_names`] | the internal resume of a retained branch and the public continuation of its last node give the same traces |
//! | [`generated_continuation_consumption_adds_per_branch`] | the metering law: `[n + k]` spends what `[n]` spends plus what `[k]` spends from the last node of each `[n]` branch |
//!
//! The generated programs are host processes on string channels, so a step is
//! one COMM of the source program. Every exploration runs in
//! [`TraceMode::EveryTrace`] on a funded standalone sandbox. A re-rooted state
//! starts with empty sleep sets, and the merge modes drop traces, so only
//! EveryTrace composes.
//!
//! ## What "the same trace" means here
//!
//! Two traces are compared node by node after two differences are removed.
//!
//! 1. **The order of parallel components.**
//!    [`reify`](crate::speculation::delivery::reify) orders the data of one
//!    channel by their `Produce` hashes and the continuations by their
//!    `Consume` hashes. Both hashes cover the random state of the datum or of
//!    the continuation. A state that is saturated again gets new random states,
//!    so two data on one channel, or two receives on one channel group, can
//!    change places in the published bytes. Each comparison therefore sorts the
//!    top-level sends and receives of each node: it compares configurations up
//!    to the order of parallel components, which Rholang's structural
//!    congruence identifies.
//! 2. **Fresh names**, in the `..._up_to_fresh_names` properties only. A body
//!    that runs `new` after the cut mints a different name in a continued run,
//!    because the last node cannot carry the random state that the name is
//!    minted from. These properties number each unforgeable name by its first
//!    occurrence in its trace before they compare. The numbering reads the
//!    components of each node in the order of their name-erased encodings. The
//!    generator gives every `new` body a unique tag, so that order is never
//!    ambiguous, and the comparison refuses a case where it would be.

use super::*;
use crate::language_install::{exact_expr, exact_list};
use crate::speculation::delivery::{deliver, running_entry};
use models::rhoapi::expr::ExprInstance;
use models::rhoapi::g_unforgeable::UnfInstance;
use models::rhoapi::{cost_signature, CostSignature, Receive, Send};
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::TestRunner;
use prost::Message;
use rholang::rust::interpreter::accounting::cost_accounting::CostAccounting;
use rholang::rust::interpreter::compiler::compiler::Compiler;

/// Generated cases per property.
const CASES: usize = 32;

// ── generated host programs ────────────────────────────────────────────────

/// The body of a generated receive.
#[derive(Clone, Debug)]
enum Body {
    /// `Nil`.
    Nil,
    /// `@"cC"!(V)`.
    Send { channel: u8, value: u8 },
    /// `@"cC"!(V) | for (_ <- @"cL") { Nil }`.
    Relay { channel: u8, value: u8, listen: u8 },
    /// `new fresh in { fresh!(T) | for (_ <- fresh) { @"cC"!(T) } }`. The tag
    /// `T` is unique to the receive, so the name that the body mints is the
    /// only part that two such components can share.
    Fresh { channel: u8 },
}

/// One parallel component of a generated program.
#[derive(Clone, Debug)]
enum Component {
    /// `@"cC"!(V)`.
    Send { channel: u8, value: u8 },
    /// `for (_ <- @"cC") { body }`.
    Receive { channel: u8, body: Body },
}

/// Receive bodies. `fresh` admits bodies that run `new`.
fn body(fresh: bool) -> BoxedStrategy<Body> {
    let plain = prop_oneof![
        Just(Body::Nil),
        (0u8..2, 0u8..2).prop_map(|(channel, value)| Body::Send { channel, value }),
        (0u8..2, 0u8..2, 0u8..2).prop_map(|(channel, value, listen)| Body::Relay {
            channel,
            value,
            listen
        }),
    ];
    match fresh {
        true => prop_oneof![
            1 => plain,
            2 => (0u8..2).prop_map(|channel| Body::Fresh { channel }),
        ]
        .boxed(),
        false => plain.boxed(),
    }
}

/// Programs of one to four components on the channels `c0` and `c1`. Two
/// channels and two values make collisions likely: several data or receives
/// on one channel, and branches that publish equal traces.
fn host_program(fresh: bool) -> BoxedStrategy<Vec<Component>> {
    proptest::collection::vec(
        prop_oneof![
            (0u8..2, 0u8..2).prop_map(|(channel, value)| Component::Send { channel, value }),
            (0u8..2, body(fresh)).prop_map(|(channel, body)| Component::Receive { channel, body }),
        ],
        1..5,
    )
    .boxed()
}

/// The Rholang source of a generated program.
fn render(components: &[Component]) -> String {
    let mut parts = Vec::with_capacity(components.len());
    for (index, component) in components.iter().enumerate() {
        parts.push(match component {
            Component::Send { channel, value } => format!(r#"@"c{channel}"!({value})"#),
            Component::Receive { channel, body } => {
                format!(r#"for (_ <- @"c{channel}") {{ {} }}"#, render_body(body, index))
            },
        });
    }
    parts.join(" | ")
}

/// The source of the body of the receive at position `index`.
fn render_body(body: &Body, index: usize) -> String {
    match body {
        Body::Nil => "Nil".to_string(),
        Body::Send { channel, value } => format!(r#"@"c{channel}"!({value})"#),
        Body::Relay { channel, value, listen } => {
            format!(r#"@"c{channel}"!({value}) | for (_ <- @"c{listen}") {{ Nil }}"#)
        },
        Body::Fresh { channel } => {
            let tag = 100 + index;
            format!(
                r#"new fresh in {{ fresh!({tag}) | for (_ <- fresh) {{ @"c{channel}"!({tag}) }} }}"#
            )
        },
    }
}

fn compile(source: &str) -> Par {
    Compiler::source_to_adt(source).expect("a generated host program compiles")
}

// ── exploration and the FIPS reply ─────────────────────────────────────────

async fn funded_sandbox() -> SpeculativeSandbox {
    let sandbox = SpeculativeSandbox::new_standalone()
        .await
        .expect("a standalone sandbox");
    let budget = CostAccounting::empty_cost();
    budget.set(Cost::create(100_000_000, "bounded continuation properties"));
    sandbox
        .fund_from_standalone(&budget)
        .expect("fund the standalone sandbox");
    sandbox
}

/// The seed of the root (`branch == 0`) or of one continued branch of a case.
/// The direct run and the `[n]` run of a case share the root seed, so they
/// mint the same names before the cut.
fn seed(case: usize, branch: usize) -> Blake2b512Random {
    let mut bytes = [0u8; 128];
    bytes[..8].copy_from_slice(&(case as u64).to_le_bytes());
    bytes[8..16].copy_from_slice(&(branch as u64).to_le_bytes());
    Blake2b512Random::create_from_bytes(&bytes)
}

async fn explore(
    sandbox: &SpeculativeSandbox,
    program: Par,
    rand: Blake2b512Random,
    bound: u64,
) -> Exploration {
    Explorer::with_mode(sandbox, TraceMode::EveryTrace)
        .explore(program, rand, Lookahead::Steps(bound))
        .await
        .expect("a funded host exploration completes")
}

/// The two names of a FIPS reply, each as its traces in canonical trie order.
struct Reply {
    success: Vec<Vec<Par>>,
    failure: Vec<Vec<Par>>,
}

fn reply(exploration: &Exploration) -> Reply {
    let delivery = deliver(exploration).expect("a host configuration reifies");
    let [success, failure] = delivery.fips_reply();
    Reply {
        success: traces(success),
        failure: traces(failure),
    }
}

fn traces(name: &Par) -> Vec<Vec<Par>> {
    let Some(ExprInstance::EPathmapBody(map)) = exact_expr(name) else {
        panic!("a reply name is a PathMap");
    };
    let entries = map.entry_trie().entries_owned();
    let mut traces = Vec::with_capacity(entries.len());
    for entry in entries.iter() {
        traces.push(exact_list(entry).expect("a trace entry is a list").to_vec());
    }
    traces
}

/// `splice` of `Theorem continuation_law`: the prefix `trace`, then the
/// continued trace without its root pair `[last, ⟦sat last⟧]`.
fn splice(trace: &[Par], continued: &[Par]) -> Vec<Par> {
    let mut spliced = Vec::with_capacity(trace.len() + continued.len() - 2);
    spliced.extend_from_slice(trace);
    spliced.extend_from_slice(&continued[2..]);
    spliced
}

/// Splice each trace of `continuation`, the reply of `[k]` from `last`, onto
/// `trace`, the trace that `last` ends.
fn splice_reply(trace: &[Par], last: &Par, continuation: &Reply) -> Reply {
    let mut success = Vec::with_capacity(continuation.success.len());
    for continued in continuation.success.iter() {
        assert!(
            continued.len() >= 2 && continued[0] == *last,
            "a continued trace starts with the submitted last node and its saturation"
        );
        success.push(splice(trace, continued));
    }
    let mut failure = Vec::with_capacity(continuation.failure.len());
    for continued in continuation.failure.iter() {
        assert!(
            continued.len() >= 3 && continued[0] == *last,
            "a continued failure follows the saturated last node"
        );
        failure.push(splice(trace, continued));
    }
    Reply { success, failure }
}

/// The right-hand side of `continuation_law`: each `success` trace of `first`
/// continued with `[extra]` from its last node and spliced, and each failure
/// of `first` unchanged. Also counts the spliced traces that are longer than
/// their prefix.
async fn continue_each(
    sandbox: &SpeculativeSandbox,
    first: &Reply,
    extra: u64,
    case: usize,
) -> (Reply, usize) {
    let mut success = Vec::with_capacity(first.success.len());
    let mut failure = Vec::with_capacity(first.failure.len());
    failure.extend(first.failure.iter().cloned());
    let mut extended = 0;
    for (member, trace) in first.success.iter().enumerate() {
        let last = trace.last().expect("a success trace is never empty");
        let continuation =
            reply(&explore(sandbox, last.clone(), seed(case, member + 1), extra).await);
        let spliced = splice_reply(trace, last, &continuation);
        extended += spliced
            .success
            .iter()
            .filter(|joined| joined.len() > trace.len())
            .count();
        success.extend(spliced.success);
        failure.extend(spliced.failure);
    }
    (Reply { success, failure }, extended)
}

// ── comparison ─────────────────────────────────────────────────────────────

/// How [`canonical_trace`] treats unforgeable names.
#[derive(Clone, Copy, Debug)]
enum Names {
    /// Names are compared byte for byte.
    Exact,
    /// Each name is replaced by the index of its first occurrence in its trace.
    UpToFreshNames,
}

/// Apply `visit` to each `GPrivate` id in `par`, depth first, in field order.
///
/// The generated programs and their reified states use sends, receives,
/// `new` and ground values only. Any other construct fails the test, so a
/// name cannot hide in a field that this walk does not read.
fn visit_private_names(par: &mut Par, visit: &mut dyn FnMut(&mut Vec<u8>)) {
    for unforgeable in par.unforgeables.iter_mut() {
        match unforgeable.unf_instance.as_mut() {
            Some(UnfInstance::GPrivateBody(private)) => visit(&mut private.id),
            other => panic!("a generated program holds no {other:?}"),
        }
    }
    for send in par.sends.iter_mut() {
        visit_send(send, visit);
    }
    for receive in par.receives.iter_mut() {
        visit_receive(receive, visit);
    }
    for new in par.news.iter_mut() {
        assert!(new.injections.is_empty(), "a generated `new` injects no name");
        visit_optional(&mut new.p, visit);
    }
    for expr in par.exprs.iter_mut() {
        match expr.expr_instance.as_mut() {
            Some(ExprInstance::EListBody(list)) => {
                for element in list.ps.iter_mut() {
                    visit_private_names(element, visit);
                }
            },
            Some(
                ExprInstance::GBool(_)
                | ExprInstance::GInt(_)
                | ExprInstance::GString(_)
                | ExprInstance::EVarBody(_),
            ) => {},
            other => panic!("a generated program holds no {other:?}"),
        }
    }
    assert!(
        par.matches.is_empty()
            && par.bundles.is_empty()
            && par.connectives.is_empty()
            && par.conditionals.is_empty()
            && par.cost_signed_terms.is_empty()
            && par.cost_stacks.is_empty(),
        "a generated program uses sends, receives, `new` and ground values only"
    );
}

fn visit_send(send: &mut Send, visit: &mut dyn FnMut(&mut Vec<u8>)) {
    visit_optional(&mut send.chan, visit);
    for datum in send.data.iter_mut() {
        visit_private_names(datum, visit);
    }
}

fn visit_receive(receive: &mut Receive, visit: &mut dyn FnMut(&mut Vec<u8>)) {
    for bind in receive.binds.iter_mut() {
        for pattern in bind.patterns.iter_mut() {
            visit_private_names(pattern, visit);
        }
        visit_optional(&mut bind.source, visit);
        if let Some(signature) = bind.cost_signature.as_mut() {
            visit_cost_signature(signature, visit);
        }
    }
    visit_optional(&mut receive.body, visit);
    visit_optional(&mut receive.condition, visit);
}

fn visit_cost_signature(signature: &mut CostSignature, visit: &mut dyn FnMut(&mut Vec<u8>)) {
    match signature.value.as_mut() {
        Some(cost_signature::Value::Quote(par) | cost_signature::Value::Name(par)) => {
            visit_private_names(par, visit)
        },
        Some(cost_signature::Value::Compound(compound)) => {
            for element in compound.elements.iter_mut() {
                visit_cost_signature(element, visit);
            }
        },
        Some(
            cost_signature::Value::Ground(_)
            | cost_signature::Value::BoundLevel(_)
            | cost_signature::Value::Unit(_),
        )
        | None => {},
    }
}

fn visit_optional(par: &mut Option<Par>, visit: &mut dyn FnMut(&mut Vec<u8>)) {
    if let Some(par) = par.as_mut() {
        visit_private_names(par, visit);
    }
}

fn erased_send(send: &Send) -> Vec<u8> {
    let mut erased = send.clone();
    visit_send(&mut erased, &mut |id| id.clear());
    erased.encode_to_vec()
}

fn erased_receive(receive: &Receive) -> Vec<u8> {
    let mut erased = receive.clone();
    visit_receive(&mut erased, &mut |id| id.clear());
    erased.encode_to_vec()
}

/// Refuse two adjacent components that are equal up to names when either one
/// carries a name that has no number yet: their order, and so the numbering,
/// would be arbitrary.
fn refuse_ambiguous<T: Clone>(
    components: &[T],
    erased: fn(&T) -> Vec<u8>,
    visit: fn(&mut T, &mut dyn FnMut(&mut Vec<u8>)),
    numbers: &HashMap<Vec<u8>, usize>,
) {
    for pair in components.windows(2) {
        match erased(&pair[0]) == erased(&pair[1]) {
            true => {
                for component in pair.iter() {
                    let mut copy = component.clone();
                    let mut unnumbered = false;
                    visit(&mut copy, &mut |id| unnumbered |= !numbers.contains_key(id.as_slice()));
                    assert!(
                        !unnumbered,
                        "two components are equal up to a name that has no number yet"
                    );
                }
            },
            false => {},
        }
    }
}

/// One trace with its nodes' top-level sends and receives sorted and, under
/// [`Names::UpToFreshNames`], each unforgeable name numbered by its first
/// occurrence. See the module header.
fn canonical_trace(trace: &[Par], names: Names) -> Vec<Vec<u8>> {
    let mut nodes = trace.to_vec();
    match names {
        Names::Exact => {},
        Names::UpToFreshNames => {
            let mut numbers: HashMap<Vec<u8>, usize> = HashMap::new();
            for node in nodes.iter_mut() {
                node.sends.sort_by_cached_key(erased_send);
                node.receives.sort_by_cached_key(erased_receive);
                refuse_ambiguous(&node.sends, erased_send, visit_send, &numbers);
                refuse_ambiguous(&node.receives, erased_receive, visit_receive, &numbers);
                visit_private_names(node, &mut |id| {
                    let next = numbers.len();
                    numbers.entry(id.clone()).or_insert(next);
                });
            }
            for node in nodes.iter_mut() {
                visit_private_names(node, &mut |id| {
                    let number = numbers.get(id.as_slice()).expect("every name has a number");
                    *id = (*number as u64).to_le_bytes().to_vec();
                });
            }
        },
    }
    let mut canonical = Vec::with_capacity(nodes.len());
    for mut node in nodes {
        node.sends.sort_by_cached_key(|send| send.encode_to_vec());
        node.receives
            .sort_by_cached_key(|receive| receive.encode_to_vec());
        canonical.push(node.encode_to_vec());
    }
    canonical
}

fn canonical_set(traces: &[Vec<Par>], names: Names) -> BTreeSet<Vec<Vec<u8>>> {
    traces
        .iter()
        .map(|trace| canonical_trace(trace, names))
        .collect()
}

// ── law 2 ──────────────────────────────────────────────────────────────────

/// Law 2, `unsaturable_subject_is_one_failure`.
///
/// A subject that administrative reduction aborts gives the one failure `[P]`
/// for every bound, and the reply renders it as `[P, [code, message]]`. The
/// saturation of `@"c0"!(1 + "a")` evaluates the payload, and the sum of an
/// integer and a string aborts it before any step.
#[tokio::test]
async fn unsaturable_subject_is_one_failure_for_every_bound() {
    let sandbox = funded_sandbox().await;
    let subject = compile(r#"@"c0"!(1 + "a")"#);
    for lookahead in [
        Lookahead::Steps(0),
        Lookahead::Steps(1),
        Lookahead::Steps(2),
        Lookahead::Unbounded,
    ] {
        let exploration = Explorer::with_mode(&sandbox, TraceMode::EveryTrace)
            .explore(subject.clone(), seed(0, 0), lookahead)
            .await
            .expect("an aborted saturation is an answer");
        assert!(
            exploration.success.is_empty() && exploration.truncated.is_empty(),
            "{lookahead:?}: no branch reaches a configuration"
        );
        let [aborted] = exploration.failure.as_slice() else {
            panic!("{lookahead:?}: one failure, not {}", exploration.failure.len());
        };
        assert_eq!(aborted.code, ErrorCode::Interpreter, "{lookahead:?}: {}", aborted.message);
        assert!(
            aborted.trace.public_nodes() == [subject.clone()],
            "{lookahead:?}: the failure trace is [P]"
        );
        let published = reply(&exploration);
        assert!(published.success.is_empty(), "{lookahead:?}: `success` is empty");
        let [entry] = published.failure.as_slice() else {
            panic!("{lookahead:?}: `failure` holds one trace");
        };
        let [input, coded] = entry.as_slice() else {
            panic!("{lookahead:?}: the failure entry is [P, [code, message]]");
        };
        assert!(*input == subject, "{lookahead:?}: the entry starts with the subject");
        let pair: &[Par] = exact_list(coded).expect("the code and the message are a list");
        let code = match pair {
            [code, _message] => exact_expr(code),
            _ => panic!("{lookahead:?}: the last node is [code, message]"),
        };
        assert!(
            matches!(code, Some(ExprInstance::GInt(value)) if *value == ErrorCode::Interpreter.as_i64()),
            "{lookahead:?}: the code is the interpreter code"
        );
    }
}

// ── law 7 ──────────────────────────────────────────────────────────────────

/// Check law 7 on [`CASES`] generated programs. Returns the number of spliced
/// traces that took a step after the cut, and the number of cases whose
/// traces differ byte for byte before fresh names are numbered.
async fn check_composition(fresh: bool, names: Names) -> (usize, usize) {
    let sandbox = funded_sandbox().await;
    let mut runner = TestRunner::deterministic();
    let strategy = (host_program(fresh), 0u64..=2, 0u64..=2);
    let mut extended = 0;
    let mut renamed = 0;
    for case in 0..CASES {
        let (components, bound, extra) = strategy
            .new_tree(&mut runner)
            .expect("composition strategy")
            .current();
        let source = render(&components);
        let program = compile(&source);
        let direct = reply(&explore(&sandbox, program.clone(), seed(case, 0), bound + extra).await);
        let first = reply(&explore(&sandbox, program, seed(case, 0), bound).await);
        let (spliced, longer) = continue_each(&sandbox, &first, extra, case).await;
        extended += longer;
        let direct_success = canonical_set(&direct.success, names);
        let spliced_success = canonical_set(&spliced.success, names);
        assert!(
            direct_success == spliced_success,
            "case {case}, `{source}`: `success` of [{bound} + {extra}] has {} traces, the \
             continuation has {}",
            direct_success.len(),
            spliced_success.len()
        );
        assert!(
            canonical_set(&direct.failure, names) == canonical_set(&spliced.failure, names),
            "case {case}, `{source}`: `failure` of [{bound} + {extra}]"
        );
        renamed += usize::from(
            canonical_set(&direct.success, Names::Exact)
                != canonical_set(&spliced.success, Names::Exact),
        );
    }
    (extended, renamed)
}

/// Law 7, `continuation_law`, on host programs that mint no name.
///
/// `[n + k]` gives the same `success` and `failure` traces as `[n]` followed
/// by `[k]` from the last node of each `success` trace of `[n]`, with each
/// continued trace `u` spliced as `t ++ u[2..]`. The first two nodes of `u`
/// are the submitted last node and its saturation, and the splice drops them.
/// A finished trace continues with no step, and a failure passes through.
#[tokio::test]
async fn generated_host_continuation_composes() {
    let (extended, _) = check_composition(false, Names::Exact).await;
    assert!(extended > 0, "some continued trace took a step after the cut");
}

/// Law 7 when receive bodies run `new` after the cut.
///
/// A continued run mints other names than the direct run, so the comparison
/// numbers each name by its first occurrence in its trace. The cases that
/// differ byte for byte show that the numbering had names to remove.
#[tokio::test]
async fn generated_host_continuation_composes_up_to_fresh_names() {
    let (extended, renamed) = check_composition(true, Names::UpToFreshNames).await;
    assert!(extended > 0, "some continued trace took a step after the cut");
    assert!(renamed > 0, "some continued trace minted a name after the cut");
}

/// The re-rooting hypothesis of law 7: `saturate (view f) = inl f`.
///
/// For each node `t_i`, `i ≥ 1`, of each `success` trace, `[0]` on `t_i` gives
/// the one trace `[t_i, t_i]`: the submitted state, then its saturation, which
/// denotes the same configuration. Saturation stages the sends and receives of
/// a reified state and fires nothing. A reified state has no top-level `new`,
/// so the saturation mints no name. The saturation gets new random states, so
/// two data or two receives on one channel can change places, and the
/// comparison sorts the components of each node (see the module header).
#[tokio::test]
async fn generated_reified_state_reroots_to_itself() {
    let sandbox = funded_sandbox().await;
    let mut runner = TestRunner::deterministic();
    let strategy = host_program(true);
    let mut rerooted = 0;
    for case in 0..CASES {
        let source = render(
            &strategy
                .new_tree(&mut runner)
                .expect("host program strategy")
                .current(),
        );
        let explored = reply(&explore(&sandbox, compile(&source), seed(case, 0), 3).await);
        let mut states: BTreeMap<Vec<u8>, Par> = BTreeMap::new();
        for trace in explored.success.iter() {
            for state in trace.iter().skip(1) {
                states
                    .entry(state.encode_to_vec())
                    .or_insert_with(|| state.clone());
            }
        }
        for (index, state) in states.into_values().enumerate() {
            let zero = reply(&explore(&sandbox, state.clone(), seed(case, index + 1), 0).await);
            assert!(zero.failure.is_empty(), "case {case}, `{source}`: a reified state saturates");
            let [trace] = zero.success.as_slice() else {
                panic!("case {case}, `{source}`: [0] returns one trace");
            };
            let [submitted, saturated] = trace.as_slice() else {
                panic!("case {case}, `{source}`: [0] returns a trace of two nodes");
            };
            assert!(
                *submitted == state,
                "case {case}, `{source}`: the first node is the submitted state"
            );
            assert!(
                canonical_trace(std::slice::from_ref(saturated), Names::Exact)
                    == canonical_trace(std::slice::from_ref(&state), Names::Exact),
                "case {case}, `{source}`: the saturation denotes the submitted state"
            );
            rerooted += 1;
        }
    }
    assert!(rerooted > CASES, "every case re-rooted the states of its traces");
}

/// The internal resume of a retained branch and the public continuation of its
/// last node give the same traces.
///
/// A branch that `[n]` cuts short keeps its exact state host-side, in its
/// [`ResumableBranch`]. Resuming it for `k` more steps gives the traces of
/// `[k]` from the last node of its running trace, spliced as `t ++ u[2..]`, up
/// to the names minted after the cut and to the order of the components on one
/// channel: the resume keeps the random state of every datum and continuation,
/// and the reified last node cannot.
#[tokio::test]
async fn continuation_matches_handle_resume_up_to_fresh_names() {
    let sandbox = funded_sandbox().await;
    let mut runner = TestRunner::deterministic();
    let strategy = (host_program(true), 0u64..=2, 1u64..=2);
    let mut resumed_branches = 0;
    let mut renamed = 0;
    for case in 0..CASES {
        let (components, bound, extra) = strategy
            .new_tree(&mut runner)
            .expect("resume strategy")
            .current();
        let source = render(&components);
        let first = explore(&sandbox, compile(&source), seed(case, 0), bound).await;
        for (index, leaf) in first.truncated.iter().enumerate() {
            let entry = running_entry(leaf).expect("a running host branch reifies");
            let trace = exact_list(&entry)
                .expect("a running entry is a list")
                .to_vec();
            let last = trace.last().expect("a running trace is never empty");
            let resumed = reply(
                &Explorer::with_mode(&sandbox, TraceMode::EveryTrace)
                    .resume(std::slice::from_ref(&leaf.branch), Lookahead::Steps(extra))
                    .await
                    .expect("a retained host branch resumes"),
            );
            let continuation =
                reply(&explore(&sandbox, last.clone(), seed(case, index + 1), extra).await);
            let spliced = splice_reply(&trace, last, &continuation);
            assert!(
                canonical_set(&resumed.success, Names::UpToFreshNames)
                    == canonical_set(&spliced.success, Names::UpToFreshNames),
                "case {case}, `{source}`: `success` of the resume of branch {index} by [{extra}]"
            );
            assert!(
                canonical_set(&resumed.failure, Names::UpToFreshNames)
                    == canonical_set(&spliced.failure, Names::UpToFreshNames),
                "case {case}, `{source}`: `failure` of the resume of branch {index} by [{extra}]"
            );
            resumed_branches += 1;
            renamed += usize::from(
                canonical_set(&resumed.success, Names::Exact)
                    != canonical_set(&spliced.success, Names::Exact),
            );
        }
    }
    assert!(resumed_branches > 0, "some case cut a branch short");
    assert!(renamed > 0, "some resumed branch minted a name after the cut");
}

// ── the metering law ───────────────────────────────────────────────────────

/// The units that `sandbox` has spent: one per COMM fired.
fn consumed(sandbox: &SpeculativeSandbox) -> i64 {
    sandbox.consumed().value
}

/// What `[bound + extra]` spends, what `[bound]` spends, and what `[extra]`
/// spends from the last node of each `[bound]` branch and of each distinct
/// `success` trace of the `[bound]` reply.
struct Consumption {
    direct: i64,
    first: i64,
    per_branch: i64,
    per_trace: i64,
    branches: usize,
    traces: usize,
}

async fn consumption(
    sandbox: &SpeculativeSandbox,
    program: Par,
    bound: u64,
    extra: u64,
    case: usize,
) -> Consumption {
    let before = consumed(sandbox);
    explore(sandbox, program.clone(), seed(case, 0), bound + extra).await;
    let direct = consumed(sandbox) - before;

    let before = consumed(sandbox);
    let first = explore(sandbox, program, seed(case, 0), bound).await;
    let first_spent = consumed(sandbox) - before;

    let mut lasts = Vec::with_capacity(first.success.len() + first.truncated.len());
    for leaf in first.success.iter() {
        lasts.push(
            leaf.trace
                .public_nodes()
                .pop()
                .expect("a finished trace is never empty"),
        );
    }
    for leaf in first.truncated.iter() {
        lasts.push(
            leaf.branch
                .trace
                .public_nodes()
                .pop()
                .expect("a running trace is never empty"),
        );
    }
    let mut per_branch = 0;
    for (index, last) in lasts.iter().enumerate() {
        let before = consumed(sandbox);
        explore(sandbox, last.clone(), seed(case, index + 1), extra).await;
        per_branch += consumed(sandbox) - before;
    }

    let published = reply(&first);
    let mut per_trace = 0;
    for (index, trace) in published.success.iter().enumerate() {
        let last = trace.last().expect("a success trace is never empty");
        let before = consumed(sandbox);
        explore(sandbox, last.clone(), seed(case, index + 1), extra).await;
        per_trace += consumed(sandbox) - before;
    }

    Consumption {
        direct,
        first: first_spent,
        per_branch,
        per_trace,
        branches: lasts.len(),
        traces: published.success.len(),
    }
}

/// The metering law, per branch.
///
/// A fired COMM costs one unit and staging is free (DR-131), so
/// `[bound + extra]` spends what `[bound]` spends plus what `[extra]` spends
/// from the last node of each `[bound]` branch. The sum runs over the branches,
/// not over the distinct traces of the reply: two branches can publish equal
/// traces, and the `success` PathMap holds such a trace once. In the recorded
/// program, the two equal data on `c0` give two branches and one published
/// trace, and a sum over the published traces misses one COMM.
#[tokio::test]
async fn generated_continuation_consumption_adds_per_branch() {
    let sandbox = funded_sandbox().await;

    let recorded = consumption(
        &sandbox,
        compile(
            r#"@"c0"!(0) | @"c0"!(0) | for (_ <- @"c0") { @"c1"!(0) | for (_ <- @"c1") { Nil } }"#,
        ),
        1,
        1,
        CASES,
    )
    .await;
    assert_eq!(
        (recorded.branches, recorded.traces),
        (2, 1),
        "two branches of [1] publish one trace"
    );
    assert_eq!(
        recorded.direct,
        recorded.first + recorded.per_branch,
        "[2] spends [1] plus [1] from each branch"
    );
    assert!(
        recorded.first + recorded.per_trace < recorded.direct,
        "a sum over the published traces misses the second branch"
    );

    let mut runner = TestRunner::deterministic();
    let strategy = (host_program(true), 0u64..=2, 0u64..=2);
    let mut continued = 0;
    for case in 0..CASES {
        let (components, bound, extra) = strategy
            .new_tree(&mut runner)
            .expect("metering strategy")
            .current();
        let source = render(&components);
        let spent = consumption(&sandbox, compile(&source), bound, extra, case).await;
        assert_eq!(
            spent.direct,
            spent.first + spent.per_branch,
            "case {case}, `{source}`: [{bound} + {extra}] spends [{bound}] plus [{extra}] from \
             each branch"
        );
        continued += usize::from(spent.per_branch > 0);
    }
    assert!(continued > 0, "some continuation fired a COMM");
}
