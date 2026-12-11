//! Tests of the administrative closure of the lookahead sandbox (design
//! report 27 section 5.1, record 14845).
//!
//! A latent installed FLT lowers to a trampoline: a request to the construct
//! or the pattern service and a receive on the private reply name of the
//! request. [`SpeculativeSandbox::administrative_closure`] (settle in report 27) fires
//! the service rendezvous and
//! the confined reply with no trace step (owner rule OQ10 (a)). The law is
//! `confined_admin_closure_preserves_traces` of
//! `formal/rocq/runtime_grammar/theories/LookaheadLatentActivation.v`.

use super::*;
use crate::language_install::tests::tiny_runtime_fixture;
use crate::language_install::{
    encode_flt_construct_call, language_runtime_definitions, language_sandbox_definitions,
    LANGUAGE_CAPABILITY_ABI_CURRENT, LANGUAGE_FLT_CONSTRUCT_ABI_V1, LANGUAGE_FLT_PATTERN_ABI_V1,
};
use crate::speculation::search::{Explorer, Lookahead, TraceMode};
use mettail_grammar_core::RuntimeTemplatePiece;
use mettail_languages::rholang::Proc;
use mettail_rholang_codegen::{
    LANGUAGE_FLT_CONSTRUCT_BAND, LANGUAGE_FLT_PATTERN_BAND, LANGUAGE_INSTALL_BAND,
};
use models::rhoapi::ReceiveBind;
use models::rust::rholang::implicits::GPrivateBuilder;
use models::rust::utils::{
    new_freevar_par, new_gint_par, new_gstring_par, new_receive_par, new_send_par,
};
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::TestRunner;
use rholang::rust::interpreter::accounting::cost_accounting::CostAccounting;
use rspace_plus_plus::rspace::hot_store::shard_of;

pub(super) fn seed(case: u64) -> Blake2b512Random {
    let mut bytes = [0u8; 128];
    bytes[..8].copy_from_slice(&case.to_le_bytes());
    Blake2b512Random::create_from_bytes(&bytes)
}

pub(super) fn int(value: i64) -> Par {
    new_gint_par(value, Vec::new(), false)
}

pub(super) fn public(name: &str) -> Par {
    new_gstring_par(name.into(), Vec::new(), false)
}

pub(super) fn send(channel: Par, datum: Par) -> Par {
    new_send_par(channel, vec![datum], false, Vec::new(), false, Vec::new(), false)
}

/// `for (_ <- channel) { body }`, linear, with one bind.
pub(super) fn receive(channel: Par, body: Par) -> Par {
    new_receive_par(
        vec![ReceiveBind {
            patterns: vec![new_freevar_par(0, Vec::new())],
            source: Some(channel),
            free_count: 1,
            ..ReceiveBind::default()
        }],
        body,
        false,
        false,
        1,
        Vec::new(),
        false,
        Vec::new(),
        false,
    )
}

fn construct_channel() -> Par {
    LANGUAGE_FLT_CONSTRUCT_BAND.channel(0, LANGUAGE_FLT_CONSTRUCT_ABI_V1)
}

fn pattern_channel() -> Par {
    LANGUAGE_FLT_PATTERN_BAND.channel(0, LANGUAGE_FLT_PATTERN_ABI_V1)
}

/// A construct trampoline as the lowering makes it: a request for the `Tiny`
/// term `0` on the construct channel, and a receive on its private reply
/// name whose body sends `index` on `OUT`. It also returns the reply name.
fn trampoline(handle: &Par, index: i64) -> (Par, Par) {
    let reply = GPrivateBuilder::new_par_from_string(format!("closure-reply-{index}"));
    let request = encode_flt_construct_call(
        handle.clone(),
        &[RuntimeTemplatePiece::Text("0".into())],
        &[],
        "Expr",
        &BTreeMap::new(),
        reply.clone(),
    );
    let program = send(construct_channel(), request)
        .append(receive(reply.clone(), send(public("OUT"), int(index))));
    (program, reply)
}

/// The Rholang `source`, parsed and lowered.
pub(super) fn lowered(source: &str) -> Par {
    let proc = Proc::parse_via_wpda(source).expect("the test source parses");
    crate::rholang_ast::lower_rholang_proc(&proc).expect("the test source lowers")
}

/// A funded standalone sandbox with the construct and pattern services of
/// `runtime`.
pub(super) async fn language_sandbox(runtime: &Arc<RholangLanguageRuntime>) -> SpeculativeSandbox {
    let sandbox = SpeculativeSandbox::with_language_services(Arc::clone(runtime), Vec::new(), true)
        .await
        .expect("a sandbox with the language services");
    let budget = CostAccounting::empty_cost();
    budget.set(Cost::create(100_000_000, "administrative closure tests"));
    sandbox
        .fund_from_standalone(&budget)
        .expect("fund the standalone sandbox");
    sandbox
}

/// The data on the public channel `name` in `state`.
fn data_on(state: &SpeculativeState, name: &str) -> Vec<Par> {
    let channel = public(name);
    state.data[shard_of(&channel)]
        .get(&channel)
        .map(|data| {
            data.iter()
                .flat_map(|datum| datum.a.pars.iter().cloned())
                .collect()
        })
        .unwrap_or_default()
}

/// The body of a latent FLT runs in the sandbox as in ordinary evaluation.
/// Before record 14845 the sandbox had no construct service, so the
/// trampoline stalled and `DONE` stayed empty.
#[tokio::test]
async fn latent_flt_body_runs_like_ordinary_evaluation() {
    mettail_runtime::clear_var_cache();
    let (runtime, handle) = tiny_runtime_fixture();
    let program = lowered(r#"for(lambda <- @"HANDLE"){ lambda:Expr`0` | @"DONE"!(1) }"#)
        .append(send(public("HANDLE"), handle));
    let ordinary = crate::run::run_normalized_par_with_definitions_and_read_par_channels(
        &program,
        language_runtime_definitions(Arc::clone(&runtime)),
        &["DONE"],
    )
    .await
    .expect("ordinary evaluation runs the latent body");
    assert_eq!(ordinary.get("DONE"), Some(&vec![int(1)]));

    let sandbox = language_sandbox(&runtime).await;
    sandbox
        .saturate(program, seed(0))
        .await
        .expect("saturate the program");
    let enabled = sandbox.enabled().expect("E(S)");
    assert_eq!(enabled.len(), 1, "the HANDLE COMM is the only host step");
    sandbox
        .fire(enabled[0].clone())
        .await
        .expect("fire the HANDLE COMM");
    assert_eq!(Some(&data_on(&sandbox.snapshot(), "DONE")), ordinary.get("DONE"));
    assert!(
        sandbox.enabled().expect("E(S)").is_empty(),
        "the administrative closure ran the trampoline"
    );
}

/// The construct COMM and the reply COMM of a trampoline are administrative
/// reduction (owner rule OQ10 (a)). The lookahead trace has the HANDLE COMM
/// only, and the sandbox budget meters both closure COMMs.
#[tokio::test]
async fn construct_and_reply_are_not_trace_steps() {
    mettail_runtime::clear_var_cache();
    let (runtime, handle) = tiny_runtime_fixture();
    let program = lowered(r#"for(lambda <- @"HANDLE"){ @"OUT"!(lambda:Expr`0`) }"#)
        .append(send(public("HANDLE"), handle.clone()));
    let ordinary = crate::run::run_normalized_par_with_definitions_and_read_par_channels(
        &program,
        language_runtime_definitions(Arc::clone(&runtime)),
        &["OUT"],
    )
    .await
    .expect("ordinary evaluation constructs the FLT");
    let sandbox = language_sandbox(&runtime).await;
    let exploration = Explorer::with_mode(&sandbox, TraceMode::EveryTrace)
        .explore(program, seed(0), Lookahead::Unbounded)
        .await
        .expect("explore the program");
    assert_eq!(exploration.success.len(), 1);
    let leaf = &exploration.success[0];
    assert_eq!(leaf.trace.len(), 1, "the HANDLE COMM is the only trace step");
    assert_eq!(Some(&data_on(&leaf.state, "OUT")), ordinary.get("OUT"));

    let (trampoline, reply) = trampoline(&handle, 1);
    let sandbox = language_sandbox(&runtime).await;
    sandbox
        .runtime
        .inj(trampoline, Env::new(), seed(1))
        .await
        .expect("inject the trampoline");
    let before = sandbox.consumed().value;
    let report = sandbox
        .administrative_closure()
        .await
        .expect("run the administrative closure");
    assert_eq!(report.comms, 2, "the construct COMM and the reply COMM");
    assert_eq!(report.replies, vec![ServiceReply { reply, handle, category: "Expr".into() }]);
    assert!(sandbox.consumed().value > before, "the closure COMMs are metered");
    assert!(sandbox.enabled().expect("E(S)").is_empty());
    assert_eq!(data_on(&sandbox.snapshot(), "OUT"), vec![int(1)]);
}

/// A reply name that another process holds is not confined. Its COMM stays
/// an ordinary host step.
#[tokio::test]
async fn unconfined_reply_stays_a_host_step() {
    mettail_runtime::clear_var_cache();
    let (runtime, handle) = tiny_runtime_fixture();
    let (trampoline, reply) = trampoline(&handle, 1);
    let sandbox = language_sandbox(&runtime).await;
    sandbox
        .saturate(trampoline.append(send(public("LEAK"), reply.clone())), seed(0))
        .await
        .expect("saturate the program");
    let enabled = sandbox.enabled().expect("E(S)");
    assert_eq!(enabled.len(), 1);
    assert_eq!(enabled[0].channels, vec![reply], "the reply COMM is a host step");
    assert!(data_on(&sandbox.snapshot(), "OUT").is_empty());
    let step = sandbox
        .fire(enabled[0].clone())
        .await
        .expect("fire the reply COMM");
    assert!(!step.system_process);
    assert_eq!(data_on(&sandbox.snapshot(), "OUT"), vec![int(1)]);
}

/// A program receive on the construct channel blocks the administrative
/// closure (settle in report 27). The service
/// rendezvous is then not administrative, so both rendezvous on the channel
/// stay host steps.
#[tokio::test]
async fn foreign_receive_on_construct_channel_blocks_settle() {
    mettail_runtime::clear_var_cache();
    let (runtime, handle) = tiny_runtime_fixture();
    let (trampoline, _) = trampoline(&handle, 1);
    let foreign = receive(construct_channel(), send(public("FOREIGN"), int(1)));
    let sandbox = language_sandbox(&runtime).await;
    sandbox
        .saturate(trampoline.append(foreign), seed(0))
        .await
        .expect("saturate the program");
    let enabled = sandbox.enabled().expect("E(S)");
    assert_eq!(enabled.len(), 2, "the service and the foreign receive both want the request");
    assert!(enabled
        .iter()
        .all(|rendezvous| rendezvous.channels == vec![construct_channel()]));
    assert_eq!(
        sandbox
            .administrative_closure()
            .await
            .expect("run the administrative closure"),
        AdministrativeClosureReport::default()
    );
    let state = sandbox.snapshot();
    assert!(data_on(&state, "OUT").is_empty());
    assert!(data_on(&state, "FOREIGN").is_empty());
}

/// The sandbox has the construct and pattern services only. An install
/// request stays pending, as in a sandbox without services.
#[tokio::test]
async fn install_service_is_absent_in_sandbox() {
    mettail_runtime::clear_var_cache();
    let (runtime, _) = tiny_runtime_fixture();
    let channels: Vec<Par> = language_sandbox_definitions(Arc::clone(&runtime))
        .iter()
        .map(|definition| definition.fixed_channel.clone())
        .collect();
    assert_eq!(channels, vec![construct_channel(), pattern_channel()]);
    let install = LANGUAGE_INSTALL_BAND.channel(0, LANGUAGE_CAPABILITY_ABI_CURRENT);
    let sandbox = language_sandbox(&runtime).await;
    sandbox
        .saturate(send(install.clone(), int(0)), seed(0))
        .await
        .expect("saturate the install request");
    assert!(
        sandbox.enabled().expect("E(S)").is_empty(),
        "no install service consumes the request"
    );
    let state = sandbox.snapshot();
    assert_eq!(
        state.data[shard_of(&install)]
            .get(&install)
            .map_or(0, Vec::len),
        1
    );
}

/// A receive with an installed FLT pattern matches in the sandbox as in
/// ordinary evaluation (report 25 risk 3, owner rule OQ14 (a)). The
/// administrative closure runs the pattern trampoline, and the sandbox matcher
/// resolves the prepared pattern.
#[tokio::test]
async fn installed_pattern_receive_matches_in_sandbox() {
    mettail_runtime::clear_var_cache();
    let (runtime, handle) = tiny_runtime_fixture();
    let zero = runtime
        .construct_template(
            &handle,
            &[RuntimeTemplatePiece::Text("0".into())],
            &[],
            Some("Expr"),
            &BTreeMap::new(),
        )
        .expect("zero is reflected through the installed grammar");
    let program = lowered(
        r#"for(lambda <- @"HANDLE"){ for(@lambda:Expr`${x:Expr}` <- @"IN"){ @"OUT"!(x) } }"#,
    )
    .append(send(public("HANDLE"), handle))
    .append(send(public("IN"), zero.clone()));
    let ordinary = crate::run::run_normalized_par_with_language_runtime_and_read_par_channels(
        &program,
        Arc::clone(&runtime),
        &["OUT"],
    )
    .await
    .expect("ordinary evaluation matches the prepared pattern");
    assert_eq!(ordinary.get("OUT"), Some(&vec![zero]));
    let sandbox = language_sandbox(&runtime).await;
    let exploration = Explorer::with_mode(&sandbox, TraceMode::EveryTrace)
        .explore(program, seed(0), Lookahead::Unbounded)
        .await
        .expect("explore the program");
    assert_eq!(exploration.success.len(), 1);
    let leaf = &exploration.success[0];
    assert_eq!(leaf.trace.len(), 2, "the HANDLE COMM and the IN COMM");
    assert_eq!(Some(&data_on(&leaf.state, "OUT")), ordinary.get("OUT"));
    assert!(data_on(&leaf.state, "IN").is_empty());
}

/// Settle reaches one state in every firing order of the eligible
/// rendezvous (model hypothesis `administrative_diamond` of theorem
/// `confined_admin_closure_preserves_traces`).
#[tokio::test]
async fn settle_order_does_not_change_the_state() {
    mettail_runtime::clear_var_cache();
    let (runtime, handle) = tiny_runtime_fixture();
    let mut runner = TestRunner::deterministic();
    let strategy = (1i64..5, proptest::collection::vec(any::<usize>(), 0..24));
    for case in 0..16u64 {
        let (requests, picks) = strategy
            .new_tree(&mut runner)
            .expect("closure order strategy")
            .current();
        let mut program = Par::default();
        for index in 0..requests {
            program = program.append(trampoline(&handle, index).0);
        }
        let ordered = language_sandbox(&runtime).await;
        ordered
            .runtime
            .inj(program.clone(), Env::new(), seed(case))
            .await
            .expect("inject the trampolines");
        let first = ordered
            .administrative_closure()
            .await
            .expect("close in E(S) order");
        let shuffled = language_sandbox(&runtime).await;
        shuffled
            .runtime
            .inj(program, Env::new(), seed(case))
            .await
            .expect("inject the trampolines");
        let mut choices = picks.into_iter();
        let other = shuffled
            .administrative_closure_by(|count| choices.next().unwrap_or(0) % count)
            .await
            .expect("close in another order");
        let expected = usize::try_from(requests).expect("a small request count");
        assert_eq!(first.comms, 2 * expected, "case {case}");
        assert_eq!(other.comms, first.comms, "case {case}");
        assert_eq!(other.replies.len(), first.replies.len(), "case {case}");
        assert!(
            other
                .replies
                .iter()
                .all(|reply| first.replies.contains(reply)),
            "case {case}"
        );
        assert_eq!(
            content_fingerprint_digest(&ordered.snapshot()),
            content_fingerprint_digest(&shuffled.snapshot()),
            "case {case}"
        );
        assert_eq!(data_on(&ordered.snapshot(), "OUT").len(), expected, "case {case}");
    }
}
