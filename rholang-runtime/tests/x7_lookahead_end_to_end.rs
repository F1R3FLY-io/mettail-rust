//! # X7 — ★★ `[*]` END TO END: the acceptance program
//!
//! The two halves of the lookahead feature were built and measured separately — the SURFACE
//! (`x5_lookahead_lowering.rs`: `x!(P)[*] ⟿ @"^spec-all-v2"!([2, ⟦P⟧, bindings], x)`, and the
//! fail-closed resting request when nothing serves it) and the ENGINE (`s2_lookahead_service.rs`:
// Changed by the merge of feature/cost-accounted-rho: was "`LookaheadService::serve` over a
// genuine tuplespace conflict). Neither of them makes a". The s2 engine tests now take the
// standalone path, because the node refuses a resting commit outside CostV2.
//! `LookaheadService::serve_local` over a genuine tuplespace conflict). Neither of them makes a
//! lookahead in a running program *do* anything. This file is the bolt, and its central cell is
//! the acceptance program:
//!
//! ```text
//! @"^spec-all"!(lambda:Term`plus two three`, "results") |
//! @"^spec-all"!(lambda:Term`mult two three`, "results") |
//! for(@lambda:Term`lam f. lam x. ${body}` <- @"results") { @"OUT"!(lambda:Term`${body}`) }
//! ```
//!
//! The λ cells write the request channels of the explicit bare API (`^spec-all`, `^spec-n`)
//! by hand. That API delivers one bare term per quiescent branch, which an ordinary FLT receive
//! matches verbatim. The surface `x!(P)[*]` is the FIPS request instead: it delivers ONE datum
//! with the two PathMap names `(success, failure)`
//! ([`surface_lookahead_delivers_one_fips_pair`]).
//!
//! ★ **The payloads on `@"results"` are normal forms the MACHINE computed.** Nothing in the
//! source spells out a Church numeral; `plus 2 3` and `mult 2 3` are β-reduced inside a
//! speculative sandbox, one enumerated COMM at a time, and the results arrive on `@"results"`
//! *because the lookahead drove them*. A demo whose inputs are transcribed constants proves
//! nothing about the machine, which is exactly why `demos/flt-lambda-lab/04-desk.rho` — whose
//! three numerals ARE transcribed — is not this.
//!
//! ## What each cell holds down
//!
//! | cell | the thing that would otherwise be silently wrong |
//! |---|---|
//! | [`the_acceptance_program_runs`] | the whole bolt: request → server → engine → reply → an ordinary FLT receive, in ONE round |
//! | [`both_delivery_forms_are_published`] | the bare term AND the trace-keyed provenance AND the FIPS collections — "both forms are wanted, this is not either/or" |
//! | [`two_independent_lookaheads_do_not_collide`] | one installed continuation serves `n` requests; two requests in one program deliver two different answers |
//! | [`a_bounded_lookahead_truncates_and_says_so`] | a bare `^spec-n` request publishes a resumable handle rather than an empty answer |
//! | [`surface_lookahead_delivers_one_fips_pair`] | the surface `x!(P)[*]` delivers one `(success, failure)` datum, not bare terms |
//! | [`an_unregistered_guest_is_refused_loudly`] | ★ a foreign subject with no evaluator is a typed refusal, NOT an inert exploration that hands the subject back as a "normal form" |
//! | [`omega_reports_the_guest_evaluator_giving_up`] | a branch that reached quiescence WITHOUT computing is a trace-keyed FAILURE, not silence |
//! | [`installing_the_server_changes_nothing_a_lookahead_free_program_observes`] | ★ the server is INERT for a program that contains no `[*]` — two installed continuations on channels nothing sends to |
#![cfg(all(feature = "rholang-runtime", feature = "lambda-runtime"))]

use std::collections::HashMap;
use std::sync::Arc;

use mettail_languages::lambda::LambdaLanguage;
use mettail_languages::rholang::Proc;
use mettail_rholang_codegen::drive_fuel_channel;
use mettail_rholang_codegen::{
    lower_language_def, plan_rho_default_backend, reconstruct_language_def,
    suggest_rejected_rule_dispositions, FltRegistry, FltResolve, RhoCoverageEvidence,
    RhoDefaultBackendRequirements, RhoGuardCoverageEvidence,
};
use mettail_rholang_runtime::lookahead::{
    SPEC_ALL_CHANNEL, SPEC_DELIVERY_CHANNEL, SPEC_ERR_CHANNEL, SPEC_FAILURE_CHANNEL,
    SPEC_LEAF_CHANNEL, SPEC_REQUEST_CHANNELS, SPEC_SUCCESS_CHANNEL, SPEC_TRUNCATED_CHANNEL,
};
use mettail_rholang_runtime::run_normalized_par_with_standalone_lookahead_engine;
use mettail_rholang_runtime::speculation::search::ErrorCode;
use mettail_rholang_runtime::speculation::server::{LookaheadEngine, SpeculationGuest};
use mettail_rholang_runtime::{
    lower_rholang_proc_with_resolver, par_as_runtime_observation_value,
    run_normalized_par_with_lookahead_engine, PlannedRhoBackend,
};
use mettail_runtime::{clear_var_cache, Language, RuntimeObservationValue};
use models::rhoapi::Par;

// ══════════════════════════════════════════════════════════════════════════
// The λ terms, spelled out ONCE — as SOURCE, never as an expected answer
// ══════════════════════════════════════════════════════════════════════════

/// `plus ≡ λm.λn.λf.λx. m f (n f x)` applied to the Church numerals 2 and 3.
const PLUS_TWO_THREE: &str = "lambda:Term`((lam m. lam n. lam f. lam x. ((m, f), ((n, f), x)), \
                              lam f. lam x. (f, (f, x))), lam f. lam x. (f, (f, (f, x))))`";

/// `mult ≡ λm.λn.λf. m (n f)` applied to the Church numerals 2 and 3.
const MULT_TWO_THREE: &str =
    "lambda:Term`((lam m. lam n. lam f. (m, (n, f)), lam f. lam x. (f, (f, x))), \
                              lam f. lam x. (f, (f, (f, x))))`";

/// `Ω ≡ (λx. x x) (λx. x x)` — one β step takes it to itself, forever.
const OMEGA: &str = "lambda:Term`(lam x. (x, x), lam x. (x, x))`";

// ══════════════════════════════════════════════════════════════════════════
// Harness
// ══════════════════════════════════════════════════════════════════════════

fn lambda_backend() -> (PlannedRhoBackend, String) {
    let source = LambdaLanguage
        .metadata()
        .definition_source()
        .expect("generated LambdaLanguage must expose its definition_source");
    let def = reconstruct_language_def(source)
        .expect("LambdaLanguage definition_source must reconstruct as a LanguageDef");
    let lowering = lower_language_def(&def);
    let requirements = RhoDefaultBackendRequirements {
        coverage: RhoCoverageEvidence::CoveredRejectedRules(suggest_rejected_rule_dispositions(
            &def, &lowering,
        )),
        guard_coverage: RhoGuardCoverageEvidence::NoGuardObligations,
    };
    let plan = plan_rho_default_backend(&def, requirements)
        .expect("production Lambda must plan its Rho-default backend");
    let fingerprint = plan.definition_fingerprint().to_string();
    (PlannedRhoBackend::from_plan(plan), fingerprint)
}

/// The Lambda guest installed into the interpreter's lookahead engine: its in-Rho receiver
/// network plus the seed constructor that starts its quiescence driver.
fn lambda_guest() -> SpeculationGuest {
    let (backend, fingerprint) = lambda_backend();
    let prelude = backend
        .plan()
        .installed_rho_net_program_par()
        .expect("the installed Lambda Rho-net program must lower");
    SpeculationGuest::driven(fingerprint, prelude)
}

/// The engine the `rholang` interpreter installs: the Lambda guest, driven by its own in-Rho
/// quiescence driver inside every speculative sandbox.
fn lambda_engine() -> LookaheadEngine {
    LookaheadEngine::new().with_guest(lambda_guest())
}

fn guest_resolver() -> Arc<dyn FltResolve> {
    Arc::new(FltRegistry::new().with_guest("lambda", Box::new(LambdaLanguage)))
}

fn lower(source: &str) -> Par {
    clear_var_cache();
    let proc = Proc::parse_via_wpda(source)
        .unwrap_or_else(|err| panic!("X7 source must parse: {source}\n{err}"));
    lower_rholang_proc_with_resolver(&proc, guest_resolver())
        .unwrap_or_else(|err| panic!("X7 source must lower: {source}\n{err:?}"))
}

/// Every channel a lookahead-bearing run has anything to say on, every request channel
/// included.
fn observed() -> Vec<&'static str> {
    let mut channels = Vec::with_capacity(7 + SPEC_REQUEST_CHANNELS.len());
    channels.extend_from_slice(&[
        "OUT",
        "results",
        SPEC_SUCCESS_CHANNEL,
        SPEC_FAILURE_CHANNEL,
        SPEC_TRUNCATED_CHANNEL,
        SPEC_ERR_CHANNEL,
        SPEC_DELIVERY_CHANNEL,
    ]);
    channels.extend_from_slice(SPEC_REQUEST_CHANNELS);
    channels
}

async fn run(source: &str) -> HashMap<String, Vec<Par>> {
    let program = lower(source);
    let engine = lambda_engine();
    // Changed by the merge of feature/cost-accounted-rho: the node now refuses a resting
    // commit in a space that is not CostV2 (rspace++ `ops_resting.rs`), so a `[*]`
    // exploration that fires a COMM takes the standalone path. The call was
    // `run_normalized_par_with_lookahead_engine(`.
    let rest = run_normalized_par_with_standalone_lookahead_engine(&program, &engine, &observed())
        .await
        .expect("the lookahead-bearing program must run to rest");
    for channel in observed() {
        let count = rest.get(channel).map(Vec::len).unwrap_or_default();
        if count > 0 {
            eprintln!("[X7] {channel} ← {count} datum(a)");
        }
    }
    rest
}

fn on<'rest>(rest: &'rest HashMap<String, Vec<Par>>, channel: &str) -> &'rest [Par] {
    rest.get(channel).map(Vec::as_slice).unwrap_or_default()
}

/// The DECODED observation values on a channel, sorted so a comparison is over the multiset.
fn decoded(rest: &HashMap<String, Vec<Par>>, channel: &str) -> Vec<String> {
    let mut rendered: Vec<String> = on(rest, channel)
        .iter()
        .map(|par| match par_as_runtime_observation_value(par) {
            Some(value) => format!("{value:?}"),
            None => "<undecodable>".to_string(),
        })
        .collect();
    rendered.sort();
    rendered
}

/// How deeply a decoded Church-numeral BODY nests `App` — i.e. which numeral it is.
///
/// The acceptance program republishes the λ-term's *body* (`lam f. lam x. ${body}`), so `n`
/// applications of `f` to `x` is the numeral `n`.
fn application_depth(rendered: &str) -> usize {
    rendered.matches("constructor: \"App\"").count()
}

/// The request channels must be EMPTY: a request still resting means nothing served it, and
/// `crate::lookahead::unserved_requests` exists to make exactly that loud.
fn assert_every_request_was_served(rest: &HashMap<String, Vec<Par>>) {
    for channel in SPEC_REQUEST_CHANNELS {
        assert!(
            on(rest, channel).is_empty(),
            "★ a lookahead request RESTED on {channel}: nothing served it. {:?}",
            on(rest, channel)
        );
    }
    assert!(
        on(rest, SPEC_ERR_CHANNEL).is_empty(),
        "the engine reported a request-level refusal: {:?}",
        on(rest, SPEC_ERR_CHANNEL)
    );
}

// ══════════════════════════════════════════════════════════════════════════
// ★★ THE ACCEPTANCE PROGRAM
// ══════════════════════════════════════════════════════════════════════════

/// ★★ Two bare `^spec-all` requests and one collecting FLT receive, in one program, in one
/// round.
///
/// The receive's pattern `lambda\`lam f. lam x. ${body}\`` is an ORDINARY Foreign Language
/// Term pattern — nothing about it knows a speculation produced the datum it matched. That is
/// the point of the bare API putting the bare terminal term on the reply channel rather than a
/// tuple: a program filters over values the machine computed with the same syntax it filters
/// over values someone sent.
#[tokio::test]
async fn the_acceptance_program_runs() {
    let rest = run(&format!(
        r#"@"^spec-all"!({PLUS_TWO_THREE}, "results") |
           @"^spec-all"!({MULT_TWO_THREE}, "results") |
           for(@lambda:Term`lam f. lam x. ${{body}}` <- @"results") {{ @"OUT"!(lambda:Term`${{body}}`) }}"#
    ))
    .await;

    assert_every_request_was_served(&rest);

    let out = decoded(&rest, "OUT");
    for (index, value) in out.iter().enumerate() {
        eprintln!("[X7] OUT[{index}] depth={} {value}", application_depth(value));
    }
    let leftover = decoded(&rest, "results");
    for (index, value) in leftover.iter().enumerate() {
        eprintln!("[X7] results[{index}] depth={} (unconsumed)", application_depth(value));
    }

    // ONE receive consumes ONE datum; the other speculative result is left resting, exactly
    // as it would be for two ordinary sends.
    assert_eq!(out.len(), 1, "the single `for` consumes one delivered normal form: {out:?}");
    assert_eq!(
        leftover.len(),
        1,
        "…and the other speculative result rests, unconsumed: {leftover:?}"
    );

    // ★ THE MEASUREMENT: the two delivered values are the Church numerals 5 (`plus 2 3`) and
    // 6 (`mult 2 3`), each read as the nesting depth of the republished BODY. Nothing in the
    // source spells either of them out.
    let mut depths: Vec<usize> = out
        .iter()
        .chain(leftover.iter())
        .map(|value| application_depth(value))
        .collect();
    depths.sort();
    assert_eq!(
        depths,
        vec![5, 6],
        "★ the machine must have COMPUTED `plus 2 3` = 5 and `mult 2 3` = 6 — the two \
         payloads on @\"results\" are normal forms `[*]` drove, not literals. Got {out:?} / \
         {leftover:?}"
    );
}

// ══════════════════════════════════════════════════════════════════════════
// Both delivery forms
// ══════════════════════════════════════════════════════════════════════════

/// ★ The bare term on `x`, the trace-keyed provenance on the companion channels, AND the
/// FIPS's own three collections — from one exploration. Both forms are wanted.
#[tokio::test]
async fn both_delivery_forms_are_published() {
    let rest = run(&format!(r#"@"^spec-all"!({PLUS_TWO_THREE}, "results")"#)).await;
    assert_every_request_was_served(&rest);

    // 1. The bare terminal term, on the send's own channel.
    let reply = on(&rest, "results");
    assert_eq!(reply.len(), 1, "λ is confluent: one branch, one bare term");
    assert_eq!(
        application_depth(&decoded(&rest, "results")[0]),
        5,
        "and it is the computed Church numeral 5"
    );

    // 2. The trace-keyed provenance: `[trace, terms]` per success branch. The trace is the
    // complete root-to-leaf PROCESS/configuration path; digests name resumable paths but never
    // replace the path's nodes.
    use models::rhoapi::expr::ExprInstance;
    let success = on(&rest, SPEC_SUCCESS_CHANNEL);
    assert_eq!(success.len(), 1, "one provenance datum per success branch");
    let Some(ExprInstance::EListBody(entry)) = success[0]
        .exprs
        .first()
        .and_then(|expr| expr.expr_instance.as_ref())
    else {
        panic!("a provenance datum must be an EList, got {:?}", success[0]);
    };
    assert_eq!(entry.ps.len(), 2, "[trace, term]");
    let Some(ExprInstance::EListBody(trace)) = entry.ps[0]
        .exprs
        .first()
        .and_then(|expr| expr.expr_instance.as_ref())
    else {
        panic!("the trace must be an EList of process/configuration nodes");
    };
    assert!(
        trace.ps.len() > 2,
        "this reducing guest trace must contain successor configurations after the submitted \
         input and saturated initial configuration"
    );
    let guest = lambda_guest();
    let submitted = guest
        .prelude()
        .clone()
        .append(guest.seed(lower(PLUS_TWO_THREE), SPEC_LEAF_CHANNEL));
    assert!(
        trace.ps.first() == Some(&submitted),
        "the first provenance node must be the exact submitted guest program: installed \
         receiver network in parallel with the evaluator seed"
    );
    eprintln!(
        "[X7] the success branch's trace is {} process/configuration node(s) long",
        trace.ps.len()
    );
    let Some(ExprInstance::EListBody(projected_terms)) = entry.ps[1]
        .exprs
        .first()
        .and_then(|expr| expr.expr_instance.as_ref())
    else {
        panic!("the success report's second element must be its projected-term list");
    };
    assert_eq!(
        projected_terms.ps, reply,
        "the provenance report and bare reply must carry the same term"
    );
    let leaf_channel =
        models::rust::utils::new_gstring_par(SPEC_LEAF_CHANNEL.to_string(), Vec::new(), false);
    let terminal_terms: Vec<Par> = trace
        .ps
        .last()
        .expect("a complete trace has a terminal configuration")
        .sends
        .iter()
        .filter(|send| send.chan.as_ref() == Some(&leaf_channel))
        .flat_map(|send| send.data.iter().cloned())
        .collect();
    assert_eq!(
        terminal_terms, reply,
        "the trace's final node must be the terminal configuration from which the guest \
         projection reads the bare reply"
    );

    // 3. The FIPS's own three set-mode PathMap collections, as one datum:
    // `[success, truncated, failure]`.
    let delivery = on(&rest, SPEC_DELIVERY_CHANNEL);
    assert_eq!(delivery.len(), 1, "one collection triple per served request");
    let Some(ExprInstance::EListBody(collections)) = delivery[0]
        .exprs
        .first()
        .and_then(|expr| expr.expr_instance.as_ref())
    else {
        panic!("the delivery datum must be an EList, got {:?}", delivery[0]);
    };
    assert_eq!(collections.ps.len(), 3, "[success, truncated, failure]");
    let Some(ExprInstance::EPathmapBody(fips_success)) = collections.ps[0]
        .exprs
        .first()
        .and_then(|expr| expr.expr_instance.as_ref())
    else {
        panic!("the FIPS `success` collection must be an EPathMap");
    };
    assert_eq!(
        fips_success.mode(),
        models::rust::epathmap_trie_codec::EPathMapMode::Set,
        "the success collection is a set-valued PathMap rather than a positional list or map"
    );
    assert_eq!(
        fips_success.len(),
        1,
        "the FIPS success set carries one entry per quiescent branch"
    );
    assert_eq!(
        fips_success.entry_trie().entries_owned(),
        vec![entry.ps[0].clone()],
        "the aggregate PathMap must contain the same complete process trace published in the \
         per-branch provenance report"
    );

    // Nothing died and nothing was cut short.
    assert!(on(&rest, SPEC_FAILURE_CHANNEL).is_empty(), "nothing aborted");
    assert!(on(&rest, SPEC_TRUNCATED_CHANNEL).is_empty(), "`[*]` runs to quiescence");
}

// ══════════════════════════════════════════════════════════════════════════
// Independence, bounds, and the two loud failure modes
// ══════════════════════════════════════════════════════════════════════════

/// Two independent bare `^spec-all` requests in one program are both served — the installed
/// continuation is persistent, so `n` requests need no arrangement by the caller — and they
/// deliver two DIFFERENT answers, so one delivery cannot masquerade as two.
#[tokio::test]
async fn two_independent_lookaheads_do_not_collide() {
    let rest = run(&format!(
        r#"@"^spec-all"!({PLUS_TWO_THREE}, "results") | @"^spec-all"!({MULT_TWO_THREE}, "results")"#
    ))
    .await;
    assert_every_request_was_served(&rest);

    let mut depths: Vec<usize> = decoded(&rest, "results")
        .iter()
        .map(|value| application_depth(value))
        .collect();
    depths.sort();
    assert_eq!(depths, vec![5, 6], "two requests, two distinct computed answers");
    assert_eq!(
        on(&rest, SPEC_SUCCESS_CHANNEL).len(),
        2,
        "…and two provenance data, one per request's single branch"
    );
    assert_eq!(
        on(&rest, SPEC_DELIVERY_CHANNEL).len(),
        2,
        "…and two FIPS collection triples, one per served request"
    );
}

/// A bare `^spec-n` request cuts the exploration short and publishes a RESUMABLE handle rather
/// than an empty answer: `[trace, handle, |E(S)|]` on the truncated channel, and nothing on the
/// reply channel, because the bare API delivers only normal forms and no branch reached one.
#[tokio::test]
async fn a_bounded_lookahead_truncates_and_says_so() {
    let rest = run(&format!(r#"@"^spec-n"!({PLUS_TWO_THREE}, 3, "results")"#)).await;
    assert_every_request_was_served(&rest);

    assert!(
        on(&rest, "results").is_empty(),
        "three steps do not reach `plus 2 3`'s normal form, so nothing may be delivered as one"
    );
    let truncated = on(&rest, SPEC_TRUNCATED_CHANNEL);
    assert!(!truncated.is_empty(), "…and the cut branch is PUBLISHED, not dropped");

    use models::rhoapi::expr::ExprInstance;
    let Some(ExprInstance::EListBody(entry)) = truncated[0]
        .exprs
        .first()
        .and_then(|expr| expr.expr_instance.as_ref())
    else {
        panic!("a truncated datum must be an EList");
    };
    assert_eq!(entry.ps.len(), 3, "[trace, handle, |E(S)|]");
    assert!(
        matches!(
            entry.ps[1].exprs.first().and_then(|e| e.expr_instance.as_ref()),
            Some(ExprInstance::GByteArray(bytes)) if bytes.len() == 32
        ),
        "the handle is a 32-byte trace digest"
    );
    let Some(ExprInstance::GInt(frontier)) = entry.ps[2]
        .exprs
        .first()
        .and_then(|expr| expr.expr_instance.as_ref())
    else {
        panic!("the frontier must be a ground integer");
    };
    assert!(*frontier > 0, "a truncated branch had somewhere left to go");
    eprintln!("[X7] the `[3]` cut left a frontier of {frontier}");
}

/// A delivered FIPS name, read as the PathMap it is.
fn pathmap(par: &Par) -> &models::rhoapi::EPathMap {
    use models::rhoapi::expr::ExprInstance;
    match par
        .exprs
        .first()
        .and_then(|expr| expr.expr_instance.as_ref())
    {
        Some(ExprInstance::EPathmapBody(map)) => map,
        other => panic!("a FIPS reply payload must be an EPathMap, got {other:?}"),
    }
}

/// The surface `x!(P)[*]` is the FIPS request: it delivers ONE datum on `x` with the two
/// PathMap names `(success, failure)`, which a binary receive consumes whole. The subject is
/// host-only, so no guest evaluator runs.
#[tokio::test]
async fn surface_lookahead_delivers_one_fips_pair() {
    let program = lower(
        r#"@"results"!(@"x7.tick"!(1) | for (@value <- @"x7.tick") { @"x7.out"!(value) })[*] |
           for (@success, @failure <- @"results") {
             @"x7.success"!(success) | @"x7.failure"!(failure)
           }"#,
    );
    let mut channels = Vec::with_capacity(6 + SPEC_REQUEST_CHANNELS.len());
    channels.extend_from_slice(&[
        "results",
        "x7.success",
        "x7.failure",
        "x7.tick",
        "x7.out",
        SPEC_ERR_CHANNEL,
    ]);
    channels.extend_from_slice(SPEC_REQUEST_CHANNELS);
    let rest = run_normalized_par_with_standalone_lookahead_engine(
        &program,
        &LookaheadEngine::new(),
        &channels,
    )
    .await
    .expect("the surface lookahead program must run to rest");
    assert_every_request_was_served(&rest);

    assert!(
        on(&rest, "results").is_empty(),
        "the binary receive consumed the one reply datum"
    );
    let success = on(&rest, "x7.success");
    let failure = on(&rest, "x7.failure");
    assert_eq!(success.len(), 1, "one `success` name");
    assert_eq!(failure.len(), 1, "one `failure` name");
    assert_eq!(pathmap(&success[0]).len(), 1, "one quiescent trace");
    assert_eq!(pathmap(&failure[0]).len(), 0, "nothing aborted");
    assert!(on(&rest, "x7.tick").is_empty(), "the subject ran in the sandbox only");
    assert!(on(&rest, "x7.out").is_empty(), "the subject ran in the sandbox only");
}

/// ★ A reflected foreign subject with NO registered evaluator is refused on `^spec-err`, and
/// **nothing is delivered**.
///
/// This is the failure this whole design is arranged around. A reflected term is inert: an
/// engine that explored it anyway would find exactly one leaf — the subject, unreduced — and
/// publish it on the reply channel, where it is indistinguishable from a normal form. The
/// program would look correct and would be reporting its own input back to itself.
#[tokio::test]
async fn an_unregistered_guest_is_refused_loudly() {
    let program = lower(&format!(r#"@"^spec-all"!({PLUS_TWO_THREE}, "results")"#));
    // An engine with NO guests — the Lambda prelude is deliberately not registered.
    let engine = LookaheadEngine::new();
    let rest = run_normalized_par_with_lookahead_engine(&program, &engine, &observed())
        .await
        .expect("the program still runs; the REQUEST is what is refused");

    assert!(
        on(&rest, "results").is_empty(),
        "★ nothing may be delivered for a subject no evaluator can reduce — a term published \
         here would be the SUBJECT masquerading as a normal form: {:?}",
        decoded(&rest, "results")
    );
    let refusals = on(&rest, SPEC_ERR_CHANNEL);
    assert_eq!(refusals.len(), 1, "…and the refusal is LOUD");
    let rendered = format!("{:?}", refusals[0]);
    assert!(
        rendered.contains("no evaluator is registered"),
        "the refusal must say what is missing: {rendered}"
    );
    // The request WAS consumed — the server is installed, it simply refuses this subject.
    assert!(
        on(&rest, SPEC_ALL_CHANNEL).is_empty(),
        "a refusal is an answer: the request must not also rest unserved"
    );
}

/// ★ **Non-interference.** Installing the request server changes nothing a program without a
/// `[*]` observes.
///
/// The server is two *installed* continuations on two reserved quoted channels. A program
/// that sends on neither cannot interact with them — but "cannot" is a claim about f1r3node's
/// installed-continuation semantics, and the `rholang` interpreter now routes **every**
/// process through the server-bearing runtime. So the claim is measured rather than reasoned:
/// the corpus below is the demo shapes that present tonight, run both ways, asserted equal
/// datum-for-datum.
///
/// This is also the cell that tells a future reader which side a demo regression is on. If a
/// demo publishes nothing, this test says whether the server is why.
#[tokio::test]
async fn installing_the_server_changes_nothing_a_lookahead_free_program_observes() {
    // Every shape the two bundled demo suites use: a plain FLT send + receive, a nested-hole
    // destructure, a `where`-guarded desk, and a nested-hole desk with a `where` guard.
    let corpus: [(&str, String); 4] = [
        (
            "plain send + receive",
            r#"@"r"!(lambda:Term`lam f. lam x. (f, (f, x))`) | for(@lambda:Term`${t}` <- @"r") { @"OUT"!(lambda:Term`${t}`) }"#
                .to_string(),
        ),
        (
            "nested-hole destructure",
            r#"@"r"!(lambda:Term`lam f. lam x. (f, (f, x))`) |
               for(@lambda:Term`lam f. lam x. ${b}` <- @"r") { @"OUT"!(lambda:Term`${b}`) }"#
                .to_string(),
        ),
        (
            "where-guarded desk (bare hole)",
            r#"@"r"!(lambda:Term`lam f. lam x. (f, (f, x))`) |
               @"r"!(lambda:Term`lam x. x`) |
               for(@lambda:Term`${t}` <- @"r"
                   where lambda:Term`${t}` == lambda:Term`lam f. lam x. (f, (f, x))`) { @"OUT"!(lambda:Term`${t}`) }"#
                .to_string(),
        ),
        (
            // ★ `demos/flt-lambda-lab/04-desk.rho`'s shape: a NESTED-hole pattern under a
            // `where` guard over the reconstructed term.
            "where-guarded desk (nested hole)",
            r#"@"r"!(lambda:Term`lam f. lam x. (f, (f, x))`) |
               @"r"!(lambda:Term`lam x. x`) |
               for(@lambda:Term`lam f. lam x. ${b}` <- @"r"
                   where lambda:Term`lam f. lam x. ${b}` == lambda:Term`lam f. lam x. (f, (f, x))`) {
                 @"OUT"!(lambda:Term`${b}`)
               }"#
            .to_string(),
        ),
    ];

    for (label, source) in corpus {
        let program = lower(&source);
        // Changed by the merge of feature/cost-accounted-rho: the `rholang` interpreter now
        // runs every program through the standalone lookahead path (`src/bin/rholang.rs`), so
        // this check of what such a program observes uses that path too. The call was
        // `run_normalized_par_with_lookahead_engine(`.
        let with_server = run_normalized_par_with_standalone_lookahead_engine(
            &program,
            &lambda_engine(),
            &["OUT", "r"],
        )
        .await
        .expect("the program runs with the request server installed");
        let without_server =
            mettail_rholang_runtime::run_normalized_par_for_oracle_and_read_par_channels(
                &program,
                &["OUT", "r"],
            )
            .await
            .expect("…and without it");

        for channel in ["OUT", "r"] {
            let served = with_server.get(channel).cloned().unwrap_or_default();
            let bare = without_server.get(channel).cloned().unwrap_or_default();
            eprintln!(
                "[X7] non-interference {label:?}: {channel} → {} with server, {} without",
                served.len(),
                bare.len()
            );
            assert_eq!(
                served, bare,
                "★ installing the `[*]` request server must not change what {label:?} \
                 observes on {channel}"
            );
        }
    }
}

/// ★ Ω under `[*]`: the branch reaches tuplespace quiescence having computed nothing, because
/// the guest's driver ran out of per-path fuel. That is published as a trace-keyed branch
/// FAILURE, not as silence.
///
/// Ω is the term whose only honest answer is "I could not finish". A server that published
/// only successful projections would deliver an empty `@"results"` here — the same thing it
/// delivers for a program that legitimately computed nothing — and the difference between
/// "no answer exists" and "I gave up" would be unobservable.
#[tokio::test]
async fn omega_reports_the_guest_evaluator_giving_up() {
    let rest = run(&format!(r#"@"^spec-all"!({OMEGA}, "results")"#)).await;
    assert!(
        on(&rest, SPEC_ALL_CHANNEL).is_empty(),
        "the request was served — Ω is an answer, not an unserved request"
    );
    assert!(
        on(&rest, "results").is_empty(),
        "Ω has no normal form, so nothing may be delivered as one: {:?}",
        decoded(&rest, "results")
    );
    let failures = on(&rest, SPEC_FAILURE_CHANNEL);
    assert!(
        !failures.is_empty(),
        "★ the guest evaluator gave up and must SAY SO on {SPEC_FAILURE_CHANNEL}"
    );

    // ── the FIPS shape, asserted STRUCTURALLY rather than by substring ──────────────────────
    //
    // The old cell did `format!("{:?}", failures[0]).contains("^drive-fuel")`. That passed
    // against a 14 KB prost `Debug` dump and would pass against almost anything else, so it
    // could not distinguish "reports legibly" from "reports at all". It also read the datum
    // through the derived `Debug`, which is what the message itself used to embed.
    let decoded = par_as_runtime_observation_value(&failures[0])
        .expect("a failure datum is a ground `[trace…, [code, message]]` list");
    let RuntimeObservationValue::List(entry) = &decoded else {
        panic!("the FIPS failure entry is a list, got {decoded:?}");
    };
    let [RuntimeObservationValue::Bytes(handle), RuntimeObservationValue::List(leaf)] =
        entry.as_slice()
    else {
        panic!("a guest-evaluator failure is `[trace_digest, [code, message]]`, got {entry:?}");
    };
    assert_eq!(handle.len(), 32, "the trace handle is a Blake2b256 digest");
    let [RuntimeObservationValue::Int(code), RuntimeObservationValue::Text(message)] =
        leaf.as_slice()
    else {
        panic!("the leaf is the FIPS two-element `[code, message]`, got {leaf:?}");
    };
    eprintln!("[X7] Ω failure: code {code} · {message}");

    assert_eq!(
        *code,
        ErrorCode::GuestEvaluatorExhausted.as_i64(),
        "★ Ω is 'I stopped before finishing', not 'I could not reduce this' — those are \
         different facts and the codes must keep them apart"
    );

    // Full equality, with the channel DERIVED from the fingerprint the harness already has, so
    // the assertion is exact without churning when the λ definition changes.
    let (_, fingerprint) = lambda_backend();
    assert_eq!(
        message.as_str(),
        format!(
            "the guest evaluator rested on {}: the stuck redex is ⟦App(λ.App(0, 0), λ.App(0, 0))⟧",
            drive_fuel_channel(&fingerprint)
        ),
        "the message must name the channel AND render the stuck redex in the neutral notation"
    );

    // ── the CLASS assertions: these hold whatever the message says ──────────────────────────
    //
    // ★ Any reintroduced prost dump fails both, regardless of its content. The message rides in
    // a datum this server `produce`s onto the live tuplespace, so it is part of the post-deploy
    // state; a derive-dependent, unbounded serialization there is a replay hazard, not an
    // aesthetic one. See `crate::observation`'s module header.
    assert!(
        message.chars().count() < 256,
        "a consensus-visible message must be bounded; got {} chars",
        message.chars().count()
    );
    for marker in ["expr_instance", "EListBody", "unforgeables", "connective_used", "locally_free"]
    {
        assert!(
            !message.contains(marker),
            "★ {marker:?} in the message means a prost `Debug` dump got back in: {message}"
        );
    }
}
