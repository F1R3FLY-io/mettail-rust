//! X5 — what `x!(P)[*]` and `x!(P)[n]` **lower to**, and the fail-closed guarantee.
//!
//! The parse half is measured by `languages/tests/x4_rholang_lookahead_parse.rs`; the in-process
//! evaluation substrate by `x3_inprocess_lookahead_probe.rs`. This file is the lowering, and its
//! central assertion is a **negative** one.
//!
//! ## Why the negative assertion is the important one
//!
//! λ-calculus is confluent. A `[*]` implemented as "drive the term once to quiescence, publish
//! the answer" returns the **correct normal form for every λ term**. It would pass every
//! λ-flavoured test anyone would think to write, and produce a flawless demo transcript. It is
//! nevertheless not `[*]`: it never enumerates the path set, and it silently returns one answer
//! for a guest that has several.
//!
//! So [`lookahead_does_not_lower_onto_the_single_path_drive`] asserts that the lowering does
//! **not** emit a `^drive` seed — the exact shortcut that would look perfect and be wrong. And
//! [`an_unserved_lookahead_request_rests_and_is_reported`] asserts that with no engine installed
//! the program produces **nothing on the reply channel and a loud resting request**, rather than
//! quietly falling back to anything.
#![cfg(all(feature = "rholang-runtime", feature = "lambda-runtime"))]

use std::sync::Arc;

use mettail_languages::lambda::LambdaLanguage;
use mettail_languages::rholang::Proc;
use mettail_rholang_codegen::{FltRegistry, FltResolve};
use mettail_rholang_runtime::lookahead::{
    spec_all_request_v2, spec_channel_par, spec_n_request_v2, SPEC_ALL_CHANNEL,
    SPEC_ALL_V2_CHANNEL, SPEC_ALL_V4_CHANNEL, SPEC_N_V2_CHANNEL, SPEC_REQUEST_CHANNELS,
};
use mettail_rholang_runtime::{
    lower_rholang_proc_with_resolver,
    run_normalized_par_for_oracle_and_read_runtime_value_channels, RholangAstLowerError,
};
use mettail_runtime::clear_var_cache;
use models::rhoapi::expr::ExprInstance;
use models::rhoapi::Par;
use models::rust::utils::{new_boundvar_par, new_gint_par, new_gstring_par};

fn guest_resolver() -> Arc<dyn FltResolve> {
    Arc::new(FltRegistry::new().with_guest("lambda", Box::new(LambdaLanguage)))
}

fn lower(source: &str) -> Result<Par, RholangAstLowerError> {
    clear_var_cache();
    let proc = Proc::parse_via_wpda(source)
        .unwrap_or_else(|err| panic!("X5 source must parse: {source}\n{err}"));
    lower_rholang_proc_with_resolver(&proc, guest_resolver())
}

fn lower_ok(source: &str) -> Par {
    lower(source).unwrap_or_else(|err| panic!("X5 source must lower: {source}\n{err:?}"))
}

/// The `(channel, payload)` of a program that is exactly one send.
fn sole_send(par: &Par) -> (Par, Par) {
    assert_eq!(par.sends.len(), 1, "expected exactly one send, got {}", par.sends.len());
    let send = &par.sends[0];
    let chan = send.chan.clone().expect("a send must carry a channel");
    assert_eq!(send.data.len(), 1, "expected a unary send payload");
    (chan, send.data[0].clone())
}

/// Return request data below lexical receive and `new` scopes, including FLT trampolines.
fn request_data(par: &Par, channel: &str) -> Vec<Vec<Par>> {
    let mut pending = vec![par];
    let mut found = Vec::new();
    let channel = spec_channel_par(channel);
    while let Some(par) = pending.pop() {
        for send in &par.sends {
            if send.chan.as_ref() == Some(&channel) {
                found.push(send.data.clone());
            }
        }
        for new in &par.news {
            if let Some(body) = new.p.as_ref() {
                pending.push(body);
            }
        }
        for receive in &par.receives {
            if let Some(body) = receive.body.as_ref() {
                pending.push(body);
            }
        }
    }
    found
}

fn list_items(par: &Par) -> &[Par] {
    match par
        .exprs
        .first()
        .and_then(|expr| expr.expr_instance.as_ref())
    {
        Some(ExprInstance::EListBody(list)) => &list.ps,
        other => panic!("expected an EList, got {other:?}"),
    }
}

// ════════════════════════════════════════════════════════════════════════════════════════════
// 1. The request shapes
// ════════════════════════════════════════════════════════════════════════════════════════════

/// `x!(P)[*]` lowers to the unbounded v2 request, carrying the SAME reflected subject an
/// ordinary send of `P` would carry, and the send's own channel as the reply channel. A
/// registered guest needs no owner binding, so the binding list is empty.
#[test]
fn lookahead_all_lowers_to_the_unbounded_speculation_request() {
    let ordinary = lower_ok(r#"@"results"!(lambda:Term`(lam x. x, lam a. lam b. a)`)"#);
    let (channel, subject) = sole_send(&ordinary);

    let speculated = lower_ok(r#"@"results"!(lambda:Term`(lam x. x, lam a. lam b. a)`)[*]"#);
    assert_eq!(
        speculated,
        spec_all_request_v2(subject, vec![], channel),
        "`[*]` must lower to the `{SPEC_ALL_V2_CHANNEL}` request over the reflected subject"
    );
}

/// `x!(P)[n]` lowers to the bounded v2 request, carrying the step bound.
#[test]
fn bounded_lookahead_lowers_to_the_bounded_speculation_request() {
    let ordinary = lower_ok(r#"@"results"!(lambda:Term`(lam x. x, lam a. a)`)"#);
    let (channel, subject) = sole_send(&ordinary);

    let speculated = lower_ok(r#"@"results"!(lambda:Term`(lam x. x, lam a. a)`)[7]"#);
    assert_eq!(
        speculated,
        spec_n_request_v2(subject, 7, vec![], channel),
        "`[7]` must lower to the `{SPEC_N_V2_CHANNEL}` request with bound 7"
    );
}

/// The lexical FLT selector is retained through construction's `*result` replacement.
#[test]
fn direct_lexical_flt_lookahead_carries_its_original_selector() {
    let lowered = lower_ok(
        r#"for(lambda <- @"HANDLE"){
             @"results"!(lambda:Term`(lam x. x, lam a. a)`)[*]
           }"#,
    );
    let requests = request_data(&lowered, SPEC_ALL_V2_CHANNEL);
    assert_eq!(requests.len(), 1);
    assert_eq!(requests[0].len(), 2);
    let envelope = list_items(&requests[0][0]);
    assert_eq!(envelope.len(), 3);
    assert_eq!(envelope[0], new_gint_par(2, Vec::new(), false));
    assert_eq!(envelope[1], new_boundvar_par(0, Vec::new(), false));
    let bindings = list_items(&envelope[2]);
    assert_eq!(bindings.len(), 1);
    let binding = list_items(&bindings[0]);
    assert_eq!(binding.len(), 4);
    assert!(list_items(&binding[0]).is_empty(), "the direct FLT is at root path []");
    assert_eq!(binding[1], new_boundvar_par(2, Vec::new(), false));
    assert_eq!(binding[2], new_gstring_par("Term".into(), Vec::new(), false));
    assert_eq!(binding[3], new_gint_par(0, Vec::new(), false));
}

#[test]
fn bounded_direct_lexical_flt_lookahead_uses_v2() {
    let lowered = lower_ok(
        r#"for(lambda <- @"HANDLE"){
             @"results"!(lambda:Term`lam x. x`)[7]
           }"#,
    );
    let requests = request_data(&lowered, SPEC_N_V2_CHANNEL);
    assert_eq!(requests.len(), 1);
    assert_eq!(requests[0].len(), 3);
    assert_eq!(requests[0][1], new_gint_par(7, Vec::new(), false));
    let envelope = list_items(&requests[0][0]);
    assert_eq!(envelope[0], new_gint_par(2, Vec::new(), false));
    assert_eq!(list_items(&envelope[2]).len(), 1);
}

/// A lexical FLT nested in a composite payload has no direct owner position, so the request is
/// v2 with an empty binding list. The server refuses it on `^spec-err` because the bindings do
/// not cover the installed FLT.
#[test]
fn composite_payload_with_a_lexical_flt_uses_v2_without_binding() {
    let lowered = lower_ok(
        r#"for(lambda <- @"HANDLE"){
             @"results"!([lambda:Term`lam x. x`])[*]
           }"#,
    );
    assert!(request_data(&lowered, SPEC_ALL_CHANNEL).is_empty(), "no v1 request");
    let requests = request_data(&lowered, SPEC_ALL_V2_CHANNEL);
    assert_eq!(requests.len(), 1);
    assert_eq!(requests[0].len(), 2);
    let envelope = list_items(&requests[0][0]);
    assert_eq!(envelope.len(), 3);
    assert_eq!(envelope[0], new_gint_par(2, Vec::new(), false));
    assert_eq!(list_items(&envelope[1]), [new_boundvar_par(0, Vec::new(), false)]);
    assert!(list_items(&envelope[2]).is_empty(), "a composite payload carries no binding");
}

/// A direct FLT beside host processes lowers to the v4 request
/// `[4, subject, grants, []]`. Its selector is the one grant, and the request
/// has no claim: the server selects the grant by the language fingerprint of
/// the FLT and the category by its root constructor.
#[test]
fn parallel_payload_with_one_direct_flt_grants_its_selector() {
    let lowered = lower_ok(
        r#"for(lambda <- @"HANDLE"){
             @"results"!(lambda:Term`lam x. x` | @"host"!(1))[*]
           }"#,
    );
    let requests = request_data(&lowered, SPEC_ALL_V4_CHANNEL);
    assert_eq!(requests.len(), 1);
    assert_eq!(requests[0].len(), 2);
    let envelope = list_items(&requests[0][0]);
    assert_eq!(envelope.len(), 4);
    assert_eq!(envelope[0], new_gint_par(4, Vec::new(), false));
    assert_eq!(list_items(&envelope[2]).len(), 1, "one selector is one grant");
    assert!(list_items(&envelope[3]).is_empty(), "the lowering writes no claim");
}

/// A host-only subject lowers to the v2 request with an empty binding list. The v1 channels are
/// the explicit bare API and are never a lowering.
#[test]
fn ordinary_lookahead_uses_the_v2_request_shape() {
    assert_eq!(
        lower_ok(r#"@"results"!(Nil)[*]"#),
        spec_all_request_v2(Par::default(), Vec::new(), spec_channel_par("results")),
    );
}

/// `[0]` is admitted and is the identity of the bounded family — it fires no step.
#[test]
fn a_zero_bound_is_admitted() {
    assert_eq!(
        lower_ok(r#"@"r"!(Nil)[0]"#),
        spec_n_request_v2(Par::default(), 0, Vec::new(), spec_channel_par("r")),
        "a `[0]` bound must lower to the `{SPEC_N_V2_CHANNEL}` request"
    );
}

#[test]
fn upper_unsigned_bounds_parse_and_lower_without_signed_narrowing() {
    for value in [i64::MAX as u64 + 1, u64::MAX] {
        let source = format!(r#"@"r"!(Nil)[{value}]"#);
        assert_eq!(
            lower_ok(&source),
            spec_n_request_v2(Par::default(), value, Vec::new(), spec_channel_par("r")),
            "the upper half uses the exact versioned scalar wire",
        );
    }
}

/// The lookahead attaches to every send SUGAR, not only the one the demo uses.
#[test]
fn every_send_sugar_accepts_the_lookahead_suffix() {
    for source in [
        r#"@"r"!(Nil)[*]"#,
        r#"@Nil!(Nil)[*]"#,
        "new r in { r!(Nil)[*] }",
        r#"@"r"!(Nil, Nil)[*]"#,
    ] {
        let lowered = lower_ok(source);
        assert!(
            format!("{lowered:?}").contains(SPEC_ALL_CHANNEL),
            "{source:?} must lower to a speculation request"
        );
    }
}

// ════════════════════════════════════════════════════════════════════════════════════════════
// 2. ★ THE NEGATIVE ASSERTION — the shortcut that would look perfect and be wrong
// ════════════════════════════════════════════════════════════════════════════════════════════

/// `[*]` must NOT lower onto the `^drive` single-path quiescence driver.
///
/// Driving once is measured, working, and returns the correct answer for every λ term (λ is
/// confluent). That is exactly what makes it dangerous: it is indistinguishable from a real
/// enumerator on the guest the demo uses, and wrong on the first guest that has two normal forms.
#[test]
fn lookahead_does_not_lower_onto_the_single_path_drive() {
    let lowered = lower_ok(r#"@"results"!(lambda:Term`(lam x. x, lam a. lam b. a)`)[*]"#);
    let rendered = format!("{lowered:?}");
    assert!(
        !rendered.contains("^drive"),
        "`[*]` must not lower onto the single-path `^drive` seed — that returns the right \
         answer for a CONFLUENT guest and is wrong in principle. Lowered: {rendered}"
    );
    assert!(
        rendered.contains(SPEC_ALL_CHANNEL),
        "`[*]` must lower to a speculation request: {rendered}"
    );
}

/// A lookahead is NOT also an ordinary send: `x!(P)[*]` must not deposit `P` on `x`. The datum
/// that eventually rests on `x` is the `(success, failure)` trace-set pair the engine computed,
/// never the subject.
#[test]
fn a_lookahead_does_not_also_send_the_subject_on_the_channel() {
    let lowered = lower_ok(r#"@"results"!(lambda:Term`(lam x. x, lam a. lam b. a)`)[*]"#);
    assert_eq!(
        lowered.sends.len(),
        1,
        "a lookahead emits exactly ONE send — the request — and no send on the reply channel"
    );
    let channel = lowered.sends[0]
        .chan
        .clone()
        .expect("a send must carry a channel");
    let rendered = format!("{channel:?}");
    assert!(
        rendered.contains(SPEC_ALL_CHANNEL),
        "the ONLY send a lookahead emits is the request; it must not also send on the reply \
         channel. Channel was: {rendered}"
    );
    // The request is binary: the envelope with the reflected subject, then the reply channel.
    assert_eq!(
        lowered.sends[0].data.len(),
        2,
        "the `[*]` request carries ([2, subject, bindings], replyChannel)"
    );
}

// ════════════════════════════════════════════════════════════════════════════════════════════
// 3. Fail-closed admission
// ════════════════════════════════════════════════════════════════════════════════════════════

#[test]
fn a_non_send_operand_is_rejected_with_a_typed_error() {
    for (source, what) in
        [(r#"@"r"!!(Nil)[*]"#, "a persistent send (`!!`)"), ("[1][*]", "a list literal")]
    {
        match lower(source) {
            Err(RholangAstLowerError::LookaheadOperandNotASend(found)) => {
                println!("X5 rejected {source:?} → operand is {found}");
                assert_eq!(found, what, "{source:?} must name its operand precisely");
            },
            other => panic!("{source:?} must be rejected as a non-send operand, got {other:?}"),
        }
    }
}

#[test]
fn a_non_ground_or_negative_bound_is_rejected_with_a_typed_error() {
    for source in [r#"@"r"!(Nil)[-1]"#, r#"@"r"!(Nil)[Nil]"#] {
        match lower(source) {
            Err(RholangAstLowerError::LookaheadBoundNotAGroundNonNegativeInt(found)) => {
                println!("X5 rejected bound in {source:?} → {found}");
            },
            other => panic!("{source:?} must be rejected as an unusable bound, got {other:?}"),
        }
    }
}

// ════════════════════════════════════════════════════════════════════════════════════════════
// 4. ★ THE FAIL-CLOSED GUARANTEE — no engine ⟹ nothing delivered, and it is LOUD
// ════════════════════════════════════════════════════════════════════════════════════════════

/// With no speculation engine installed, a `[*]` program must deliver **nothing** on the reply
/// channel and leave its request **resting** where a caller can see it.
///
/// This is the property that makes the missing-engine case honest. The failure mode it excludes
/// is the one that matters: a `[*]` that quietly degrades to a single-path answer would publish
/// a plausible term on `@"results"`, the demo would look correct, and nobody would learn that
/// the exploration never happened.
#[tokio::test]
async fn an_unserved_lookahead_request_rests_and_is_reported() {
    let program = lower_ok(
        r#"@"results"!(lambda:Term`(lam x. x, lam a. lam b. a)`)[*] |
           for(@r <- @"results") { @"OUT"!(r) }"#,
    );

    let mut channels: Vec<&str> = Vec::with_capacity(SPEC_REQUEST_CHANNELS.len() + 1);
    channels.push("OUT");
    channels.extend_from_slice(SPEC_REQUEST_CHANNELS);

    let rest = run_normalized_par_for_oracle_and_read_runtime_value_channels(&program, &channels)
        .await
        .expect("the lookahead program must run to rest");

    for (channel, data) in &rest {
        println!("X5 unserved: {channel} ← {} datum(a)", data.len());
    }
    let on = |name: &str| {
        rest.iter()
            .find(|(c, _)| c.as_str() == name)
            .map(|(_, d)| d.len())
            .unwrap_or_default()
    };

    assert_eq!(
        on("OUT"),
        0,
        "★ with no engine installed NOTHING may be delivered — a `[*]` that quietly degrades to \
         a single-path drive would publish a plausible answer here and the demo would look correct"
    );
    // The readback yields one value per DATA ELEMENT of the resting send, and the `[*]` request
    // is binary — `([2, subject, bindings], replyChannel)` — so one unserved request surfaces as
    // two values.
    assert_eq!(
        on(SPEC_ALL_V2_CHANNEL),
        2,
        "the unserved request must REST on {SPEC_ALL_V2_CHANNEL} where the caller can report it \
         (2 values = the one binary request's envelope + reply channel)"
    );
}
