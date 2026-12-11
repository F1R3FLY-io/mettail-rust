//! # The `[*]` / `[n]` REQUEST SERVER — the bolt between the surface and the engine
//!
//! [`crate::lookahead`] owns the **wire**: a lowered `x!(P)[*]` is the send
//! `@"^spec-all"!(⟦P⟧, x)`, and a request that nothing consumes is reported as a typed
//! [`UnservedRequest`](crate::lookahead::UnservedRequest). [`super::service`] owns the
//! **answer**: given a request's operands it runs a real branching exploration and hands
//! back the values each report channel carries. Neither of them makes a request *happen*.
//! This module does: it installs four **system-process `Definition`s**, two v1
//! and two v2, which consume requests out of a running program and publish
//! results back into that same program.
//!
//! ## ★ Why a system process, and not a host-side driver
//!
//! The obvious alternative is a host-side fixpoint driver: run the program, notice a request
//! resting on `^spec-all`, serve it, inject the answers, run again. It is simpler, and it is
//! **semantically wrong**, because it stages the execution:
//!
//! ```text
//!   host driver                    system process
//!   ───────────                    ──────────────
//!   round 1: program runs          the request's COMM fires
//!            request rests         │
//!            for(…) blocks         ├─ handler runs the exploration
//!   ─────── program is done ──────┤
//!   round 2: answers injected      └─ handler PRODUCES onto x
//!            for(…) finally fires     for(…) matches, in the SAME reduction
//! ```
//!
//! In the staged reading the collecting `for` fires *a round later* than the request, so a
//! program cannot express "speculate and consume the result" as one concurrent process —
//! which is the only thing `x!(P)[*] | for(@r <- x){ … }` was ever asking for. The system
//! process is concurrent by construction: the request is an ordinary COMM against an
//! *installed* continuation, the handler `produce`s through f1r3node's own
//! [`ContractCall`] producer (which dispatches whatever continuation the produce matches),
//! and the waiting `for` is matched inside the same reduction. There is one round.
//!
//! Installed continuations are also **persistent** — `RSpace::install` writes
//! `installed_continuations`, which no COMM removes — so `n` independent `[*]` sends in one
//! program are each served, without the caller arranging anything.
//!
//! ## ★★ The field it is easiest to get wrong: `prelude`
//!
//! A reflected guest term is **inert**. `⟦(λx.x) (λa.λb.a)⟧` is an `EList` of `GPrivate`
//! tags: it contains no send, no receive, and nothing in it can reduce. It only computes
//! alongside two things the *caller* has and the request does not:
//!
//! 1. the guest's **installed program** — the σ-receivers, the `^drive` receiver family, the
//!    per-rule carrier receivers ([`SpeculationGuest::prelude`]); and
//! 2. a **seed** that hands the term to that program ([`SpeculationGuest::seed`]).
//!
//! Omit either and the exploration runs over an inert term, finds one leaf, and returns a
//! wrong-but-entirely-plausible answer — the subject itself, unreduced. So a guest is
//! *registered*, with both, and the server composes `prelude | seed(⟦P⟧)` — which is
//! byte-for-byte the program an ordinary run of that guest injects.
//!
//! ## Which guest? The subject says so
//!
//! The server does not guess and is not configured with a default. A reflected term carries
//! its language fingerprint in its own head tag (`mettail.term.{fingerprint}.{label}` — the
//! constructor-reflection ABI, read with the single shared inverse
//! [`parse_reflected_tag`](mettail_rholang_codegen::parse_reflected_tag)), so the **subject
//! selects the guest**:
//!
//! | subject | what the server injects | projection |
//! |---|---|---|
//! | a reflected term of a REGISTERED guest | `prelude \| seed(⟦P⟧)` | the data resting on [`SPEC_LEAF_CHANNEL`] |
//! | a reflected term of an UNREGISTERED language | nothing — a typed refusal on [`SPEC_ERR_CHANNEL`] | — |
//! | anything else (an ordinary process or value) | the subject itself | the reified terminal configuration |
//!
//! The middle row is the one that matters: speculating over a foreign term with no evaluator
//! installed is refused **loudly**, because the alternative is to explore an inert term and
//! deliver the subject back as though it were a normal form.
//!
//! ## ★ This is not the shortcut `x5` forbids
//!
//! `tests/x5_lookahead_lowering.rs::lookahead_does_not_lower_onto_the_single_path_drive`
//! asserts that the LOWERING emits no `^drive` seed, because a `[*]` that lowers onto the
//! host's single-path quiescence driver returns the right answer for every λ term (λ is
//! confluent) and is silently wrong on the first guest that has two.
//!
//! The seed this module builds is a different object in a different place. It is injected
//! into a **speculative sandbox**, where every COMM is enumerated by BFS over `E(S)`
//! ([`super::search`]) rather than scheduled by tokio: the guest's driver is the *evaluator*
//! being explored, not the answer being trusted. Where a guest's lowering presents a choice
//! to the tuplespace the search branches and every outcome is delivered
//! (`tests/s2_speculative_branching.rs`: `c!(1) | c!(2) | for(@x <- c){OUT!(x)}` yields two
//! leaves, `max_conflict_class == 2`); where it does not, one leaf is the honest answer and
//! `max_conflict_class == 1` says so in the machine's own words
//! (`tests/s2_ambient_open_race.rs`). The lowering stays clean: `x!(P)[*]` still emits
//! nothing but the request.
//!
//! ## What is published, and where
//!
//! A v2 or v3 request (the surface `x!(P)[n]` and `x!(P)[*]`) delivers one
//! atomic `(successPathMap, failurePathMap)` datum on `x`. `success` holds the
//! branches that finished before the bound and the branches still running at
//! it; the last node of each trace is the continuation of that branch.
//! `failure` holds the branches that aborted. Every versioned request explores
//! under [`TraceMode::EveryTrace`]. The companion reports and the aggregate
//! delivery remain available for every request version.
//!
//! The v1 channels are the explicit bare API. They keep their bare-result
//! replies (one projected term per quiescent branch) and the companion reports.
//! The v1 publication path is:
//!
//! ```text
//!            @"^spec-all"!( ⟦P⟧ , x )
//!                     │  (a COMM against the installed continuation)
//!                     ▼
//!         ┌──────────────────────────────────┐
//!         │  LookaheadService::serve         │
//!         │  prelude | seed(⟦P⟧) ⟶ BFS E(S) │
//!         └──────────────────────────────────┘
//!                     │
//!   ┌─────────┬───────┴────┬───────────────┬──────────────────┬─────────────────┐
//!   ▼         ▼            ▼               ▼                  ▼                 ▼
//!   x     ^spec-success  ^spec-failure  ^spec-truncated   ^spec-delivery    ^spec-err
//!  bare   [trace, term]  [trace,        [trace, handle,   [success,        [code,
//!  term                   [code,msg]]    |E(S)|]           truncated,       message]
//!                                                          failure]
//! ```
//!
//! The bare term on `x` is what makes an ordinary FLT receive pattern match a speculative
//! result **verbatim**; the trace-keyed data on the companion channels are the provenance;
//! the aggregate three collections are on [`SPEC_DELIVERY_CHANNEL`] for an
//! existing consumer that wants one value rather than data on channels.
//!
//! ### A guest branch that computed nothing is a FAILURE, not silence
//!
//! A branch whose guest driver hit an unrecognized head or ran out of per-path fuel reaches
//! tuplespace quiescence like any other: nothing raised, `E(S)` merely emptied. Its
//! projection is empty, so a server that only published `reply` would deliver **nothing at
//! all** for it and be indistinguishable from a branch that legitimately published nothing.
//! The server therefore reads the guest's own `^drive-err` / `^drive-fuel` channels out of
//! each leaf and republishes them as trace-keyed branch failures
//! ([`ErrorCode::GuestEvaluatorRefused`] / [`ErrorCode::GuestEvaluatorExhausted`]) — the
//! same fail-closed check the `rholang` interpreter makes before it reports a normal form,
//! made per-branch.
//!
//! ## Metering
//!
//! The handler funds its sandbox from the host deploy's remaining phlogiston and charges
//! back what it spent, one [`reserve_comm`](rholang::rust::interpreter::metering::MeteredMachine::reserve_comm)
//! call per committed COMM ([`charge_host_comms`]). `ProcessContext` carries no budget — no
//! f1r3node system process has ever needed one — so the host's [`RuntimeBudget`] is bound
//! into the engine by whoever builds the runtime, through [`LookaheadEngine::bind_host`],
//! **after** `create_rho_runtime` returns. Until it is bound the server refuses requests
//! typed rather than running an unfunded (and therefore silently empty) exploration: budgets
//! are F1r3node's, and a speculation that cannot name the budget it draws on must not run.

use std::borrow::Cow;
use std::future::Future;
use std::pin::Pin;
use std::sync::{Arc, OnceLock};

use crypto::rust::hash::blake2b512_random::Blake2b512Random;
use mettail_dovetail_runtime::{SemanticInputLimits, SemanticTransitionInput};
use mettail_grammar_core::{
    CategoryId, InstalledLanguage, InstalledLanguageHandle, InstalledLanguageTable, LanguageRight,
    TheorySortId,
};
use mettail_rholang_codegen::{
    drive_err_channel, drive_fuel_channel, encode_dynamic_native_label, parse_reflected_tag,
    rho_net_drive_call_par, rho_net_drive_float_call_par, DynamicNativeRef, ReflectedCodecBudget,
    ReflectedPositionalContext, LOOKAHEAD_BAND,
};
use models::rhoapi::expr::ExprInstance;
use models::rhoapi::{ListParWithRandom, Par};
use models::rust::utils::{new_gint_par, new_gstring_par};
use rholang::rust::interpreter::accounting::costs::Cost;
use rholang::rust::interpreter::accounting::RuntimeBudget;
use rholang::rust::interpreter::contract_call::ContractCall;
use rholang::rust::interpreter::errors::InterpreterError;
// Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered,
// so no request-admission charge uses the host meter.
// use rholang::rust::interpreter::metering::MeteredMachine;
use rholang::rust::interpreter::system_processes::Definition;
use rspace_plus_plus::rspace::errors::RSpaceError;
use rspace_plus_plus::rspace::rspace_interface::ProduceCommitGuard;

use crate::installed_flt::InstalledFltAdapter;
use crate::language_install::{
    exact_expr, exact_list, exact_string, grammar_fingerprint_label, RholangLanguageRuntime,
};
use crate::lookahead::{
    spec_channel_par, SPEC_ALL_CHANNEL, SPEC_ALL_V2_CHANNEL, SPEC_ALL_V3_CHANNEL,
    SPEC_ALL_V4_CHANNEL, SPEC_DELIVERY_CHANNEL, SPEC_ERR_CHANNEL, SPEC_FAILURE_CHANNEL,
    SPEC_LEAF_CHANNEL, SPEC_N_CHANNEL, SPEC_N_V2_CHANNEL, SPEC_N_V3_CHANNEL, SPEC_N_V4_CHANNEL,
    SPEC_SUCCESS_CHANNEL, SPEC_TRUNCATED_CHANNEL,
};
use crate::native_contract::private_name_tag;
use crate::observation::render_par_text;
use crate::semantic_service::SemanticServiceLimits;

use super::delivery::{resting_on_string, trace_digest};
use super::occurrences::{
    scan_installed_occurrences, scan_top_level_reflected_exprs_granted,
    split_preflighted_top_level_exprs, term_at_path, OccurrenceArena, OccurrenceClass,
    OccurrenceRoster, TopLevelExprOccurrence,
};
use super::search::{ErrorCode, Lookahead, QuiescentLeaf, TraceMode};
use super::service::{LeafProjection, LookaheadRequest, LookaheadResponse, LookaheadService};

/// The ABI version the two `body_ref`s are derived from. Bumping it re-derives both, which is
/// what a wire-incompatible change to the request shape should do.
pub const LOOKAHEAD_ABI_VERSION: &str = "mettail-lookahead-v1";
/// V2 handlers use new channels and body refs; v1 registrations stay exact.
pub const LOOKAHEAD_ABI_VERSION_V2: &str = "mettail-lookahead-v2";
pub const LOOKAHEAD_ABI_VERSION_V3: &str = "mettail-lookahead-v3";
/// V4 grant requests (record 14837) use their own channels and body refs.
pub const LOOKAHEAD_ABI_VERSION_V4: &str = "mettail-lookahead-v4";

/// The lookahead band index of the unbounded request channel.
const SPEC_ALL_INDEX: u8 = 0;
/// The lookahead band index of the bounded request channel.
const SPEC_N_INDEX: u8 = 1;
const SPEC_ALL_V2_INDEX: u8 = 2;
const SPEC_N_V2_INDEX: u8 = 3;
const SPEC_ALL_V3_INDEX: u8 = 4;
const SPEC_N_V3_INDEX: u8 = 5;
const SPEC_ALL_V4_INDEX: u8 = 6;
const SPEC_N_V4_INDEX: u8 = 7;

/// The request envelope that a channel serves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Envelope {
    /// v1: the bare subject. It admits no installed FLT.
    Legacy,
    /// v2: `[2, subject, path claims]`.
    Paths,
    /// v3: `[3, subject, top-level claims]`.
    TopLevel,
    /// v4: `[4, subject, grants, top-level claims]`.
    Grants,
}

/// The result of admission: the subject, its slots in locator order, its
/// inert owners, the fingerprint labels of the languages whose inert roots a
/// host value may hold, and the grant set of the request (record 14847).
type AdmittedSubject = (
    Par,
    Vec<AdmittedLookaheadBinding>,
    Vec<AdmittedDataOccurrence>,
    Vec<String>,
    GrantSet,
);

/// The weight of each charged-back COMM on the host's lane. In the merged node
/// `reserve_comm` lowers the host's budget by this weight, so it must stay one unit:
/// a fired speculative COMM cost the sandbox one unit (see [`charge_host_comms`]).
/// Its label makes speculation legible in a cost trace.
fn speculation_weight() -> Cost {
    Cost::create(1, "speculative COMM charged back to the host deploy")
}

// ══════════════════════════════════════════════════════════════════════════
// A registered guest
// ══════════════════════════════════════════════════════════════════════════

/// How a reflected term of ONE guest language is made to run inside a speculative sandbox.
///
/// Both halves are the caller's to supply because both are the caller's to know — see the
/// module header's `prelude` section.
#[derive(Clone)]
pub struct SpeculationGuest {
    fingerprint: String,
    prelude: Par,
    seed: Arc<dyn Fn(&str, Par, &str) -> Par + Send + Sync>,
    definitions: Option<Arc<dyn Fn() -> Vec<Definition> + Send + Sync>>,
}

impl SpeculationGuest {
    /// A guest whose reflected terms are seeded into its in-Rho quiescence driver with the
    /// ordinary `^drive` seed — `⌜^drive⌝!(⟦P⟧, fuel, @out)`.
    ///
    /// `prelude` is the guest's installed Rho-net program
    /// (`RhoDefaultBackendPlan::installed_rho_net_program_par`).
    pub fn driven(fingerprint: impl Into<String>, prelude: Par) -> Self {
        SpeculationGuest {
            fingerprint: fingerprint.into(),
            prelude,
            seed: Arc::new(|fingerprint, subject, out| {
                rho_net_drive_call_par(fingerprint, subject, out)
            }),
            definitions: None,
        }
    }

    /// A guest whose driver needs the A-S5.8 **float-routed** seed — the shape a
    /// float-bearing language's production run uses, which canonicalizes the raw subject
    /// through the installed `^float` dispatcher before the first `^drive` frame sees it.
    ///
    /// Selected by the caller (`language_is_float_bearing`), never guessed here: a guest
    /// served with the wrong seed reduces differently, and differently-but-plausibly is the
    /// failure mode this module is written to make impossible.
    pub fn float_driven(fingerprint: impl Into<String>, prelude: Par) -> Self {
        SpeculationGuest {
            fingerprint: fingerprint.into(),
            prelude,
            seed: Arc::new(|fingerprint, subject, out| {
                rho_net_drive_float_call_par(fingerprint, subject, out)
            }),
            definitions: None,
        }
    }

    /// A guest with an arbitrary seed builder `(fingerprint, subject, out_channel) -> Par`,
    /// for an evaluator that is neither of the two drive shapes.
    pub fn with_seed(
        fingerprint: impl Into<String>,
        prelude: Par,
        seed: Arc<dyn Fn(&str, Par, &str) -> Par + Send + Sync>,
    ) -> Self {
        SpeculationGuest {
            fingerprint: fingerprint.into(),
            prelude,
            seed,
            definitions: None,
        }
    }

    /// The guest's Tier-3 fold-contract / A-S3 native-handler system processes.
    ///
    /// A **factory**, not a `Vec`: `Definition` is not `Clone` (it carries a boxed handler),
    /// and every served request builds its own fresh sandbox, so each needs its own set.
    /// Speculation over a language's terms needs these for the same reason ordinary
    /// execution does — a native `fold` rule that cannot dispatch simply does not fire, and
    /// the branch quietly reaches a *different* normal form.
    pub fn with_definitions(
        mut self,
        definitions: Arc<dyn Fn() -> Vec<Definition> + Send + Sync>,
    ) -> Self {
        self.definitions = Some(definitions);
        self
    }

    /// The language fingerprint this guest's reflected terms carry.
    pub fn fingerprint(&self) -> &str {
        &self.fingerprint
    }

    /// The guest's installed Rho-net program.
    pub fn prelude(&self) -> &Par {
        &self.prelude
    }

    /// The seed that hands `subject` to this guest's evaluator, pointed at `out_channel`.
    pub fn seed(&self, subject: Par, out_channel: &str) -> Par {
        (self.seed)(&self.fingerprint, subject, out_channel)
    }

    fn definitions(&self) -> Vec<Definition> {
        match &self.definitions {
            Some(factory) => factory(),
            None => Vec::new(),
        }
    }
}

/// Hand-written because two fields are closures, which have no `Debug`. The fingerprint is
/// the guest's identity and is what a diagnostic needs; the other three are reported by
/// presence, which is exactly the question a reader of a failed lookup is asking ("was a
/// prelude registered at all?").
impl std::fmt::Debug for SpeculationGuest {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("SpeculationGuest")
            .field("fingerprint", &self.fingerprint)
            .field("prelude_is_empty", &(self.prelude == Par::default()))
            .field("has_definitions", &self.definitions.is_some())
            .finish()
    }
}

// ══════════════════════════════════════════════════════════════════════════
// The engine
// ══════════════════════════════════════════════════════════════════════════

/// One-way authority tag. In particular, a standalone binding has no
/// conversion into an adopted-genesis consensus authority.
enum BoundLookaheadHost {
    /// Pre-CostV2 legacy callers retain their original epoch and cannot
    /// authorize a RestingComm transition merely by presenting a payload.
    Legacy(RuntimeBudget),
    /// Only the trusted standalone node composition binds this variant. It
    /// authorizes a local CostV2 sandbox, never a consensus root or replay.
    Standalone(RuntimeBudget),
}

impl BoundLookaheadHost {
    fn funding(&self) -> &RuntimeBudget {
        match self {
            Self::Legacy(funding) | Self::Standalone(funding) => funding,
        }
    }

    fn is_standalone(&self) -> bool {
        matches!(self, Self::Standalone(_))
    }
}

/// **The installable request server.** Hand [`definitions`](Self::definitions) to
/// `create_rho_runtime`'s `extra_system_processes` seam, then [`bind_host`](Self::bind_host)
/// the runtime's budget (or, in the standalone node,
/// [`bind_standalone_host`](Self::bind_standalone_host)), and `[*]` / `[n]` are live in every
/// program that runtime reduces.
///
/// Cheap to clone (everything inside is behind an `Arc`), which is what lets
/// the handlers share one immutable host binding.
#[derive(Clone)]
pub struct LookaheadEngine {
    guests: Arc<Vec<SpeculationGuest>>,
    installed_runtime: Option<Arc<RholangLanguageRuntime>>,
    trace_mode: TraceMode,
    /// The host deploy's budget, bound after `create_rho_runtime` returns. A `OnceLock`
    /// rather than a lock: it is written once, read from every handler invocation, and read
    /// on the reduction's hot path — so the read must not be able to block a reducer task.
    host: Arc<OnceLock<BoundLookaheadHost>>,
}

impl Default for LookaheadEngine {
    fn default() -> Self {
        Self::new()
    }
}

impl LookaheadEngine {
    /// An engine with no registered guests: `[*]` over an ordinary process works, `[*]` over
    /// a reflected foreign term is refused typed.
    pub fn new() -> Self {
        LookaheadEngine {
            guests: Arc::new(Vec::new()),
            installed_runtime: None,
            trace_mode: TraceMode::default(),
            host: Arc::new(OnceLock::new()),
        }
    }

    /// Register a guest language. The subject's own fingerprint selects it.
    pub fn with_guest(mut self, guest: SpeculationGuest) -> Self {
        Arc::make_mut(&mut self.guests).push(guest);
        self
    }

    /// Bind the authority directory used to admit versioned installed FLT
    /// requests. Each request still resolves and rechecks its opaque selector.
    pub fn with_language_runtime(mut self, runtime: Arc<RholangLanguageRuntime>) -> Self {
        self.installed_runtime = Some(runtime);
        self
    }

    /// The search mode of the v1 bare API (`^spec-all`, `^spec-n`).
    ///
    /// Every v2 and v3 request explores under [`TraceMode::EveryTrace`], whatever this mode
    /// is: the FIPS reply and its continuation law need every trace. Installed guests also
    /// force [`TraceMode::EveryTrace`].
    ///
    /// [`TraceMode::IndependenceReduced`] (the default) is the only mode in which a guest
    /// whose driver fans out over many independent receivers is tractable at all: the λ
    /// drive of `plus 2 3` expands 404 nodes under it and prunes 513 redundant interleavings.
    pub fn with_trace_mode(mut self, trace_mode: TraceMode) -> Self {
        self.trace_mode = trace_mode;
        self
    }

    /// **Bind the host deploy's budget.** Call once, after `create_rho_runtime` returns, with
    /// `runtime.cost()`.
    ///
    /// The ordering is forced and is not an inconvenience to design around: the
    /// `Definition`s have to exist *before* the runtime that dispatches them, and the budget
    /// belongs to that runtime. `RuntimeBudget` is a handle over shared atomics, so a clone
    /// bound here observes every later `set` — including
    /// `run.rs::inj_on_runtime`'s — rather than a snapshot.
    ///
    /// Returns whether this call is the one that bound it; a second call changes nothing,
    /// because two different budgets behind one engine would mean two answers to *"whose
    /// tokens paid for this exploration?"*.
    pub fn bind_host(&self, budget: RuntimeBudget) -> bool {
        self.host.set(BoundLookaheadHost::Legacy(budget)).is_ok()
    }

    /// Bind a standalone-only CostV2 sandbox authority from the node's trusted
    /// composition. This capability cannot be promoted to a consensus context;
    /// the adopted-genesis policy path lives in Casper, not here. No host work
    /// is metered (DR-131 extension to F1R3Lang, user decision 1 of 2026-10-16).
    /// Returns whether this call bound the engine, as `bind_host` does.
    pub fn bind_standalone_host(&self, funding: RuntimeBudget) -> bool {
        self.host
            .set(BoundLookaheadHost::Standalone(funding))
            .is_ok()
    }

    /// Whether a host budget has been bound.
    pub fn host_bound(&self) -> bool {
        self.host.get().is_some()
    }

    /// Admit the request's installed owner claims before constructing a
    /// sandbox. The structural scanner supplies the complete tagged occurrence
    /// roster. Each roster occurrence needs a claim, and its class selects the
    /// result of that claim (the refusal matrix of the integration plan):
    ///
    /// - A claim on the subject root makes the root a slot. Its owner must
    ///   grant `Reduce`.
    /// - A claim on a `Data` occurrence keeps the occurrence inert. Its owner
    ///   must be live, and the owner needs no right.
    /// - A claim on a `Latent` occurrence also keeps it inert, and its owner
    ///   joins the activation grants of the request (record 14847).
    /// - A `Pattern` occurrence is never a slot or a claim. It needs no claim,
    ///   and it is inert when exactly one activation grant has its language
    ///   and gives `Match` (owner answer OQ14 (a)).
    ///
    /// A claim on a path outside the roster names a native literal, which has
    /// no tag for the scan to find. Such a claim is a slot claim, like a claim
    /// on the root.
    fn admit_subject(
        &self,
        wire_subject: Par,
        host: &RuntimeBudget,
        versioned: bool,
    ) -> Result<AdmittedSubject, String> {
        if !versioned {
            let arena = OccurrenceArena::new();
            if !self
                .scan_and_charge(&wire_subject, &arena, host)?
                .is_empty()
            {
                return Err("legacy lookahead request cannot authorize an installed FLT".into());
            }
            return Ok((wire_subject, Vec::new(), Vec::new(), Vec::new(), GrantSet::default()));
        }
        let (slots, inert, claimed, grants) = {
            let (subject, bindings) = self
                .parse_envelope_and_charge(&wire_subject, host)?
                .ok_or_else(|| "v2 request requires [2, subject, owner-bindings]".to_string())?;
            let arena = OccurrenceArena::new();
            let roster = self.scan_and_charge(subject, &arena, host)?;
            if bindings
                .windows(2)
                .any(|pair| pair[1].path.starts_with(&pair[0].path))
            {
                return Err("v2 owner binding paths may not overlap".into());
            }
            // A v2 binding names a child path. Only a v3 claim names a
            // reflected expression slot of a composite root.
            if !roster.top_level_exprs.is_empty() {
                return Err(
                    "v2 owner bindings do not cover the exact installed occurrence roster".into()
                );
            }
            let mut inert_count = 0;
            let mut patterns: Vec<&str> = Vec::new();
            for occurrence in &roster.paths {
                let claimed = bindings
                    .binary_search_by(|binding| binding.path.cmp(&occurrence.path))
                    .is_ok();
                match (occurrence.class, claimed) {
                    (OccurrenceClass::Pattern, true) => {
                        return Err("v2 owner binding cannot claim a pattern occurrence".into());
                    },
                    // A pattern occurrence needs a grant, checked below.
                    (OccurrenceClass::Pattern, false) => {
                        patterns
                            .try_reserve(1)
                            .map_err(|_| "v2 pattern roster allocation failed".to_string())?;
                        patterns.push(occurrence.fingerprint.as_str());
                    },
                    (_, false) => {
                        return Err(
                            "v2 owner bindings do not cover the exact installed occurrence roster"
                                .into(),
                        );
                    },
                    (OccurrenceClass::TopLevel, true) => {},
                    // A claim keeps a Data or a Latent occurrence inert
                    // (record 14847).
                    (OccurrenceClass::Data | OccurrenceClass::Latent, true) => inert_count += 1,
                }
            }
            let (slots, inert, claimed, grants) = if bindings.is_empty() {
                (Vec::new(), Vec::new(), GrantSet::default(), GrantSet::default())
            } else {
                let runtime = self
                    .installed_runtime
                    .as_ref()
                    .ok_or_else(|| "v2 installed language runtime is not bound".to_string())?;
                // Each roster occurrence has exactly one claim, so the Data
                // claims are exactly `inert_count` of the bindings.
                let mut slots = Vec::new();
                slots
                    .try_reserve(bindings.len().saturating_sub(inert_count))
                    .map_err(|_| "v2 admitted binding roster allocation failed".to_string())?;
                let mut inert = Vec::new();
                inert
                    .try_reserve(inert_count)
                    .map_err(|_| "v2 admitted binding roster allocation failed".to_string())?;
                let mut claimed = GrantSet::default();
                let mut grants = GrantSet::default();
                for binding in &bindings {
                    // Each lookup decodes into its own arena. The arena ends
                    // with the admission of its binding.
                    let lookup = OccurrenceArena::new();
                    let term =
                        self.term_at_path_and_charge(subject, &lookup, &binding.path, host)?;
                    match roster
                        .paths
                        .binary_search_by(|occurrence| occurrence.path.cmp(&binding.path))
                        .map(|index| roster.paths[index].class)
                    {
                        Ok(class @ (OccurrenceClass::Data | OccurrenceClass::Latent)) => {
                            let admitted = self.admit_binding(
                                binding,
                                &term,
                                runtime,
                                ClaimAuthority::Inert,
                                host,
                            )?;
                            let grant = RequestGrant {
                                token: binding.token.clone(),
                                handle: admitted.handle.clone(),
                                fingerprint: grammar_fingerprint_label(
                                    admitted.installed.commitment().language_fingerprint,
                                ),
                                category: None,
                            };
                            // The owner of a Latent claim joins the
                            // activation grants (record 14847) with the
                            // declared category of the claim (record
                            // 14846). Two categories of one owner refuse the
                            // request.
                            if matches!(class, OccurrenceClass::Latent) {
                                grants.insert(RequestGrant {
                                    category: match binding.category {
                                        ClaimCategory::Declared(name) => Some(name.to_owned()),
                                        ClaimCategory::RootConstructor => None,
                                    },
                                    ..grant.clone()
                                })?;
                            }
                            claimed.insert(grant)?;
                            inert.push(AdmittedDataOccurrence { handle: admitted.handle });
                        },
                        // The loop above refused each claim on a Pattern
                        // occurrence. Any other claim names the root, or a
                        // native literal, which has no tag for the scan to find.
                        _ => slots.push(self.admit_binding(
                            binding,
                            &term,
                            runtime,
                            ClaimAuthority::Slot,
                            host,
                        )?),
                    }
                }
                (slots, inert, claimed, grants)
            };
            // A pattern occurrence is inert under exactly one activation
            // grant of its language with `Match` (owner answer OQ14 (a)).
            if patterns.iter().any(|fingerprint| {
                grants
                    .select(fingerprint, Some(LanguageRight::Match))
                    .is_none()
            }) {
                return Err(
                    "v2 owner bindings do not cover the exact installed occurrence roster".into()
                );
            }
            (slots, inert, claimed, grants)
        };
        // The exact envelope has already been parsed and charged. Move its
        // subject out after all borrowed claims expire; cloning it here would
        // duplicate arbitrary caller-controlled structure without metering.
        let subject = take_envelope_subject(wire_subject)
            .ok_or_else(|| "validated v2 envelope lost its subject".to_string())?;
        // A host value may hold an installed root of the language of each
        // claim, under the one claim owner of that language.
        Ok((subject, slots, inert, claimed.labels(None), grants))
    }

    /// Admit a v3 request: one claim for each top-level FLT of the subject,
    /// in expression order. Each FLT becomes a slot under the owner of its
    /// claim, and each slot owner must grant `Reduce`. A guest below the
    /// root refuses the request.
    fn admit_top_level_subject(
        &self,
        wire_subject: Par,
        host: &RuntimeBudget,
    ) -> Result<(Par, Vec<AdmittedLookaheadBinding>), String> {
        let slots = {
            let (subject, claims) = self
                .parse_envelope_v3_and_charge(&wire_subject, host)?
                .ok_or_else(|| "v3 request requires [3, subject, owner-bindings]".to_string())?;
            if claims.iter().any(|claim| claim.context != 0) {
                return Err("v3 top-level guest must be closed".into());
            }
            let occurrences = self.scan_top_level_and_charge(subject, &[], host)?;
            if occurrences.len() != claims.len()
                || occurrences
                    .iter()
                    .zip(&claims)
                    .any(|(occurrence, claim)| occurrence.index != claim.expr_index)
            {
                return Err(
                    "v3 owner locators do not name the exact installed occurrence roster".into()
                );
            }
            let runtime = self
                .installed_runtime
                .as_ref()
                .ok_or_else(|| "v3 installed language runtime is not bound".to_string())?;
            let unclaimed: Vec<Option<&Par>> = Vec::new();
            self.admit_top_level_slots(subject, &occurrences, &claims, unclaimed, runtime, host)?
        };
        let subject = take_envelope_subject(wire_subject)
            .ok_or_else(|| "validated v3 envelope lost its subject".to_string())?;
        Ok((subject, slots))
    }

    /// Admit a v4 request (record 14837, model `accept_subject` of
    /// `LookaheadMultiSlot.v`). The grants are the authority of the request:
    ///
    /// - Each grant resolves to a live handle. Equal handles count as one
    ///   grant.
    /// - A claim names a top-level FLT and one of the grants. The language of
    ///   the grant and the category of the claim must be those of the FLT.
    /// - An unclaimed top-level FLT takes the one grant with its language
    ///   fingerprint and the category of its root constructor.
    /// - Each top-level FLT is a slot, so its grant must give `Reduce`.
    /// - Each `Data` FLT and each `Latent` FLT needs exactly one grant with
    ///   its fingerprint, and it stays inert (record 14847). Two different
    ///   handles for one fingerprint refuse it.
    /// - A `Pattern` FLT is never a slot or a claim. It needs exactly one grant
    ///   with its fingerprint, and that grant must give `Match` (owner answer
    ///   OQ14 (a)).
    ///
    /// The result holds the slots in expression order, and each grant as an
    /// inert owner for the publication guard and as an activation grant. It
    /// also holds the fingerprint labels that exactly one grant has: a host
    /// value may hold an installed root of these languages.
    fn admit_grant_subject(
        &self,
        wire_subject: Par,
        host: &RuntimeBudget,
    ) -> Result<AdmittedSubject, String> {
        let runtime = self
            .installed_runtime
            .as_ref()
            .ok_or_else(|| "v4 installed language runtime is not bound".to_string())?;
        let (slots, owners, data_fingerprints, grants) = {
            let (subject, grant_tokens, claims) = self
                .parse_envelope_v4_and_charge(&wire_subject)?
                .ok_or_else(|| "v4 request requires [4, subject, grants, claims]".to_string())?;
            if claims.iter().any(|claim| claim.context != 0) {
                return Err("v4 top-level guest must be closed".into());
            }
            let mut grants = GrantSet::default();
            for token in grant_tokens {
                let handle = runtime
                    .resolve_all(token, ClaimAuthority::Inert.rights())
                    .map_err(|_| "v4 grant is not a live installed owner".to_string())?;
                // Model `matching_grants`: equal handles count as one grant.
                if grants.contains(&handle) {
                    continue;
                }
                let installed = runtime
                    .service()
                    .table()
                    .authorize_all(&handle, ClaimAuthority::Inert.rights())
                    .map_err(|_| "v4 grant is no longer live".to_string())?;
                let fingerprint =
                    grammar_fingerprint_label(installed.commitment().language_fingerprint);
                grants.insert(RequestGrant {
                    token: token.clone(),
                    handle,
                    fingerprint,
                    category: None,
                })?;
            }
            let arena = OccurrenceArena::new();
            let roster = self.scan_and_charge(subject, &arena, host)?;
            for occurrence in &roster.paths {
                match occurrence.class {
                    // An installed subject is one top-level FLT at the empty
                    // path. The top-level scan below makes it slot 0.
                    OccurrenceClass::TopLevel => {},
                    // Model `check_data`. A grant keeps a Latent FLT inert as
                    // it keeps a Data FLT inert (record 14847).
                    OccurrenceClass::Data | OccurrenceClass::Latent => {
                        if grants.select(&occurrence.fingerprint, None).is_none() {
                            return Err("v4 Data or Latent FLT does not have exactly one grant \
                                        for its language"
                                .into());
                        }
                    },
                    // Owner answer OQ14 (a).
                    OccurrenceClass::Pattern => {
                        if grants
                            .select(&occurrence.fingerprint, Some(LanguageRight::Match))
                            .is_none()
                        {
                            return Err("v4 pattern FLT does not have exactly one grant with \
                                        Match for its language"
                                .into());
                        }
                    },
                }
            }
            // A host value may hold an installed root of each language that
            // exactly one grant has.
            let data_fingerprints = grants.labels(None);
            let occurrences = self.scan_top_level_and_charge(subject, &data_fingerprints, host)?;
            // Model `claims_well_placed`: each claim names a top-level FLT.
            if claims.iter().any(|claim| {
                occurrences
                    .binary_search_by_key(&claim.expr_index, |occurrence| occurrence.index)
                    .is_err()
            }) {
                return Err("v4 claim does not name a top-level FLT".into());
            }
            // Model `root_grant`: an unclaimed FLT takes the one grant with
            // its fingerprint. A claimed FLT names its grant in the claim.
            let mut unclaimed: Vec<Option<&Par>> = Vec::new();
            unclaimed
                .try_reserve_exact(occurrences.len())
                .map_err(|_| "v4 admitted slot roster allocation failed".to_string())?;
            for occurrence in &occurrences {
                if claims
                    .binary_search_by_key(&occurrence.index, |claim| claim.expr_index)
                    .is_ok()
                {
                    unclaimed.push(None);
                    continue;
                }
                let grant = grants
                    .select(&occurrence.fingerprint, None)
                    .ok_or_else(|| {
                        "v4 top-level FLT does not have exactly one grant for its language"
                            .to_string()
                    })?;
                unclaimed.push(Some(&grant.token));
            }
            for claim in &claims {
                // Model `claimed_grant`: the claim names one of the grants.
                let handle = runtime
                    .resolve_all(claim.token, ClaimAuthority::Inert.rights())
                    .map_err(|_| "v4 claim grant is not a live installed owner".to_string())?;
                if !grants.contains(&handle) {
                    return Err("v4 claim names a handle that is not a grant".into());
                }
            }
            let slots = self.admit_top_level_slots(
                subject,
                &occurrences,
                &claims,
                unclaimed,
                runtime,
                host,
            )?;
            let owners = grants.owners();
            (slots, owners, data_fingerprints, grants)
        };
        let subject = take_envelope_subject(wire_subject)
            .ok_or_else(|| "validated v4 envelope lost its subject".to_string())?;
        Ok((subject, slots, owners, data_fingerprints, grants))
    }

    /// Make one slot for each top-level FLT of a v3 or v4 subject, in
    /// expression order. A claimed FLT uses the owner and the category of
    /// its claim. An unclaimed FLT of a v4 request has the token of its
    /// selected grant in `unclaimed` and takes the category of its root
    /// constructor. Every slot owner must grant `Reduce`.
    fn admit_top_level_slots(
        &self,
        subject: &Par,
        occurrences: &[TopLevelExprOccurrence<'_>],
        claims: &[WireTopLevelBinding<'_>],
        unclaimed: Vec<Option<&Par>>,
        runtime: &RholangLanguageRuntime,
        host: &RuntimeBudget,
    ) -> Result<Vec<AdmittedLookaheadBinding>, String> {
        if occurrences.is_empty() {
            return Ok(Vec::new());
        }
        let mut indexes = Vec::new();
        indexes
            .try_reserve_exact(occurrences.len())
            .map_err(|_| "admitted slot roster allocation failed".to_string())?;
        indexes.extend(occurrences.iter().map(|occurrence| occurrence.index));
        // The preceding complete, bounded preflight funds the shared
        // iterative split and its exact guest expressions.
        let (_, guests) = split_preflighted_top_level_exprs(subject, &indexes)
            .ok_or_else(|| "owner locators disappeared after preflight".to_string())?;
        let mut slots = Vec::new();
        slots
            .try_reserve_exact(occurrences.len())
            .map_err(|_| "admitted slot roster allocation failed".to_string())?;
        for (position, (occurrence, guest)) in occurrences.iter().zip(&guests).enumerate() {
            let claim = claims
                .binary_search_by_key(&occurrence.index, |claim| claim.expr_index)
                .ok()
                .and_then(|index| claims.get(index));
            let wire = match (claim, unclaimed.get(position).copied().flatten()) {
                (Some(claim), _) => WireOwnerBinding {
                    path: Vec::new(),
                    token: claim.token,
                    category: ClaimCategory::Declared(claim.category),
                    context: claim.context,
                },
                (None, Some(token)) => WireOwnerBinding {
                    path: Vec::new(),
                    token,
                    category: ClaimCategory::RootConstructor,
                    context: 0,
                },
                (None, None) => {
                    return Err("top-level FLT has no claim and no grant".into());
                },
            };
            let mut admitted =
                self.admit_binding(&wire, guest, runtime, ClaimAuthority::Slot, host)?;
            if grammar_fingerprint_label(admitted.installed.commitment().language_fingerprint)
                != occurrence.fingerprint
            {
                return Err("top-level occurrence fingerprint differs from admitted owner".into());
            }
            admitted.top_level_expr = Some(occurrence.index);
            slots.push(admitted);
        }
        Ok(slots)
    }

    /// Check one claim against the live installed table: the owner and the
    /// rights that `authority` selects, then the fingerprint and the declared
    /// category of the term at the claim path. The result is a slot binding.
    /// The caller of an inert claim keeps only the owner of that binding.
    fn admit_binding(
        &self,
        binding: &WireOwnerBinding<'_>,
        subject: &Par,
        runtime: &RholangLanguageRuntime,
        authority: ClaimAuthority,
        // Changed by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16):
        // admission no longer charges the host. The parameter was `host`.
        _host: &RuntimeBudget,
    ) -> Result<AdmittedLookaheadBinding, String> {
        if binding.context != 0 {
            return Err("v2 nonzero guest context is not supported by closed-term admission".into());
        }
        let handle = runtime
            .resolve_all(binding.token, authority.rights())
            .map_err(|_| authority.refusal().to_string())?;
        let installed = runtime
            .service()
            .table()
            .authorize_all(&handle, authority.rights())
            .map_err(|_| "v2 installed owner is no longer live".to_string())?;
        let fingerprint = grammar_fingerprint_label(installed.commitment().language_fingerprint);
        // Native admission is intentionally limited to the three codec forms
        // below. BigInt, BigRat, and Fixed need their own exact bounded codec
        // paths before they can be accepted as untagged v2 roots.
        if let Some(actual) = reflected_fingerprint(subject) {
            if actual != fingerprint {
                return Err("v2 subject does not have the bound installed owner".into());
            }
        } else if !matches!(
            exact_expr(subject),
            Some(ExprInstance::GString(_) | ExprInstance::GInt(_) | ExprInstance::GBool(_))
        ) {
            return Err(
                "v2 root is neither a reflected FLT nor a supported text/int64/bool literal".into(),
            );
        }
        let limits = installed.language_core().theory.limits;
        let policy = runtime.service().policy().semantic_service;
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // let available = host.remaining().value.max(0) as u64;
        // let work_limit = u64::from(limits.max_steps)
        //     .min(policy.execution.work)
        //     .min(available);
        // if work_limit == 0 {
        //     return Err("v2 installed admission has no funded host work".into());
        // }
        let work_limit = u64::from(limits.max_steps).min(policy.execution.work);
        let byte_limit = (limits.max_output_bytes as usize)
            .min(policy.execution.term_bytes)
            .min(policy.boundary_payload_bytes);
        let mut used = 0;
        let mut cancelled = || false;
        let mut budget =
            ReflectedCodecBudget::new(&mut used, work_limit, byte_limit, &mut cancelled);
        let checked = (|| {
            let native = match exact_expr(subject) {
                Some(ExprInstance::GString(value)) => Some(DynamicNativeRef::Text(value)),
                Some(ExprInstance::GInt(value)) => {
                    Some(DynamicNativeRef::Integer(i128::from(*value)))
                },
                Some(ExprInstance::GBool(value)) => Some(DynamicNativeRef::Boolean(*value)),
                _ => None,
            };
            let reflected_native = if let Some(native) = native {
                let context = ReflectedPositionalContext::new(&fingerprint, &mut budget)
                    .map_err(|_| "v2 native owner context could not be prepared".to_string())?;
                let label = encode_dynamic_native_label(native, &mut budget)
                    .map_err(|_| "v2 native literal could not be reflected".to_string())?;
                Some(
                    context
                        .assemble(&label, Vec::new(), &mut budget)
                        .map_err(|_| "v2 native literal could not be reflected".to_string())?
                        .0,
                )
            } else {
                None
            };
            let adapter = InstalledFltAdapter::new(&installed, &mut budget)
                .map_err(|_| "v2 installed image could not be prepared".to_string())?;
            let (category, sort) = match binding.category {
                ClaimCategory::Declared(name) => adapter
                    .select_category(name, &mut budget)
                    .map_err(|_| "v2 expected category is not bound by the owner".to_string())?,
                // Owner answer OQ1: the root constructor of an unclaimed
                // top-level FLT gives its category.
                ClaimCategory::RootConstructor => adapter
                    .root_category(reflected_native.as_ref().unwrap_or(subject), &mut budget)
                    .ok()
                    .flatten()
                    .ok_or_else(|| {
                        "v4 root constructor does not select exactly one category".to_string()
                    })?,
            };
            let input = adapter
                .to_kernel(
                    reflected_native.as_ref().unwrap_or(subject),
                    category,
                    SemanticInputLimits {
                        work: work_limit,
                        nodes: (limits.max_term_nodes as usize).min(policy.execution.term_nodes),
                        bytes: byte_limit,
                    },
                    &mut budget,
                )
                .map_err(|_| {
                    "v2 subject is not a canonical term of the declared sort".to_string()
                })?;
            Ok::<_, String>((category, sort, input))
        })();
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // let spent = budget.work_used();
        drop(budget);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // if spent > 0 {
        //     MeteredMachine::new(host.clone())
        //         .reserve_primitive(Cost::create(
        //             i64::try_from(spent).unwrap_or(i64::MAX),
        //             "installed lookahead request admission",
        //         ))
        //         .map_err(|_| "v2 installed admission exhausted host phlogiston".to_string())?;
        // }
        let (category, sort, input) = checked?;
        let admitted = AdmittedLookaheadBinding {
            path: binding.path.clone(),
            top_level_expr: None,
            handle,
            installed,
            sort,
            category,
            context: binding.context,
            input,
        };
        Ok(admitted)
    }

    fn term_at_path_and_charge<'a>(
        &self,
        subject: &'a Par,
        arena: &'a OccurrenceArena,
        path: &[u32],
        // Changed by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16):
        // the path lookup no longer charges the host. The parameter was `host`.
        _host: &RuntimeBudget,
    ) -> Result<Cow<'a, Par>, String> {
        let policy = self
            .installed_runtime
            .as_ref()
            .map(|runtime| runtime.service().policy().semantic_service)
            .unwrap_or_else(SemanticServiceLimits::default);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // let work_limit = policy
        //     .execution
        //     .work
        //     .min(host.remaining().value.max(0) as u64);
        // if work_limit == 0 {
        //     return Err("v2 owner path lookup has no funded host work".into());
        // }
        let work_limit = policy.execution.work;
        let mut used = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(
            &mut used,
            work_limit,
            policy.boundary_payload_bytes,
            &mut cancelled,
        );
        let located = term_at_path(subject, arena, path, &mut budget);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // let spent = budget.work_used();
        drop(budget);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // if spent > 0 {
        //     MeteredMachine::new(host.clone())
        //         .reserve_primitive(Cost::create(
        //             i64::try_from(spent).unwrap_or(i64::MAX),
        //             "lookahead owner path lookup",
        //         ))
        //         .map_err(|_| "v2 owner path lookup exhausted host phlogiston".to_string())?;
        // }
        located
            .map_err(|error| error.to_string())?
            .ok_or_else(|| "v2 owner binding path does not exist in subject".to_string())
    }

    fn scan_and_charge<'a>(
        &self,
        subject: &'a Par,
        arena: &'a OccurrenceArena,
        // Changed by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16):
        // the scan no longer charges the host. The parameter was `host`.
        _host: &RuntimeBudget,
    ) -> Result<OccurrenceRoster<'a>, String> {
        let policy = self
            .installed_runtime
            .as_ref()
            .map(|runtime| runtime.service().policy().semantic_service)
            .unwrap_or_else(SemanticServiceLimits::default);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // let work_limit = policy
        //     .execution
        //     .work
        //     .min(host.remaining().value.max(0) as u64);
        // if work_limit == 0 {
        //     return Err("lookahead subject scan has no funded host work".into());
        // }
        let work_limit = policy.execution.work;
        let mut used = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(
            &mut used,
            work_limit,
            policy.boundary_payload_bytes,
            &mut cancelled,
        );
        let scanned = scan_installed_occurrences(subject, arena, &mut budget);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // let spent = budget.work_used();
        drop(budget);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // if spent > 0 {
        //     MeteredMachine::new(host.clone())
        //         .reserve_primitive(Cost::create(
        //             i64::try_from(spent).unwrap_or(i64::MAX),
        //             "lookahead subject occurrence scan",
        //         ))
        //         .map_err(|_| "lookahead subject scan exhausted host phlogiston".to_string())?;
        // }
        scanned.map_err(|error| error.to_string())
    }

    /// Scan the top-level FLTs of a v3 or v4 subject. A host child may hold
    /// an installed root only of a language in `granted` (the granted `Data`
    /// languages of a v4 request).
    fn scan_top_level_and_charge<'a>(
        &self,
        subject: &'a Par,
        granted: &[String],
        // Changed by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16):
        // the scan no longer charges the host. The parameter was `host`.
        _host: &RuntimeBudget,
    ) -> Result<Vec<TopLevelExprOccurrence<'a>>, String> {
        let policy = self
            .installed_runtime
            .as_ref()
            .map(|runtime| runtime.service().policy().semantic_service)
            .unwrap_or_else(SemanticServiceLimits::default);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // let work_limit = policy
        //     .execution
        //     .work
        //     .min(host.remaining().value.max(0) as u64);
        // if work_limit == 0 {
        //     return Err("v3 top-level scan has no funded host work".into());
        // }
        let work_limit = policy.execution.work;
        let mut used = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(
            &mut used,
            work_limit,
            policy.boundary_payload_bytes,
            &mut cancelled,
        );
        let scanned = scan_top_level_reflected_exprs_granted(subject, granted, &mut budget);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // let spent = budget.work_used();
        drop(budget);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // // One proportional charge for the scan and one for the bounded
        // // iterative clone performed by the caller after successful preflight.
        // let charged = spent
        //     .checked_mul(2)
        //     .and_then(|work| i64::try_from(work).ok())
        //     .ok_or_else(|| "v3 scan and clone work exceeds the host charge domain".to_string())?;
        // MeteredMachine::new(host.clone())
        //     .reserve_primitive(Cost::create(charged, "lookahead v3 scan and clone"))
        //     .map_err(|_| "v3 scan and clone exhausted host phlogiston".to_string())?;
        scanned.map_err(|error| error.to_string())
    }

    fn parse_envelope_v3_and_charge<'a>(
        &self,
        subject: &'a Par,
        // Changed by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16):
        // envelope parsing no longer charges the host. The parameter was `host`.
        _host: &RuntimeBudget,
    ) -> Result<Option<(&'a Par, Vec<WireTopLevelBinding<'a>>)>, String> {
        let policy = self
            .installed_runtime
            .as_ref()
            .map(|runtime| runtime.service().policy().semantic_service)
            .unwrap_or_else(SemanticServiceLimits::default);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // let work_limit = policy
        //     .execution
        //     .work
        //     .min(host.remaining().value.max(0) as u64);
        // if work_limit == 0 {
        //     return Err("v3 envelope parsing has no funded host work".into());
        // }
        let work_limit = policy.execution.work;
        let mut used = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(
            &mut used,
            work_limit,
            policy.boundary_payload_bytes,
            &mut cancelled,
        );
        let parsed = parse_envelope_v3_with_charge(subject, |work, bytes| {
            budget
                .charge(work, bytes)
                .map_err(|_| "v3 envelope exceeds the funded request budget".to_string())
        });
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // let spent = budget.work_used();
        drop(budget);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // if spent != 0 {
        //     let charged = i64::try_from(spent)
        //         .map_err(|_| "v3 envelope work exceeds the host charge domain".to_string())?;
        //     MeteredMachine::new(host.clone())
        //         .reserve_primitive(Cost::create(charged, "lookahead v3 envelope parsing"))
        //         .map_err(|_| "v3 envelope parsing exhausted host phlogiston".to_string())?;
        // }
        parsed
    }

    fn parse_envelope_v4_and_charge<'a>(&self, subject: &'a Par) -> Result<ParsedV4<'a>, String> {
        let policy = self
            .installed_runtime
            .as_ref()
            .map(|runtime| runtime.service().policy().semantic_service)
            .unwrap_or_else(SemanticServiceLimits::default);
        let mut used = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(
            &mut used,
            policy.execution.work,
            policy.boundary_payload_bytes,
            &mut cancelled,
        );
        parse_envelope_v4_with_charge(subject, |work, bytes| {
            budget
                .charge(work, bytes)
                .map_err(|_| "v4 envelope exceeds the funded request budget".to_string())
        })
    }

    fn parse_envelope_and_charge<'a>(
        &self,
        subject: &'a Par,
        // Changed by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16):
        // envelope parsing no longer charges the host. The parameter was `host`.
        _host: &RuntimeBudget,
    ) -> Result<Option<(&'a Par, Vec<WireOwnerBinding<'a>>)>, String> {
        let policy = self
            .installed_runtime
            .as_ref()
            .map(|runtime| runtime.service().policy().semantic_service)
            .unwrap_or_else(SemanticServiceLimits::default);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // let work_limit = policy
        //     .execution
        //     .work
        //     .min(host.remaining().value.max(0) as u64);
        // if work_limit == 0 {
        //     return Err("v2 envelope parsing has no funded host work".into());
        // }
        let work_limit = policy.execution.work;
        let mut used = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(
            &mut used,
            work_limit,
            policy.boundary_payload_bytes,
            &mut cancelled,
        );
        let parsed = parse_envelope_v2_with_charge(subject, |work, bytes| {
            budget
                .charge(work, bytes)
                .map_err(|_| "v2 envelope exceeds the funded request budget".to_string())
        });
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // let spent = budget.work_used();
        drop(budget);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // if spent > 0 {
        //     MeteredMachine::new(host.clone())
        //         .reserve_primitive(Cost::create(
        //             i64::try_from(spent).unwrap_or(i64::MAX),
        //             "lookahead v2 envelope parsing",
        //         ))
        //         .map_err(|_| "v2 envelope parsing exhausted host phlogiston".to_string())?;
        // }
        parsed
    }

    /// Six system-process definitions cover v1, v2, and v3. Each version has an
    /// unbounded request channel and a bounded request channel.
    ///
    /// The `fixed_channel`s are the **quoted strings** the lowering sends on, not band
    /// channels: a `Definition` installs a continuation on exactly the channel named, and the
    /// surface emits `@"^spec-all"!(…)`. The `body_ref`s come from
    /// [`LOOKAHEAD_BAND`](mettail_rholang_codegen::LOOKAHEAD_BAND), so they are deterministic
    /// and provably disjoint from f1r3node's own and from the two MeTTaIL contract bands.
    pub fn definitions(&self) -> Vec<Definition> {
        vec![
            self.definition(false, Envelope::Legacy),
            self.definition(true, Envelope::Legacy),
            self.definition(false, Envelope::Paths),
            self.definition(true, Envelope::Paths),
            self.definition(false, Envelope::TopLevel),
            self.definition(true, Envelope::TopLevel),
            self.definition(false, Envelope::Grants),
            self.definition(true, Envelope::Grants),
        ]
    }

    fn definition(&self, bounded: bool, envelope: Envelope) -> Definition {
        let (channel, arity, index, urn, abi) = match (bounded, envelope) {
            (false, Envelope::Legacy) => {
                (SPEC_ALL_CHANNEL, 2, SPEC_ALL_INDEX, "mtl:spec:all", LOOKAHEAD_ABI_VERSION)
            },
            (true, Envelope::Legacy) => {
                (SPEC_N_CHANNEL, 3, SPEC_N_INDEX, "mtl:spec:n", LOOKAHEAD_ABI_VERSION)
            },
            (false, Envelope::Paths) => (
                SPEC_ALL_V2_CHANNEL,
                2,
                SPEC_ALL_V2_INDEX,
                "mtl:spec:all:v2",
                LOOKAHEAD_ABI_VERSION_V2,
            ),
            (true, Envelope::Paths) => {
                (SPEC_N_V2_CHANNEL, 3, SPEC_N_V2_INDEX, "mtl:spec:n:v2", LOOKAHEAD_ABI_VERSION_V2)
            },
            (false, Envelope::TopLevel) => (
                SPEC_ALL_V3_CHANNEL,
                2,
                SPEC_ALL_V3_INDEX,
                "mtl:spec:all:v3",
                LOOKAHEAD_ABI_VERSION_V3,
            ),
            (true, Envelope::TopLevel) => {
                (SPEC_N_V3_CHANNEL, 3, SPEC_N_V3_INDEX, "mtl:spec:n:v3", LOOKAHEAD_ABI_VERSION_V3)
            },
            (false, Envelope::Grants) => (
                SPEC_ALL_V4_CHANNEL,
                2,
                SPEC_ALL_V4_INDEX,
                "mtl:spec:all:v4",
                LOOKAHEAD_ABI_VERSION_V4,
            ),
            (true, Envelope::Grants) => {
                (SPEC_N_V4_CHANNEL, 3, SPEC_N_V4_INDEX, "mtl:spec:n:v4", LOOKAHEAD_ABI_VERSION_V4)
            },
        };
        let engine = self.clone();
        Definition {
            urn: urn.to_string(),
            fixed_channel: spec_channel_par(channel),
            arity,
            body_ref: LOOKAHEAD_BAND.body_ref(index, abi),
            remainder: None,
            handler: Box::new(move |context| {
                let space = context.space.clone();
                let dispatcher = context.dispatcher.clone();
                let engine = engine.clone();
                Box::new(move |args: (Vec<ListParWithRandom>, bool, Vec<Par>)| {
                    let call = ContractCall {
                        space: space.clone(),
                        dispatcher: dispatcher.clone(),
                    };
                    let engine = engine.clone();
                    Box::pin(async move { engine.serve(call, args, bounded, envelope).await })
                        as Pin<Box<dyn Future<Output = Result<Vec<Par>, InterpreterError>> + Send>>
                })
            }),
        }
    }

    // ── serving one request ──────────────────────────────────────────────

    /// Consume one request, explore, publish. The whole of the server.
    async fn serve(
        &self,
        call: ContractCall,
        args: (Vec<ListParWithRandom>, bool, Vec<Par>),
        bounded: bool,
        envelope: Envelope,
    ) -> Result<Vec<Par>, InterpreterError> {
        let urn = match (bounded, envelope) {
            (false, Envelope::Legacy) => SPEC_ALL_CHANNEL,
            (true, Envelope::Legacy) => SPEC_N_CHANNEL,
            (false, Envelope::Paths) => SPEC_ALL_V2_CHANNEL,
            (true, Envelope::Paths) => SPEC_N_V2_CHANNEL,
            (false, Envelope::TopLevel) => SPEC_ALL_V3_CHANNEL,
            (true, Envelope::TopLevel) => SPEC_N_V3_CHANNEL,
            (false, Envelope::Grants) => SPEC_ALL_V4_CHANNEL,
            (true, Envelope::Grants) => SPEC_N_V4_CHANNEL,
        };
        let versioned = envelope != Envelope::Legacy;
        // The arriving datum's randomness IS the deploy's, split at the position the send
        // occupied — so every name a speculation mints is a function of the deploy and two
        // validators serving the same request mint the same ones. Read before `unapply`,
        // which consumes `args`.
        let seed_random = args
            .0
            .first()
            .map(|datum| datum.random_state.clone())
            .unwrap_or_default();
        let Some((_produce, is_replay, previous, payload)) = call.unapply(args) else {
            return Err(InterpreterError::IllegalArgumentError(format!(
                "{urn}: not a single-message contract call"
            )));
        };

        let mut publisher = Publisher {
            call: &call,
            random: Blake2b512Random::from_bytes(&seed_random),
            is_replay,
            previous,
            index: 0,
            guard: None,
        };

        // ── the operands ─────────────────────────────────────────────────
        let (subject, lookahead, reply) = match parse_request_owned(payload, bounded) {
            Ok(operands) => operands,
            Err(message) => {
                // A malformed request is REPORTED, not silently dropped: the send committed,
                // so something is going to wait for an answer forever otherwise.
                publisher
                    .publish(
                        request_error_datum(ErrorCode::Interpreter, &message),
                        &spec(SPEC_ERR_CHANNEL),
                    )
                    .await?;
                return Err(InterpreterError::IllegalArgumentError(format!("{urn}: {message}")));
            },
        };

        // ── the budget ───────────────────────────────────────────────────
        let Some(bound_host) = self.host.get() else {
            let message = format!(
                "{urn}: no host budget is bound to the lookahead engine, so this exploration \
                 cannot be funded or charged back. An unfunded sandbox evaluates nothing and \
                 would return an empty answer that is indistinguishable from a search that \
                 found none — refusing instead. Bind it with LookaheadEngine::bind_host."
            );
            publisher
                .publish(
                    request_error_datum(ErrorCode::Bootstrap, &message),
                    &spec(SPEC_ERR_CHANNEL),
                )
                .await?;
            return Err(InterpreterError::SetupError(message));
        };
        let host = bound_host.funding();

        let admitted: Result<AdmittedSubject, String> = match envelope {
            Envelope::TopLevel => {
                self.admit_top_level_subject(subject, host)
                    .map(|(subject, bindings)| {
                        (subject, bindings, Vec::new(), Vec::new(), GrantSet::default())
                    })
            },
            Envelope::Grants => self.admit_grant_subject(subject, host),
            Envelope::Legacy | Envelope::Paths => self.admit_subject(subject, host, versioned),
        };
        let (subject, installed_bindings, data_occurrences, data_fingerprints, grants) =
            match admitted {
                Ok(admitted) => admitted,
                Err(message) => {
                    publisher
                        .publish(
                            request_error_datum(ErrorCode::Bootstrap, &message),
                            &spec(SPEC_ERR_CHANNEL),
                        )
                        .await?;
                    return Ok(Vec::new());
                },
            };
        if !(installed_bindings.is_empty() && data_occurrences.is_empty()) {
            let runtime = self
                .installed_runtime
                .as_ref()
                .expect("admitted installed bindings require a live runtime");
            publisher.guard = Some(Arc::new(InstalledLookaheadPublication::new(
                Arc::clone(runtime.service().table()),
                &installed_bindings,
                data_occurrences,
            )));
        }

        // ── which guest, if any ──────────────────────────────────────────
        let guest = match if installed_bindings.is_empty() && grants.is_empty() {
            self.guest_for(&subject)
        } else {
            Ok(None)
        } {
            Ok(guest) => guest,
            Err(refusal) => {
                // ★ The DATUM names only the refused fingerprint. The engine's guest list —
                // which languages this binary was built with, in the order they were
                // registered — is node configuration, and goes to the operator's log instead.
                // See [`GuestRefusal`].
                publisher
                    .publish(
                        request_error_datum(ErrorCode::Bootstrap, &refusal.published()),
                        &spec(SPEC_ERR_CHANNEL),
                    )
                    .await?;
                tracing::warn!("lookahead: {refusal}");
                return Ok(Vec::new());
            },
        };

        // ★ `prelude | seed(⟦P⟧)` for a registered guest; the bare subject otherwise. This
        // is the line the module header's `prelude` warning is about.
        // A request with a slot or a grant runs through the installed
        // provider (record 14847).
        let request = if !(installed_bindings.is_empty() && grants.is_empty()) {
            let projection = if installed_bindings.len() == 1
                && installed_bindings[0].path.is_empty()
                && installed_bindings[0].top_level_expr.is_none()
            {
                LeafProjection::InstalledGuestRoot
            } else {
                LeafProjection::Configuration
            };
            let runtime = self
                .installed_runtime
                .as_ref()
                .expect("admitted installed bindings or grants require a live runtime")
                .clone();
            LookaheadRequest::new(subject, lookahead)
                .with_projection(projection)
                .with_installed_bindings(runtime, installed_bindings)
                .with_installed_data_fingerprints(data_fingerprints)
                .with_installed_grants(grants)
        } else {
            match guest {
                Some(guest) => {
                    LookaheadRequest::new(guest.seed(subject, SPEC_LEAF_CHANNEL), lookahead)
                        .with_prelude(guest.prelude.clone())
                        .with_projection(LeafProjection::resting_on(SPEC_LEAF_CHANNEL))
                        .with_definitions(guest.definitions())
                },
                None => LookaheadRequest::new(subject, lookahead)
                    .with_projection(LeafProjection::Configuration)
                    .with_installed_runtime(self.installed_runtime.clone()),
            }
        }
        .with_trace_mode(match versioned {
            true => TraceMode::EveryTrace,
            false => self.trace_mode,
        });

        // ── the exploration ──────────────────────────────────────────────
        let attempt = if bound_host.is_standalone() {
            LookaheadService::serve_local(request, publisher.random.clone(), host).await
        } else {
            LookaheadService::serve(request, publisher.random.clone(), host).await
        };

        // ── the charge-back, BEFORE anything is delivered ────────────────
        //
        // An exploration the deploy cannot afford must not also hand back an answer: the
        // failure is reported and the results are withheld, exactly as an over-budget
        // program produces no output.
        // The attempt carries the same receipt after a response or an error.
        // A provider may refuse after earlier sandbox COMMs; settle those
        // before publishing even the refusal datum.
        let outcome = match attempt.settle(host, speculation_weight()) {
            Ok(outcome) => outcome,
            Err(failure) => {
                // `{error}`, not `{error:?}`: this string becomes a `^spec-err` datum, and
                // `InterpreterError`'s derived `Debug` is generated code — the same
                // build-artifact-in-consensus-bytes hazard `SpeculationError`'s `Display` header
                // spells out. `InterpreterError` has a hand-written `Display`.
                let datum = request_error_datum(
                    ErrorCode::OutOfPhlogistons,
                    &format!(
                        "the exploration committed {} COMM(s) the host could not pay for: \
                     {charged} charged before {error}",
                        failure.owed.value,
                        charged = failure.charged,
                        error = failure.error,
                    ),
                );
                publisher.publish(datum, &spec(SPEC_ERR_CHANNEL)).await?;
                return Err(InterpreterError::OutOfPhlogistonsError);
            },
        };

        let response = match outcome {
            Ok(response) => response,
            Err(error) => {
                let datum = request_error_datum(
                    ErrorCode::of(&error),
                    &format!("the exploration could not run: {error}"),
                );
                publisher.publish(datum, &spec(SPEC_ERR_CHANNEL)).await?;
                return Ok(Vec::new());
            },
        };

        self.publish_response(&mut publisher, response, guest, &reply, versioned)
            .await
    }

    /// Publish one served response onto the five channels of the module header's diagram.
    async fn publish_response(
        &self,
        publisher: &mut Publisher<'_>,
        response: LookaheadResponse,
        guest: Option<&SpeculationGuest>,
        reply: &Par,
        versioned: bool,
    ) -> Result<Vec<Par>, InterpreterError> {
        let LookaheadResponse {
            reply: terms,
            success,
            failure,
            truncated,
            error,
            delivery,
            exploration,
            ..
        } = response;

        // A v2 reply is ONE RSpace produce with two PathMap payloads in the
        // approved order: the finished and running branches, then the aborted
        // ones. The complete delivery was assembled before this point; a
        // service-level rendering refusal cannot leak a partial success/failure
        // answer onto the public channel. V1, the explicit bare API, retains its
        // original one-bare-term-per-success ABI for existing programs.
        let published = if versioned {
            if let Some(datum) = error.as_ref() {
                publisher
                    .publish(datum.clone(), &spec(SPEC_ERR_CHANNEL))
                    .await?;
                return Ok(Vec::new());
            }
            let [success_name, failure_name] = delivery.fips_reply();
            let payloads = [success_name.clone(), failure_name.clone()];
            publisher.publish_payloads(&payloads, reply).await?;
            payloads.to_vec()
        } else {
            let mut published = Vec::with_capacity(terms.len());
            for term in terms {
                publisher.publish(term.clone(), reply).await?;
                published.push(term);
            }
            published
        };

        // The trace-keyed per-branch provenance.
        for report in success.iter() {
            publisher
                .publish(report.datum.clone(), &spec(SPEC_SUCCESS_CHANNEL))
                .await?;
        }
        for datum in failure.iter() {
            publisher
                .publish(datum.clone(), &spec(SPEC_FAILURE_CHANNEL))
                .await?;
        }
        for datum in truncated.iter() {
            publisher
                .publish(datum.clone(), &spec(SPEC_TRUNCATED_CHANNEL))
                .await?;
        }

        // ★ A guest branch that reached quiescence WITHOUT computing anything: the driver
        // refused the head or ran out of fuel. Republished as a trace-keyed branch failure
        // rather than left as an empty projection nobody can see. See the module header.
        if let Some(guest) = guest {
            for leaf in exploration.success.iter() {
                for datum in guest_evaluator_failures(guest, leaf) {
                    publisher
                        .publish(datum, &spec(SPEC_FAILURE_CHANNEL))
                        .await?;
                }
            }
        }

        // A request-level refusal the service itself raised (a leaf it could not render).
        if let Some(datum) = error {
            publisher.publish(datum, &spec(SPEC_ERR_CHANNEL)).await?;
        }

        // ★ The FIPS's own three collections, as ONE datum.
        let [success_set, truncated_set, failure_set] = delivery.as_slice();
        let collections =
            ground_list(vec![success_set.clone(), truncated_set.clone(), failure_set.clone()]);
        publisher
            .publish(collections, &spec(SPEC_DELIVERY_CHANNEL))
            .await?;

        Ok(published)
    }

    /// The registered guest a subject belongs to.
    ///
    /// `Ok(None)` is *"this is not a reflected foreign term at all"* — an ordinary process,
    /// explored as itself. `Err` is *"this IS a foreign term and no evaluator is
    /// registered"*, which must never be silently explored as an inert value.
    ///
    /// The `Err` is a [`GuestRefusal`] rather than a `String` because the refusal has **two
    /// audiences with different rules**: see that type's header.
    fn guest_for(&self, subject: &Par) -> Result<Option<&SpeculationGuest>, GuestRefusal> {
        let Some(fingerprint) = reflected_fingerprint(subject) else {
            return Ok(None);
        };
        match self
            .guests
            .iter()
            .find(|guest| guest.fingerprint == fingerprint)
        {
            Some(guest) => Ok(Some(guest)),
            None => Err(GuestRefusal {
                fingerprint,
                registered: self
                    .guests
                    .iter()
                    .map(|guest| guest.fingerprint.clone())
                    .collect(),
            }),
        }
    }
}

/// **A refused subject, split by audience.** The whole type exists because the two audiences
/// obey different rules, and rendering one string for both put node configuration on chain.
///
/// The refusal used to be one `String` embedding `{registered:?}` — the engine's guest list,
/// built by iterating `self.guests` in `with_guest` **registration order** — and that string
/// became a `^spec-err` datum, which `Publisher::publish` `produce`s into the live deploy's
/// RSpace.
///
/// Both halves of it are node configuration rather than a function of the program:
///
/// | what | why it is not a property of the deploy |
/// |---|---|
/// | the **contents** | which languages this binary was built with — a `--features` decision, and for a host embedding the engine, a decision made in that host's `main` |
/// | the **order** | the sequence of [`LookaheadEngine::with_guest`] calls, which no deploy can observe or reproduce |
///
/// ★ It is the one member of this defect class that **no deploy-derived seed could ever
/// repair**: the former store indices in `step_digest` and `reify`'s map order were at least
/// computed from the configuration, so canonicalising them recovers a function of the program. A list of what
/// some other binary was compiled with is not in the program at all. Two validators built from
/// the same source with different feature sets would publish different bytes for the same
/// refusal — and *neither would be wrong*.
///
/// So the datum names only the **refused fingerprint**, which is read off the subject and is
/// therefore program-derived; the engine's inventory goes to the operator through
/// [`Display`](std::fmt::Display) and `tracing`, where it is a diagnostic and not a value
/// anybody has to agree on.
///
/// ⚠ The two renderings must stay different. `the_refusal_datum_carries_no_node_configuration`
/// asserts exactly that: the published text names the fingerprint and no registered guest.
#[derive(Clone, Debug, PartialEq, Eq)]
struct GuestRefusal {
    /// The language fingerprint carried by the refused subject. **Program-derived** — read off
    /// the reflected term's own ABI head — so it is safe to publish.
    fingerprint: String,
    /// The fingerprints registered with this engine, in registration order. **Node
    /// configuration**, host-side only, never a datum.
    registered: Vec<String>,
}

impl GuestRefusal {
    /// The text that becomes the `^spec-err` datum: the refused fingerprint and the reason,
    /// and nothing about this node.
    ///
    /// It still says *"no evaluator is registered"* — the phrase a consumer greps and
    /// `x7_lookahead_end_to_end::an_unregistered_guest_is_refused_loudly` asserts — because the
    /// fix is to stop publishing the **inventory**, not to stop publishing the **fact**.
    fn published(&self) -> String {
        format!(
            "the subject is a reflected term of language {:?}, for which no evaluator is \
             registered with the lookahead engine. A reflected term is INERT without its \
             guest's installed program, so exploring it would find one leaf and hand back the \
             subject itself as though it were a normal form. Refusing instead.",
            self.fingerprint
        )
    }
}

/// The **host-side** rendering: the published text plus the engine's inventory, for an operator
/// who has to work out which feature or which `with_guest` call is missing. Never published.
impl std::fmt::Display for GuestRefusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "{} Registered with this engine, in registration order: {:?}.",
            self.published(),
            self.registered
        )
    }
}

// ══════════════════════════════════════════════════════════════════════════
// Publishing
// ══════════════════════════════════════════════════════════════════════════

/// Recheck every installed owner at the exact RSpace produce commit. The
/// registry lock is held only around the synchronous commit closure, never
/// across the asynchronous producer or the speculative search. A slot owner
/// must still grant `Reduce`. The owner of an inert `Data` occurrence, and
/// each grant of a v4 request, must still be live.
struct InstalledLookaheadPublication {
    table: Arc<InstalledLanguageTable>,
    handles: Vec<InstalledLanguageHandle>,
    data_owners: Vec<InstalledLanguageHandle>,
}

impl InstalledLookaheadPublication {
    /// The guard of an admitted request: the owner of each slot, and each
    /// inert owner (a v2 `Data` claim or a v4 grant).
    fn new(
        table: Arc<InstalledLanguageTable>,
        slots: &[AdmittedLookaheadBinding],
        inert: Vec<AdmittedDataOccurrence>,
    ) -> Self {
        Self {
            table,
            handles: slots.iter().map(|binding| binding.handle.clone()).collect(),
            data_owners: inert
                .into_iter()
                .map(|occurrence| occurrence.handle)
                .collect(),
        }
    }
}

impl ProduceCommitGuard for InstalledLookaheadPublication {
    fn with_commit(&self, commit: Box<dyn FnOnce() + '_>) -> Result<(), RSpaceError> {
        let slots = self
            .handles
            .iter()
            .map(|handle| (handle, ClaimAuthority::Slot.rights()));
        let inert = self
            .data_owners
            .iter()
            .map(|handle| (handle, ClaimAuthority::Inert.rights()));
        self.table
            .with_authorized_batch(slots.chain(inert), commit)
            .map_err(|_| RSpaceError::ProduceCommitDenied)
    }
}

/// Produces the server's data back into the running program, one datum at a time, each with
/// its own randomness.
///
/// Every publication goes through f1r3node's own [`ContractCall`] producer, which is what
/// makes the delivery **concurrent**: `produce` matches whatever continuation is waiting and
/// dispatches it inside this reduction, so the collecting `for` fires in the same round the
/// request did.
///
/// [`ContractCall::unapply`]'s producer is `FnOnce`, so one is built per datum. That is not a
/// workaround: it is the seam at which each datum gets its own `Blake2b512Random`, split from
/// the request's at the datum's position — exactly as `Reduce::eval_par` splits a parallel
/// composition's, and with the same `i16` position type.
struct Publisher<'call> {
    call: &'call ContractCall,
    random: Blake2b512Random,
    is_replay: bool,
    previous: Vec<Par>,
    index: i16,
    guard: Option<Arc<dyn ProduceCommitGuard>>,
}

impl Publisher<'_> {
    async fn publish(&mut self, datum: Par, channel: &Par) -> Result<(), InterpreterError> {
        self.publish_payloads(&[datum], channel).await
    }

    /// One RSpace produce, so all payloads enter the same datum atomically.
    async fn publish_payloads(
        &mut self,
        payloads: &[Par],
        channel: &Par,
    ) -> Result<(), InterpreterError> {
        // `Blake2b512Random::split_short` takes an `i16`, which is also the width
        // `Reduce::eval_par` splits a parallel composition at. Exhausting it would mean one
        // request delivered 32 768 data; refusing is honest, silently reusing a split would
        // mint two names that must differ.
        if self.index == i16::MAX {
            return Err(InterpreterError::IllegalArgumentError(
                "a lookahead response exceeded 32767 published data, which is the width of \
                 the randomness split f1r3node uses for a parallel composition"
                    .to_string(),
            ));
        }
        let random = self.random.split_short(self.index);
        self.index += 1;
        let args = (
            vec![ListParWithRandom {
                pars: Vec::new(),
                random_state: random.to_bytes(),
                ..ListParWithRandom::default()
            }],
            self.is_replay,
            self.previous.clone(),
        );
        let producer = match &self.guard {
            Some(guard) => self.call.unapply_guarded(args, Arc::clone(guard)),
            None => self.call.unapply(args),
        };
        let Some((produce, _, _, _)) = producer else {
            return Err(InterpreterError::IllegalArgumentError(
                "the lookahead publisher could not build a producer".to_string(),
            ));
        };
        produce(payloads, channel).await?;
        Ok(())
    }
}

// ══════════════════════════════════════════════════════════════════════════
// Request parsing and wire shapes
// ══════════════════════════════════════════════════════════════════════════

/// Authority admitted against the live installed table, independent of the
/// caller's serialized claims. The opaque handle retains its revocation epoch;
/// publication must revalidate it under the table's commit guard.
pub(crate) struct AdmittedLookaheadBinding {
    pub(crate) path: Vec<u32>,
    /// `Some(index)` is the disjoint v3 top-level expression locator. Its
    /// `path` is empty only for compatibility with the shared checked adapter;
    /// it is never interpreted as a v2 root binding.
    pub(crate) top_level_expr: Option<usize>,
    pub(crate) handle: InstalledLanguageHandle,
    pub(crate) installed: Arc<InstalledLanguage>,
    pub(crate) sort: TheorySortId,
    pub(crate) category: CategoryId,
    pub(crate) context: u32,
    /// Exact, checked structural input, including native-literal roots that
    /// have no constructor-head fingerprint.
    pub(crate) input: SemanticTransitionInput,
}

/// A claimed `Data` or `Latent` occurrence. The occurrence is a value in the
/// subject, and no provider reduces it, so it stays inert. Admission checked
/// that its owner was live and that the owner binds the declared category.
/// Publication checks again that the owner is live. A v4 request gives one
/// such owner for each grant, so publication checks every grant again.
pub(crate) struct AdmittedDataOccurrence {
    pub(crate) handle: InstalledLanguageHandle,
}

/// The authority that a v2 claim needs. A slot reduces in the sandbox, so
/// its owner must grant `Reduce`. An inert occurrence never reduces, so a
/// live owner is enough (the refusal matrix of
/// `docs/design/plans/installed-gslt-lookahead-integration.md`).
#[derive(Clone, Copy)]
enum ClaimAuthority {
    Slot,
    Inert,
}

impl ClaimAuthority {
    /// The rights that the owner of the claim must grant. An empty list
    /// checks only that the owner is live.
    fn rights(self) -> &'static [LanguageRight] {
        match self {
            Self::Slot => &[LanguageRight::Reduce],
            Self::Inert => &[],
        }
    }

    /// The refusal of a claim whose selector fails `rights`.
    fn refusal(self) -> &'static str {
        match self {
            Self::Slot => "v2 installed owner selector is not authorized for Reduce",
            Self::Inert => "v2 installed owner selector is not a live installed owner",
        }
    }
}

struct WireOwnerBinding<'a> {
    path: Vec<u32>,
    token: &'a Par,
    category: ClaimCategory<'a>,
    context: u32,
}

/// The category of a claim. A v2 or v3 claim, and a v4 claim, declare it. An
/// unclaimed top-level FLT of a v4 request takes the category of its root
/// constructor (owner answer OQ1).
#[derive(Clone, Copy)]
enum ClaimCategory<'a> {
    Declared(&'a str),
    RootConstructor,
}

/// One distinct grant of a request: its wire token, its live handle and the
/// fingerprint label of its language.
#[derive(Clone)]
pub(crate) struct RequestGrant {
    pub(crate) token: Par,
    pub(crate) handle: InstalledLanguageHandle,
    pub(crate) fingerprint: String,
    /// The declared category of the v2 claim on a `Latent` occurrence that
    /// made this grant. A v4 grant has none. An activated root that is not
    /// the value of a construct request takes this category, else the
    /// category of its root constructor (record 14846, owner answer OQ1). Two
    /// such claims of one handle with two categories refuse the request.
    pub(crate) category: Option<String>,
}

/// The grants of an admitted request, normalized once at admission: sorted by
/// the fingerprint label of their language, with no two equal handles (model
/// `matching_grants`). A v4 request grants each handle of its grant list. A v2
/// request grants the owner of each claim on a `Latent` occurrence (record
/// 14847). Admission, the pattern check of the provider and the publication
/// of a configuration select a grant only through [`GrantSet::select`]. The
/// order does not depend on the request, so the index of a grant stays stable
/// across a continuation.
#[derive(Clone, Default)]
pub(crate) struct GrantSet {
    grants: Vec<RequestGrant>,
}

impl GrantSet {
    /// Add `grant`. An equal handle counts as one grant. An equal handle with
    /// another declared category is ambiguous, so the request is refused
    /// (record 14846). A new grant follows the grants with an equal or a lower
    /// fingerprint label.
    pub(crate) fn insert(&mut self, grant: RequestGrant) -> Result<(), String> {
        if let Some(kept) = self.grants.iter().find(|kept| kept.handle == grant.handle) {
            return match kept.category == grant.category {
                true => Ok(()),
                false => Err("v2 Latent claims of one owner declare two categories".into()),
            };
        }
        self.grants
            .try_reserve(1)
            .map_err(|_| "grant roster allocation failed".to_string())?;
        let position = self
            .grants
            .partition_point(|kept| kept.fingerprint <= grant.fingerprint);
        self.grants.insert(position, grant);
        Ok(())
    }

    /// Whether `handle` is one of the grants.
    fn contains(&self, handle: &InstalledLanguageHandle) -> bool {
        self.grants.iter().any(|grant| grant.handle == *handle)
    }

    /// The one grant with `fingerprint` (model `select_grant`). With `right`,
    /// that grant must also give `right` (owner answer OQ14 (a) for `Match`).
    /// The set holds no two equal handles, so a second grant with
    /// `fingerprint` is a different handle, and the result is `None`.
    pub(crate) fn select(
        &self,
        fingerprint: &str,
        right: Option<LanguageRight>,
    ) -> Option<&RequestGrant> {
        let mut matching = self
            .grants
            .iter()
            .filter(|grant| grant.fingerprint == fingerprint);
        match (matching.next(), matching.next()) {
            (Some(grant), None) => right
                .is_none_or(|right| grant.handle.rights().contains(right))
                .then_some(grant),
            _ => None,
        }
    }

    /// The fingerprint labels for which [`select`](Self::select) finds a
    /// grant with `right`, each once, in the order of the set.
    pub(crate) fn labels(&self, right: Option<LanguageRight>) -> Vec<String> {
        let mut labels = Vec::with_capacity(self.grants.len());
        for grant in &self.grants {
            if self.select(&grant.fingerprint, right).is_some() {
                labels.push(grant.fingerprint.clone());
            }
        }
        labels
    }

    /// Whether the request has no grant.
    pub(crate) fn is_empty(&self) -> bool {
        self.grants.is_empty()
    }

    /// Each grant as an inert owner, for the publication guard.
    fn owners(&self) -> Vec<AdmittedDataOccurrence> {
        self.grants
            .iter()
            .map(|grant| AdmittedDataOccurrence { handle: grant.handle.clone() })
            .collect()
    }
}

/// The parts of a v4 envelope: the subject, the grant tokens and the claims.
type ParsedV4<'a> = Option<(&'a Par, &'a [Par], Vec<WireTopLevelBinding<'a>>)>;

struct WireTopLevelBinding<'a> {
    expr_index: usize,
    token: &'a Par,
    category: &'a str,
    context: u32,
}

/// Move the validated subject out of an owned v2, v3 or v4 envelope. The
/// caller must first parse the envelope with its version's parser, so this
/// positional extraction has no independent interpretation of
/// program-controlled wire data. The subject is field 1 of each version.
fn take_envelope_subject(mut envelope: Par) -> Option<Par> {
    let ExprInstance::EListBody(list) = envelope.exprs.first_mut()?.expr_instance.as_mut()? else {
        return None;
    };
    matches!(list.ps.len(), 3 | 4).then(|| std::mem::take(&mut list.ps[1]))
}

/// The exact v2 first datum is `[2, subject, owner-bindings]`; each binding is
/// `[path, opaque-handle, expected-category, context]`. A claim never grants
/// authority: resolution and structural admission happen separately.
fn parse_envelope_v2_with_charge<'a>(
    subject: &'a Par,
    mut charge: impl FnMut(usize, usize) -> Result<(), String>,
) -> Result<Option<(&'a Par, Vec<WireOwnerBinding<'a>>)>, String> {
    charge(1, 0)?;
    let Some([version, actual, claims]) = exact_list(subject) else {
        return Ok(None);
    };
    if ground_int(version) != Some(2) {
        return Ok(None);
    }
    let claims =
        exact_list(claims).ok_or_else(|| "v2 owner-bindings must be an exact list".to_string())?;
    charge(
        claims.len(),
        claims
            .len()
            .checked_mul(32)
            .ok_or_else(|| "v2 binding roster is too large".to_string())?,
    )?;
    let mut bindings = Vec::new();
    bindings
        .try_reserve(claims.len())
        .map_err(|_| "v2 binding roster allocation failed".to_string())?;
    for claim in claims {
        charge(1, 0)?;
        let Some([path, token, category, context]) = exact_list(claim) else {
            return Err("v2 owner binding must have four fields".into());
        };
        let indices =
            exact_list(path).ok_or_else(|| "v2 owner path must be an exact list".to_string())?;
        charge(
            indices.len(),
            indices
                .len()
                .checked_mul(4)
                .ok_or_else(|| "v2 owner path is too long".to_string())?,
        )?;
        let mut path = Vec::new();
        path.try_reserve(indices.len())
            .map_err(|_| "v2 owner path allocation failed".to_string())?;
        for index in indices {
            path.push(
                ground_int(index)
                    .and_then(|index| u32::try_from(index).ok())
                    .ok_or_else(|| "v2 owner path contains a noncanonical index".to_string())?,
            );
        }
        let category = exact_string(category)
            .filter(|category| !category.is_empty())
            .ok_or_else(|| "v2 owner category must be a nonempty string".to_string())?;
        charge(category.len(), 0)?;
        let context = ground_int(context)
            .and_then(|context| u32::try_from(context).ok())
            .ok_or_else(|| "v2 owner context must be a nonnegative coordinate".to_string())?;
        bindings.push(WireOwnerBinding {
            path,
            token,
            category: ClaimCategory::Declared(category),
            context,
        });
    }
    charge(bindings.len(), 0)?;
    if bindings.windows(2).any(|pair| pair[0].path >= pair[1].path) {
        return Err("v2 owner paths must be distinct and strictly ordered".into());
    }
    Ok(Some((actual, bindings)))
}

/// V3 retains the three-field envelope but uses a disjoint, typed locator.
/// It holds one or more claims with strictly increasing expression indexes;
/// every other shape fails before any sandbox is constructed.
fn parse_envelope_v3_with_charge<'a>(
    envelope: &'a Par,
    mut charge: impl FnMut(usize, usize) -> Result<(), String>,
) -> Result<Option<(&'a Par, Vec<WireTopLevelBinding<'a>>)>, String> {
    charge(1, 0)?;
    let Some([version, subject, claims]) = exact_list(envelope) else {
        return Ok(None);
    };
    if ground_int(version) != Some(3) {
        return Ok(None);
    }
    let claims =
        exact_list(claims).ok_or_else(|| "v3 owner-bindings must be an exact list".to_string())?;
    if claims.is_empty() {
        return Err("v3 requires at least one closed top-level owner binding".into());
    }
    let bindings = parse_top_level_claims(claims, "v3", &mut charge)?;
    Ok(Some((subject, bindings)))
}

/// The v4 envelope `[4, subject, grants, claims]` (record 14837). Each grant
/// is an opaque language handle. Each claim has the v3 shape
/// `[["expr", index], grant, category, context]`, and a claim is optional, so
/// the claim list can be empty. Resolution and admission happen separately.
fn parse_envelope_v4_with_charge<'a>(
    envelope: &'a Par,
    mut charge: impl FnMut(usize, usize) -> Result<(), String>,
) -> Result<ParsedV4<'a>, String> {
    charge(1, 0)?;
    let Some([version, subject, grants, claims]) = exact_list(envelope) else {
        return Ok(None);
    };
    if ground_int(version) != Some(4) {
        return Ok(None);
    }
    let grants = exact_list(grants).ok_or_else(|| "v4 grants must be an exact list".to_string())?;
    charge(grants.len(), 0)?;
    let claims = exact_list(claims).ok_or_else(|| "v4 claims must be an exact list".to_string())?;
    let bindings = parse_top_level_claims(claims, "v4", &mut charge)?;
    Ok(Some((subject, grants, bindings)))
}

/// The typed top-level claims of a v3 or v4 envelope. The expression indexes
/// must increase strictly (model `claims_well_placed`).
fn parse_top_level_claims<'a>(
    claims: &'a [Par],
    version: &str,
    charge: &mut impl FnMut(usize, usize) -> Result<(), String>,
) -> Result<Vec<WireTopLevelBinding<'a>>, String> {
    let mut bindings = Vec::new();
    bindings
        .try_reserve_exact(claims.len())
        .map_err(|_| format!("{version} claim roster allocation failed"))?;
    for claim in claims {
        charge(2, 64)?;
        let Some([locator, token, category, context]) = exact_list(claim) else {
            return Err(format!("{version} owner binding must have four fields"));
        };
        let Some([kind, index]) = exact_list(locator) else {
            return Err(format!("{version} owner locator must have a typed kind and index"));
        };
        if exact_string(kind) != Some("expr") {
            return Err(format!("{version} only admits a top-level expression locator"));
        }
        let expr_index = ground_int(index)
            .and_then(|index| usize::try_from(index).ok())
            .ok_or_else(|| format!("{version} expression index is not canonical"))?;
        let category = exact_string(category)
            .filter(|category| !category.is_empty())
            .ok_or_else(|| format!("{version} owner category must be a nonempty string"))?;
        charge(category.len(), category.len())?;
        let context = ground_int(context)
            .and_then(|context| u32::try_from(context).ok())
            .ok_or_else(|| format!("{version} owner context must be a nonnegative coordinate"))?;
        bindings.push(WireTopLevelBinding { expr_index, token, category, context });
    }
    if bindings
        .windows(2)
        .any(|pair| pair[0].expr_index >= pair[1].expr_index)
    {
        return Err(format!("{version} expression indexes must increase strictly"));
    }
    Ok(bindings)
}

#[cfg(test)]
fn parse_envelope_v2(subject: &Par) -> Result<Option<(&Par, Vec<WireOwnerBinding<'_>>)>, String> {
    parse_envelope_v2_with_charge(subject, |_, _| Ok(()))
}

/// `(subject, lookahead, replyChannel)` from a request's payload.
///
/// ★ Every operand here is **program-controlled**, and the refusals are consensus-visible. The
/// surface's `lookahead_bound` (`rholang_ast`) restricts `[n]` to a ground
/// unsigned-64-bit literal,
/// but `^spec-n` is an ordinary Rholang channel served by an installed system process: a program
/// can write `@"^spec-n"!(P, <any Par at all>, x)` and reach this function directly. So the
/// malformed-bound arm renders its operand through [`render_par_text`] — bounded and
/// derive-independent — for the reason spelled out on [`guest_evaluator_failures`], with the
/// aggravation that here the input is attacker-chosen rather than merely large.
fn parse_request_owned(
    mut payload: Vec<Par>,
    bounded: bool,
) -> Result<(Par, Lookahead, Par), String> {
    match bounded {
        false if payload.len() == 2 => {
            let reply = payload.pop().expect("arity checked");
            let subject = payload.pop().expect("arity checked");
            Ok((subject, Lookahead::Unbounded, reply))
        },
        false => Err(format!("expected (subject, replyChannel), got arity {}", payload.len())),
        true if payload.len() == 3 => {
            let reply = payload.pop().expect("arity checked");
            let bound = payload.pop().expect("arity checked");
            let subject = payload.pop().expect("arity checked");
            let bound = crate::semantic_wire::decode_u64_literal(&bound).map_err(|_| {
                format!(
                    "the `[n]` bound must be a ground integer in canonical unsigned 64-bit form, got {}",
                    render_par_text(&bound)
                )
            })?;
            Ok((subject, Lookahead::Steps(bound), reply))
        },
        true => {
            Err(format!("expected (subject, bound, replyChannel), got arity {}", payload.len()))
        },
    }
}

#[cfg(test)]
fn parse_request(payload: &[Par], bounded: bool) -> Result<(Par, Lookahead, Par), String> {
    parse_request_owned(payload.to_vec(), bounded)
}

/// The `i64` a ground-integer `Par` carries.
fn ground_int(par: &Par) -> Option<i64> {
    match crate::language_install::exact_expr(par) {
        Some(ExprInstance::GInt(value)) => Some(*value),
        _ => None,
    }
}

/// The language fingerprint of a reflected constructor term, or `None` if `subject` is not
/// one.
///
/// Reads the constructor-reflection ABI head — `EList[GPrivate("mettail.term.{fp}.{label}"),
/// …]` — with the tree's single shared tag inverse, so it can never disagree with
/// [`crate::native_contract::par_to_ground_term`] about what a reflected term is.
fn reflected_fingerprint(subject: &Par) -> Option<String> {
    let [expr] = subject.exprs.as_slice() else {
        return None;
    };
    let Some(ExprInstance::EListBody(list)) = expr.expr_instance.as_ref() else {
        return None;
    };
    let (head, _) = list.ps.split_first()?;
    let tag = private_name_tag(head)?;
    let (fingerprint, _) = parse_reflected_tag(&tag)?;
    Some(fingerprint.to_string())
}

/// A quoted-string channel `@"name"`.
fn spec(name: &str) -> Par {
    spec_channel_par(name)
}

/// A ground `EList`.
fn ground_list(elements: Vec<Par>) -> Par {
    models::rust::utils::new_elist_par(
        elements,
        Vec::new(),
        false,
        None::<models::rhoapi::Var>,
        Vec::new(),
        false,
    )
}

/// `[code, message]` — a REQUEST-level refusal, the same shape
/// [`super::service`] uses. The request was not served, as opposed to a path that died.
///
/// The message goes through [`super::budgeted_message`]: this datum is published on
/// `^spec-err`, so its free-text field is consensus-visible and must be bounded. Two of the
/// callers interpolate a foreign error whose own `Display` may embed a `Par`.
fn request_error_datum(code: ErrorCode, message: &str) -> Par {
    ground_list(vec![
        new_gint_par(code.as_i64(), Vec::new(), false),
        new_gstring_par(super::budgeted_message(message), Vec::new(), false),
    ])
}

/// `[trace, [code, message]]` per guest-evaluator diagnostic resting in `leaf`'s terminal
/// configuration — the FIPS failure shape, so a consumer reads a guest refusal and a reducer
/// abort with one rule.
///
/// ★ The stuck redex goes through [`render_par_text`], **never** `format!("{par:?}")`. Two
/// reasons, and the second is the load-bearing one:
///
/// 1. prost's derived `Debug` for the reflected Ω redex is 14 KB of nested-struct noise; the
///    same fact in the neutral notation is 30 characters.
/// 2. This string is published by [`Publisher::publish`], which calls `produce` into the
///    **live** deploy's RSpace — so it is part of the post-deploy state and therefore of the
///    checkpoint root. A derived `Debug` is generated code: a `prost` bump that re-spells it
///    silently changes those bytes, and a node built against the new derive can no longer
///    replay a block produced by the old one. That is precisely the hazard
///    [`ErrorCode`](super::search::ErrorCode) writes its discriminants out longhand to
///    prevent, and the `message` beside the code had no such protection.
fn guest_evaluator_failures(guest: &SpeculationGuest, leaf: &QuiescentLeaf) -> Vec<Par> {
    let err = drive_err_channel(&guest.fingerprint);
    let fuel = drive_fuel_channel(&guest.fingerprint);
    let refused = resting_on_string(&leaf.state, &err);
    let exhausted = resting_on_string(&leaf.state, &fuel);
    let mut data = Vec::with_capacity(refused.len() + exhausted.len());
    for (code, channel, resting) in [
        (ErrorCode::GuestEvaluatorRefused, err.as_str(), refused),
        (ErrorCode::GuestEvaluatorExhausted, fuel.as_str(), exhausted),
    ] {
        for stuck in resting {
            data.push(ground_list(vec![
                trace_list(leaf),
                ground_list(vec![
                    new_gint_par(code.as_i64(), Vec::new(), false),
                    new_gstring_par(
                        // `render_par_text` bounds the redex; `budgeted_message` bounds the
                        // whole line, so the ONE contract holds at the datum rather than at
                        // one of its two ingredients.
                        super::budgeted_message(&format!(
                            "the guest evaluator rested on {channel}: the stuck redex is {}",
                            render_par_text(&stuck),
                        )),
                        Vec::new(),
                        false,
                    ),
                ]),
            ]));
        }
    }
    data
}

/// A branch's trace as the single-element handle list a guest-evaluator failure is keyed by.
///
/// The handle is [`trace_digest`] — the same name a truncated branch publishes and the same
/// one [`LookaheadService::resume`] takes back — so a guest failure and a resumable branch
/// are keyed alike.
fn trace_list(leaf: &QuiescentLeaf) -> Par {
    models::rust::utils::new_gbytearray_par(trace_digest(&leaf.trace).bytes(), Vec::new(), false)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lower_plain(source: &str) -> Par {
        use mettail_languages::rholang::Proc;

        let parsed = Proc::parse_via_wpda(source).expect("plain Rholang test process parses");
        crate::rholang_ast::lower_rholang_proc(&parsed).expect("plain Rholang test process lowers")
    }

    fn pathmap_length(value: &Par) -> usize {
        let Some(ExprInstance::EPathmapBody(map)) = exact_expr(value) else {
            panic!("reply payload must be a PathMap");
        };
        // The native carrier represents an empty set with its dedicated
        // `Empty` mode; populated trace collections use `Set` mode.
        let expected_mode = if map.is_empty() {
            models::rust::epathmap_trie_codec::EPathMapMode::Empty
        } else {
            models::rust::epathmap_trie_codec::EPathMapMode::Set
        };
        assert_eq!(map.mode(), expected_mode);
        map.len()
    }

    /// The trace entries of one reply PathMap, in canonical trie order.
    fn trace_entries(value: &Par) -> Vec<Par> {
        let Some(ExprInstance::EPathmapBody(map)) = exact_expr(value) else {
            panic!("reply payload must be a PathMap");
        };
        map.entry_trie().entries_owned()
    }

    /// The nodes of one trace entry.
    fn trace_nodes(trace: &Par) -> &[Par] {
        exact_list(trace).expect("a trace entry is a list")
    }

    /// The encoded nodes of one trace entry, each node with its top-level sends and receives
    /// in encoding order. `reify` orders the data of one channel by their `Produce` hashes and
    /// the continuations of one channel group by their `Consume` hashes. Both hashes cover the
    /// random state, so two requests can publish the same configuration with its components
    /// in another order.
    fn canonical_nodes(trace: &Par) -> Vec<Vec<u8>> {
        use prost::Message;

        let nodes = trace_nodes(trace);
        let mut canonical = Vec::with_capacity(nodes.len());
        for node in nodes.iter() {
            let mut node = node.clone();
            node.sends.sort_by_cached_key(|send| send.encode_to_vec());
            node.receives
                .sort_by_cached_key(|receive| receive.encode_to_vec());
            canonical.push(node.encode_to_vec());
        }
        canonical
    }

    /// The sorted node counts of the traces in one reply PathMap.
    fn trace_lengths(value: &Par) -> Vec<usize> {
        let mut lengths: Vec<usize> = trace_entries(value)
            .iter()
            .map(|trace| trace_nodes(trace).len())
            .collect();
        lengths.sort_unstable();
        lengths
    }

    #[test]
    fn authored_native_owner_request_matches_the_versioned_builder() {
        use crate::lookahead::{spec_all_request_v2, LookaheadOwnerBinding};

        let authored =
            lower_plain(r#"@"^spec-all-v2"!([2, "a", [[[], "token", "Scalar", 0]]], "reply")"#);
        let expected = spec_all_request_v2(
            new_gstring_par("a".into(), Vec::new(), false),
            vec![LookaheadOwnerBinding {
                path: Vec::new(),
                handle: new_gstring_par("token".into(), Vec::new(), false),
                expected_category: "Scalar".into(),
                context: 0,
            }],
            spec_channel_par("reply"),
        );
        assert_eq!(authored.sends.len(), 1);
        assert_eq!(expected.sends.len(), 1);
        assert_eq!(authored.sends[0].chan, expected.sends[0].chan);
        assert_eq!(authored.sends[0].data.len(), expected.sends[0].data.len());
        assert_eq!(authored.sends[0].data[0], expected.sends[0].data[0]);
    }

    #[test]
    fn authored_native_owner_request_keeps_two_operands_under_new() {
        let authored = lower_plain(
            r#"new regex, lookaheadNative in {
                @"^spec-all-v2"!([2, "a", [[[], *regex, "Scalar", 0]]], *lookaheadNative)
            }"#,
        );
        let body = authored.news[0].p.as_ref().expect("new body");
        assert_eq!(body.sends.len(), 1);
        assert_eq!(body.sends[0].data.len(), 2, "v2 ABI has two operands");
    }

    #[tokio::test]
    async fn versioned_reply_is_one_two_pathmap_datum() {
        use crate::lookahead::spec_all_request_v2;

        let receiver = lower_plain(
            r#"for (@success, @failure <- @"reply") {
                 @"seen-success"!(success) | @"seen-failure"!(failure)
               }"#,
        );
        let request = spec_all_request_v2(
            new_gint_par(7, Vec::new(), false),
            Vec::new(),
            spec_channel_par("reply"),
        );
        let rest = crate::run_normalized_par_with_lookahead_engine(
            &request.append(receiver),
            &LookaheadEngine::new(),
            &["reply", "seen-success", "seen-failure", SPEC_ERR_CHANNEL],
        )
        .await
        .expect("versioned lookahead runs in the same RSpace as its receiver");

        assert!(rest["reply"].is_empty(), "the two-payload datum was consumed once");
        assert_eq!(rest["seen-success"].len(), 1);
        assert_eq!(rest["seen-failure"].len(), 1);
        assert_eq!(pathmap_length(&rest["seen-success"][0]), 1);
        assert_eq!(pathmap_length(&rest["seen-failure"][0]), 0);
        assert!(rest[SPEC_ERR_CHANNEL].is_empty());
    }

    /// `x!(P)[0]` fires no step and returns the single trace `[P, S]`, where `S` is `P` after
    /// administrative reduction. The internal classification still calls the branch truncated.
    #[tokio::test]
    async fn versioned_zero_bound_returns_the_subject_trace() {
        use crate::lookahead::spec_n_request_v2;

        let subject = lower_plain(r#"@"tick"!(1) | for (@value <- @"tick") { @"OUT"!(value) }"#);
        let request = spec_n_request_v2(subject.clone(), 0, Vec::new(), spec_channel_par("reply"));
        let rest = crate::run_normalized_par_with_standalone_lookahead_engine(
            &request,
            &LookaheadEngine::new(),
            &["reply", SPEC_TRUNCATED_CHANNEL, SPEC_ERR_CHANNEL],
        )
        .await
        .expect("bounded versioned lookahead runs");

        assert_eq!(rest["reply"].len(), 2, "x has exactly the approved two map payloads");
        assert_eq!(pathmap_length(&rest["reply"][0]), 1, "[0] returns one trace");
        let traces = trace_entries(&rest["reply"][0]);
        let nodes = trace_nodes(&traces[0]);
        assert_eq!(nodes.len(), 2, "the trace is [P, S]");
        assert_eq!(nodes[0], subject, "the first node is the subject itself");
        assert_eq!(pathmap_length(&rest["reply"][1]), 0);
        assert_eq!(rest[SPEC_TRUNCATED_CHANNEL].len(), 1, "the provenance report stays");
        assert!(rest[SPEC_ERR_CHANNEL].is_empty());
    }

    /// The v2 `success` name holds the branches that finished before the bound and the branches
    /// still running at it. `[*]` holds the finished branch of `[1]` and the completion of the
    /// running one. The two requests run under different random states, and the two receives
    /// on `@"a"` can change places, so the traces are compared with [`canonical_nodes`].
    #[tokio::test]
    async fn versioned_bound_includes_finished_and_running_branches() {
        use crate::lookahead::{spec_all_request_v2, spec_n_request_v2};

        let subject = lower_plain(
            r#"@"a"!(0) | for (_ <- @"a") { Nil } |
               for (_ <- @"a") { @"b"!(0) | for (_ <- @"b") { Nil } }"#,
        );
        let bounded =
            spec_n_request_v2(subject.clone(), 1, Vec::new(), spec_channel_par("bounded"));
        let unbounded = spec_all_request_v2(subject, Vec::new(), spec_channel_par("unbounded"));
        let rest = crate::run_normalized_par_with_standalone_lookahead_engine(
            &bounded.append(unbounded),
            &LookaheadEngine::new(),
            &["bounded", "unbounded", SPEC_ERR_CHANNEL],
        )
        .await
        .expect("versioned lookahead runs");

        assert!(rest[SPEC_ERR_CHANNEL].is_empty());
        assert_eq!(rest["bounded"].len(), 2);
        assert_eq!(rest["unbounded"].len(), 2);
        assert_eq!(trace_lengths(&rest["bounded"][0]), vec![3, 3]);
        assert_eq!(pathmap_length(&rest["bounded"][1]), 0);
        assert_eq!(trace_lengths(&rest["unbounded"][0]), vec![3, 4]);
        assert_eq!(pathmap_length(&rest["unbounded"][1]), 0);

        let bounded: Vec<Vec<Vec<u8>>> = trace_entries(&rest["bounded"][0])
            .iter()
            .map(canonical_nodes)
            .collect();
        let unbounded: Vec<Vec<Vec<u8>>> = trace_entries(&rest["unbounded"][0])
            .iter()
            .map(canonical_nodes)
            .collect();
        let finished = unbounded
            .iter()
            .find(|trace| trace.len() == 3)
            .expect("the branch that finishes in one step");
        let completed = unbounded
            .iter()
            .find(|trace| trace.len() == 4)
            .expect("the branch that finishes in two steps");
        assert!(bounded.contains(finished), "[1] holds the finished branch");
        let running = bounded
            .iter()
            .find(|trace| *trace != finished)
            .expect("[1] holds a running branch");
        assert!(
            running.as_slice() == &completed[..3],
            "the running branch is the first step of the branch that [*] completes"
        );
    }

    /// Every versioned request explores every trace, whatever the engine's v1 mode is. Two
    /// independent COMMs have two interleavings; the v1 bare API under the default
    /// independence-reduced mode reports their one shared final configuration once.
    #[tokio::test]
    async fn versioned_requests_use_every_trace() {
        use crate::lookahead::{spec_all_request, spec_all_request_v2};

        let subject = lower_plain(
            r#"@"left"!(1) | for (_ <- @"left") { Nil } |
               @"right"!(2) | for (_ <- @"right") { Nil }"#,
        );
        let versioned = spec_all_request_v2(subject.clone(), Vec::new(), spec_channel_par("v2"));
        let bare = spec_all_request(subject, spec_channel_par("v1"));
        let rest = crate::run_normalized_par_with_standalone_lookahead_engine(
            &versioned.append(bare),
            &LookaheadEngine::new(),
            &["v2", "v1", SPEC_ERR_CHANNEL],
        )
        .await
        .expect("versioned and bare lookahead run");

        assert!(rest[SPEC_ERR_CHANNEL].is_empty());
        assert_eq!(rest["v2"].len(), 2);
        assert_eq!(trace_lengths(&rest["v2"][0]), vec![4, 4], "both interleavings");
        assert_eq!(pathmap_length(&rest["v2"][1]), 0);
        assert_eq!(rest["v1"].len(), 1, "the v1 bare API keeps the default reduced mode");
    }

    #[tokio::test]
    async fn native_scalar_root_admits_with_explicit_installed_owner() {
        use crate::lookahead::{spec_envelope_v2, LookaheadOwnerBinding};

        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let runtime = Arc::new(runtime);
        let engine = LookaheadEngine::new().with_language_runtime(Arc::clone(&runtime));
        let host = RuntimeBudget::new(Cost::create(10_000_000, "native lookahead test"));
        let subject = new_gstring_par("a".into(), Vec::new(), false);
        let envelope = spec_envelope_v2(
            subject.clone(),
            vec![LookaheadOwnerBinding {
                path: Vec::new(),
                handle: token,
                expected_category: "Scalar".into(),
                context: 0,
            }],
        );
        let (admitted, bindings, data, ..) = engine
            .admit_subject(envelope, &host, true)
            .expect("explicit Scalar owner admits the native root");
        assert_eq!(admitted, subject);
        assert_eq!(bindings.len(), 1);
        assert!(data.is_empty());
        let response = LookaheadService::serve(
            LookaheadRequest::new(admitted, Lookahead::Unbounded)
                .with_projection(LeafProjection::InstalledGuestRoot)
                .with_installed_bindings(runtime, bindings),
            Blake2b512Random::create_from_length(128),
            &host,
        )
        .await
        .settle(&host, Cost::create(1, "server lookahead test charge"))
        .expect("the host can pay for the exploration")
        .expect("native Scalar search has a complete checked roster");
        assert!(response.error.is_none());
        assert!(response.failure.is_empty());
        assert_eq!(response.reply, vec![subject]);
    }

    #[test]
    fn native_root_rejects_forged_and_revoked_installed_owner_handles() {
        use crate::lookahead::{spec_envelope_v2, LookaheadOwnerBinding};

        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let runtime = Arc::new(runtime);
        let engine = LookaheadEngine::new().with_language_runtime(Arc::clone(&runtime));
        let host = RuntimeBudget::new(Cost::create(10_000_000, "native owner refusal test"));
        let subject = new_gstring_par("a".into(), Vec::new(), false);
        let request = |handle| {
            spec_envelope_v2(
                subject.clone(),
                vec![LookaheadOwnerBinding {
                    path: Vec::new(),
                    handle,
                    expected_category: "Scalar".into(),
                    context: 0,
                }],
            )
        };

        let forged = models::rust::rholang::implicits::GPrivateBuilder::new_par_from_string(
            "forged-installed-owner".to_string(),
        );
        let forged_error = engine
            .admit_subject(request(forged), &host, true)
            .err()
            .expect("an arbitrary private name is not an installed authority");
        assert!(forged_error.contains("not authorized for Reduce"));

        runtime.revoke(&token).expect("revoke installed owner");
        let revoked_error = engine
            .admit_subject(request(token), &host, true)
            .err()
            .expect("a revoked token cannot authorize a native literal");
        assert!(revoked_error.contains("not authorized for Reduce"));
    }

    #[test]
    fn top_level_guest_admission_requires_exact_locator_and_live_owner() {
        use crate::lookahead::{spec_envelope_v3, LookaheadTopLevelBinding};

        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let guest = runtime
            .construct_template(
                &token,
                &[mettail_grammar_core::RuntimeTemplatePiece::Text("a+".into())],
                &[],
                Some("Pattern"),
                &std::collections::BTreeMap::new(),
            )
            .expect("installed guest constructor");
        assert_eq!(guest.exprs.len(), 1);
        let subject = guest.clone().append(lower_plain(r#"@"tick"!(1)"#));
        let runtime = Arc::new(runtime);
        let engine = LookaheadEngine::new().with_language_runtime(Arc::clone(&runtime));
        let host = RuntimeBudget::new(Cost::create(10_000_000, "v3 admission test"));
        let claim = |handle, expr_index| LookaheadTopLevelBinding {
            expr_index,
            handle,
            expected_category: "Pattern".into(),
            context: 0,
        };

        let (admitted, bindings) = engine
            .admit_top_level_subject(
                spec_envelope_v3(subject.clone(), claim(token.clone(), 0)),
                &host,
            )
            .expect("one exact top-level reflected guest admits");
        assert_eq!(admitted, subject);
        assert_eq!(bindings.len(), 1);
        assert_eq!(bindings[0].top_level_expr, Some(0));

        let wrong_index = engine
            .admit_top_level_subject(
                spec_envelope_v3(subject.clone(), claim(token.clone(), 1)),
                &host,
            )
            .err()
            .expect("a host sibling cannot be selected as the guest");
        assert!(wrong_index.contains("exact installed occurrence"));

        let nested = models::rust::utils::new_elist_par(
            vec![guest],
            Vec::new(),
            false,
            None::<models::rhoapi::Var>,
            Vec::new(),
            false,
        );
        let nested_error = engine
            .admit_top_level_subject(spec_envelope_v3(nested, claim(token.clone(), 0)), &host)
            .err()
            .expect("a transported guest has no top-level owner slot");
        assert!(
            nested_error.contains("reflected FLT is embedded in a composite Par"),
            "{nested_error}"
        );

        let forged = models::rust::rholang::implicits::GPrivateBuilder::new_par_from_string(
            "forged-v3-owner".into(),
        );
        let forged_error = engine
            .admit_top_level_subject(spec_envelope_v3(subject.clone(), claim(forged, 0)), &host)
            .err()
            .expect("a forged owner cannot authorize the guest");
        assert!(forged_error.contains("not authorized for Reduce"));

        runtime.revoke(&token).expect("revoke installed owner");
        let revoked_error = engine
            .admit_top_level_subject(spec_envelope_v3(subject, claim(token, 0)), &host)
            .err()
            .expect("a revoked owner cannot authorize the guest");
        assert!(revoked_error.contains("not authorized for Reduce"));
    }

    #[test]
    fn generated_top_level_admission_requires_exact_live_owner_and_locator() {
        use crate::lookahead::{spec_envelope_v3, LookaheadTopLevelBinding};
        use proptest::prelude::*;
        use proptest::test_runner::{Config, TestRunner};

        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let guest = runtime
            .construct_template(
                &token,
                &[mettail_grammar_core::RuntimeTemplatePiece::Text("a+".into())],
                &[],
                Some("Pattern"),
                &std::collections::BTreeMap::new(),
            )
            .expect("installed Pattern constructor");
        let runtime = Arc::new(runtime);
        let engine = LookaheadEngine::new().with_language_runtime(Arc::clone(&runtime));
        let host = RuntimeBudget::new(Cost::create(100_000_000, "generated v3 admission"));
        let forged = models::rust::rholang::implicits::GPrivateBuilder::new_par_from_string(
            "forged-generated-v3-owner".into(),
        );

        let mut runner = TestRunner::new(Config::with_cases(128));
        runner
            .run(
                &(
                    proptest::collection::vec(any::<i16>(), 0..16),
                    any::<usize>(),
                    any::<u16>(),
                    1usize..8,
                ),
                |(host_values, placement, salt, depth)| {
                    let guest_index = placement % (host_values.len() + 1);
                    let mut subject = Par::default();
                    subject.exprs = host_values
                        .into_iter()
                        .map(|value| {
                            new_gint_par(i64::from(value), Vec::new(), false)
                                .exprs
                                .remove(0)
                        })
                        .collect();
                    subject.exprs.insert(guest_index, guest.exprs[0].clone());

                    let claim = |handle: Par, expr_index: usize, category: &str, context| {
                        LookaheadTopLevelBinding {
                            expr_index: u32::try_from(expr_index).expect("small generated index"),
                            handle,
                            expected_category: category.into(),
                            context,
                        }
                    };
                    let admitted = engine.admit_top_level_subject(
                        spec_envelope_v3(
                            subject.clone(),
                            claim(token.clone(), guest_index, "Pattern", 0),
                        ),
                        &host,
                    );
                    let (accepted, bindings) = admitted.map_err(|error| {
                        TestCaseError::fail(format!("valid generated owner refused: {error}"))
                    })?;
                    prop_assert_eq!(accepted, subject.clone());
                    prop_assert_eq!(bindings.len(), 1);
                    prop_assert_eq!(bindings[0].top_level_expr, Some(guest_index));

                    let mut missing = subject.clone();
                    missing.exprs.remove(guest_index);
                    prop_assert!(engine
                        .admit_top_level_subject(
                            spec_envelope_v3(
                                missing,
                                claim(token.clone(), guest_index, "Pattern", 0),
                            ),
                            &host,
                        )
                        .is_err());
                    let mut duplicate = subject.clone();
                    duplicate.exprs.push(guest.exprs[0].clone());
                    prop_assert!(engine
                        .admit_top_level_subject(
                            spec_envelope_v3(
                                duplicate,
                                claim(token.clone(), guest_index, "Pattern", 0),
                            ),
                            &host,
                        )
                        .is_err());
                    let mut nested = guest.clone();
                    for _ in 0..depth {
                        nested = crate::language_install::wire_list(vec![nested]);
                    }
                    prop_assert!(engine
                        .admit_top_level_subject(
                            spec_envelope_v3(nested, claim(token.clone(), 0, "Pattern", 0)),
                            &host,
                        )
                        .is_err());
                    let unfunded = RuntimeBudget::new(Cost::create(0, "unfunded v3 admission"));
                    let log_before = unfunded.get_log().len();
                    // Changed by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16):
                    // admission no longer charges host work, so an unfunded host is admitted
                    // and is not charged.
                    // prop_assert!(engine
                    //     .admit_top_level_subject(
                    //         spec_envelope_v3(
                    //             subject.clone(),
                    //             claim(token.clone(), guest_index, "Pattern", 0),
                    //         ),
                    //         &unfunded,
                    //     )
                    //     .is_err());
                    prop_assert!(engine
                        .admit_top_level_subject(
                            spec_envelope_v3(
                                subject.clone(),
                                claim(token.clone(), guest_index, "Pattern", 0),
                            ),
                            &unfunded,
                        )
                        .is_ok());
                    prop_assert_eq!(unfunded.remaining().value, 0);
                    prop_assert_eq!(unfunded.get_log().len(), log_before);

                    let wrong_index = if subject.exprs.len() == 1 {
                        1
                    } else {
                        (guest_index + 1) % subject.exprs.len()
                    };
                    prop_assert!(engine
                        .admit_top_level_subject(
                            spec_envelope_v3(
                                subject.clone(),
                                claim(token.clone(), wrong_index, "Pattern", 0),
                            ),
                            &host,
                        )
                        .is_err());
                    prop_assert!(engine
                        .admit_top_level_subject(
                            spec_envelope_v3(
                                subject.clone(),
                                claim(token.clone(), guest_index, "Scalar", 0),
                            ),
                            &host,
                        )
                        .is_err());
                    prop_assert!(engine
                        .admit_top_level_subject(
                            spec_envelope_v3(
                                subject.clone(),
                                claim(token.clone(), guest_index, "Pattern", 1),
                            ),
                            &host,
                        )
                        .is_err());
                    prop_assert!(engine
                        .admit_top_level_subject(
                            spec_envelope_v3(
                                subject.clone(),
                                claim(forged.clone(), guest_index, "Pattern", 0),
                            ),
                            &host,
                        )
                        .is_err());
                    let foreign = mettail_rholang_codegen::reflect_ground_term_par(
                        &mettail_rholang_codegen::GroundTerm::nullary("PFail"),
                        &format!("mettail-langdef-v1:foreign-{salt}"),
                    );
                    let mut wrong_commitment = subject;
                    wrong_commitment.exprs[guest_index] = foreign.exprs[0].clone();
                    prop_assert!(engine
                        .admit_top_level_subject(
                            spec_envelope_v3(
                                wrong_commitment,
                                claim(token.clone(), guest_index, "Pattern", 0),
                            ),
                            &host,
                        )
                        .is_err());
                    Ok(())
                },
            )
            .expect("generated v3 authority and locator properties");
    }

    #[test]
    fn generated_request_channels_keep_legacy_host_and_installed_authority_disjoint() {
        use crate::lookahead::{spec_envelope_v2, spec_envelope_v3, LookaheadTopLevelBinding};
        use proptest::prelude::*;
        use proptest::test_runner::{Config, TestRunner};

        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let guest = runtime
            .construct_template(
                &token,
                &[mettail_grammar_core::RuntimeTemplatePiece::Text("a+".into())],
                &[],
                Some("Pattern"),
                &std::collections::BTreeMap::new(),
            )
            .expect("installed Pattern constructor");
        let engine = LookaheadEngine::new().with_language_runtime(Arc::new(runtime));
        let host = RuntimeBudget::new(Cost::create(100_000_000, "request channel property"));
        let mut runner = TestRunner::new(Config::with_cases(128));
        runner
            .run(
                &(proptest::collection::vec(any::<i16>(), 0..16), any::<usize>()),
                |(values, placement)| {
                    let mut ordinary = Par::default();
                    ordinary.exprs = values
                        .into_iter()
                        .map(|value| {
                            new_gint_par(i64::from(value), Vec::new(), false)
                                .exprs
                                .remove(0)
                        })
                        .collect();
                    let (legacy_host, legacy_claims, legacy_data, ..) = engine
                        .admit_subject(ordinary.clone(), &host, false)
                        .map_err(|error| {
                            TestCaseError::fail(format!("ordinary legacy host refused: {error}"))
                        })?;
                    prop_assert_eq!(legacy_host, ordinary.clone());
                    prop_assert!(legacy_claims.is_empty());
                    prop_assert!(legacy_data.is_empty());

                    let v2 = spec_envelope_v2(ordinary.clone(), Vec::new());
                    prop_assert!(engine.admit_top_level_subject(v2.clone(), &host).is_err());
                    let (v2_host, v2_claims, v2_data, ..) =
                        engine.admit_subject(v2, &host, true).map_err(|error| {
                            TestCaseError::fail(format!("ordinary v2 host refused: {error}"))
                        })?;
                    prop_assert_eq!(v2_host, ordinary.clone());
                    prop_assert!(v2_claims.is_empty());
                    prop_assert!(v2_data.is_empty());

                    let guest_index = placement % (ordinary.exprs.len() + 1);
                    let mut mixed = ordinary;
                    mixed.exprs.insert(guest_index, guest.exprs[0].clone());
                    prop_assert!(engine.admit_subject(mixed.clone(), &host, false).is_err());
                    prop_assert!(engine
                        .admit_subject(spec_envelope_v2(mixed.clone(), Vec::new()), &host, true)
                        .is_err());
                    let v3 = spec_envelope_v3(
                        mixed,
                        LookaheadTopLevelBinding {
                            expr_index: u32::try_from(guest_index).expect("small index"),
                            handle: token.clone(),
                            expected_category: "Pattern".into(),
                            context: 0,
                        },
                    );
                    prop_assert!(engine.admit_subject(v3.clone(), &host, true).is_err());
                    prop_assert!(engine.admit_top_level_subject(v3, &host).is_ok());
                    Ok(())
                },
            )
            .expect("generated legacy/v2/v3 channel separation properties");
    }

    #[test]
    fn host_only_pathmap_subject_passes_with_an_empty_roster() {
        use crate::lookahead::spec_envelope_v2;
        use models::rhoapi::{EPathMap, EZipper, Expr};
        use models::rust::pathmap_integration::{par_to_path, CursorKind};

        let keys = vec![new_gint_par(1, Vec::new(), false), new_gint_par(2, Vec::new(), false)];
        let cursor = new_gint_par(1, Vec::new(), false);
        let mut subject = lower_plain(r#"@"tick"!(1)"#);
        subject.exprs.push(Expr {
            expr_instance: Some(ExprInstance::EPathmapBody(EPathMap::from_set_iter(
                keys.clone(),
                Vec::new(),
                false,
                None,
            ))),
        });
        subject.exprs.push(Expr {
            expr_instance: Some(ExprInstance::EZipperBody(EZipper {
                pathmap: Some(EPathMap::from_set_iter(keys, Vec::new(), false, None)),
                current_path: par_to_path(&cursor),
                cursor_kind: CursorKind::of(&cursor).to_wire(),
                ..EZipper::default()
            })),
        });
        let engine = LookaheadEngine::new();
        let host = RuntimeBudget::new(Cost::create(10_000_000, "host-only PathMap admission"));

        let (legacy, legacy_claims, legacy_data, ..) = engine
            .admit_subject(subject.clone(), &host, false)
            .expect("a host-only PathMap subject has an empty roster");
        assert_eq!(legacy, subject);
        assert!(legacy_claims.is_empty());
        assert!(legacy_data.is_empty());

        let (versioned, versioned_claims, versioned_data, ..) = engine
            .admit_subject(spec_envelope_v2(subject.clone(), Vec::new()), &host, true)
            .expect("v2 needs no owner binding for a host-only PathMap subject");
        assert_eq!(versioned, subject);
        assert!(versioned_claims.is_empty());
        assert!(versioned_data.is_empty());
    }

    /// An installed Regex `Pattern` term of the fixture owner.
    fn regex_guest(runtime: &RholangLanguageRuntime, token: &Par) -> Par {
        runtime
            .construct_template(
                token,
                &[mettail_grammar_core::RuntimeTemplatePiece::Text("a+".into())],
                &[],
                Some("Pattern"),
                &std::collections::BTreeMap::new(),
            )
            .expect("installed Pattern constructor")
    }

    fn pathmap_par(pathmap: models::rhoapi::EPathMap) -> Par {
        Par::default().with_exprs(vec![models::rhoapi::Expr {
            expr_instance: Some(ExprInstance::EPathmapBody(pathmap)),
        }])
    }

    /// The set `{| key |}`. The key is child 0 of the set.
    fn set_holding(key: Par) -> Par {
        pathmap_par(models::rhoapi::EPathMap::from_set_iter(vec![key], Vec::new(), false, None))
    }

    /// The map `{| "k": value |}`. The value is child 1 of the map, after its
    /// key.
    fn map_holding(value: Par) -> Par {
        let key = new_gstring_par("k".into(), Vec::new(), false);
        pathmap_par(models::rhoapi::EPathMap::new_map(vec![(key, value)], Vec::new(), false, None))
    }

    /// The zipper that `{| "c" |}.readZipperAt([element])` makes. The element
    /// is child 1 of the zipper, after the one entry of its PathMap.
    fn zipper_holding(element: Par) -> Par {
        use models::rust::pathmap_integration::{par_to_path, CursorKind};

        let cursor = crate::language_install::wire_list(vec![element]);
        let entries = vec![new_gstring_par("c".into(), Vec::new(), false)];
        Par::default().with_exprs(vec![models::rhoapi::Expr {
            expr_instance: Some(ExprInstance::EZipperBody(models::rhoapi::EZipper {
                pathmap: Some(models::rhoapi::EPathMap::from_set_iter(
                    entries,
                    Vec::new(),
                    false,
                    None,
                )),
                current_path: par_to_path(&cursor),
                cursor_kind: CursorKind::of(&cursor).to_wire(),
                ..models::rhoapi::EZipper::default()
            })),
        }])
    }

    /// `@"held"!(data)`. Datum `i` is child `i + 1` of the send, after the
    /// channel.
    fn held(data: Vec<Par>) -> Par {
        models::rust::utils::new_send_par(
            spec_channel_par("held"),
            data,
            false,
            Vec::new(),
            false,
            Vec::new(),
            false,
        )
    }

    /// `guest` in a set key, a map value and a zipper cursor, at the paths of
    /// [`held_paths`].
    fn held_in_pathmaps(guest: &Par) -> Par {
        held(vec![
            set_holding(guest.clone()),
            map_holding(guest.clone()),
            zipper_holding(guest.clone()),
        ])
    }

    fn held_paths() -> Vec<Vec<u32>> {
        vec![vec![1, 0], vec![2, 1], vec![3, 1]]
    }

    /// A v2 claim with the Regex `Pattern` category on each path.
    fn owner_claims(
        token: &Par,
        paths: &[Vec<u32>],
    ) -> Vec<crate::lookahead::LookaheadOwnerBinding> {
        paths
            .iter()
            .map(|path| crate::lookahead::LookaheadOwnerBinding {
                path: path.clone(),
                handle: token.clone(),
                expected_category: "Pattern".into(),
                context: 0,
            })
            .collect()
    }

    /// The Regex fixture with every host right except `Reduce`.
    fn fixture_without_reduce() -> (RholangLanguageRuntime, Par) {
        use crate::language_install::{
            tests::installed_flt_adapter_fixture_with_policy, LanguageInstallPolicy,
        };
        use mettail_grammar_core::LanguageRights;

        let mut policy = LanguageInstallPolicy::default();
        policy.host_grants = LanguageRights::from_rights(
            LanguageRights::all()
                .iter()
                .filter(|right| *right != LanguageRight::Reduce),
        );
        let (runtime, token, _) = installed_flt_adapter_fixture_with_policy(policy);
        (runtime, token)
    }

    #[test]
    fn v1_refuses_hidden_key_flt() {
        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let guest = regex_guest(&runtime, &token);
        let engine = LookaheadEngine::new();
        let host = RuntimeBudget::new(Cost::create(10_000_000, "v1 hidden FLT refusal"));
        for subject in [
            held(vec![set_holding(guest.clone())]),
            held(vec![map_holding(guest.clone())]),
            held(vec![zipper_holding(guest)]),
        ] {
            let error = engine
                .admit_subject(subject, &host, false)
                .err()
                .expect("v1 has no claim for an FLT in a key, a value or a cursor");
            assert!(
                error.contains("legacy lookahead request cannot authorize an installed FLT"),
                "{error}"
            );
        }
    }

    /// Batch S1 (record 14836): an FLT of a theory without a projection is
    /// admitted under a v4 grant with the category of its root constructor,
    /// and its slot reduces in lookahead. The theory gets its theory sorts
    /// through its `oslf` section, the owner's route to `language/3` (owner
    /// ruling of 2026-12-10).
    #[tokio::test]
    async fn v4_admits_projection_less_flt_under_its_root_category() {
        use crate::lookahead::{spec_all_request_v4, spec_envelope_v4};

        let (runtime, token, installed) =
            crate::language_install::tests::projection_less_flag_fixture();
        let guest = runtime
            .construct_template(
                &token,
                &[mettail_grammar_core::RuntimeTemplatePiece::Text("check(on)".into())],
                &[],
                Some("Flag"),
                &std::collections::BTreeMap::new(),
            )
            .expect("projection-less Flag FLT");
        let mut work = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancelled);
        let (flag, _) = InstalledFltAdapter::new(&installed, &mut budget)
            .expect("checked adapter")
            .select_category("Flag", &mut budget)
            .expect("Flag category");
        drop(budget);
        let runtime = Arc::new(runtime);
        let engine = LookaheadEngine::new().with_language_runtime(Arc::clone(&runtime));
        let host = RuntimeBudget::new(Cost::create(10_000_000, "projection-less v4 admission"));
        let subject = guest.append(held(vec![new_gint_par(1, Vec::new(), false)]));

        let (admitted, slots, owners, _, ..) = engine
            .admit_grant_subject(
                spec_envelope_v4(subject.clone(), vec![token.clone()], Vec::new()),
                &host,
            )
            .expect("a projection-less FLT is a v4 slot");
        assert_eq!(admitted, subject);
        assert_eq!(slots.len(), 1);
        assert_eq!(slots[0].top_level_expr, Some(0));
        assert_eq!(slots[0].category, flag, "the root constructor Check gives the category Flag");
        assert_eq!(owners.len(), 1);

        let request = spec_all_request_v4(
            subject.clone(),
            vec![token],
            Vec::new(),
            spec_channel_par("reply"),
        );
        let rest = crate::run_normalized_par_with_standalone_lookahead_engine(
            &request,
            &engine,
            &["reply", SPEC_ERR_CHANNEL],
        )
        .await
        .expect("lookahead over a projection-less slot runs");
        assert!(rest[SPEC_ERR_CHANNEL].is_empty(), "{:?}", rest[SPEC_ERR_CHANNEL]);
        assert_eq!(rest["reply"].len(), 2);
        assert_eq!(pathmap_length(&rest["reply"][0]), 1);
        assert_eq!(pathmap_length(&rest["reply"][1]), 0);
        let traces = trace_entries(&rest["reply"][0]);
        let nodes = trace_nodes(&traces[0]);
        assert_eq!(nodes.len(), 4, "input, saturation, one proof marker and one result");
        assert_ne!(nodes[1], nodes[3], "the slot reduces by CheckOn");
    }

    #[tokio::test]
    async fn v2_key_claim_is_inert_data() {
        use crate::lookahead::{spec_all_request_v2, spec_envelope_v2};

        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let subject = held_in_pathmaps(&regex_guest(&runtime, &token));
        let paths = held_paths();
        let runtime = Arc::new(runtime);
        let engine = LookaheadEngine::new().with_language_runtime(Arc::clone(&runtime));
        let host = RuntimeBudget::new(Cost::create(10_000_000, "inert Data claims"));

        let (admitted, slots, data, ..) = engine
            .admit_subject(
                spec_envelope_v2(subject.clone(), owner_claims(&token, &paths)),
                &host,
                true,
            )
            .expect("a claim on a Data occurrence admits it as inert");
        assert_eq!(admitted, subject);
        assert!(slots.is_empty(), "a Data occurrence is never a slot");
        assert_eq!(data.len(), paths.len());

        let request = spec_all_request_v2(
            subject.clone(),
            owner_claims(&token, &paths),
            spec_channel_par("reply"),
        );
        let rest = crate::run_normalized_par_with_standalone_lookahead_engine(
            &request,
            &engine,
            &["reply", "held", SPEC_ERR_CHANNEL],
        )
        .await
        .expect("lookahead over inert Data occurrences runs");

        assert!(rest[SPEC_ERR_CHANNEL].is_empty(), "{:?}", rest[SPEC_ERR_CHANNEL]);
        assert!(rest["held"].is_empty(), "the subject runs only in the sandbox");
        assert_eq!(rest["reply"].len(), 2);
        assert_eq!(pathmap_length(&rest["reply"][0]), 1);
        assert_eq!(pathmap_length(&rest["reply"][1]), 0);
        let traces = trace_entries(&rest["reply"][0]);
        let nodes = trace_nodes(&traces[0]);
        assert_eq!(nodes.len(), 2, "no step reduces an inert occurrence");
        assert_eq!(nodes[0], subject);
        let arena = OccurrenceArena::new();
        let rescanned = engine
            .scan_and_charge(&nodes[1], &arena, &host)
            .expect("the reified state rescans");
        let found: Vec<(Vec<u32>, OccurrenceClass)> = rescanned
            .paths
            .iter()
            .map(|occurrence| (occurrence.path.clone(), occurrence.class))
            .collect();
        let expected: Vec<(Vec<u32>, OccurrenceClass)> = paths
            .into_iter()
            .map(|path| (path, OccurrenceClass::Data))
            .collect();
        assert_eq!(found, expected, "the reified state holds each occurrence as data");
    }

    #[test]
    fn data_claim_needs_a_live_owner_and_its_category() {
        use crate::lookahead::spec_envelope_v2;

        // Parsing a template needs `Reduce`, so a second install of the same
        // Regex module builds the guest. Both installs have one fingerprint.
        let (builder, builder_token, _) =
            crate::language_install::tests::installed_flt_adapter_fixture();
        let guest = regex_guest(&builder, &builder_token);
        let (runtime, token) = fixture_without_reduce();
        let subject = held_in_pathmaps(&guest);
        let paths = held_paths();
        let runtime = Arc::new(runtime);
        let engine = LookaheadEngine::new().with_language_runtime(Arc::clone(&runtime));
        let host = RuntimeBudget::new(Cost::create(10_000_000, "Data claim authority"));

        let (_, slots, data, ..) = engine
            .admit_subject(
                spec_envelope_v2(subject.clone(), owner_claims(&token, &paths)),
                &host,
                true,
            )
            .expect("an inert occurrence needs a live owner, not the Reduce right");
        assert!(slots.is_empty());
        assert_eq!(data.len(), paths.len());

        let slot_error = engine
            .admit_subject(
                spec_envelope_v2(guest, owner_claims(&token, &[Vec::new()])),
                &host,
                true,
            )
            .err()
            .expect("a slot needs the Reduce right");
        assert!(slot_error.contains("not authorized for Reduce"), "{slot_error}");

        let mut absent = owner_claims(&token, &paths);
        absent[1].expected_category = "AbsentCategory".into();
        let category_error = engine
            .admit_subject(spec_envelope_v2(subject.clone(), absent), &host, true)
            .err()
            .expect("the owner must bind the declared category");
        assert!(category_error.contains("expected category is not bound"), "{category_error}");

        let forged = models::rust::rholang::implicits::GPrivateBuilder::new_par_from_string(
            "forged-data-owner".into(),
        );
        let forged_error = engine
            .admit_subject(
                spec_envelope_v2(subject.clone(), owner_claims(&forged, &paths)),
                &host,
                true,
            )
            .err()
            .expect("a private name that no install made is not an owner");
        assert!(forged_error.contains("not a live installed owner"), "{forged_error}");

        runtime.revoke(&token).expect("revoke installed owner");
        let revoked_error = engine
            .admit_subject(spec_envelope_v2(subject, owner_claims(&token, &paths)), &host, true)
            .err()
            .expect("a revoked owner cannot hold an inert occurrence");
        assert!(revoked_error.contains("not a live installed owner"), "{revoked_error}");
    }

    /// Record 14847: a v2 claim on a Latent occurrence keeps it inert, and
    /// its owner joins the activation grants. The request runs through the
    /// installed provider, which accepts the inert root in the body. Report
    /// 25 refused this claim (owner answer OQ7).
    #[tokio::test]
    async fn v2_latent_claim_is_inert() {
        use crate::lookahead::{spec_all_request_v2, spec_envelope_v2};
        use models::rhoapi::{New, Receive, ReceiveBind};

        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let guest = regex_guest(&runtime, &token);
        let engine = LookaheadEngine::new().with_language_runtime(Arc::new(runtime));
        let host = RuntimeBudget::new(Cost::create(10_000_000, "inert Latent claim"));
        // `Par` implements `Drop`, so the subjects are built by pushes.
        let mut receive_body = Par::default();
        receive_body.receives.push(Receive {
            binds: vec![ReceiveBind {
                patterns: vec![new_gint_par(0, Vec::new(), false)],
                source: Some(spec_channel_par("latent")),
                ..ReceiveBind::default()
            }],
            body: Some(guest.clone()),
            ..Receive::default()
        });
        let mut new_body = Par::default();
        new_body.news.push(New { p: Some(guest), ..New::default() });
        for (subject, path) in [(receive_body.clone(), vec![2]), (new_body, vec![0])] {
            let (admitted, slots, inert, _, grants) = engine
                .admit_subject(
                    spec_envelope_v2(subject.clone(), owner_claims(&token, &[path])),
                    &host,
                    true,
                )
                .expect("a v2 claim keeps a Latent occurrence inert");
            assert_eq!(admitted, subject);
            assert!(slots.is_empty());
            assert_eq!(inert.len(), 1);
            assert_eq!(
                grants.labels(None).len(),
                1,
                "the owner of a Latent claim is an activation grant"
            );
            let unclaimed = engine
                .admit_subject(spec_envelope_v2(subject, Vec::new()), &host, true)
                .err()
                .expect("an unclaimed Latent occurrence leaves the roster uncovered");
            assert!(unclaimed.contains("do not cover"), "{unclaimed}");
        }

        let request = spec_all_request_v2(
            receive_body,
            owner_claims(&token, &[vec![2]]),
            spec_channel_par("reply"),
        );
        let rest = crate::run_normalized_par_with_standalone_lookahead_engine(
            &request,
            &engine,
            &["reply", SPEC_ERR_CHANNEL],
        )
        .await
        .expect("lookahead over an inert Latent occurrence runs");
        assert!(rest[SPEC_ERR_CHANNEL].is_empty(), "{:?}", rest[SPEC_ERR_CHANNEL]);
        assert_eq!(rest["reply"].len(), 2);
        assert_eq!(pathmap_length(&rest["reply"][0]), 1, "one trace with no step");
        assert_eq!(pathmap_length(&rest["reply"][1]), 0);
    }

    /// Record 14846: two v2 claims on Latent occurrences of one owner with two
    /// categories make the category of an activation ambiguous, so admission
    /// refuses the request before a sandbox exists, as it refuses overlapping
    /// claims. Two claims of one owner with one category give one grant.
    #[tokio::test]
    async fn v2_latent_claims_with_two_categories_refuse() {
        use crate::lookahead::spec_envelope_v2;
        use mettail_grammar_core::RuntimeTemplatePiece;
        use models::rhoapi::New;

        // The `Flag` theory has two categories without a native carrier.
        let (runtime, token, _) = crate::language_install::tests::selected_projection::fixture();
        let construct = |source: &str, category: &str| {
            runtime
                .construct_template(
                    &token,
                    &[RuntimeTemplatePiece::Text(source.into())],
                    &[],
                    Some(category),
                    &std::collections::BTreeMap::new(),
                )
                .expect("installed Flag constructor")
        };
        let (on, off, boxed) = (
            construct("on", "Flag"),
            construct("off", "Flag"),
            construct("box(on)", "Holder"),
        );
        let engine = LookaheadEngine::new().with_language_runtime(Arc::new(runtime));
        let host = RuntimeBudget::new(Cost::create(10_000_000, "two Latent categories"));
        // `Par` implements `Drop`, so the subjects are built by pushes.
        let latent = |bodies: [Par; 2]| {
            let mut subject = Par::default();
            for body in bodies {
                subject.news.push(New { p: Some(body), ..New::default() });
            }
            subject
        };
        let claims = |categories: [&str; 2]| {
            categories
                .iter()
                .zip(0u32..)
                .map(|(category, path)| crate::lookahead::LookaheadOwnerBinding {
                    path: vec![path],
                    handle: token.clone(),
                    expected_category: (*category).into(),
                    context: 0,
                })
                .collect::<Vec<_>>()
        };

        let (_, slots, inert, _, grants) = engine
            .admit_subject(
                spec_envelope_v2(latent([on.clone(), off]), claims(["Flag", "Flag"])),
                &host,
                true,
            )
            .expect("two claims of one owner with one category are one grant");
        assert!(slots.is_empty());
        assert_eq!(inert.len(), 2);
        assert_eq!(grants.labels(None).len(), 1);

        let refused = engine
            .admit_subject(
                spec_envelope_v2(latent([on, boxed]), claims(["Flag", "Holder"])),
                &host,
                true,
            )
            .err()
            .expect("two categories of one owner are ambiguous");
        assert!(refused.contains("two categories"), "{refused}");
    }

    /// The Rholang `source`, parsed and lowered.
    fn lowered_source(source: &str) -> Par {
        let proc = mettail_languages::rholang::Proc::parse_via_wpda(source)
            .expect("the test source parses");
        crate::rholang_ast::lower_rholang_proc(&proc).expect("the test source lowers")
    }

    /// The data of each send on `channel` in `lowered`, outside the payload
    /// of any request.
    fn lowered_requests(lowered: &Par, channel: &str) -> Vec<Vec<Par>> {
        let channel = spec_channel_par(channel);
        let mut pending = vec![lowered];
        let mut found = Vec::new();
        while let Some(par) = pending.pop() {
            for send in &par.sends {
                if send.chan.as_ref() == Some(&channel) {
                    found.push(send.data.clone());
                }
            }
            pending.extend(par.news.iter().filter_map(|new| new.p.as_ref()));
            pending.extend(
                par.receives
                    .iter()
                    .filter_map(|receive| receive.body.as_ref()),
            );
        }
        found
    }

    /// Record 14847: the lowering walks the whole payload, nested receive and
    /// `new` bodies included. The run-time selector of a latent FLT that a
    /// binder outside the payload binds is the one grant of a v4 request
    /// with no claim.
    #[test]
    fn lowering_grants_latent_selector() {
        use crate::language_install::exact_list;
        use models::rust::utils::new_boundvar_par;

        mettail_runtime::clear_var_cache();
        for source in [
            r#"for(lambda <- @"HANDLE"){
                 @"results"!(for(_ <- @"go"){ lambda:Expr`0` })[*]
               }"#,
            r#"for(lambda <- @"HANDLE"){
                 @"results"!(new inner in { for(_ <- inner){ @"out"!(lambda:Expr`0`) } })[*]
               }"#,
        ] {
            let lowered = lowered_source(source);
            assert!(lowered_requests(&lowered, SPEC_ALL_V2_CHANNEL).is_empty(), "{source}");
            let requests = lowered_requests(&lowered, SPEC_ALL_V4_CHANNEL);
            assert_eq!(requests.len(), 1, "{source}");
            let envelope = exact_list(&requests[0][0]).expect("a v4 envelope");
            assert_eq!(envelope.len(), 4, "{source}");
            assert_eq!(envelope[0], new_gint_par(4, Vec::new(), false));
            assert_eq!(
                exact_list(&envelope[2]).expect("the grants").to_vec(),
                vec![new_boundvar_par(0, Vec::new(), false)],
                "{source}"
            );
            assert!(exact_list(&envelope[3]).expect("the claims").is_empty(), "{source}");
        }
    }

    /// Record 14847: a selector that a binder of the payload binds gets no
    /// grant, also when it shadows a binder outside the payload. The request
    /// stays a v2 request with no claim.
    #[test]
    fn inner_selector_gets_no_grant() {
        use crate::language_install::exact_list;

        mettail_runtime::clear_var_cache();
        for source in [
            r#"@"results"!(for(lambda <- @"HANDLE"){ lambda:Expr`0` })[*]"#,
            r#"for(lambda <- @"OUTER"){
                 @"results"!(for(lambda <- @"HANDLE"){ lambda:Expr`0` })[*]
               }"#,
        ] {
            let lowered = lowered_source(source);
            assert!(lowered_requests(&lowered, SPEC_ALL_V4_CHANNEL).is_empty(), "{source}");
            let requests = lowered_requests(&lowered, SPEC_ALL_V2_CHANNEL);
            assert_eq!(requests.len(), 1, "{source}");
            let envelope = exact_list(&requests[0][0]).expect("a v2 envelope");
            assert_eq!(envelope[0], new_gint_par(2, Vec::new(), false));
            assert!(exact_list(&envelope[2]).expect("the claims").is_empty(), "{source}");
        }
    }

    #[test]
    fn pattern_claim_refuses() {
        use crate::lookahead::spec_envelope_v2;
        use models::rhoapi::{Match, MatchCase, Receive, ReceiveBind};

        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let guest = regex_guest(&runtime, &token);
        let engine = LookaheadEngine::new().with_language_runtime(Arc::new(runtime));
        let host = RuntimeBudget::new(Cost::create(10_000_000, "Pattern claim refusal"));
        // `Par` implements `Drop`, so the subjects are built by pushes.
        let mut receive_pattern = Par::default();
        receive_pattern.receives.push(Receive {
            binds: vec![ReceiveBind {
                patterns: vec![guest.clone()],
                source: Some(spec_channel_par("pattern")),
                ..ReceiveBind::default()
            }],
            body: Some(Par::default()),
            ..Receive::default()
        });
        let mut case_pattern = Par::default();
        case_pattern.matches.push(Match {
            target: Some(new_gint_par(0, Vec::new(), false)),
            cases: vec![MatchCase {
                pattern: Some(guest),
                source: Some(Par::default()),
                ..MatchCase::default()
            }],
            ..Match::default()
        });
        for (subject, path) in [(receive_pattern, vec![0]), (case_pattern, vec![1])] {
            let claimed = engine
                .admit_subject(
                    spec_envelope_v2(subject.clone(), owner_claims(&token, &[path])),
                    &host,
                    true,
                )
                .err()
                .expect("a Pattern occurrence is never a claim");
            assert!(claimed.contains("cannot claim a pattern occurrence"), "{claimed}");
            let unclaimed = engine
                .admit_subject(spec_envelope_v2(subject, Vec::new()), &host, true)
                .err()
                .expect("an unclaimed Pattern occurrence leaves the roster uncovered");
            assert!(unclaimed.contains("do not cover"), "{unclaimed}");
        }
    }

    #[test]
    fn data_owner_publication_rechecks_liveness_without_reduce() {
        use rspace_plus_plus::rspace::rspace_interface::commit_produce;

        let (runtime, token) = fixture_without_reduce();
        assert!(runtime.resolve(&token, LanguageRight::Reduce).is_err());
        let handle = runtime
            .resolve_all(&token, ClaimAuthority::Inert.rights())
            .expect("a live owner resolves with no right");
        let inert = InstalledLookaheadPublication {
            table: Arc::clone(runtime.service().table()),
            handles: Vec::new(),
            data_owners: vec![handle.clone()],
        };
        let slot = InstalledLookaheadPublication {
            table: Arc::clone(runtime.service().table()),
            handles: vec![handle],
            data_owners: Vec::new(),
        };
        let mut commits = 0;
        assert_eq!(commit_produce(Some(&inert), || commits += 1), Ok(()));
        assert_eq!(commits, 1, "a live Data owner needs no Reduce right");
        assert_eq!(
            commit_produce(Some(&slot), || commits += 1),
            Err(RSpaceError::ProduceCommitDenied)
        );
        assert_eq!(commits, 1, "a slot owner needs the Reduce right");

        runtime.revoke(&token).expect("revoke installed owner");
        assert_eq!(
            commit_produce(Some(&inert), || commits += 1),
            Err(RSpaceError::ProduceCommitDenied)
        );
        assert_eq!(commits, 1, "a revoked Data owner cannot enter the commit closure");
    }

    #[test]
    fn generated_data_claims_admit_inert_exactly_when_they_cover_the_roster() {
        use crate::lookahead::spec_envelope_v2;
        use proptest::prelude::*;
        use proptest::test_runner::{Config, TestRunner};

        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let guest = regex_guest(&runtime, &token);
        let engine = LookaheadEngine::new().with_language_runtime(Arc::new(runtime));
        let host = RuntimeBudget::new(Cost::create(100_000_000, "generated Data claims"));
        TestRunner::new(Config::with_cases(64))
            .run(&proptest::collection::vec(0u8..4, 1..6), |placements| {
                // 0 puts the guest in a set key, 1 in a map value and 2 in a
                // zipper cursor. 3 adds a host-only set.
                let mut data = Vec::with_capacity(placements.len());
                let mut paths = Vec::with_capacity(placements.len());
                for (index, placement) in placements.into_iter().enumerate() {
                    let datum = u32::try_from(index + 1).expect("small generated index");
                    match placement {
                        0 => {
                            data.push(set_holding(guest.clone()));
                            paths.push(vec![datum, 0]);
                        },
                        1 => {
                            data.push(map_holding(guest.clone()));
                            paths.push(vec![datum, 1]);
                        },
                        2 => {
                            data.push(zipper_holding(guest.clone()));
                            paths.push(vec![datum, 1]);
                        },
                        _ => data.push(set_holding(new_gint_par(7, Vec::new(), false))),
                    }
                }
                let subject = held(data);

                prop_assert_eq!(
                    engine.admit_subject(subject.clone(), &host, false).is_err(),
                    !paths.is_empty()
                );
                let (admitted, slots, inert, ..) = engine
                    .admit_subject(
                        spec_envelope_v2(subject.clone(), owner_claims(&token, &paths)),
                        &host,
                        true,
                    )
                    .map_err(|error| {
                        TestCaseError::fail(format!("complete Data claims refused: {error}"))
                    })?;
                prop_assert_eq!(admitted, subject.clone());
                prop_assert!(slots.is_empty());
                prop_assert_eq!(inert.len(), paths.len());
                for omitted in 0..paths.len() {
                    let mut partial = paths.clone();
                    partial.remove(omitted);
                    let refused = engine.admit_subject(
                        spec_envelope_v2(subject.clone(), owner_claims(&token, &partial)),
                        &host,
                        true,
                    );
                    prop_assert!(matches!(
                        refused,
                        Err(error) if error.contains("do not cover")
                    ));
                }
                Ok(())
            })
            .expect("generated Data claim properties");
    }

    #[test]
    fn generated_native_owner_admission_requires_exact_handle_sort_path_and_context() {
        use crate::lookahead::{spec_envelope_v2, LookaheadOwnerBinding};
        use proptest::prelude::*;
        use proptest::test_runner::{Config, TestRunner};

        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let engine = LookaheadEngine::new().with_language_runtime(Arc::new(runtime));
        let host = RuntimeBudget::new(Cost::create(100_000_000, "native owner property"));
        let mut runner = TestRunner::new(Config::with_cases(128));
        runner
            .run(&(any::<u8>(), any::<u16>()), |(letter, salt)| {
                let subject =
                    new_gstring_par(char::from(b'a' + letter % 26).to_string(), Vec::new(), false);
                let claim =
                    |handle: Par, path: Vec<u32>, category: &str, context| LookaheadOwnerBinding {
                        path,
                        handle,
                        expected_category: category.into(),
                        context,
                    };
                let admitted = engine.admit_subject(
                    spec_envelope_v2(
                        subject.clone(),
                        vec![claim(token.clone(), Vec::new(), "Scalar", 0)],
                    ),
                    &host,
                    true,
                );
                let (actual, bindings, data, ..) = admitted.map_err(|error| {
                    TestCaseError::fail(format!("valid native Scalar owner refused: {error}"))
                })?;
                prop_assert_eq!(actual, subject.clone());
                prop_assert_eq!(bindings.len(), 1);
                prop_assert!(data.is_empty());
                prop_assert!(bindings[0].path.is_empty());
                prop_assert_eq!(bindings[0].top_level_expr, None);
                let root_claim = claim(token.clone(), Vec::new(), "Scalar", 0);
                prop_assert!(engine
                    .admit_subject(
                        spec_envelope_v2(
                            subject.clone(),
                            vec![root_claim.clone(), root_claim.clone()],
                        ),
                        &host,
                        true,
                    )
                    .is_err());
                prop_assert!(engine
                    .admit_subject(
                        spec_envelope_v2(
                            subject.clone(),
                            vec![root_claim.clone(), claim(token.clone(), vec![0], "Scalar", 0)],
                        ),
                        &host,
                        true,
                    )
                    .is_err());
                let unfunded = RuntimeBudget::new(Cost::create(0, "unfunded v2 admission"));
                let log_before = unfunded.get_log().len();
                // Changed by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16):
                // admission no longer charges host work, so an unfunded host is admitted
                // and is not charged.
                // prop_assert!(engine
                //     .admit_subject(
                //         spec_envelope_v2(subject.clone(), vec![root_claim]),
                //         &unfunded,
                //         true,
                //     )
                //     .is_err());
                prop_assert!(engine
                    .admit_subject(
                        spec_envelope_v2(subject.clone(), vec![root_claim]),
                        &unfunded,
                        true,
                    )
                    .is_ok());
                prop_assert_eq!(unfunded.remaining().value, 0);
                prop_assert_eq!(unfunded.get_log().len(), log_before);

                let forged = models::rust::rholang::implicits::GPrivateBuilder::new_par_from_string(
                    format!("forged-native-owner-{salt}"),
                );
                for bad_claim in [
                    claim(forged, Vec::new(), "Scalar", 0),
                    claim(token.clone(), vec![0], "Scalar", 0),
                    claim(token.clone(), Vec::new(), "AbsentCategory", 0),
                    claim(token.clone(), Vec::new(), "Scalar", 1),
                ] {
                    prop_assert!(engine
                        .admit_subject(
                            spec_envelope_v2(subject.clone(), vec![bad_claim]),
                            &host,
                            true,
                        )
                        .is_err());
                }
                prop_assert!(engine
                    .admit_subject(
                        spec_envelope_v2(
                            new_gint_par(i64::from(letter), Vec::new(), false),
                            vec![claim(token.clone(), Vec::new(), "Scalar", 0)],
                        ),
                        &host,
                        true,
                    )
                    .is_err());
                Ok(())
            })
            .expect("generated native-owner admission properties");
    }

    #[test]
    fn generated_native_admission_rechecks_reduce_right_and_revocation_generation() {
        use crate::language_install::{
            tests::{installed_flt_adapter_fixture_with_policy, rholang_ddl_candidate},
            LanguageInstallPolicy,
        };
        use crate::lookahead::{spec_envelope_v2, LookaheadOwnerBinding};
        use mettail_grammar_core::LanguageRights;
        use proptest::prelude::*;
        use proptest::test_runner::{Config, TestRunner};

        let subject = |letter: u8| {
            new_gstring_par(char::from(b'a' + letter % 26).to_string(), Vec::new(), false)
        };
        let request = |letter, handle| {
            spec_envelope_v2(
                subject(letter),
                vec![LookaheadOwnerBinding {
                    path: Vec::new(),
                    handle,
                    expected_category: "Scalar".into(),
                    context: 0,
                }],
            )
        };
        let mut policy = LanguageInstallPolicy::default();
        policy.host_grants = LanguageRights::from_rights(
            LanguageRights::all()
                .iter()
                .filter(|right| *right != LanguageRight::Reduce),
        );
        let (limited_runtime, limited_token, _) = installed_flt_adapter_fixture_with_policy(policy);
        let limited_engine =
            LookaheadEngine::new().with_language_runtime(Arc::new(limited_runtime));
        let host = RuntimeBudget::new(Cost::create(100_000_000, "owner generation admission"));
        let (runtime, old_token, _) =
            crate::language_install::tests::installed_flt_adapter_fixture();
        let runtime = Arc::new(runtime);
        let engine = LookaheadEngine::new().with_language_runtime(Arc::clone(&runtime));
        let mut runner = TestRunner::new(Config::with_cases(128));
        runner
            .run(&any::<u8>(), |letter| {
                prop_assert!(matches!(
                    limited_engine.admit_subject(
                        request(letter, limited_token.clone()),
                        &host,
                        true,
                    ),
                    Err(error) if error.contains("not authorized for Reduce")
                ));
                let (actual, bindings, data, ..) = engine
                    .admit_subject(request(letter, old_token.clone()), &host, true)
                    .map_err(|error| {
                        TestCaseError::fail(format!("live initial owner refused: {error}"))
                    })?;
                prop_assert_eq!(actual, subject(letter));
                prop_assert_eq!(bindings.len(), 1);
                prop_assert!(data.is_empty());
                Ok(())
            })
            .expect("generated Reduce-right admission properties");
        runtime
            .revoke(&old_token)
            .expect("revoke initial generation");
        let batch = runtime
            .install_all(rholang_ddl_candidate(include_str!(
                "../../tests/fixtures/regex_extension.rho"
            )))
            .expect("same Regex grammar reinstalls in a fresh generation");
        let fresh_token = batch
            .exports
            .into_iter()
            .find(|export| export.name == "Regex")
            .expect("Regex export")
            .handle;
        assert_ne!(old_token, fresh_token, "generation is part of the token");
        runner
            .run(&any::<u8>(), |letter| {
                prop_assert!(matches!(
                    engine.admit_subject(request(letter, old_token.clone()), &host, true),
                    Err(error) if error.contains("not authorized for Reduce")
                ));
                let (actual, bindings, data, ..) = engine
                    .admit_subject(request(letter, fresh_token.clone()), &host, true)
                    .map_err(|error| {
                        TestCaseError::fail(format!("fresh generation refused: {error}"))
                    })?;
                prop_assert_eq!(actual, subject(letter));
                prop_assert_eq!(bindings.len(), 1);
                prop_assert!(data.is_empty());
                Ok(())
            })
            .expect("generated revocation-generation admission properties");
    }

    #[test]
    fn generated_installed_publication_checks_live_owner_at_the_rspace_commit() {
        use crate::lookahead::{spec_envelope_v2, LookaheadOwnerBinding};
        use models::rhoapi::tagged_continuation::TaggedCont;
        use models::rhoapi::{BindPattern, TaggedContinuation};
        use models::rust::utils::new_freevar_par;
        use proptest::prelude::*;
        use proptest::test_runner::{Config, TestRunner};
        use rholang::rust::interpreter::dispatch::RholangAndScalaDispatcher;
        use rholang::rust::interpreter::rho_runtime::RhoISpace;
        use rholang::rust::interpreter::system_processes::RhoDispatchMap;
        use std::collections::{BTreeSet, HashMap};
        use std::sync::Mutex;

        let tokio = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .expect("publication property runtime");
        TestRunner::new(Config::with_cases(32))
            .run(&(any::<u8>(), any::<bool>(), any::<bool>()), |(seed, matched, revoke)| {
                tokio.block_on(async {
                    let (runtime, token, _) =
                        crate::language_install::tests::installed_flt_adapter_fixture();
                    let runtime = Arc::new(runtime);
                    let engine = LookaheadEngine::new().with_language_runtime(Arc::clone(&runtime));
                    let host = RuntimeBudget::new(Cost::create(10_000_000, "publication property"));
                    let subject = new_gstring_par(
                        char::from(b'a' + seed % 26).to_string(),
                        Vec::new(),
                        false,
                    );
                    let envelope = spec_envelope_v2(
                        subject.clone(),
                        vec![LookaheadOwnerBinding {
                            path: Vec::new(),
                            handle: token.clone(),
                            expected_category: "Scalar".into(),
                            context: 0,
                        }],
                    );
                    let (admitted, bindings, data, ..) = engine
                        .admit_subject(envelope, &host, true)
                        .expect("installed Scalar admission");
                    prop_assert!(data.is_empty());
                    let handles = bindings
                        .iter()
                        .map(|binding| binding.handle.clone())
                        .collect();
                    let response = LookaheadService::serve(
                        LookaheadRequest::new(admitted, Lookahead::Unbounded)
                            .with_projection(LeafProjection::InstalledGuestRoot)
                            .with_installed_bindings(Arc::clone(&runtime), bindings),
                        Blake2b512Random::create_from_bytes(&[seed; 128]),
                        &host,
                    )
                    .await
                    .settle(&host, Cost::create(1, "publication property settlement"))
                    .expect("settled exploration")
                    .expect("complete Scalar roster");
                    prop_assert!(response.error.is_none());
                    prop_assert_eq!(&response.reply, &vec![subject]);
                    let expected: Vec<_> = response
                        .delivery
                        .fips_reply()
                        .into_iter()
                        .cloned()
                        .collect();
                    prop_assert_eq!(expected.len(), 2);
                    prop_assert_eq!(pathmap_length(&expected[0]), 1);
                    prop_assert_eq!(pathmap_length(&expected[1]), 0);

                    let space = crate::speculation::publication_tests::new_space().await;
                    let raw_space: RhoISpace = Arc::new(Box::new(space));
                    let table: RhoDispatchMap = Arc::new(tokio::sync::RwLock::new(HashMap::new()));
                    let call = ContractCall {
                        space: raw_space.clone().into(),
                        dispatcher: Arc::new(RholangAndScalaDispatcher {
                            _dispatch_table: table,
                            reducer: Arc::new(OnceLock::new()),
                        }),
                    };
                    let reply = spec_channel_par("guarded-property-reply");
                    let received = Arc::new(Mutex::new(Vec::<Vec<Par>>::new()));
                    if matched {
                        let recorded = Arc::clone(&received);
                        call.dispatcher._dispatch_table.write().await.insert(
                            777,
                            Box::new(move |args| {
                                let recorded = Arc::clone(&recorded);
                                Box::pin(async move {
                                    assert_eq!(args.0.len(), 1);
                                    recorded
                                        .lock()
                                        .expect("record received datum")
                                        .push(args.0[0].pars.clone());
                                    Ok(Vec::new())
                                })
                            }),
                        );
                        prop_assert!(
                            call.space
                                .consume(
                                    vec![reply.clone()],
                                    vec![BindPattern {
                                        patterns: vec![
                                            new_freevar_par(0, Vec::new()),
                                            new_freevar_par(1, Vec::new())
                                        ],
                                        remainder: None,
                                        free_count: 2,
                                    }],
                                    TaggedContinuation {
                                        tagged_cont: Some(TaggedCont::ScalaBodyRef(777)),
                                        guard: None,
                                        cost_authority: None,
                                    },
                                    false,
                                    BTreeSet::new(),
                                )
                                .await
                                .expect("waiting two-payload receiver")
                                .is_none(),
                            "receiver waits before publication"
                        );
                    }
                    let mut publisher = Publisher {
                        call: &call,
                        random: Blake2b512Random::create_from_bytes(&[seed; 128]),
                        is_replay: false,
                        previous: Vec::new(),
                        index: 0,
                        guard: Some(Arc::new(InstalledLookaheadPublication {
                            table: Arc::clone(runtime.service().table()),
                            handles,
                            data_owners: Vec::new(),
                        })),
                    };
                    let publication =
                        engine.publish_response(&mut publisher, response, None, &reply, true);
                    if revoke {
                        runtime
                            .revoke(&token)
                            .expect("revoke after preparation before commit");
                    }
                    let result = publication.await;
                    let stored = raw_space.get_data(&reply).await.expect("reply data");
                    let waiting = raw_space
                        .get_waiting_continuations(vec![reply])
                        .await
                        .expect("reply receivers");
                    let delivered = received.lock().expect("received data").clone();
                    if revoke {
                        prop_assert!(matches!(
                            result,
                            Err(InterpreterError::RSpaceError(RSpaceError::ProduceCommitDenied))
                        ));
                        prop_assert!(stored.is_empty());
                        prop_assert!(delivered.is_empty());
                        prop_assert_eq!(waiting.len(), usize::from(matched));
                        for channel in [
                            SPEC_SUCCESS_CHANNEL,
                            SPEC_FAILURE_CHANNEL,
                            SPEC_TRUNCATED_CHANNEL,
                            SPEC_DELIVERY_CHANNEL,
                            SPEC_ERR_CHANNEL,
                        ] {
                            prop_assert!(raw_space
                                .get_data(&spec_channel_par(channel))
                                .await
                                .expect("refused report data")
                                .is_empty());
                        }
                    } else {
                        prop_assert_eq!(result.expect("authorized publication"), expected.clone());
                        prop_assert!(waiting.is_empty());
                        if matched {
                            prop_assert!(stored.is_empty());
                            prop_assert_eq!(delivered, vec![expected]);
                        } else {
                            prop_assert!(delivered.is_empty());
                            prop_assert_eq!(stored.len(), 1);
                            prop_assert_eq!(&stored[0].a.pars, &expected);
                        }
                        prop_assert!(raw_space
                            .get_data(&spec_channel_par(SPEC_ERR_CHANNEL))
                            .await
                            .expect("error channel")
                            .is_empty());
                    }
                    Ok(())
                })
            })
            .expect("installed authority gates the actual two-payload RSpace commit");
    }

    #[test]
    fn installed_publication_commits_once_only_while_every_owner_is_live() {
        use rspace_plus_plus::rspace::rspace_interface::commit_produce;

        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let handle = runtime
            .resolve(&token, LanguageRight::Reduce)
            .expect("live installed owner");
        let guard = InstalledLookaheadPublication {
            table: Arc::clone(runtime.service().table()),
            handles: vec![handle.clone(), handle],
            data_owners: Vec::new(),
        };
        let mut commits = 0;
        assert_eq!(commit_produce(Some(&guard), || commits += 1), Ok(()));
        assert_eq!(commits, 1, "one produce runs its commit exactly once");

        runtime
            .revoke(&token)
            .expect("no table lock survives commit");
        assert_eq!(
            commit_produce(Some(&guard), || commits += 1),
            Err(RSpaceError::ProduceCommitDenied)
        );
        assert_eq!(commits, 1, "a revoked owner cannot enter the commit closure");
    }

    /// Model `grant_selects_unique_handle`, `ambiguous_fingerprint_selects_nothing`
    /// and `ambiguous_data_grant_refuses` (`LookaheadMultiSlot.v`): equal handles
    /// count as one grant, and two different handles for one fingerprint select
    /// no grant. Claims then select the grant of each slot, a Data FLT of that
    /// fingerprint is refused, and a claim must name one of the grants.
    #[test]
    fn v4_two_handles_one_fingerprint_refuse_data() {
        use crate::lookahead::{spec_envelope_v4, LookaheadTopLevelBinding};
        use mettail_grammar_core::LanguageRights;

        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let guest = regex_guest(&runtime, &token);
        let owner = runtime
            .resolve(&token, LanguageRight::Reduce)
            .expect("live Regex owner");
        let dropped = owner
            .rights()
            .iter()
            .find(|right| *right != LanguageRight::Reduce)
            .expect("the owner has a right other than Reduce");
        let narrowed = runtime
            .attenuated_token(
                &token,
                &LanguageRights::from_rights(
                    owner.rights().iter().filter(|right| *right != dropped),
                ),
            )
            .expect("a second handle of the Regex owner");
        assert_ne!(
            runtime
                .resolve(&narrowed, LanguageRight::Reduce)
                .expect("the second handle keeps Reduce"),
            owner,
        );
        let engine = LookaheadEngine::new().with_language_runtime(Arc::new(runtime));
        let host = RuntimeBudget::new(Cost::create(10_000_000, "v4 grant selection"));
        let data = held_in_pathmaps(&guest);
        let two_slots = guest.clone().append(guest.clone());
        let claim = |handle: &Par, expr_index| LookaheadTopLevelBinding {
            expr_index,
            handle: handle.clone(),
            expected_category: "Pattern".into(),
            context: 0,
        };

        let subject = two_slots.clone().append(data.clone());
        let (admitted, slots, owners, granted, ..) = engine
            .admit_grant_subject(
                spec_envelope_v4(subject.clone(), vec![token.clone(), token.clone()], Vec::new()),
                &host,
            )
            .expect("equal handles are one grant for every slot and every Data FLT");
        assert_eq!(admitted, subject);
        assert_eq!(
            slots
                .iter()
                .map(|slot| slot.top_level_expr)
                .collect::<Vec<_>>(),
            [Some(0), Some(1)]
        );
        assert_eq!(owners.len(), 1, "equal handles count as one grant");
        assert_eq!(granted.len(), 1, "one granted Data language");

        for unclaimed in [data.clone(), guest.clone()] {
            let error = engine
                .admit_grant_subject(
                    spec_envelope_v4(unclaimed, vec![token.clone(), narrowed.clone()], Vec::new()),
                    &host,
                )
                .err()
                .expect("two handles for one fingerprint select no grant");
            assert!(error.contains("exactly one grant"), "{error}");
        }

        let claims = vec![claim(&token, 0), claim(&narrowed, 1)];
        let (_, slots, owners, _, ..) = engine
            .admit_grant_subject(
                spec_envelope_v4(
                    two_slots.clone(),
                    vec![token.clone(), narrowed.clone()],
                    claims.clone(),
                ),
                &host,
            )
            .expect("claims select the grant of each slot");
        assert_eq!(slots.len(), 2);
        assert_ne!(slots[0].handle, slots[1].handle);
        assert_eq!(owners.len(), 2);

        let error = engine
            .admit_grant_subject(
                spec_envelope_v4(
                    two_slots.append(data),
                    vec![token.clone(), narrowed.clone()],
                    claims,
                ),
                &host,
            )
            .err()
            .expect("claims do not select a grant for a Data FLT");
        assert!(error.contains("exactly one grant"), "{error}");

        let error = engine
            .admit_grant_subject(
                spec_envelope_v4(guest, vec![token], vec![claim(&narrowed, 0)]),
                &host,
            )
            .err()
            .expect("a claim names one of the grants");
        assert!(error.contains("not a grant"), "{error}");
    }

    /// Model `accepted_slot_authority` and `data_occurrence_keeps_live_grant`:
    /// the guard of an admitted multi-slot request holds the owner of every
    /// slot and every grant. The revocation of any one of them denies the
    /// produce commit, also of a grant that only a Data FLT uses.
    #[test]
    fn publication_rechecks_every_handle() {
        use crate::language_install::InstallCandidate;
        use crate::lookahead::spec_envelope_v4;
        use rspace_plus_plus::rspace::rspace_interface::commit_produce;

        let admitted_guard = || {
            let (runtime, token, installed) =
                crate::language_install::tests::installed_flt_adapter_fixture();
            let mut other_core = installed.language_core().clone();
            other_core.theory.limits.max_steps -= 1;
            let other_token = runtime
                .install(InstallCandidate::Canonical(
                    mettail_elab::core_value::language_core_to_value(&other_core)
                        .expect("canonical second language"),
                ))
                .expect("second installed language");
            let guest = regex_guest(&runtime, &token);
            let subject = guest
                .clone()
                .append(guest)
                .append(held(vec![set_holding(regex_guest(&runtime, &other_token))]));
            let runtime = Arc::new(runtime);
            let engine = LookaheadEngine::new().with_language_runtime(Arc::clone(&runtime));
            let host = RuntimeBudget::new(Cost::create(10_000_000, "every handle at publication"));
            let (_, slots, owners, granted, ..) = engine
                .admit_grant_subject(
                    spec_envelope_v4(subject, vec![token.clone(), other_token.clone()], Vec::new()),
                    &host,
                )
                .expect("two slots of one language and a Data FLT of another admit");
            assert_eq!(slots.len(), 2);
            assert_eq!(owners.len(), 2);
            // Changed by batch L3 (record 14847, deviation accepted by the
            // coordinator on 2026-12-10): a host value may hold a root of each
            // language that exactly one grant has, here both languages.
            assert_eq!(granted.len(), 2);
            let guard = InstalledLookaheadPublication::new(
                Arc::clone(runtime.service().table()),
                &slots,
                owners,
            );
            (runtime, token, other_token, guard)
        };

        let mut commits = 0;
        let (runtime, _, data_grant, guard) = admitted_guard();
        assert_eq!(commit_produce(Some(&guard), || commits += 1), Ok(()));
        assert_eq!(commits, 1, "every live owner admits one commit");
        runtime
            .revoke(&data_grant)
            .expect("revoke the grant of the Data FLT");
        assert_eq!(
            commit_produce(Some(&guard), || commits += 1),
            Err(RSpaceError::ProduceCommitDenied)
        );
        assert_eq!(commits, 1, "a revoked Data grant denies the commit");

        let (runtime, slot_grant, _, guard) = admitted_guard();
        runtime
            .revoke(&slot_grant)
            .expect("revoke the grant of both slots");
        assert_eq!(
            commit_produce(Some(&guard), || commits += 1),
            Err(RSpaceError::ProduceCommitDenied)
        );
        assert_eq!(commits, 1, "a revoked slot owner denies the commit");
    }

    /// Each wire version retains distinct deterministic IDs in the reserved band.
    #[test]
    fn request_definitions_occupy_distinct_reserved_body_refs() {
        let all = LOOKAHEAD_BAND.body_ref(SPEC_ALL_INDEX, LOOKAHEAD_ABI_VERSION);
        let bounded = LOOKAHEAD_BAND.body_ref(SPEC_N_INDEX, LOOKAHEAD_ABI_VERSION);
        let all_v2 = LOOKAHEAD_BAND.body_ref(SPEC_ALL_V2_INDEX, LOOKAHEAD_ABI_VERSION_V2);
        let bounded_v2 = LOOKAHEAD_BAND.body_ref(SPEC_N_V2_INDEX, LOOKAHEAD_ABI_VERSION_V2);
        let all_v3 = LOOKAHEAD_BAND.body_ref(SPEC_ALL_V3_INDEX, LOOKAHEAD_ABI_VERSION_V3);
        let bounded_v3 = LOOKAHEAD_BAND.body_ref(SPEC_N_V3_INDEX, LOOKAHEAD_ABI_VERSION_V3);
        let all_v4 = LOOKAHEAD_BAND.body_ref(SPEC_ALL_V4_INDEX, LOOKAHEAD_ABI_VERSION_V4);
        let bounded_v4 = LOOKAHEAD_BAND.body_ref(SPEC_N_V4_INDEX, LOOKAHEAD_ABI_VERSION_V4);
        assert_eq!(all, LOOKAHEAD_BAND.body_ref(0, "mettail-lookahead-v1"));
        assert_eq!(bounded, LOOKAHEAD_BAND.body_ref(1, "mettail-lookahead-v1"));
        let body_refs = [all, bounded, all_v2, bounded_v2, all_v3, bounded_v3, all_v4, bounded_v4];
        assert_eq!(
            body_refs
                .into_iter()
                .collect::<std::collections::BTreeSet<_>>()
                .len(),
            8,
        );
        let band = LOOKAHEAD_BAND.body_ref_range();
        assert!(body_refs.iter().all(|body_ref| band.contains(body_ref)));
        assert!(*band.start() > 108, "above f1r3node's std and test-framework body_refs");
    }

    /// The `Definition`s install on the QUOTED-STRING channels the lowering sends on, with
    /// the arities each mode carries.
    #[test]
    fn the_definitions_install_on_the_wire_channels() {
        let engine = LookaheadEngine::new();
        let definitions = engine.definitions();
        assert_eq!(definitions.len(), 8);
        assert_eq!(definitions[0].fixed_channel, spec_channel_par(SPEC_ALL_CHANNEL));
        assert_eq!(definitions[0].arity, 2, "(subject, replyChannel)");
        assert_eq!(definitions[1].fixed_channel, spec_channel_par(SPEC_N_CHANNEL));
        assert_eq!(definitions[1].arity, 3, "(subject, bound, replyChannel)");
        assert_eq!(definitions[2].fixed_channel, spec_channel_par(SPEC_ALL_V2_CHANNEL));
        assert_eq!(definitions[2].arity, 2);
        assert_eq!(definitions[3].fixed_channel, spec_channel_par(SPEC_N_V2_CHANNEL));
        assert_eq!(definitions[3].arity, 3);
        assert_eq!(definitions[4].fixed_channel, spec_channel_par(SPEC_ALL_V3_CHANNEL));
        assert_eq!(definitions[4].arity, 2);
        assert_eq!(definitions[5].fixed_channel, spec_channel_par(SPEC_N_V3_CHANNEL));
        assert_eq!(definitions[5].arity, 3);
        assert_eq!(definitions[6].fixed_channel, spec_channel_par(SPEC_ALL_V4_CHANNEL));
        assert_eq!(definitions[6].arity, 2);
        assert_eq!(definitions[7].fixed_channel, spec_channel_par(SPEC_N_V4_CHANNEL));
        assert_eq!(definitions[7].arity, 3);
    }

    #[test]
    fn legacy_host_list_starting_with_two_is_never_an_envelope() {
        use crate::language_install::wire_list;

        let host_subject = wire_list(vec![
            new_gint_par(2, Vec::new(), false),
            spec_channel_par("ordinary-host-data"),
            wire_list(Vec::new()),
        ]);
        let host = RuntimeBudget::unmetered();
        let engine = LookaheadEngine::new();
        let (legacy, bindings, data, ..) = engine
            .admit_subject(host_subject.clone(), &host, false)
            .expect("v1 channel preserves host list data");
        assert_eq!(legacy, host_subject);
        assert!(bindings.is_empty());
        assert!(data.is_empty());
        let (versioned, bindings, data, ..) = engine
            .admit_subject(host_subject, &host, true)
            .expect("same datum is the v2 envelope only on the v2 channel");
        assert_eq!(versioned, spec_channel_par("ordinary-host-data"));
        assert!(bindings.is_empty());
        assert!(data.is_empty());
    }

    #[test]
    fn versioned_subject_is_moved_out_of_the_owned_envelope() {
        use crate::language_install::wire_list;
        use crate::lookahead::spec_envelope_v2;

        let subject = wire_list(vec![spec_channel_par("retained-child")]);
        let child_storage = exact_list(&subject).expect("subject list").as_ptr();
        let envelope = spec_envelope_v2(subject, Vec::new());
        let (admitted, bindings, data, ..) = LookaheadEngine::new()
            .admit_subject(envelope, &RuntimeBudget::unmetered(), true)
            .expect("empty v2 binding roster preserves the host subject");
        assert!(bindings.is_empty());
        assert!(data.is_empty());
        assert_eq!(
            exact_list(&admitted)
                .expect("admitted subject list")
                .as_ptr(),
            child_storage
        );
    }

    /// A request's operands are read positionally, and a malformed one is a typed refusal
    /// rather than a guess.
    #[test]
    fn request_operands_are_read_or_refused() {
        let subject = spec_channel_par("subject");
        let reply = spec_channel_par("results");
        let (read_subject, lookahead, read_reply) =
            parse_request(&[subject.clone(), reply.clone()], false).expect("the `[*]` shape");
        assert_eq!(read_subject, subject);
        assert_eq!(read_reply, reply);
        assert_eq!(lookahead, Lookahead::Unbounded);

        let bound = new_gint_par(7, Vec::new(), false);
        let (_, lookahead, _) =
            parse_request(&[subject.clone(), bound, reply.clone()], true).expect("the `[n]` shape");
        assert_eq!(lookahead, Lookahead::Steps(7));

        assert!(
            parse_request(std::slice::from_ref(&subject), false).is_err(),
            "arity 1 is not a request"
        );
        assert!(
            parse_request(&[subject.clone(), reply.clone(), reply.clone()], true).is_err(),
            "a non-integer bound must be refused, never coerced"
        );
        let negative = new_gint_par(-1, Vec::new(), false);
        assert!(
            parse_request(&[subject, negative, reply], true).is_err(),
            "a negative bound must be refused"
        );
    }

    #[test]
    fn request_bound_accepts_full_u64_and_rejects_noncanonical_wide_values() {
        let subject = spec_channel_par("subject");
        let reply = spec_channel_par("results");
        for expected in [i64::MAX as u64 + 1, u64::MAX] {
            let bound = crate::semantic_wire::encode_u64_literal(expected);
            let (_, actual, _) = parse_request(&[subject.clone(), bound, reply.clone()], true)
                .expect("canonical upper-half bound");
            assert_eq!(actual, Lookahead::Steps(expected));
        }
        for bytes in [vec![], vec![0], vec![0; 9], vec![0; 10], vec![0xff; 9]] {
            let bound =
                Par::default().with_exprs(vec![models::rust::utils::new_gbigint_expr(bytes)]);
            assert!(
                parse_request(&[subject.clone(), bound, reply.clone()], true).is_err(),
                "malformed or out-of-range BigInt bound must be refused"
            );
        }
    }

    #[test]
    fn generated_unsigned_lookahead_bounds_round_trip_through_the_request_wire() {
        use proptest::prelude::*;
        use proptest::test_runner::{Config, TestRunner};

        let subject = spec_channel_par("subject");
        let reply = spec_channel_par("results");
        let mut runner = TestRunner::new(Config::with_cases(256));
        runner
            .run(&any::<u64>(), |expected| {
                let wire = crate::semantic_wire::encode_u64_literal(expected);
                if expected <= i64::MAX as u64 {
                    prop_assert!(matches!(exact_expr(&wire), Some(ExprInstance::GInt(_))));
                } else {
                    prop_assert!(matches!(exact_expr(&wire), Some(ExprInstance::GBigInt(_))));
                }
                let (actual_subject, actual_bound, actual_reply) =
                    parse_request(&[subject.clone(), wire, reply.clone()], true)
                        .map_err(TestCaseError::fail)?;
                prop_assert_eq!(actual_subject, subject.clone());
                prop_assert_eq!(actual_bound, Lookahead::Steps(expected));
                prop_assert_eq!(actual_reply, reply.clone());
                Ok(())
            })
            .expect("generated unsigned request bounds retain their exact value and carrier");
    }

    #[test]
    fn generated_bigint_request_bounds_are_canonical_and_bounded() {
        use mettail_rholang_codegen::ReflectedCodecBudget;
        use proptest::prelude::*;
        use proptest::test_runner::{Config, TestRunner};

        let subject = spec_channel_par("subject");
        let reply = spec_channel_par("results");
        let mut runner = TestRunner::new(Config::with_cases(256));
        runner
            .run(
                &(
                    any::<u64>(),
                    any::<u64>(),
                    proptest::collection::vec(any::<u8>(), 0..25),
                    i64::MIN..=-1i64,
                ),
                |(first, second, arbitrary, negative_small)| {
                    let first_wire = crate::semantic_wire::encode_u64_literal(first);
                    let second_wire = crate::semantic_wire::encode_u64_literal(second);
                    prop_assert_eq!(first_wire == second_wire, first == second);
                    let canonical =
                        num_bigint::BigInt::from(first | (1u64 << 63)).to_signed_bytes_be();
                    let mut redundant = canonical.clone();
                    redundant.insert(0, 0);
                    let mut trailing = canonical.clone();
                    trailing.push(0);
                    let mut negative = canonical.clone();
                    negative[0] = 0xff;
                    let candidates = [
                        arbitrary,
                        canonical.clone(),
                        canonical[..8].to_vec(),
                        redundant,
                        trailing,
                        negative,
                        num_bigint::BigInt::from(first & i64::MAX as u64).to_signed_bytes_be(),
                    ];
                    for bytes in candidates {
                        let integer = num_bigint::BigInt::from_signed_bytes_be(&bytes);
                        let expected = u64::try_from(&integer).ok().filter(|value| {
                            *value > i64::MAX as u64 && integer.to_signed_bytes_be() == bytes
                        });
                        let bound = Par::default()
                            .with_exprs(vec![models::rust::utils::new_gbigint_expr(bytes.clone())]);
                        let mut work = 0;
                        let mut cancel = || false;
                        let mut budget = ReflectedCodecBudget::new(&mut work, 10, 0, &mut cancel);
                        let decoded = crate::semantic_wire::decode_u64(&bound, &mut budget);
                        prop_assert_eq!(decoded.ok(), expected);
                        prop_assert!(budget.work_used() <= 10);
                        let actual = parse_request(&[subject.clone(), bound, reply.clone()], true);
                        match expected {
                            Some(value) => {
                                let (read_subject, lookahead, read_reply) =
                                    actual.map_err(TestCaseError::fail)?;
                                prop_assert_eq!(read_subject, subject.clone());
                                prop_assert_eq!(read_reply, reply.clone());
                                prop_assert_eq!(lookahead, Lookahead::Steps(value));
                                let encoded = crate::semantic_wire::encode_u64_literal(value);
                                prop_assert!(matches!(exact_expr(&encoded),
                                    Some(ExprInstance::GBigInt(actual)) if *actual == bytes));
                            },
                            None => prop_assert!(actual.is_err()),
                        }
                    }
                    let bound = new_gint_par(negative_small, Vec::new(), false);
                    let mut work = 0;
                    let mut cancel = || false;
                    let mut budget = ReflectedCodecBudget::new(&mut work, 1, 0, &mut cancel);
                    prop_assert_eq!(
                        crate::semantic_wire::decode_u64(&bound, &mut budget),
                        Err(crate::semantic_wire::SemanticWireError::IntegerRange)
                    );
                    prop_assert_eq!(budget.work_used(), 1);
                    prop_assert!(
                        parse_request(&[subject.clone(), bound, reply.clone()], true).is_err()
                    );
                    Ok(())
                },
            )
            .expect("request integers have one exact encoding and bounded decoding work");
    }

    #[test]
    fn generated_v3_locator_decodes_only_canonical_single_expression_claims() {
        use proptest::prelude::*;
        use proptest::test_runner::{Config, TestRunner};

        let mut runner = TestRunner::new(Config::with_cases(128));
        runner
            .run(&(any::<u32>(), any::<i16>()), |(index, value)| {
                let subject = new_gint_par(i64::from(value), Vec::new(), false);
                let owner = spec_channel_par("owner");
                let locator = |kind: Par, index: Par| ground_list(vec![kind, index]);
                let claim = |locator: Par, category: Par, context: Par| {
                    ground_list(vec![locator, owner.clone(), category, context])
                };
                let envelope = |claims: Vec<Par>| {
                    ground_list(vec![
                        new_gint_par(3, Vec::new(), false),
                        subject.clone(),
                        ground_list(claims),
                    ])
                };
                let kind = new_gstring_par("expr".into(), Vec::new(), false);
                let coordinate = new_gint_par(i64::from(index), Vec::new(), false);
                let category = new_gstring_par("Pattern".into(), Vec::new(), false);
                let context = new_gint_par(0, Vec::new(), false);
                let valid = claim(
                    locator(kind.clone(), coordinate.clone()),
                    category.clone(),
                    context.clone(),
                );
                let canonical = envelope(vec![valid.clone()]);
                let (actual_subject, actual_claims) =
                    parse_envelope_v3_with_charge(&canonical, |_, _| Ok(()))
                        .map_err(TestCaseError::fail)?
                        .ok_or_else(|| TestCaseError::fail("canonical v3 envelope was missed"))?;
                prop_assert_eq!(actual_subject, &subject);
                prop_assert_eq!(actual_claims.len(), 1);
                let actual_claim = &actual_claims[0];
                prop_assert_eq!(actual_claim.expr_index, index as usize);
                prop_assert_eq!(actual_claim.token, &owner);
                prop_assert_eq!(actual_claim.category, "Pattern");
                prop_assert_eq!(actual_claim.context, 0);

                // Many claims are accepted in strictly increasing expression
                // order, and only in that order.
                let next = claim(
                    locator(kind.clone(), new_gint_par(i64::from(index) + 1, Vec::new(), false)),
                    category.clone(),
                    context.clone(),
                );
                let ordered_envelope = envelope(vec![valid.clone(), next.clone()]);
                let (_, ordered) = parse_envelope_v3_with_charge(&ordered_envelope, |_, _| Ok(()))
                    .map_err(TestCaseError::fail)?
                    .ok_or_else(|| TestCaseError::fail("ordered v3 claims were missed"))?;
                prop_assert_eq!(ordered.len(), 2);
                prop_assert_eq!(ordered[1].expr_index, index as usize + 1);
                prop_assert!(parse_envelope_v3_with_charge(
                    &envelope(vec![next, valid.clone()]),
                    |_, _| Ok(())
                )
                .is_err());

                let malformed = [
                    envelope(Vec::new()),
                    envelope(vec![valid.clone(), valid]),
                    envelope(vec![claim(
                        locator(
                            new_gstring_par("path".into(), Vec::new(), false),
                            coordinate.clone(),
                        ),
                        category.clone(),
                        context.clone(),
                    )]),
                    envelope(vec![claim(
                        ground_list(vec![kind.clone()]),
                        category.clone(),
                        context.clone(),
                    )]),
                    envelope(vec![claim(
                        locator(kind.clone(), new_gint_par(-1, Vec::new(), false)),
                        category.clone(),
                        context.clone(),
                    )]),
                    envelope(vec![claim(
                        locator(kind.clone(), spec_channel_par("not-an-index")),
                        category.clone(),
                        context.clone(),
                    )]),
                    envelope(vec![claim(
                        locator(kind.clone(), coordinate.clone()),
                        new_gstring_par(String::new(), Vec::new(), false),
                        context.clone(),
                    )]),
                    envelope(vec![claim(
                        locator(kind, coordinate),
                        category,
                        new_gint_par(i64::from(u32::MAX) + 1, Vec::new(), false),
                    )]),
                ];
                for malformed_envelope in &malformed {
                    prop_assert!(
                        parse_envelope_v3_with_charge(malformed_envelope, |_, _| Ok(())).is_err()
                    );
                }
                Ok(())
            })
            .expect("generated v3 claims reject malformed cardinality, locator and fields");
    }

    #[test]
    fn versioned_request_enforces_exact_ordered_binding_paths() {
        use crate::language_install::wire_list;
        use crate::lookahead::{spec_envelope_v2, LookaheadOwnerBinding};

        let subject = spec_channel_par("subject");
        let binding = |path| LookaheadOwnerBinding {
            path,
            handle: spec_channel_par("selector"),
            expected_category: "Term".into(),
            context: 0,
        };
        let envelope = spec_envelope_v2(subject.clone(), vec![binding(vec![0]), binding(vec![1])]);
        let (actual, claims) = parse_envelope_v2(&envelope)
            .expect("canonical envelope")
            .expect("versioned");
        assert_eq!(actual, &subject);
        assert_eq!(claims.len(), 2);
        assert_eq!(claims[0].path, vec![0]);
        assert_eq!(claims[1].path, vec![1]);

        for paths in [[vec![0], vec![0]], [vec![1], vec![0]]] {
            let envelope =
                spec_envelope_v2(subject.clone(), paths.into_iter().map(binding).collect());
            assert!(parse_envelope_v2(&envelope).is_err());
        }
        let malformed = wire_list(vec![
            new_gint_par(2, Vec::new(), false),
            subject,
            new_gint_par(0, Vec::new(), false),
        ]);
        assert!(parse_envelope_v2(&malformed).is_err());
    }

    /// ★ A refused `[n]` bound is named **legibly and boundedly**, because the refusal becomes
    /// a datum.
    ///
    /// `parse_request`'s `Err` is wrapped by `request_error_datum` and published on
    /// `^spec-err` — i.e. it is `produce`d into the live tuplespace, so it is part of the
    /// post-deploy state. This message used to be `format!("{bound:?}")`, prost's derived
    /// `Debug`: unbounded, and derive-version-dependent, which is a replay hazard in exactly
    /// the way [`ErrorCode`](super::search::ErrorCode) writes its discriminants out longhand
    /// to avoid.
    ///
    /// ## On reachability — measured, and narrower than first claimed
    ///
    /// I originally asserted that "any program can write `@\"^spec-n\"!(P, ⟨anything⟩, x)`".
    /// That is **not** true of Rholang source: `@c!(a, b, c)` lowers to a send of a single
    /// **list** payload (`⟦[a, b, c]⟧`), not to a polyadic send, so it arrives at arity 1 and
    /// the arity-3 `^spec-n` `Definition` never matches it. An end-to-end cell written that
    /// way does not exercise this path at all.
    ///
    /// The path is real all the same, and this is the level at which it is testable: `^spec-n`
    /// is an ordinary channel in the shared tuplespace served by an installed system process,
    /// and Rholang — f1r3node's own surface, which *does* have polyadic sends — can reach it.
    /// So the contract belongs to `parse_request`, and it is asserted here rather than through
    /// a surface that cannot express the shape.
    #[test]
    fn a_refused_bound_is_rendered_not_dumped() {
        let subject = spec_channel_par("subject");
        let reply = spec_channel_par("results");
        // A bound that is a whole reflected term rather than an integer — the shape an
        // adversary would choose, being both non-integer and arbitrarily large.
        let bound = ground_list(vec![
            spec_channel_par("not-an-integer"),
            new_gint_par(1, Vec::new(), false),
        ]);

        let message = parse_request(&[subject, bound, reply], true)
            .expect_err("a list is not a ground integer");

        assert!(
            message.contains("ground integer"),
            "the refusal must say what was wrong: {message}"
        );
        assert!(
            message.contains('⟦') || message.contains('⟨'),
            "the refusal must RENDER the offending operand rather than omit it: {message}"
        );
        assert!(
            message.chars().count() < 256,
            "an attacker-chosen operand must not become an unbounded consensus-visible \
             string; got {} chars",
            message.chars().count()
        );
        for marker in ["expr_instance", "EListBody", "unforgeables", "connective_used"] {
            assert!(
                !message.contains(marker),
                "★ {marker:?} means the operand was dumped through prost `Debug`: {message}"
            );
        }
    }

    /// A plain value is not a reflected foreign term, so it is explored as itself.
    #[test]
    fn a_plain_value_selects_no_guest() {
        let engine = LookaheadEngine::new();
        assert!(reflected_fingerprint(&new_gint_par(1, Vec::new(), false)).is_none());
        assert!(engine
            .guest_for(&new_gint_par(1, Vec::new(), false))
            .expect("a plain value is not a refusal")
            .is_none());
    }

    /// ★ A reflected term of an UNREGISTERED language is refused, never explored inert.
    #[test]
    fn an_unregistered_foreign_subject_is_refused() {
        let term = mettail_rholang_codegen::reflect_ground_term_par(
            &mettail_rholang_codegen::GroundTerm::nullary("PZero"),
            "mettail-langdef-v1:unregistered",
        );
        assert_eq!(
            reflected_fingerprint(&term).as_deref(),
            Some("mettail-langdef-v1:unregistered"),
            "the subject carries its own language fingerprint"
        );
        let refusal = LookaheadEngine::new()
            .guest_for(&term)
            .expect_err("no evaluator is registered, so this must be a refusal");
        assert!(refusal.published().contains("unregistered"), "{refusal}");

        // …and registering the guest resolves it.
        let engine = LookaheadEngine::new().with_guest(SpeculationGuest::driven(
            "mettail-langdef-v1:unregistered",
            Par::default(),
        ));
        assert!(engine
            .guest_for(&term)
            .expect("the registered guest resolves")
            .is_some());
    }

    /// ★★ **The refusal DATUM carries nothing about this node.** (D5.)
    ///
    /// The published message used to embed `{registered:?}` — the engine's guest list, built by
    /// iterating `self.guests` in `with_guest` registration order. Both the contents (which
    /// languages this binary was built with) and the order (the sequence of builder calls) are
    /// node configuration, and the message is `produce`d into the live deploy's RSpace by
    /// `Publisher::publish`.
    ///
    /// The cell is written as a **differential between two engines** rather than as a grep for
    /// a phrase: two engines with different, non-empty, differently-ordered guest lists must
    /// publish the *same bytes* for the same refused subject. That is the property — a grep
    /// only rules out the spellings someone thought of.
    #[test]
    fn the_refusal_datum_carries_no_node_configuration() {
        let term = mettail_rholang_codegen::reflect_ground_term_par(
            &mettail_rholang_codegen::GroundTerm::nullary("PZero"),
            "mettail-langdef-v1:absent",
        );
        let refuse = |guests: &[&str]| -> GuestRefusal {
            let mut engine = LookaheadEngine::new();
            for guest in guests {
                engine = engine.with_guest(SpeculationGuest::driven(*guest, Par::default()));
            }
            engine
                .guest_for(&term)
                .expect_err("none of these engines can serve the subject")
        };

        let lean = refuse(&["mettail-langdef-v1:lambda"]);
        // A different feature set, in a different registration order.
        let rich = refuse(&[
            "mettail-langdef-v1:ambient",
            "mettail-langdef-v1:calculator",
            "mettail-langdef-v1:lambda",
        ]);
        let bare = refuse(&[]);

        assert_eq!(
            lean.published(),
            rich.published(),
            "★ two nodes built with different guest sets published different refusals for one \
             program. No deploy-derived seed can repair that: the guest list is not in the \
             deploy at all."
        );
        assert_eq!(
            bare.published(),
            rich.published(),
            "★ …and a node with NO guests must publish the same bytes as a node with three"
        );

        // The fact still reaches the reader — this is not a fix by deletion.
        assert!(
            rich.published().contains("no evaluator is registered"),
            "the refusal must still SAY it is a refusal: {}",
            rich.published()
        );
        assert!(
            rich.published().contains("absent"),
            "…and must name the refused fingerprint, which is read off the SUBJECT and is \
             therefore program-derived: {}",
            rich.published()
        );
        for guest in ["ambient", "calculator", "lambda"] {
            assert!(
                !rich.published().contains(guest),
                "★ {guest:?} is this node's build configuration and must not be in a datum: {}",
                rich.published()
            );
        }

        // …and the operator still gets the inventory, on the HOST-side rendering, which is
        // what `tracing::warn!` prints and what nothing publishes.
        let host_side = format!("{rich}");
        for guest in ["ambient", "calculator", "lambda"] {
            assert!(
                host_side.contains(guest),
                "the host-side rendering must keep the hint that was dropped from the datum: \
                 {host_side}"
            );
        }
        assert_ne!(
            host_side,
            format!("{lean}"),
            "★ …and it is the rendering that DOES vary with node configuration, which is the \
             whole reason the two are separate"
        );
    }

    /// An engine with no bound host budget has not been made live; the handler's refusal
    /// path depends on this being observable.
    #[test]
    fn an_unbound_engine_says_so() {
        let engine = LookaheadEngine::new();
        assert!(!engine.host_bound());
        let budget =
            rholang::rust::interpreter::accounting::cost_accounting::CostAccounting::empty_cost();
        assert!(engine.bind_host(budget.clone()), "the first binding takes");
        assert!(engine.host_bound());
        assert!(!engine.bind_host(budget), "a second binding is refused, not silently swapped");
    }

    #[test]
    fn standalone_host_binds_once_and_cannot_replace_a_legacy_binding() {
        let funding =
            rholang::rust::interpreter::accounting::cost_accounting::CostAccounting::empty_cost();
        let engine = LookaheadEngine::new();
        assert!(engine.bind_standalone_host(funding.clone()), "the first binding takes");
        assert!(engine
            .host
            .get()
            .is_some_and(BoundLookaheadHost::is_standalone));
        assert!(!engine.bind_host(funding.clone()), "local cannot be replaced by legacy");
        assert!(!engine.bind_standalone_host(funding), "a second binding is refused");

        let legacy = LookaheadEngine::new();
        let legacy_funding =
            rholang::rust::interpreter::accounting::cost_accounting::CostAccounting::empty_cost();
        assert!(legacy.bind_host(legacy_funding.clone()));
        assert!(!legacy
            .host
            .get()
            .is_some_and(BoundLookaheadHost::is_standalone));
        assert!(!legacy.bind_standalone_host(legacy_funding), "legacy cannot be promoted");
    }
}
