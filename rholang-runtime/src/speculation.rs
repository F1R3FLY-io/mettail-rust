//! # `SpeculativeSandbox` — the space-fork mechanism for `x!(P)[n]`
//!
//! Stage 1 of the `[*]` speculation space fork, with **branching pinned to 1**:
//! one sandbox, one trace, one rendezvous fired per step. The branching search,
//! the `PathMap` assembly, the `[*]` surface syntax and the demo are later
//! stages and are deliberately absent — but every primitive they need is here
//! and is named, because a mechanism that cannot be driven off-index is a
//! mechanism that only ever reproduces ordinary execution.
//!
//! ## What `[*]` is
//!
//! `x!(P)[n]` evaluates `P` speculatively along **all** execution paths for `n`
//! steps, gathers each branch's terminal state into a `success` `PathMap` keyed
//! by the **trace** — the sequence of scheduling choices — collects aborted
//! paths into a `failure` `PathMap`, and places both on `x`. See the approved
//! FIPS `2026-01-08-Lookahead`. The four use cases it exists for are MeTTaIL
//! theories, dynamically-instantiated lambdas, **confinement**, and beam search;
//! confinement is the one that forces a real space fork rather than any form of
//! value threading, because Bob has to observe *every* message Alice's code
//! emits, including the ones she emits on channels he never handed her.
//!
//! ## The model: stratified COMM choice
//!
//! An ordinary reduction interleaves administrative steps (`new`, `match`,
//! arithmetic, `|` fan-out, substitution, the *installation* of a send or a
//! receive) with COMMs, and the interleaving is chosen by the tokio scheduler.
//! Speculation cannot enumerate a scheduler. So the sandbox **stratifies**:
//!
//! ```text
//!    inject P ──▶ [ administrative saturation ] ──▶ quiescence, state S
//!                                                      │
//!                                                      ▼
//!                                              E(S) = enabled rendezvous
//!                                                      │  choose one
//!                                                      ▼
//!                                          [ fire ] ──▶ [ saturate ] ──▶ S'
//! ```
//!
//! Nothing fires until every administrative step has run out, so a *step* of the
//! model is exactly one COMM, and a *trace* is exactly the sequence of choices
//! made at the `E(S)` fork points. The premise this rests on — that delaying
//! every COMM to quiescence removes no rendezvous — is not assumed here: it is
//! measured by `tests/x1_stratified_monotonicity.rs`, whose corpus covers two
//! data/two receives, a `where` guard, a join, a peek, a persistent receive and
//! a peek racing a linear receive, and which computes `E(S)` using RSpace's own
//! matcher as the oracle rather than reimplementing one.
//!
//! ## ★ Four measured corrections this module is built around
//!
//! Each of these was measured, and each contradicts something a reasonable
//! reader would otherwise assume.
//!
//! ### 1. `E(S)`'s least element is NOT the branch an ordinary run takes
//!
//! `RSpace::extract_produce_candidate` splices the **arriving** datum of a
//! `produce` into that channel's candidate pool at index `-1`, ahead of every
//! resting datum in the canonical order. Under stratification there is no
//! arriving datum: everything rests, and the pool is the canonical order alone.
//! The *set* of admissible selections is preserved (admissibility is monotone in
//! the pool — adding a datum can only create selections that contain it) but the
//! *least* one is not: swept over 56 ordered pairs the two regimes pick
//! differently in exactly 28, i.e. 50%.
//!
//! Consequence, and it is the governing one for this whole module: **a trace
//! names its selection explicitly.** [`SpeculativeSandbox::fire`] takes the
//! rendezvous it is to fire; it never re-searches. Nothing here assumes index 0
//! reproduces ordinary execution, and the acceptance test
//! (`tests/s1_speculative_sandbox.rs`) compares against the selection it named,
//! not against "what the reducer did".
//!
//! ### 2. A peek is TWO strata
//!
//! `RSpace::store_persistent_data` takes a `_peeks` argument and **ignores it** —
//! it removes the datum like any other consume. It is the *reducer* that puts
//! the datum back: `Reduce::produce_peeks` re-issues it as a **fresh `produce`**
//! spawned as a parallel sibling of the dispatch. So between the COMM and the
//! restore the datum is absent and not enumerable, and it returns carrying a
//! **different `Produce` source** than the one it left with.
//!
//! This module reproduces both strata rather than papering over them:
//! [`SpeculativeSandbox::fire`] performs the removal through f1r3node's checked
//! CostV2 resting-candidate commit and then [`SpeculativeSandbox::stage_peek_restores`]
//! re-produces each non-persistent datum through the ordinary `produce` path, so
//! the restored datum's `Produce` source is minted afresh exactly as it is in an
//! ordinary run. The two are separate named steps precisely so that Stage 2 can
//! treat the restore as its own branch point; within Stage 1's single trace the
//! window between them is not observable, because `E(S)` is only ever computed
//! at quiescence.
//!
//! ### 3. Read the sandbox back with `HotStore::snapshot()`, NEVER `to_map()`
//!
//! `InMemHotStore::to_map` iterates the **data** map and joins continuations
//! onto it, so a waiting continuation on a channel that holds no data is
//! invisible and `joins` never appear at all. A speculative sandbox is *mostly*
//! that shape — a staged receiver waiting for a datum that a later step will
//! produce is the normal quiescent state. Measured: `snapshot()` saw 4
//! continuations and 2 joins where `to_map()` returned 2 rows.
//! [`SpeculativeSandbox::snapshot`] is `snapshot()`; `to_map` is never called.
//!
//! ### 4. Every sandbox state is based on the runtime's POST-BOOTSTRAP snapshot
//!
//! `create_rho_runtime` installs the node's system processes (`stdout`, `stderr`,
//! the registry hooks, …) as *installed* continuations. `revert_to_soft_checkpoint`
//! replaces the hot store wholesale and does **not** call `restore_installs`
//! (which is private), so installing a hand-built `HotStoreState` erases them —
//! measured, 26 installed continuations down to 1 — and every branch loses
//! `stdout!`. [`SpeculativeSandbox`] therefore captures the post-bootstrap
//! snapshot once in [`SpeculativeSandbox::new`] and
//! [`SpeculativeSandbox::load`] layers the caller's content onto it.
//!
//! ## ★ On-chain from the start, and what that decided
//!
//! The current RestingCOMM implementation is **standalone local only**. It is
//! not a consensus or replay transition: Casper's legacy event converter and
//! `ReplayRSpace` refuse RestingCOMM until their versioned evidence path is
//! installed. The earlier on-chain design obligations remain explicit below;
//! they are not claims that the current CostV2 implementation meets them.
//!
//! | consequence | how it shows up here |
//! |---|---|
//! | the exploration is a deterministic function of the deploy | [`SpeculativeSandbox::saturate`] takes the `Blake2b512Random` from its caller — there is no seed constant in this file. The sandbox's randomness must derive from the **deploy's**, never from a fixture seed such as `step.rs`'s `FIXED_SEED`. |
//! | replay needs its own checked transition | `ReplayRSpace` currently refuses RestingCOMM; a versioned V3 native journal and explicit replay operation are required before consensus use. |
//! | **metering is the bound** | see the section below. There is no node budget, no frontier cap, no new consensus parameter. |
//! | a replay-equivalence differential is required | a future consensus route must compare play and replay with exact Resting identities and resource receipts; no local capability can be promoted into that route. |
//!
//! ## ★★ Metering is the bound — there is no separate budget
//!
//! An unmetered speculative evaluation IS the denial-of-service surface. A
//! metered one has none, and needs no new parameter to acquire one: an
//! exploration that would run away simply exhausts the deploy's phlogiston and
//! is rejected, exactly like any other over-budget program.
//!
//! This is not something the sandbox has to arrange — it is already true, and
//! the reason is worth writing down because it is not where a reader would look
//! for it. In the merged node a COMM is the only metered compute (DR-131).
//! Staging a send or a receive is free: `Reduce::eval_send` and
//! `Reduce::eval_receive` record only `reserve_primitive(send_eval_cost())` and
//! `reserve_primitive(receive_eval_cost())`, and a primitive event carries zero
//! consensus units. A COMM is charged when it fires. In this sandbox every COMM
//! fires as a resting rendezvous. The node's accounting observer reserves one
//! unit for it (`reserve_comm_identity`, weight one) before the atomic
//! retirement.
//!
//! Every speculative step is either free or passes through that charge:
//!
//! | speculative step | route | charged |
//! |---|---|---|
//! | administrative saturation | `RhoRuntime::inj` → `eval_send` / `eval_receive` | — staging a send or a receive is free |
//! | a local resting-candidate commit | `RSpace::commit_enabled_rendezvous` | ✔ one unit for one domain-separated Resting identity, charged before atomic retirement; never a synthetic Produce/Consume introduction |
//! | the continuation body | `DebruijnInterpreter::eval` → `eval_send` / `eval_receive` | — staging is free; a COMM that the body enables is charged when it fires |
//! | a peek restore | `StagedSpace::produce` | — staging is free |
//!
//! So there is no unmetered COMM in this module, and the ONE thing that could
//! have created one is not done: the sandbox's budget is **never** set to
//! `Cost::unsafe_max()`. `create_rho_runtime` gives it
//! `CostAccounting::empty_cost()` — zero. A sandbox that is never funded can
//! stage a program, but it cannot fire a COMM. Only
//! [`SpeculativeSandbox::fund_from_standalone`] binds the RestingCOMM
//! authority, so [`SpeculativeSandbox::fire`] first refuses with a `Bootstrap`
//! error. That is the fail-shut direction. [`SpeculativeSandbox::fund_from`]
//! is the only way to give it phlogiston, and it takes it from the **host
//! deploy's remaining budget**, under the host's own signature, so the
//! speculation draws on the same tokens and the same lane the deploy does.
//!
//! The charge-back is the mirror: after the exploration,
//! [`SpeculativeSandbox::consumed`] is what it spent, and the caller charges the
//! host that much through f1r3node's own `MeteredMachine::reserve_comm` — which
//! returns `Err(OutOfPhlogistonsError)` if the deploy cannot afford it. Nothing
//! in this module owns a budget: budgets are F1r3node's, from `wallet.txt`.
//!
//! ### ⚠ A budget unit is one unit of `Cost.value`, and a fired COMM costs one unit
//!
//! Measured on the merged node (2026-10-20). `RuntimeBudget::reconcile_lane`
//! adds the weight of each committed COMM, produce or consume event. It adds
//! zero for a reduction, primitive or substitution event. The resting-COMM
//! charge has a weight of one. `MeteredMachine::reserve_comm(amount)` records
//! one COMM event with the weight `amount.value`, so it lowers the remaining
//! budget by `amount.value`: a weight of 11 lowered it by 11. The node that
//! MeTTaIL pinned before this merge charged one unit for each call, whatever
//! the weight.
//!
//! Two consequences for a caller:
//!
//! * [`SpeculativeSandbox::consumed`] is a **COMM count**. Measured: 64 fired
//!   COMMs cost exactly 64 units, so their 64 staged sends and 64 staged
//!   receives cost nothing (`s1_speculative_sandbox.rs::t9`).
//! * Charging it back is `consumed()` *calls* to `reserve_comm`, each with a
//!   weight of one unit. Each speculative COMM is then one COMM event of weight
//!   one on the host's lane, as it is in the sandbox.
//!   [`search::charge_host_comms`] does this, and
//!   `s1_speculative_sandbox.rs::t10` asserts the arithmetic.
//!
//! ## Depth-`n` truncation is RESUMABLE — not a normal form, not a failure
//!
//! A branch can end three ways, and [`BranchOutcome`] keeps them apart:
//!
//! | outcome | meaning | the FIPS map it belongs in |
//! |---|---|---|
//! | [`BranchOutcome::Quiescent`] | `E(S)` is empty: nothing further can fire | `success` |
//! | [`BranchOutcome::Truncated`] | the step bound `n` ran out while `E(S)` was still non-empty | `success`, as a running branch |
//! | [`BranchOutcome::Aborted`] | the reduction raised (`abort`, out of phlogistons, any error) | `failure` |
//!
//! A truncated branch is **not** an abort and **not** a completed normal form.
//! It carries a [`ResumableBranch`] — the retained configuration plus the trace
//! that produced it — and [`SpeculativeSandbox::resume`] continues from it.
//! Resumption is bounded by the remaining token budget and by nothing else,
//! which is what makes beam search literally expressible: "run `k` steps, gather
//! the leaves, keep the best `n`, run forward from those" *is* resuming `n`
//! truncated handles.
//!
//! The FIPS reply's `success` name holds the quiescent branches and the running
//! ones, and the last node of each trace is the continuation of that branch. A
//! reified process loses randomness provenance — a datum's `Blake2b512Random`
//! and a continuation's `Produce`/`Consume` source are not expressible as a
//! `Par` — so a branch continued from its reified last node continues it up to
//! the unforgeable names minted after the cut. The handle keeps the
//! `HotStoreState`, which keeps both, and is the exact internal resume.
//!
//! The three-way classification stays internal: the v1 bare API,
//! `^spec-truncated` and `^spec-delivery` publish it.
//!
//! ## The f1r3node surface this uses
//!
//! | call | what it is |
//! |---|---|
//! | `RSpace::enabled_rendezvous()` | `E(S)`. Read-only. The whole query lives on `SpaceMatcher`, so play and replay run one enumeration. |
//! | `RSpace::commit_enabled_rendezvous(pc)` | Revalidate the exact candidate under CostV2, reserve the checked Resting COMM charge before atomic retirement, emit a distinct RestingCOMM without synthetic IO, return the continuation and matched payloads. |
//! | `DebruijnInterpreter::eval` | the public, self-contained reduction entry — seeds its own completion driver and drains it. |
//! | `RholangAndScalaDispatcher::dispatch` | the system-process (`ScalaBodyRef`) arm. |
//! | `ISpace::revert_to_soft_checkpoint` | exact state install on a fresh sandbox — pinned by `tests/x3_exact_state_install.rs`. |
//!
//! ## Why the dispatch is spelled out rather than delegated
//!
//! f1r3node's post-COMM protocol lives in `Reduce::continue_consume_process`,
//! which is private, and — more to the point — is not the protocol a stratified
//! firing needs. It is written for the *arrival* regimes: on the consume path a
//! persistent continuation was never stored, so the reducer re-issues the
//! consume to put it back; on the produce path it was never removed, so the
//! reducer does not. In the sandbox the continuation is **resting** when the step
//! begins, which is the produce-path shape, and checked resting commit
//! implements it exactly (`if !persist { remove_continuation }`). Calling
//! `continue_consume_process` would re-install a persistent continuation that is
//! already there and duplicate it.
//!
//! What is left is genuinely small, and each piece is f1r3node's own code:
//! `dispatch::build_env` verbatim, `Blake2b512Random::merge` verbatim, and
//! `reducer.eval` — the entry whose own documentation calls it the public
//! reduction entry point for external callers. The one deliberate difference
//! from `RholangAndScalaDispatcher::dispatch`'s `ParBody` arm is `eval` in place
//! of `eval_with_path`: `eval_with_path` spawns onto the *ambient* completion
//! driver, and a stratified step has no ambient driver to spawn onto, so its
//! detached children would never be awaited. `eval` seeds a fresh driver and
//! drains it, which is precisely a stratified step's contract.
//!
//! ## What Stage 1 does NOT contain
//!
//! Branching/BFS, the `PathMap` assembly, the `[*]` surface syntax, the demo.
//! Those are later stages by design, not by omission.
//!
//! ## ★ Stage 2 — where the rest of it lives
//!
//! Stage 2 removed the branching pin. The mechanism above is unchanged; two
//! sibling modules build on it, and they are separate because they answer
//! separate questions and must not be able to constrain one another:
//!
//! | module | what it is |
//! |---|---|
//! | [`search`] | the **branching engine**: BFS over `E(S)` with an explicit preallocated frontier, the `[n]`/`[*]` bracket as a first-class mode, the three-outcome classification, and resumption for beam search. It builds no `Par`, so the search cannot depend on the shape of a leaf. |
//! | [`delivery`] | **result assembly**: a configuration reified as a process, and the three collections a receiving program reads (set-mode `EPathMap` / `PathMap<()>` of complete process paths, the FIPS's own entry shape). It runs no reduction, so the delivery cannot depend on how a leaf was found. |
//!
//! The entry points are [`search::Explorer::explore`] (`x!(P)[n]`),
//! [`search::Explorer::resume`] (beam search's second half),
//! [`delivery::deliver`] (the three collections) and
//! [`search::Explorer::charge_host`] (the metering mirror of
//! [`SpeculativeSandbox::fund_from`]).

/// **Stage 2 — the branching engine.** BFS over `E(S)`: the `[n]`/`[*]`
/// bracket, the three outcomes, trace-vs-configuration modes, resumption.
pub mod search;

/// Installed semantic-image adapter for checked guest edges in the shared BFS.
pub(crate) mod installed_provider;

/// Stack-safe structural scan of installed guest occurrences in a request.
pub(crate) mod occurrences;

/// **Stage 2 — result assembly.** A configuration reified as a process, and the
/// three collections `x!(P)[n]` places on `x`.
pub mod delivery;

/// **Stage 2 — the engine's side of the `[*]` / `[n]` ABI.** Takes a request's
/// operands, runs a real branching exploration, and hands back exactly the
/// values [`crate::lookahead`]'s report channels carry. The wire names no
/// search; the search names no channel.
pub mod service;

/// **Stage 3 — the REQUEST SERVER.** The system-process `Definition`s on
/// `^spec-all` / `^spec-n` that consume a request out of a *running* program,
/// call [`service::LookaheadService::serve`], and publish the results back into
/// that same program — concurrently, so the collecting `for` fires in the same
/// round. This is what makes `x!(P)[*]` an executable construct rather than a
/// wire shape.
pub mod server;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};
use std::sync::Arc;

use async_trait::async_trait;
use crypto::rust::hash::blake2b512_random::Blake2b512Random;
use models::rhoapi::tagged_continuation::TaggedCont;
use models::rhoapi::{BindPattern, ListParWithRandom, Par, TaggedContinuation};
use models::rust::rholang::par_children::visit_canonical_par_tree;
use rho_pure_eval::Env;
use rholang::rust::interpreter::accounting::costs::Cost;
use rholang::rust::interpreter::accounting::has_cost::HasCost;
use rholang::rust::interpreter::accounting::{RuntimeBudget, Sig, Token};
use rholang::rust::interpreter::dispatch::build_env;
use rholang::rust::interpreter::errors::InterpreterError;
use rholang::rust::interpreter::external_services::ExternalServices;
use rholang::rust::interpreter::rho_runtime::{create_rho_runtime, RhoRuntime, RhoRuntimeImpl};
use rholang::rust::interpreter::system_processes::Definition;
use rspace_plus_plus::rspace::checkpoint::{Checkpoint, SoftCheckpoint};
use rspace_plus_plus::rspace::errors::RSpaceError;
use rspace_plus_plus::rspace::hashing::blake2b256_hash::Blake2b256Hash;
use rspace_plus_plus::rspace::hashing::stable_hash_provider::EventCodecEpoch;
use rspace_plus_plus::rspace::hot_store::{shard_of, HotStoreState};
use rspace_plus_plus::rspace::internal::{Datum, ProduceCandidate, Row, WaitingContinuation};
use rspace_plus_plus::rspace::rspace::RSpace;
use rspace_plus_plus::rspace::rspace_interface::{
    commit_produce, ISpace, MaybeConsumeResult, MaybeProduceResult, ProduceCommitGuard,
    RSpaceAccountingObserver,
};
use rspace_plus_plus::rspace::shared::in_mem_store_manager::InMemoryStoreManager;
use rspace_plus_plus::rspace::shared::key_value_store_manager::KeyValueStoreManager;
use rspace_plus_plus::rspace::trace::event::Produce;
use rspace_plus_plus::rspace::trace::Log;

use crate::guard_par_substrate::{GuardRefusalLedger, SubstrateGuardMatcher};
use crate::language_install::RholangLanguageRuntime;

/// The concrete tuplespace the sandbox runs over.
pub type Space = RSpace<Par, BindPattern, ListParWithRandom, TaggedContinuation>;

/// The exact hot-store state — the sandbox's unit of configuration. Every
/// speculative branch is one of these plus the trace that produced it.
pub type SpeculativeState = HotStoreState<Par, BindPattern, ListParWithRandom, TaggedContinuation>;

/// One enabled rendezvous, exactly as f1r3node enumerates and fires it: the
/// channel group, the firing continuation **with its store index**, and the
/// selected data **with theirs**.
///
/// Both index families are the ones `HotStore::remove_continuation` and
/// `HotStore::remove_datum` address, computed once at enumeration time, so an
/// enumerated rendezvous can be fired verbatim without a second search.
pub type Rendezvous = ProduceCandidate<Par, BindPattern, ListParWithRandom, TaggedContinuation>;

// ══════════════════════════════════════════════════════════════════════════
// Errors
// ══════════════════════════════════════════════════════════════════════════

/// Everything that can go wrong inside a speculative step.
#[derive(Debug)]
pub enum SpeculationError {
    /// The tuplespace refused an operation (store construction, state install,
    /// a staged produce/consume).
    Space(RSpaceError),
    /// The reducer refused a term. In the `[*]` semantics this is what will
    /// route a branch into the `failure` `PathMap` — Stage 1 surfaces it to the
    /// caller unchanged rather than classifying it, because the error-code and
    /// message shape the FIPS specifies is the `PathMap` stage's business.
    Interpreter(InterpreterError),
    /// [`SpeculativeSandbox::fire`] was handed a rendezvous the store does not
    /// admit — a stale index, or a rendezvous enumerated against a different
    /// state. The checked resting-candidate commit returned `Ok(None)`.
    NotFired,
    /// The sandbox could not be built: the in-memory key-value store or the
    /// history repository refused. Carried as text because the two failures come
    /// from different foreign error types (`heed::Error`,
    /// `HistoryRepositoryError`) and neither is part of this module's contract —
    /// a blanket `From` for either would let an unrelated error silently become
    /// a speculation error at any future call site.
    Bootstrap(String),
}

/// ## ★ `{error}`, never `{error:?}` — this text becomes a published datum
///
/// [`AbortedLeaf::of`](search::AbortedLeaf::of) is `error.to_string()`, and that string is the
/// `message` of a FIPS `failure` leaf: it reaches `^spec-failure` and the `failure` collection
/// on `^spec-delivery`, both of which `Publisher::publish` `produce`s into the **live** deploy's
/// RSpace. So it is part of the post-deploy state and therefore of the checkpoint root.
///
/// Both arms used to render `{error:?}`, i.e. the **derived** `Debug` of `InterpreterError` /
/// `RSpaceError`. A derived `Debug` is generated code: a `thiserror` or `prost` bump that
/// re-spells it silently changes those bytes, and a node built against the new derive can no
/// longer replay a block produced by the old one. That is the hazard
/// [`ErrorCode`](search::ErrorCode) writes its discriminants out longhand to prevent, and it is
/// the same class `guest_evaluator_failures` and `parse_request` were cleared of; this site was
/// missed because nothing renders a `SpeculationError` in a transcript.
///
/// Both types have a **hand-written** `Display` — `rspace++/src/rspace/errors.rs:15-26` and
/// `rholang/src/rust/interpreter/errors.rs:131` — so `{error}` is source text in a repository,
/// which is the property wanted, and it is also an order of magnitude shorter.
///
/// ⚠ `Display` alone does not make it *bounded*: f1r3node's own error payloads embed `{:?}` of
/// `Par`s (`reduce.rs:1574, 1746, 2370, 3849`) inside the `String` the hand-written `Display`
/// prints. The budget is therefore applied where the text becomes a datum, by
/// [`budgeted_message`] — see its header.
impl std::fmt::Display for SpeculationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SpeculationError::Space(error) => write!(formatter, "tuplespace: {error}"),
            SpeculationError::Interpreter(error) => write!(formatter, "reducer: {error}"),
            SpeculationError::NotFired => write!(
                formatter,
                "the named rendezvous did not fire: its store indices do not address this state"
            ),
            SpeculationError::Bootstrap(detail) => {
                write!(formatter, "sandbox bootstrap: {detail}")
            },
        }
    }
}

/// **The character budget every consensus-visible free-text message passes through.**
///
/// `[*]` publishes exactly four kinds of `GString` message — a branch failure
/// ([`AbortedLeaf::of`](search::AbortedLeaf::of)), a request-level refusal
/// (`server::request_error_datum`, `service::request_error`), and a guest-evaluator diagnostic
/// (`server::guest_evaluator_failures`) — and every one of them is `produce`d into the live
/// deploy's RSpace. A message with no upper bound is an unbounded consensus-visible field.
///
/// It is not hypothetical: the reducer's own errors interpolate `{:?}` of a `Par`
/// (`reduce.rs:1574 "Undefined term: {:?}"`, `:2370 "Unimplemented expression: {:?}"`), so a
/// program that reaches one of those arms with a large term decides how many bytes land in the
/// tuplespace. [`crate::observation::render_par_text`] already closed exactly this on the two
/// messages that embed a `Par` *deliberately*; this closes it on the ones that inherit a `Par`
/// from a foreign error type by accident.
///
/// | input | image |
/// |---|---|
/// | within budget | the message, verbatim |
/// | over budget | the first [`RENDER_BUDGET_CHARS`](crate::observation::RENDER_BUDGET_CHARS) characters, then `… (elided, N chars, blake2b256:…)` |
///
/// **Total, deterministic, bounded**, the same three properties
/// [`render_par_text`](crate::observation::render_par_text) is built on, and it shares that
/// function's budget constant so there is one number in the tree rather than two that drift.
/// The elision carries a digest of the *whole* message, so two branches that failed differently
/// past the cut are still distinguishable — the same argument the opaque arm of
/// `render_par_text` makes.
///
/// ★ Truncation is on a **character** boundary. These messages contain `⟦`, `…` and `λ` (a
/// reducer error that interpolated a rendered term brings them along), so a byte index would
/// split a code point and panic — turning a diagnostic into an abort.
pub fn budgeted_message(message: &str) -> String {
    let count = message.chars().count();
    if count <= crate::observation::RENDER_BUDGET_CHARS {
        return message.to_string();
    }
    let head: String = message
        .chars()
        .take(crate::observation::RENDER_BUDGET_CHARS)
        .collect();
    let digest = Blake2b256Hash::new(message.as_bytes());
    format!("{head}… (elided, {count} chars, blake2b256:{})", hex(&digest.bytes()))
}

impl std::error::Error for SpeculationError {}

impl From<RSpaceError> for SpeculationError {
    fn from(error: RSpaceError) -> Self {
        SpeculationError::Space(error)
    }
}

impl From<InterpreterError> for SpeculationError {
    fn from(error: InterpreterError) -> Self {
        SpeculationError::Interpreter(error)
    }
}

// ══════════════════════════════════════════════════════════════════════════
// The name of a rendezvous — what a trace records
// ══════════════════════════════════════════════════════════════════════════

/// The **name** of a rendezvous: what a trace element is.
///
/// A trace is the sequence of scheduling choices a branch made, and the FIPS
/// keys the `success` / `failure` `PathMap`s by it, so a name has to be (a)
/// content-derived, so two validators agree on it, and (b) precise enough to
/// distinguish selections that lead to different states.
///
/// Both halves are recorded:
///
/// * `consume` / `data` are **content hashes** — `WaitingContinuation::source`
///   (the hash of channels, patterns, continuation and persistence) and each
///   selected datum's `Datum::source` (the hash of channel, payload and
///   persistence). These are the semantic name, stable across any re-derivation
///   that reaches the same configuration.
/// * `continuation_index` / `datum_indices` are the **store positions** at the
///   moment of enumeration. They disambiguate the case content hashing cannot:
///   two byte-identical sends on one channel produce two data with the same
///   `Produce` hash. Firing either yields the same successor state, so the
///   distinction is not semantically load-bearing — but recording it makes a
///   name reproduce a *specific* enumeration exactly, which is what a
///   replay-equivalence differential compares.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct RendezvousName {
    /// `WaitingContinuation::source` — the `Consume` content hash.
    pub consume: Blake2b256Hash,
    /// Each selected datum's `Produce` content hash, in bind order.
    pub data: Vec<Blake2b256Hash>,
    /// The continuation's index in its channel group's candidate order.
    pub continuation_index: i32,
    /// Each selected datum's store index, in bind order.
    pub datum_indices: Vec<i32>,
}

impl RendezvousName {
    /// Name the rendezvous `rendezvous`.
    pub fn of(rendezvous: &Rendezvous) -> Self {
        let mut data = Vec::with_capacity(rendezvous.data_candidates.len());
        let mut datum_indices = Vec::with_capacity(rendezvous.data_candidates.len());
        for candidate in rendezvous.data_candidates.iter() {
            data.push(candidate.datum.source.hash.clone());
            datum_indices.push(candidate.datum_index);
        }
        RendezvousName {
            consume: rendezvous.continuation.source.hash.clone(),
            data,
            continuation_index: rendezvous.continuation_index,
            datum_indices,
        }
    }

    /// The **semantic** name alone — content hashes, no store positions. Two
    /// rendezvous that agree here fire to the same successor state.
    pub fn semantic(&self) -> (Blake2b256Hash, Vec<Blake2b256Hash>) {
        (self.consume.clone(), self.data.clone())
    }
}

// ══════════════════════════════════════════════════════════════════════════
// What one fired step did
// ══════════════════════════════════════════════════════════════════════════

/// The record of one stratified step, returned by [`SpeculativeSandbox::fire`].
///
/// It exists so a driver can build a trace without re-deriving what it just did,
/// and so the two strata of a peek (correction 2) are separately visible.
#[derive(Clone, Debug)]
pub struct FiredStep {
    /// The name of the rendezvous that fired — one element of the trace.
    pub name: RendezvousName,
    /// Whether the fired continuation was persistent (`<=`). A persistent
    /// continuation is NOT removed by the firing, so it may be enabled again in
    /// the next `E(S)`.
    pub persistent: bool,
    /// Whether the fired continuation was a peek (`<<-`).
    pub peek: bool,
    /// How many data the peek restore re-produced — the second stratum. Zero for
    /// a non-peek rendezvous, and zero for a peek all of whose selected data
    /// were persistent (a persistent datum was never removed, so there is
    /// nothing to restore; this mirrors `Reduce::produce_peeks`'s own
    /// `filter(|(_, _, _, persist)| !persist)`).
    pub peek_restores: usize,
    /// Whether the fired continuation was a system process (`ScalaBodyRef`)
    /// rather than a Rholang body (`ParBody`).
    pub system_process: bool,
}

/// The channels of the installed-language services of a sandbox: FLT
/// construction and FLT pattern preparation (design report 27 section 5.1).
struct SandboxServices {
    construct: Par,
    pattern: Par,
}

/// One service request that [`SpeculativeSandbox::administrative_closure`] fired: its reply
/// name, the language handle and the root category of the request.
#[derive(Clone, Debug, PartialEq)]
pub struct ServiceReply {
    /// The name on which the service replies.
    pub reply: Par,
    /// The language handle of the request.
    pub handle: Par,
    /// The root category of the request.
    pub category: String,
}

/// What one administrative closure did. Its COMMs are no trace steps (owner
/// rule OQ10 (a)), but the sandbox budget meters each of them as a COMM.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct AdministrativeClosureReport {
    /// The COMMs that the closure fired.
    pub comms: usize,
    /// The service requests that the closure fired, in firing order.
    pub replies: Vec<ServiceReply>,
}

// ══════════════════════════════════════════════════════════════════════════
// A persistent, stack-safe reduction trace
// ══════════════════════════════════════════════════════════════════════════

/// A complete process trace, shared by prefix rather than copied per branch.
///
/// The root contains the submitted process and, when distinct, the
/// administratively-saturated initial configuration.  Every [`TraceLink`]
/// then records the typed host COMM or guest rewrite identity and the reified
/// successor configuration. [`ReductionTrace::processes`] is the configuration
/// projection; [`ReductionTrace::public_nodes`] also places proof markers before
/// guest successors. A digest is only a handle and never replaces a public node.
///
/// Cloning is one `Arc` increment.  Materialisation and destruction are
/// iterative, so neither operation consumes native stack in trace depth.
pub struct ReductionTrace {
    root: Arc<[Par]>,
    tail: Option<Arc<TraceLink>>,
    steps: usize,
    digest: Blake2b256Hash,
}

struct TraceLink {
    parent: Option<Arc<TraceLink>>,
    identity: TraceStepIdentity,
    result: Par,
}

/// Exact identity of one checked guest rewrite occurrence. `receipt` is the
/// canonical structural encoding of the complete normalization step receipt
/// (rule, before, after, and every premise), supplied by the checked guest
/// adapter. A digest of that receipt would lose the public proof marker.
/// `owner` is the non-secret `installed.commitment().language_fingerprint`
/// from the resolved sealed owner. It must never contain opaque capability,
/// selector, or unforgeable handle bytes.
#[derive(Clone, Debug, PartialEq)]
pub struct GuestRewriteIdentity {
    pub location: Vec<u32>,
    pub top_level_expr: Option<u32>,
    pub owner: [u8; 32],
    pub image: [u8; 32],
    pub ordinal: u64,
    pub receipt: Par,
}

impl GuestRewriteIdentity {
    pub fn new(
        location: Vec<u32>,
        owner: [u8; 32],
        image: [u8; 32],
        ordinal: u64,
        receipt: Par,
    ) -> Self {
        Self {
            location,
            top_level_expr: None,
            owner,
            image,
            ordinal,
            receipt,
        }
    }

    pub fn top_level_expr(
        index: u32,
        owner: [u8; 32],
        image: [u8; 32],
        ordinal: u64,
        receipt: Par,
    ) -> Self {
        Self {
            location: Vec::new(),
            top_level_expr: Some(index),
            owner,
            image,
            ordinal,
            receipt,
        }
    }
}

/// The host and guest edge domains are distinct even when they reach the same
/// successor configuration. Host identities retain their existing digest path.
#[derive(Clone, Debug, PartialEq)]
pub enum TraceStepIdentity {
    HostComm(RendezvousName),
    GuestRewrite(GuestRewriteIdentity),
}

/// The two kinds of node in a published trace. Configuration nodes retain the
/// historical `Par` encoding; guest proof nodes encode as tagged data.
#[derive(Clone, Debug, PartialEq)]
pub enum PublicTraceNode {
    Configuration(Par),
    GuestProofMarker(GuestRewriteIdentity),
}

impl PublicTraceNode {
    pub fn into_par(self) -> Par {
        match self {
            Self::Configuration(process) => process,
            Self::GuestProofMarker(proof) => guest_proof_marker(&proof),
        }
    }
}

impl ReductionTrace {
    /// An unrooted trace used only when even the initial configuration cannot
    /// be reified. Production lookahead traces are rooted before search.
    pub fn empty() -> Self {
        Self::from_processes(Vec::new())
    }

    /// Start a trace at one process/configuration.
    pub fn from_process(process: Par) -> Self {
        Self::from_processes(vec![process])
    }

    /// Start at the submitted process and its saturated configuration.
    ///
    /// Keeping both is intentional: administrative saturation is a real part
    /// of the execution from source to result even though the lookahead bound
    /// counts only COMM transitions.
    pub fn from_input_and_configuration(input: Par, configuration: Par) -> Self {
        Self::from_processes(vec![input, configuration])
    }

    fn from_processes(processes: Vec<Par>) -> Self {
        let digest = trace_root_digest(&processes);
        Self {
            root: Arc::from(processes),
            tail: None,
            steps: 0,
            digest,
        }
    }

    /// Extend by one fired COMM and its resulting configuration.
    pub fn extend(&self, name: RendezvousName, result: Par) -> Self {
        let digest = trace_extend_digest(&self.digest, &result);
        self.extend_link(TraceStepIdentity::HostComm(name), result, digest)
    }

    /// Extend by one checked guest rewrite proof and its resulting configuration.
    /// The proof marker precedes the successor in the public path, leaving the
    /// terminal configuration as its last node.
    pub fn extend_guest(&self, proof: GuestRewriteIdentity, result: Par) -> Self {
        let digest = trace_extend_guest_digest(&self.digest, &proof, &result);
        self.extend_link(TraceStepIdentity::GuestRewrite(proof), result, digest)
    }

    fn extend_link(
        &self,
        identity: TraceStepIdentity,
        result: Par,
        digest: Blake2b256Hash,
    ) -> Self {
        Self {
            root: Arc::clone(&self.root),
            tail: Some(Arc::new(TraceLink {
                parent: self.tail.clone(),
                identity,
                result,
            })),
            steps: self.steps + 1,
            digest,
        }
    }

    /// Number of fired host COMMs and guest rewrite occurrences. Root nodes do
    /// not consume the caller's lookahead bound.
    #[inline]
    pub fn len(&self) -> usize {
        self.steps
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.steps == 0
    }

    /// Deterministic handle for the complete typed path. Host-only digest bytes
    /// retain the original process-path encoding.
    #[inline]
    pub fn digest(&self) -> Blake2b256Hash {
        self.digest.clone()
    }

    /// Materialise the configuration projection in root-to-leaf order. This
    /// omits guest proof markers; use `public_nodes` for publication.
    pub fn processes(&self) -> Vec<Par> {
        let root_len = self.root.len();
        let mut out = vec![None; root_len + self.steps];
        for (index, process) in self.root.iter().enumerate() {
            out[index] = Some(process.clone());
        }

        let mut cursor = self.tail.as_deref();
        let mut index = out.len();
        while let Some(link) = cursor {
            index -= 1;
            out[index] = Some(link.result.clone());
            cursor = link.parent.as_deref();
        }
        debug_assert_eq!(index, root_len);
        out.into_iter()
            .map(|process| process.expect("every trace slot is initialized"))
            .collect()
    }

    /// Typed public trace path. A host edge contributes only its successor,
    /// while a guest edge contributes its proof marker before its successor.
    pub fn public_trace_nodes(&self) -> Vec<PublicTraceNode> {
        let mut guest_count = 0;
        let mut cursor = self.tail.as_deref();
        while let Some(link) = cursor {
            guest_count +=
                usize::from(matches!(&link.identity, TraceStepIdentity::GuestRewrite(_)));
            cursor = link.parent.as_deref();
        }
        let mut out = Vec::with_capacity(self.root.len() + self.steps + guest_count);
        out.extend(
            self.root
                .iter()
                .cloned()
                .map(PublicTraceNode::Configuration),
        );
        let mut links = Vec::with_capacity(self.steps);
        let mut cursor = self.tail.as_deref();
        while let Some(link) = cursor {
            links.push(link);
            cursor = link.parent.as_deref();
        }
        for link in links.into_iter().rev() {
            if let TraceStepIdentity::GuestRewrite(proof) = &link.identity {
                out.push(PublicTraceNode::GuestProofMarker(proof.clone()));
            }
            out.push(PublicTraceNode::Configuration(link.result.clone()));
        }
        out
    }

    /// Encode the public path for per-branch reports and PathMap entries.
    pub fn public_nodes(&self) -> Vec<Par> {
        self.public_trace_nodes()
            .into_iter()
            .map(PublicTraceNode::into_par)
            .collect()
    }

    /// Typed edge identities, in firing order.
    pub fn step_identities(&self) -> Vec<TraceStepIdentity> {
        let mut out = vec![None; self.steps];
        let mut cursor = self.tail.as_deref();
        let mut index = out.len();
        while let Some(link) = cursor {
            index -= 1;
            out[index] = Some(link.identity.clone());
            cursor = link.parent.as_deref();
        }
        debug_assert_eq!(index, 0);
        out.into_iter()
            .map(|identity| identity.expect("every trace slot is initialized"))
            .collect()
    }

    /// Materialise host scheduling choices for replay diagnostics. Guest proof
    /// identities remain available through `step_identities`.
    pub fn rendezvous_names(&self) -> Vec<RendezvousName> {
        self.step_identities()
            .into_iter()
            .filter_map(|identity| match identity {
                TraceStepIdentity::HostComm(name) => Some(name),
                TraceStepIdentity::GuestRewrite(_) => None,
            })
            .collect()
    }

    /// Continue this trace with the transitions of `suffix`.
    ///
    /// Used by the single-branch resumption API: `suffix` starts by reifying
    /// the configuration at which `self` stopped. The join is refused when
    /// those boundary configurations differ, preventing a handle from being
    /// spliced onto an unrelated execution.
    pub fn concatenate(&self, suffix: &ReductionTrace) -> Option<ReductionTrace> {
        let left_terminal = self.processes().pop()?;
        let right_root = suffix.root.first()?;
        if &left_terminal != right_root {
            return None;
        }

        let mut links = Vec::with_capacity(suffix.steps);
        let mut cursor = suffix.tail.as_deref();
        while let Some(link) = cursor {
            links.push(link);
            cursor = link.parent.as_deref();
        }

        let mut joined = self.clone();
        for link in links.into_iter().rev() {
            joined = match &link.identity {
                TraceStepIdentity::HostComm(name) => {
                    joined.extend(name.clone(), link.result.clone())
                },
                TraceStepIdentity::GuestRewrite(proof) => {
                    joined.extend_guest(proof.clone(), link.result.clone())
                },
            };
        }
        Some(joined)
    }
}

impl Clone for ReductionTrace {
    fn clone(&self) -> Self {
        Self {
            root: Arc::clone(&self.root),
            tail: self.tail.clone(),
            steps: self.steps,
            digest: self.digest.clone(),
        }
    }
}

impl Drop for ReductionTrace {
    fn drop(&mut self) {
        // `Arc<TraceLink>` is a persistent list. Letting the last tail drop
        // normally would recursively release every unique parent. Unwrap the
        // unique suffix explicitly; stop at the first shared prefix.
        let mut cursor = self.tail.take();
        while let Some(link) = cursor {
            match Arc::try_unwrap(link) {
                Ok(mut owned) => cursor = owned.parent.take(),
                Err(shared) => {
                    std::mem::drop(shared);
                    break;
                },
            }
        }
    }
}

impl std::fmt::Debug for ReductionTrace {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ReductionTrace")
            .field("process_nodes", &(self.root.len() + self.steps))
            .field("steps", &self.steps)
            .field("digest", &self.digest.bytes())
            .finish()
    }
}

impl PartialEq for ReductionTrace {
    fn eq(&self, other: &Self) -> bool {
        self.steps == other.steps
            && self.root.as_ref() == other.root.as_ref()
            && self.step_identities() == other.step_identities()
            && self.processes() == other.processes()
    }
}

impl Eq for ReductionTrace {}

fn trace_root_digest(processes: &[Par]) -> Blake2b256Hash {
    let seed = Blake2b256Hash::new(b"mettail reduction trace v1");
    processes
        .iter()
        .fold(seed, |digest, process| trace_extend_digest(&digest, process))
}

fn trace_extend_digest(prefix: &Blake2b256Hash, process: &Par) -> Blake2b256Hash {
    use prost::Message;

    let body = process.encode_to_vec();
    let mut bytes = Vec::with_capacity(32 + 8 + body.len());
    bytes.extend_from_slice(&prefix.bytes());
    bytes.extend_from_slice(&(body.len() as u64).to_le_bytes());
    bytes.extend_from_slice(&body);
    Blake2b256Hash::new(&bytes)
}

const GUEST_PROOF_MARKER_DOMAIN: &str = "mettail guest rewrite proof marker v1";
const GUEST_TRACE_DIGEST_DOMAIN: &[u8] = b"mettail guest trace link v1";

/// A public, tagged proof node containing the complete canonical receipt.
/// The marker is inserted immediately before the resulting configuration.
fn guest_proof_marker(proof: &GuestRewriteIdentity) -> Par {
    use models::rhoapi::Var;
    use models::rust::utils::{new_elist_par, new_gbytearray_par, new_gint_par, new_gstring_par};

    let list =
        |nodes: Vec<Par>| new_elist_par(nodes, Vec::new(), false, None::<Var>, Vec::new(), false);
    list(vec![
        new_gstring_par(GUEST_PROOF_MARKER_DOMAIN.to_string(), Vec::new(), false),
        match proof.top_level_expr {
            Some(index) => list(vec![
                new_gstring_par("expr".to_string(), Vec::new(), false),
                new_gint_par(i64::from(index), Vec::new(), false),
            ]),
            None => list(
                proof
                    .location
                    .iter()
                    .map(|index| new_gint_par(i64::from(*index), Vec::new(), false))
                    .collect(),
            ),
        },
        new_gbytearray_par(proof.owner.to_vec(), Vec::new(), false),
        new_gbytearray_par(proof.image.to_vec(), Vec::new(), false),
        new_gbytearray_par(proof.ordinal.to_le_bytes().to_vec(), Vec::new(), false),
        proof.receipt.clone(),
    ])
}

fn trace_extend_guest_digest(
    prefix: &Blake2b256Hash,
    proof: &GuestRewriteIdentity,
    result: &Par,
) -> Blake2b256Hash {
    use prost::Message;

    let marker = guest_proof_marker(proof).encode_to_vec();
    let body = result.encode_to_vec();
    let mut bytes = Vec::with_capacity(
        GUEST_TRACE_DIGEST_DOMAIN.len() + 32 + 8 + marker.len() + 8 + body.len(),
    );
    bytes.extend_from_slice(GUEST_TRACE_DIGEST_DOMAIN);
    bytes.extend_from_slice(&prefix.bytes());
    bytes.extend_from_slice(&(marker.len() as u64).to_le_bytes());
    bytes.extend_from_slice(&marker);
    bytes.extend_from_slice(&(body.len() as u64).to_le_bytes());
    bytes.extend_from_slice(&body);
    Blake2b256Hash::new(&bytes)
}

// ══════════════════════════════════════════════════════════════════════════
// How a branch ended — and the handle that makes truncation resumable
// ══════════════════════════════════════════════════════════════════════════

/// One exact installed guest slot in a composite speculative configuration.
/// `binding_index` selects the checked, sealed request binding; it is not a
/// caller-supplied owner token. The provider re-admits `value` against that
/// binding and verifies `exact_key` after every host COMM or guest rewrite.
#[derive(Clone, Debug, PartialEq)]
pub struct GuestSlotState {
    pub binding_index: usize,
    pub value: Par,
    pub exact_key: Vec<u8>,
}

/// Guest half of a retained composite state. `public_configuration` is the
/// canonical reification of the host snapshot together with these slots, made
/// by the installed provider after live checks. Search never edits a host
/// `HotStoreState` to simulate a guest rewrite.
#[derive(Clone, Debug, PartialEq)]
pub struct CheckedGuestConfiguration {
    pub slots: Vec<GuestSlotState>,
    pub public_configuration: Par,
}

/// A **handle to a retained configuration** — what a truncated branch returns
/// host-side, for the exact internal resume.
///
/// It is a handle rather than a reified process on purpose. A `Par` cannot
/// express a datum's `Blake2b512Random`, nor a continuation's `Consume` source,
/// nor a datum's `Produce` source. A branch continued from its reified last
/// node therefore continues the branch up to two differences. The names minted
/// after the cut can differ. The data or the continuations of one channel can
/// change places, because [`reify`](crate::speculation::delivery::reify)
/// orders them by their `Produce` and `Consume` hashes, which cover the random
/// state. The `HotStoreState` keeps all three, so the handle keeps the exact
/// state. Installed branches also retain their exact
/// guest slots and the matching public composite configuration.
#[derive(Clone, Debug)]
pub struct ResumableBranch {
    /// The retained configuration. `SpeculativeSandbox::resume` installs it.
    pub state: SpeculativeState,
    /// Exact installed guest slots and canonical composite reification. `None`
    /// preserves the historical host-only handle shape and bytes.
    pub guest: Option<CheckedGuestConfiguration>,
    /// The trace that produced it — the sequence of scheduling choices, in
    /// order. This is what the FIPS keys its `PathMap`s by.
    pub trace: ReductionTrace,
    /// `|E(S)|` at the truncation point: how many ways this branch could have
    /// continued. Non-zero by construction — a branch with an empty `E(S)` is
    /// [`BranchOutcome::Quiescent`], not truncated.
    pub frontier: usize,
}

/// How a speculative branch ended. Three cases, kept apart because a consumer
/// has to be able to tell them apart.
///
/// See the module header for how the FIPS reply publishes each case: a
/// truncated branch is a running member of `success`.
///
/// Not `Clone`: the aborted arm carries a [`SpeculationError`], which wraps
/// f1r3node's `InterpreterError` and `RSpaceError` — neither of which is
/// `Clone`, and neither of which should be made so on this module's account.
/// [`ResumableBranch`] *is* `Clone`, which is the arm a driver actually
/// duplicates (it parks handles and re-explores from them).
#[derive(Debug)]
pub enum BranchOutcome {
    /// `E(S)` is empty: no rendezvous is enabled, nothing further can fire. A
    /// completed evaluation — the FIPS's `success`.
    Quiescent {
        /// The terminal configuration.
        state: SpeculativeState,
        /// The trace that reached it.
        trace: ReductionTrace,
    },
    /// The step bound ran out while `E(S)` was still non-empty. Neither a
    /// success nor a failure: the evaluation as it stood at exhaustion,
    /// **resumable** up to the remaining token budget.
    Truncated(ResumableBranch),
    /// The reduction raised — `abort`, out of phlogistons, or any other error.
    /// The FIPS's `failure`, whose leaf is the trace with an error code and a
    /// message appended.
    Aborted {
        /// The trace up to the failing step.
        trace: ReductionTrace,
        /// What went wrong. Classifying this into the FIPS's (code, message)
        /// pair is the `PathMap` stage's job; nothing is discarded here.
        error: SpeculationError,
    },
}

impl BranchOutcome {
    /// The trace this branch made, whatever its outcome.
    pub fn trace(&self) -> &ReductionTrace {
        match self {
            BranchOutcome::Quiescent { trace, .. } => trace,
            BranchOutcome::Truncated(branch) => &branch.trace,
            BranchOutcome::Aborted { trace, .. } => trace,
        }
    }

    /// The retained configuration, for the two outcomes that have one. An
    /// aborted branch has no well-defined configuration: the failing step may
    /// have mutated the store before raising.
    pub fn state(&self) -> Option<&SpeculativeState> {
        match self {
            BranchOutcome::Quiescent { state, .. } => Some(state),
            BranchOutcome::Truncated(branch) => Some(&branch.state),
            BranchOutcome::Aborted { .. } => None,
        }
    }
}

// ══════════════════════════════════════════════════════════════════════════
// StagedSpace — stage everything, fire nothing
// ══════════════════════════════════════════════════════════════════════════

/// The `ISpace` the sandbox's reducer runs over: `produce` and `consume`
/// **stage** into the hot store and return `Ok(None)`, so no COMM ever fires
/// from inside a reduction. Everything else is delegated verbatim.
///
/// The two staged writes are byte-identical to what an ordinary run leaves
/// behind on its no-match path:
///
/// * `produce` ⇒ `put_datum` with a source minted under the wrapped space's
///   codec epoch, matching `RSpace::store_data`.
/// * `consume` ⇒ `put_continuation` with an epoch-matched source, then one
///   `put_join` per channel, matching `RSpace::store_waiting_continuation`.
///
/// So a staged state is not an approximation of a resting state; it *is* one.
///
/// The counters are the harness's own evidence that a program reached the
/// tuplespace at all: a run that stages nothing has not been suppressed, it has
/// not run.
#[derive(Clone)]
pub struct StagedSpace {
    inner: Space,
    staged_produces: Arc<AtomicUsize>,
    staged_consumes: Arc<AtomicUsize>,
}

impl StagedSpace {
    /// Wrap `inner`. The wrapper shares `inner`'s hot store by `Arc`, so a
    /// caller holding the `RSpace` sees every staged write.
    pub fn new(inner: Space) -> Self {
        StagedSpace {
            inner,
            staged_produces: Arc::new(AtomicUsize::new(0)),
            staged_consumes: Arc::new(AtomicUsize::new(0)),
        }
    }

    /// How many produces have been staged since construction.
    pub fn staged_produces(&self) -> usize {
        self.staged_produces.load(AtomicOrdering::Relaxed)
    }

    /// How many consumes have been staged since construction.
    pub fn staged_consumes(&self) -> usize {
        self.staged_consumes.load(AtomicOrdering::Relaxed)
    }

    fn stage_produce(
        &self,
        channel: Par,
        data: ListParWithRandom,
        persist: bool,
        guard: Option<&dyn ProduceCommitGuard>,
    ) -> Result<
        MaybeProduceResult<Par, BindPattern, ListParWithRandom, TaggedContinuation>,
        RSpaceError,
    > {
        let source = Produce::create_for_epoch(self.inner.codec_epoch(), &channel, &data, persist)?;
        let datum = Datum { a: Arc::new(data), persist, source };
        commit_produce(guard, || -> Result<_, RSpaceError> {
            self.inner.get_store().put_datum(&channel, datum)?;
            self.staged_produces.fetch_add(1, AtomicOrdering::Relaxed);
            Ok(None)
        })?
    }
}

#[async_trait]
impl ISpace<Par, BindPattern, ListParWithRandom, TaggedContinuation> for StagedSpace {
    fn codec_epoch(&self) -> EventCodecEpoch {
        self.inner.codec_epoch()
    }

    fn set_accounting_observer(
        &self,
        observer: Option<
            Arc<
                dyn RSpaceAccountingObserver<
                    Par,
                    BindPattern,
                    ListParWithRandom,
                    TaggedContinuation,
                >,
            >,
        >,
    ) {
        self.inner.set_accounting_observer(observer);
    }

    // ── the two overridden operations ────────────────────────────────────

    async fn produce(
        &self,
        channel: Par,
        data: ListParWithRandom,
        persist: bool,
    ) -> Result<
        MaybeProduceResult<Par, BindPattern, ListParWithRandom, TaggedContinuation>,
        RSpaceError,
    > {
        self.stage_produce(channel, data, persist, None)
    }

    async fn produce_guarded(
        &self,
        channel: Par,
        data: ListParWithRandom,
        persist: bool,
        guard: &dyn ProduceCommitGuard,
    ) -> Result<
        MaybeProduceResult<Par, BindPattern, ListParWithRandom, TaggedContinuation>,
        RSpaceError,
    > {
        self.stage_produce(channel, data, persist, Some(guard))
    }

    async fn consume(
        &self,
        channels: Vec<Par>,
        patterns: Vec<BindPattern>,
        continuation: TaggedContinuation,
        persist: bool,
        peeks: BTreeSet<i32>,
    ) -> Result<
        MaybeConsumeResult<Par, BindPattern, ListParWithRandom, TaggedContinuation>,
        RSpaceError,
    > {
        let waiting = WaitingContinuation::create_for_epoch(
            self.inner.codec_epoch(),
            &channels,
            &patterns,
            &continuation,
            persist,
            peeks,
        )?;
        let store = self.inner.get_store();
        store.put_continuation(&channels, waiting)?;
        for channel in channels.iter() {
            store.put_join(channel, &channels)?;
        }
        self.staged_consumes.fetch_add(1, AtomicOrdering::Relaxed);
        Ok(None)
    }

    // ── everything else: verbatim delegation ─────────────────────────────

    async fn create_checkpoint(&self) -> Result<Checkpoint, RSpaceError> {
        self.inner.create_checkpoint().await
    }
    async fn get_data(&self, channel: &Par) -> Result<Vec<Datum<ListParWithRandom>>, RSpaceError> {
        self.inner.get_data(channel).await
    }
    async fn get_waiting_continuations(
        &self,
        channels: Vec<Par>,
    ) -> Result<Vec<WaitingContinuation<BindPattern, TaggedContinuation>>, RSpaceError> {
        self.inner.get_waiting_continuations(channels).await
    }
    async fn get_joins(&self, channel: Par) -> Result<Vec<Vec<Par>>, RSpaceError> {
        self.inner.get_joins(channel).await
    }
    async fn remove_all_data(&self, channel: &Par) -> Result<(), RSpaceError> {
        self.inner.remove_all_data(channel).await
    }
    async fn remove_data_at(&self, channel: &Par, index: i32) -> Result<(), RSpaceError> {
        self.inner.remove_data_at(channel, index).await
    }
    async fn remove_data_at_recorded(
        &self,
        channel: &Par,
        index: i32,
        operation_id: &[u8],
    ) -> Result<(), RSpaceError> {
        self.inner
            .remove_data_at_recorded(channel, index, operation_id)
            .await
    }
    async fn remove_all_continuations(&self, channels: Vec<Par>) -> Result<(), RSpaceError> {
        self.inner.remove_all_continuations(channels).await
    }
    async fn clear(&self) -> Result<(), RSpaceError> {
        self.inner.clear().await
    }
    async fn get_root(&self) -> Blake2b256Hash {
        self.inner.get_root().await
    }
    async fn reset(&self, root: &Blake2b256Hash) -> Result<(), RSpaceError> {
        self.inner.reset(root).await
    }
    async fn consume_result(
        &self,
        channel: Vec<Par>,
        pattern: Vec<BindPattern>,
    ) -> Result<Option<(TaggedContinuation, Vec<ListParWithRandom>)>, RSpaceError> {
        self.inner.consume_result(channel, pattern).await
    }
    async fn to_map(
        &self,
    ) -> HashMap<Vec<Par>, Row<BindPattern, ListParWithRandom, TaggedContinuation>> {
        // ⚠ Correction 3: this is NOT a faithful readback of a speculative
        // sandbox — see the module header. Delegated so the `ISpace` contract is
        // complete; `SpeculativeSandbox` never calls it.
        self.inner.to_map().await
    }
    async fn create_soft_checkpoint(
        &self,
    ) -> SoftCheckpoint<Par, BindPattern, ListParWithRandom, TaggedContinuation> {
        self.inner.create_soft_checkpoint().await
    }
    async fn take_event_log(&self) -> Log {
        self.inner.take_event_log().await
    }
    async fn revert_to_soft_checkpoint(
        &self,
        checkpoint: SoftCheckpoint<Par, BindPattern, ListParWithRandom, TaggedContinuation>,
    ) -> Result<(), RSpaceError> {
        self.inner.revert_to_soft_checkpoint(checkpoint).await
    }
    async fn install(
        &self,
        channels: Vec<Par>,
        patterns: Vec<BindPattern>,
        continuation: TaggedContinuation,
    ) -> Result<Option<(TaggedContinuation, Vec<ListParWithRandom>)>, RSpaceError> {
        // NOT staged: `install` is the system-process lane, run once at
        // bootstrap, and it must reach `installed_continuations` (which
        // `put_continuation` does not write) or correction 4 bites immediately.
        self.inner.install(channels, patterns, continuation).await
    }
    async fn rig_and_reset(&self, start_root: Blake2b256Hash, log: Log) -> Result<(), RSpaceError> {
        self.inner.rig_and_reset(start_root, log).await
    }
    async fn rig(&self, log: Log) -> Result<(), RSpaceError> {
        self.inner.rig(log).await
    }
    async fn check_replay_data(&self) -> Result<(), RSpaceError> {
        self.inner.check_replay_data().await
    }
    async fn is_replay(&self) -> bool {
        self.inner.is_replay().await
    }
    async fn update_produce(&self, produce: Produce) {
        self.inner.update_produce(produce).await
    }
}

// ══════════════════════════════════════════════════════════════════════════
// SpeculativeSandbox
// ══════════════════════════════════════════════════════════════════════════

/// A fresh, empty, in-memory tuplespace and a `RhoRuntime` over it, wired so
/// that **nothing fires until told to**.
///
/// One sandbox holds one configuration at a time. A driver explores by
/// snapshotting a configuration, choosing a rendezvous, firing it, and either
/// continuing in place (Stage 1: one trace) or re-loading a saved configuration
/// into a fresh sandbox (Stage 2: branching).
pub struct SpeculativeSandbox {
    /// The real space. Held separately from the runtime's `StagedSpace` because
    /// `enabled_rendezvous` and checked resting commit are `RSpace`'s, not
    /// `ISpace`'s — and because the whole point is that the *reducer* cannot
    /// reach them.
    inner: Space,
    /// The staged space the reducer sees. Shares `inner`'s hot store.
    staged: StagedSpace,
    runtime: RhoRuntimeImpl,
    /// ★ Correction 4: the post-bootstrap state, captured once. Every
    /// [`SpeculativeSandbox::load`] layers onto this.
    baseline: SpeculativeState,
    /// ★ Where `SubstrateGuardMatcher` writes a `where` guard it could not DECIDE. Read by
    /// [`SpeculativeSandbox::fire`] and exposed by
    /// [`SpeculativeSandbox::guard_refusals`].
    guard_refusals: GuardRefusalLedger,
    /// Set only by the trusted standalone constructors. It selects a CostV2
    /// space at construction; there is no setter, and no guest payload, source
    /// syntax or cost grade reaches this choice.
    standalone: bool,
    /// The installed-language services, set only by
    /// [`SpeculativeSandbox::with_language_services`]. The administrative closure fires their
    /// rendezvous and the confined replies as administrative reduction.
    services: Option<SandboxServices>,
}

impl SpeculativeSandbox {
    /// A sandbox with no extra system processes.
    ///
    /// The matcher is [`SubstrateGuardMatcher`] — the same `where`→Dovetail/SFT
    /// decider `run::build_runtime` and `step.rs` install, so a speculative
    /// branch decides a `where` guard exactly as an ordinary reduction does. A
    /// sandbox on f1r3node's bare `Matcher` would be a second guard semantics.
    pub async fn new() -> Result<Self, SpeculationError> {
        Self::with_definitions(Vec::new()).await
    }

    /// Build an explicitly local CostV2 sandbox. The caller must then use
    /// `fund_from_standalone`; constructing a space alone grants neither
    /// phlogiston nor RestingCOMM authority.
    pub async fn new_standalone() -> Result<Self, SpeculationError> {
        Self::with_definitions_for_standalone(Vec::new()).await
    }

    /// Fund a standalone sandbox under the host's signature, then bind the
    /// matching local RestingCOMM charge capability. There is no local-to-
    /// consensus conversion; native execution/replay remains a separate path.
    pub fn fund_from_standalone(&self, host: &RuntimeBudget) -> Result<Cost, SpeculationError> {
        if !self.standalone {
            return Err(SpeculationError::Bootstrap(
                "sandbox was not built by a standalone host".into(),
            ));
        }
        if host.native_execution_active() {
            return Err(SpeculationError::Bootstrap(
                "standalone lookahead cannot use an active native accounting host".into(),
            ));
        }
        let funded = self.fund_from(host);
        self.runtime.cost().enable_standalone_resting_comm()?;
        Ok(funded)
    }

    /// A sandbox carrying `definitions` — the Tier-3 fold-contract system
    /// processes a generated language installs. Speculation over a language's
    /// terms needs them for the same reason ordinary execution does.
    pub async fn with_definitions(definitions: Vec<Definition>) -> Result<Self, SpeculationError> {
        Self::with_definitions_and_authority(definitions, false, SubstrateGuardMatcher::new(), None)
            .await
    }

    /// The trusted standalone host builds a fresh local CostV2 sandbox per
    /// request. This constructor does not represent a consensus or replay
    /// authority.
    pub(crate) async fn with_definitions_for_standalone(
        definitions: Vec<Definition>,
    ) -> Result<Self, SpeculationError> {
        Self::with_definitions_and_authority(definitions, true, SubstrateGuardMatcher::new(), None)
            .await
    }

    /// A sandbox with the installed-language services of `runtime` beside
    /// `definitions` (design report 27 section 5.1, record 14845): FLT
    /// construction and FLT pattern preparation
    /// ([`language_sandbox_definitions`](crate::language_install::language_sandbox_definitions)).
    /// The matcher resolves the prepared FLT patterns of the same runtime, as
    /// the matcher of an ordinary run does. [`administrative_closure`](Self::administrative_closure) fires
    /// their rendezvous with no trace step.
    pub async fn with_language_services(
        runtime: Arc<RholangLanguageRuntime>,
        mut definitions: Vec<Definition>,
        standalone: bool,
    ) -> Result<Self, SpeculationError> {
        definitions
            .extend(crate::language_install::language_sandbox_definitions(Arc::clone(&runtime)));
        let channels = SandboxServices {
            construct: mettail_rholang_codegen::LANGUAGE_FLT_CONSTRUCT_BAND
                .channel(0, crate::language_install::LANGUAGE_FLT_CONSTRUCT_ABI_V1),
            pattern: mettail_rholang_codegen::LANGUAGE_FLT_PATTERN_BAND
                .channel(0, crate::language_install::LANGUAGE_FLT_PATTERN_ABI_V1),
        };
        Self::with_definitions_and_authority(
            definitions,
            standalone,
            SubstrateGuardMatcher::with_language_runtime(runtime),
            Some(channels),
        )
        .await
    }

    async fn with_definitions_and_authority(
        mut definitions: Vec<Definition>,
        standalone: bool,
        guards: SubstrateGuardMatcher,
        services: Option<SandboxServices>,
    ) -> Result<Self, SpeculationError> {
        let mut manager = InMemoryStoreManager::new();
        // `{error}`, not `{error:?}`: a `Bootstrap` detail is carried into
        // `SpeculationError::Display`, which `AbortedLeaf::of` publishes as a `^spec-failure`
        // message and `LookaheadEngine` publishes as a `^spec-err` one. A derived `Debug` in a
        // published byte string is the build-artifact hazard the `Display` impl's header
        // documents; both foreign types have hand-written `Display`s.
        let store = manager
            .r_space_stores()
            .await
            .map_err(|error| SpeculationError::Bootstrap(format!("in-memory stores: {error}")))?;
        // ★ The refusal ledger, taken before the decider is boxed. `fire` reads it to tell a
        // rendezvous that did not address this configuration (`NotFired`) from one whose `where`
        // guard could not be DECIDED — distinct from a stale candidate. The
        // checked Resting commit returns `Ok(None)` only for stale candidates;
        // a guard denial is an explicit error, and the ledger distinguishes
        // an undecidable guest guard from a definite false one.
        let guard_refusals = guards.refusals();
        let epoch = if standalone {
            EventCodecEpoch::CostV2
        } else {
            EventCodecEpoch::Legacy
        };
        let inner = Space::create_for_epoch(epoch, store, Arc::new(Box::new(guards)))
            .map_err(|error| SpeculationError::Bootstrap(format!("rspace: {error}")))?;
        let staged = StagedSpace::new(inner.clone());

        let runtime = create_rho_runtime(
            staged.clone(),
            Arc::new(HashMap::new()), // mergeable tags: none (single-space speculation)
            false,                    // init_registry: the registry is not part of a sandbox
            &mut definitions,
            ExternalServices::noop(), // inert — a speculative branch calls no external service
        )
        .await
        .map_err(|error| SpeculationError::Bootstrap(format!("rho runtime: {error}")))?;

        // ★★ NO `Cost::unsafe_max()` HERE, and that is the point.
        //
        // `create_rho_runtime` gives the sandbox `CostAccounting::empty_cost()`
        // — a budget of zero. An unfunded sandbox can stage a program, because
        // staging is free (DR-131), but it cannot fire a COMM. That is the
        // fail-shut direction, and it is what makes an unmetered speculative
        // COMM unrepresentable rather than merely discouraged. `fund_from` is
        // the only way in, and it draws on the host deploy's remaining
        // phlogiston. See the metering section of the module header.

        // ★ Correction 4: capture AFTER bootstrap, so the installed system
        // continuations are in every state this sandbox ever loads.
        let baseline = inner.get_store().snapshot();

        Ok(SpeculativeSandbox {
            inner,
            staged,
            runtime,
            baseline,
            guard_refusals,
            standalone,
            services,
        })
    }

    /// **Fund the sandbox from the host deploy's remaining phlogiston.** The
    /// only way to give a sandbox anything to spend.
    ///
    /// The sandbox's budget is reset from a token carrying (a) the host's
    /// **remaining** units and (b) the host's **signature**, so the speculation
    /// draws on the same tokens and is attributed to the same per-signature lane
    /// the deploy is. It is not a new allocation: whatever the exploration
    /// spends, the caller charges back to the host with
    /// [`search::charge_host_comms`], one `MeteredMachine::reserve_comm` call of
    /// weight one for each unit of `sandbox.consumed()`. It fails shut with
    /// `OutOfPhlogistonsError` if the deploy cannot afford it.
    ///
    /// An exploration that would run away therefore exhausts the deploy and is
    /// rejected exactly like any other over-budget program — which is why there
    /// is no node budget, no frontier cap, and no new consensus parameter
    /// anywhere in this module.
    ///
    /// Returns what the sandbox was funded with, so a caller can compute the
    /// charge-back without reading the host twice.
    pub fn fund_from(&self, host: &RuntimeBudget) -> Cost {
        let available = host.remaining();
        self.runtime
            .cost()
            .reset_from_token(&Token::coalesced(host.signature(), available.value.max(0) as u64));
        available
    }

    /// Fund the sandbox with an explicit number of units, under the host's
    /// signature — for a caller that wants to cap a single exploration below the
    /// deploy's whole remaining budget (a *self*-imposed cap, not a consensus
    /// parameter: the deploy is still the hard bound, and spending less than it
    /// is always allowed).
    pub fn fund_units(&self, signature: Sig, units: u64) {
        self.runtime
            .cost()
            .reset_from_token(&Token::coalesced(signature, units));
    }

    /// The sandbox's own budget handle — for a caller that needs to read the
    /// deploy-signature lane or the cost trace directly.
    pub fn budget(&self) -> RuntimeBudget {
        self.runtime.cost().clone()
    }

    /// What this sandbox has spent: the consensus consumed cost, i.e. one unit
    /// per COMM fired. Staging a send or a receive is free (DR-131). This is the
    /// amount to charge back to the host.
    pub fn consumed(&self) -> Cost {
        self.runtime.cost().total_cost()
    }

    /// What this sandbox has left. Zero means the next COMM it fires fails with
    /// `RSpaceError::OutOfPhlogistons`.
    pub fn remaining(&self) -> Cost {
        self.runtime.cost().remaining()
    }

    /// The post-bootstrap state: the system processes and nothing else. The base
    /// every speculative configuration is layered onto.
    pub fn baseline(&self) -> &SpeculativeState {
        &self.baseline
    }

    /// The sandbox's current configuration, read with `snapshot()` (correction 3
    /// — never `to_map()`).
    pub fn snapshot(&self) -> SpeculativeState {
        self.inner.get_store().snapshot()
    }

    /// The staged space, for a caller that wants the staging counters.
    pub fn staged(&self) -> &StagedSpace {
        &self.staged
    }

    /// ★ Every `where` guard this sandbox's decider could not DECIDE.
    ///
    /// [`SpeculativeSandbox::fire`] already raises on the
    /// [`GuardRefusalClass::DeciderGap`](crate::guard_par_substrate::GuardRefusalClass::DeciderGap)
    /// half; this exposes the whole ledger, including the *data-dependent* refusals — a guard
    /// that divided by zero on this payload — which are deliberately not raised because they
    /// would refuse a guard that is good for every other payload.
    pub fn guard_refusals(&self) -> &GuardRefusalLedger {
        &self.guard_refusals
    }

    /// Install `state` exactly, layering the bootstrap installs (correction 4)
    /// underneath whatever `state` carries.
    ///
    /// A state produced by [`SpeculativeSandbox::snapshot`] already carries them,
    /// so re-loading a snapshot is idempotent; a hand-built state does not, and
    /// would otherwise lose `stdout!` and every other system process.
    ///
    /// Exactness rests on the sandbox being FRESH: `revert_to_soft_checkpoint`
    /// re-attaches the cold history layer at `history.root()`, and only a space
    /// on which `create_checkpoint` was never called has the empty root
    /// invariantly. `SpeculativeSandbox` never calls `create_checkpoint`.
    /// Pinned by `tests/x3_exact_state_install.rs`.
    pub async fn load(&self, state: SpeculativeState) -> Result<(), SpeculationError> {
        self.inner
            .revert_to_soft_checkpoint(SoftCheckpoint {
                cache_snapshot: self.rebase(state),
                log: Vec::new(),
                produce_counter: BTreeMap::new(),
                replay_cursor: None,
            })
            .await?;
        Ok(())
    }

    /// `state` with the bootstrap installs restored under it. Entries `state`
    /// already carries win, so a snapshot round-trips unchanged.
    pub fn rebase(&self, mut state: SpeculativeState) -> SpeculativeState {
        for (target, baseline) in state
            .installed_continuations
            .iter_mut()
            .zip(self.baseline.installed_continuations.iter())
        {
            for (channels, installed) in baseline {
                target
                    .entry(channels.clone())
                    .or_insert_with(|| installed.clone());
            }
        }
        for (target, baseline) in state
            .installed_joins
            .iter_mut()
            .zip(self.baseline.installed_joins.iter())
        {
            for (channel, joins) in baseline {
                target
                    .entry(channel.clone())
                    .or_insert_with(|| joins.clone());
            }
        }
        state
    }

    /// Reduce `par` to **administrative quiescence** under `rand`: `new`,
    /// `match`, arithmetic, methods, `|` fan-out, substitution, and the
    /// *installation* of every send and receive it reaches. No COMM fires.
    ///
    /// ★ `rand` is the caller's, and on chain it must derive from the **deploy's**
    /// randomness — never from a fixture constant. Two validators speculating
    /// over the same deploy have to mint the same unforgeable names, and a name
    /// is minted from the split of the seed at a positional index. (That the
    /// split is positional rather than task-order dependent is measured:
    /// `Reduce::eval_par` computes `split(index, …)` eagerly, before any future
    /// is polled, and five runs of a 16-wide `new` fan on eight worker threads
    /// are byte-identical — `x1_stratified_monotonicity.rs::r1`.)
    ///
    /// A sandbox with installed-language services then runs
    /// [`administrative_closure`](Self::administrative_closure), so administrative quiescence includes the
    /// trampolines of the installed FLTs (owner rule OQ10 (a)).
    pub async fn saturate(&self, par: Par, rand: Blake2b512Random) -> Result<(), SpeculationError> {
        self.runtime.inj(par, Env::new(), rand).await?;
        self.administrative_closure().await?;
        Ok(())
    }

    /// `E(S)` — every rendezvous the current configuration admits, in
    /// f1r3node's own deterministic enumeration order.
    ///
    /// Read-only: no store mutation, no event, no produce-counter movement
    /// (pinned by `rspace++/tests/enabled_rendezvous_spec.rs::t3`). The count is
    /// known before any of it is materialised, which is what lets a Stage 2
    /// driver preallocate its frontier.
    ///
    /// ⚠ `enabled()[0]` is what a `consume` ARRIVING at this state would take —
    /// **not** what an ordinary run does. See correction 1.
    pub fn enabled(&self) -> Result<Vec<Rendezvous>, SpeculationError> {
        self.inner
            .enabled_rendezvous()
            .map_err(SpeculationError::Space)
    }

    /// `E(S)`, named. Convenience for a driver building a trace.
    pub fn enabled_names(&self) -> Result<Vec<RendezvousName>, SpeculationError> {
        let enabled = self.enabled()?;
        let mut names = Vec::with_capacity(enabled.len());
        names.extend(enabled.iter().map(RendezvousName::of));
        Ok(names)
    }

    /// Fire exactly the rendezvous `rendezvous` **names**, then run the
    /// resulting configuration to administrative quiescence.
    ///
    /// Three things happen, in this order:
    ///
    /// 1. **The store mutation and the distinct RestingCOMM event**, inside
    ///    f1r3node's checked `RSpace::commit_enabled_rendezvous`: the selected data are removed by store
    ///    index (highest first, so a receive taking two data from one channel
    ///    does not shift an index out from under itself), the continuation is
    ///    removed unless it is persistent, the joins are dropped, and a
    ///    distinct `RestingComm` is appended to the event log, with no
    ///    synthetic Produce or Consume introduction.
    /// 2. **The dispatch**, which is also the saturation: the continuation body
    ///    is evaluated with the matched data bound, and everything it reaches
    ///    stages. It returns at quiescence.
    /// 3. **The peek restore** (correction 2), if the fired continuation was a
    ///    peek: each non-persistent selected datum is re-produced through the
    ///    ordinary `produce` path, so it comes back carrying a freshly minted
    ///    `Produce` source exactly as `Reduce::produce_peeks` gives it.
    ///
    /// Steps 2 and 3 are f1r3node's parallel detached siblings, and their order
    /// is immaterial here: under staging both terminate in the store rather than
    /// in a rendezvous, and `E(S)` is only computed at quiescence, so no
    /// intermediate configuration is observable. Keeping them as two named steps
    /// is what will let Stage 2 treat the restore as its own branch point.
    ///
    /// Returns [`SpeculationError::NotFired`] if the rendezvous does not address
    /// this configuration — a stale index, or one enumerated against a different
    /// state.
    ///
    /// A sandbox with installed-language services then runs
    /// [`administrative_closure`](Self::administrative_closure). The settled COMMs are part of this step: they
    /// add no trace step, and the sandbox budget meters each of them.
    pub async fn fire(&self, rendezvous: Rendezvous) -> Result<FiredStep, SpeculationError> {
        let step = self.fire_step(rendezvous).await?;
        self.administrative_closure().await?;
        Ok(step)
    }

    /// The administrative closure of design report 27 section 5.1, which the
    /// report calls settle (record 14845, owner rule OQ10 (a)): fire each
    /// enabled rendezvous of these two kinds, with no trace step, until
    /// neither kind is enabled.
    ///
    /// 1. A service rendezvous: its one channel is the construct or the
    ///    pattern channel, its continuation is the installed system process,
    ///    and no other continuation waits on the channel. The closure decodes
    ///    the request and records its reply name, handle and category.
    /// 2. A confined reply: its one channel is a recorded reply name with one
    ///    datum and one linear single-bind continuation, and the name occurs
    ///    nowhere else in the store. No other process holds the name, so no
    ///    other COMM can use it, and eager firing keeps the visible traces
    ///    (model `confined_admin_closure_preserves_traces`).
    ///
    /// A reply that fails the confinement check stays an ordinary host COMM.
    /// The closure picks the first eligible rendezvous of `E(S)`, so its
    /// result is deterministic. A sandbox without services fires nothing.
    pub async fn administrative_closure(
        &self,
    ) -> Result<AdministrativeClosureReport, SpeculationError> {
        self.administrative_closure_by(|_| 0).await
    }

    /// [`administrative_closure`](Self::administrative_closure) with `pick` choosing among the eligible
    /// rendezvous, in `E(S)` order. Tests use it to fire in another order.
    pub(crate) async fn administrative_closure_by(
        &self,
        mut pick: impl FnMut(usize) -> usize,
    ) -> Result<AdministrativeClosureReport, SpeculationError> {
        let mut report = AdministrativeClosureReport::default();
        let Some(services) = self.services.as_ref() else {
            return Ok(report);
        };
        while let Some((rendezvous, request)) =
            self.next_administrative(services, &report.replies, &mut pick)?
        {
            report.replies.extend(request);
            self.fire_step(rendezvous).await?;
            report.comms += 1;
        }
        Ok(report)
    }

    /// The rendezvous that `pick` chooses among the eligible rendezvous of
    /// `E(S)`, in `E(S)` order, with the request of a service rendezvous.
    /// `None` when no rendezvous of `E(S)` is eligible.
    fn next_administrative(
        &self,
        services: &SandboxServices,
        replies: &[ServiceReply],
        pick: &mut impl FnMut(usize) -> usize,
    ) -> Result<Option<(Rendezvous, Option<ServiceReply>)>, SpeculationError> {
        let enabled = self.enabled()?;
        if enabled.is_empty() {
            return Ok(None);
        }
        let state = self.snapshot();
        let mut eligible = Vec::with_capacity(enabled.len());
        for rendezvous in enabled {
            if let Some(request) = service_request(services, &rendezvous, &state) {
                eligible.push((rendezvous, Some(request)));
            } else if is_confined_reply(&rendezvous, replies, &state) {
                eligible.push((rendezvous, None));
            }
        }
        if eligible.is_empty() {
            return Ok(None);
        }
        let chosen = pick(eligible.len()) % eligible.len();
        Ok(Some(eligible.swap_remove(chosen)))
    }

    /// One checked COMM with its dispatch and its peek restore: the body of
    /// [`fire`](Self::fire) before the administrative closure.
    async fn fire_step(&self, rendezvous: Rendezvous) -> Result<FiredStep, SpeculationError> {
        let name = RendezvousName::of(&rendezvous);
        let persistent = rendezvous.continuation.persist;
        let peek = !rendezvous.continuation.peeks.is_empty();

        // (1) Checked CostV2 resting commit. Only a sandbox built by the trusted
        // standalone constructors has a CostV2 space, and only
        // `fund_from_standalone` sets the RestingCOMM bit. Legacy and consensus
        // contexts have neither and cannot select this event through a guest
        // payload.
        if !self.standalone {
            return Err(SpeculationError::Bootstrap(
                "resting rendezvous requires a standalone CostV2 sandbox".into(),
            ));
        }
        let budget = self.runtime.cost();
        if !budget.standalone_resting_comm_enabled() || budget.native_execution_active() {
            return Err(SpeculationError::Bootstrap(
                "resting rendezvous lacks local accounting authority".into(),
            ));
        }
        // RSpace invokes its observer before atomic retirement. The scope
        // makes that checked, domain-separated Resting identity reserve one
        // sandbox COMM unit, which host charge-back later mirrors exactly.
        let scope = budget.enter_comm_accounting_scope();
        let result = self.inner.commit_enabled_rendezvous(&rendezvous).await;
        drop(scope);
        let (continuation, results) = match result {
            Ok(Some(fired)) => fired,
            Ok(None) => return Err(SpeculationError::NotFired),
            Err(RSpaceError::ProduceCommitDenied) => {
                return Err(match self.guard_refusals.decider_gap_error() {
                    Some(error) => SpeculationError::Interpreter(error),
                    None => SpeculationError::Space(RSpaceError::ProduceCommitDenied),
                });
            },
            Err(error) => return Err(SpeculationError::Space(error)),
        };

        let mut payloads = Vec::with_capacity(results.len());
        payloads.extend(results.iter().map(|result| result.matched_datum.clone()));

        // (2) dispatch, which saturates.
        let system_process = self.dispatch(continuation.continuation, payloads).await?;

        // (3) the peek restore — the second stratum.
        let peek_restores = match peek {
            true => self.stage_peek_restores(&results).await?,
            false => 0,
        };

        Ok(FiredStep {
            name,
            persistent,
            peek,
            peek_restores,
            system_process,
        })
    }

    /// Resume a truncated branch: install its retained configuration and hand
    /// back the trace that produced it, so a driver can continue appending to
    /// the same trace.
    ///
    /// Resumption is bounded by the sandbox's remaining token budget and by
    /// nothing else. Because the handle carries the whole `HotStoreState`, the
    /// resumed branch mints the same unforgeable names the truncated one would
    /// have: every datum's `Blake2b512Random` and every continuation's source
    /// survive the round trip, which a reified process could not have preserved.
    pub async fn resume(
        &self,
        branch: ResumableBranch,
    ) -> Result<ReductionTrace, SpeculationError> {
        self.load(branch.state).await?;
        Ok(branch.trace)
    }

    /// Drive ONE trace for at most `steps` stratified steps, letting `choose`
    /// pick a member of `E(S)` at each fork.
    ///
    /// Branching is pinned to 1 by construction: `choose` returns one index, so
    /// exactly one successor is explored. A Stage 2 search drives this once per
    /// branch, parking each [`BranchOutcome::Truncated`] handle and resuming the
    /// ones it keeps.
    ///
    /// `choose` receives the whole of `E(S)` and returns an index into it. An
    /// index out of range is a caller bug and is reported as
    /// [`SpeculationError::NotFired`] rather than silently clamped, because
    /// clamping would substitute a different rendezvous for the one named.
    ///
    /// The three outcomes are exactly the module header's table:
    /// empty `E(S)` ⇒ quiescent, `steps` exhausted with `E(S)` non-empty ⇒
    /// truncated and resumable, an error ⇒ aborted. Running out of phlogistons
    /// arrives as an abort, which is correct: the deploy could not afford the
    /// exploration.
    pub async fn run_trace(
        &self,
        steps: usize,
        mut choose: impl FnMut(&[Rendezvous]) -> usize,
    ) -> BranchOutcome {
        let initial = match delivery::reify(&self.snapshot()) {
            Ok(process) => process,
            Err(error) => {
                return BranchOutcome::Aborted {
                    trace: ReductionTrace::empty(),
                    error: SpeculationError::Bootstrap(format!(
                        "initial trace configuration could not be reified: {error}"
                    )),
                };
            },
        };
        let mut trace = ReductionTrace::from_process(initial);
        for _ in 0..steps {
            let enabled = match self.enabled() {
                Ok(enabled) => enabled,
                Err(error) => return BranchOutcome::Aborted { trace, error },
            };
            if enabled.is_empty() {
                return BranchOutcome::Quiescent { state: self.snapshot(), trace };
            }
            let index = choose(&enabled);
            if index >= enabled.len() {
                return BranchOutcome::Aborted { trace, error: SpeculationError::NotFired };
            }
            match self.fire(enabled[index].clone()).await {
                Ok(step) => {
                    let result = match delivery::reify(&self.snapshot()) {
                        Ok(process) => process,
                        Err(error) => {
                            return BranchOutcome::Aborted {
                                trace,
                                error: SpeculationError::Bootstrap(format!(
                                    "trace configuration could not be reified: {error}"
                                )),
                            };
                        },
                    };
                    trace = trace.extend(step.name, result);
                },
                Err(error) => return BranchOutcome::Aborted { trace, error },
            }
        }

        // The bound ran out. Quiescent or truncated is decided by whether
        // anything is still enabled — NOT by whether the bound was reached, so a
        // branch that happens to finish on its last allotted step is reported as
        // the completed evaluation it is.
        let frontier = match self.enabled() {
            Ok(enabled) => enabled.len(),
            Err(error) => return BranchOutcome::Aborted { trace, error },
        };
        let state = self.snapshot();
        match frontier {
            0 => BranchOutcome::Quiescent { state, trace },
            _ => BranchOutcome::Truncated(ResumableBranch { state, guest: None, trace, frontier }),
        }
    }

    /// Restore the data a peek's COMM removed, as `Reduce::produce_peeks` does:
    /// one fresh, non-persistent `produce` of the **removed** payload per
    /// non-persistent selected datum.
    ///
    /// The restored datum is NOT the one that left. Its `Produce` source is
    /// minted anew from (channel, payload, persistence), which is why a peek is
    /// two strata rather than a read: a trace that names the pre-peek datum does
    /// not name the post-peek one, even though they carry the same payload.
    ///
    /// Returns how many were restored. Public and separately callable so a Stage
    /// 2 driver can treat the restore as its own branch point.
    pub async fn stage_peek_restores(
        &self,
        results: &[rspace_plus_plus::rspace::rspace_interface::RSpaceResult<
            Par,
            ListParWithRandom,
        >],
    ) -> Result<usize, SpeculationError> {
        let mut restored = 0usize;
        for result in results.iter().filter(|result| !result.persistent) {
            self.staged
                .produce(result.channel.clone(), result.removed_datum.clone(), false)
                .await?;
            restored += 1;
        }
        Ok(restored)
    }

    /// Evaluate a fired continuation. Returns whether it was a system process.
    ///
    /// See the module header for why this is spelled out rather than delegated
    /// to `Reduce::continue_consume_process`, and why the `ParBody` arm uses
    /// `eval` where `RholangAndScalaDispatcher::dispatch` uses `eval_with_path`.
    async fn dispatch(
        &self,
        continuation: TaggedContinuation,
        payloads: Vec<ListParWithRandom>,
    ) -> Result<bool, SpeculationError> {
        match &continuation.tagged_cont {
            Some(TaggedCont::ParBody(body_with_random)) => {
                // `dispatch.rs`'s `ParBody` arm, verbatim except for `eval`.
                let environment = build_env(payloads.clone());
                let mut randoms = Vec::with_capacity(payloads.len() + 1);
                randoms.push(Blake2b512Random::from_bytes(&body_with_random.random_state));
                randoms.extend(
                    payloads
                        .iter()
                        .map(|payload| Blake2b512Random::from_bytes(&payload.random_state)),
                );
                let body = body_with_random.body.clone().unwrap_or_default();
                self.runtime
                    .reducer
                    .eval(body, &environment, Blake2b512Random::merge(randoms))
                    .await?;
                Ok(false)
            },
            Some(TaggedCont::ScalaBodyRef(_)) => {
                // A system process. The dispatch table's functions are plain
                // async fns — they do not spawn onto a completion driver — so
                // this arm is reached through f1r3node's dispatcher unchanged.
                // `path` is display-only and is ignored on this arm.
                self.runtime
                    .reducer
                    .dispatcher
                    // The reduction coordinate is display-only and is ignored
                    // on this arm. Spelled `Default::default()` rather than
                    // `SmallVec::new()` so this crate does not need a
                    // `smallvec` dependency of its own — the type comes from
                    // f1r3node's signature, which is the only place it should
                    // be pinned.
                    .dispatch(
                        continuation.clone(),
                        payloads,
                        false,
                        Vec::new(),
                        Default::default(),
                    )
                    .await?;
                Ok(true)
            },
            // `TaggedContinuation { tagged_cont: None }` is `dispatch`'s `Skip`.
            None => Ok(false),
        }
    }
}

// ══════════════════════════════════════════════════════════════════════════
// The administrative closure (design report 27 section 5.1)
// ══════════════════════════════════════════════════════════════════════════

/// The request of `rendezvous` when it is a service rendezvous: its one
/// channel is the construct or the pattern channel, its continuation is the
/// installed system process, and no other continuation waits on the channel.
/// A request that does not decode is no service rendezvous: it stays a host
/// COMM, and the service refuses it when the branch fires it.
fn service_request(
    services: &SandboxServices,
    rendezvous: &Rendezvous,
    state: &SpeculativeState,
) -> Option<ServiceReply> {
    let [channel] = rendezvous.channels.as_slice() else {
        return None;
    };
    let construct = *channel == services.construct;
    if !(construct || *channel == services.pattern)
        || !matches!(
            rendezvous.continuation.continuation.tagged_cont,
            Some(TaggedCont::ScalaBodyRef(_))
        )
        || user_waiting(state, channel) != 0
    {
        return None;
    }
    let [candidate] = rendezvous.data_candidates.as_slice() else {
        return None;
    };
    let [request] = candidate.removed_datum.pars.as_slice() else {
        return None;
    };
    if construct {
        let call = crate::language_install::decode_flt_construct_call(request).ok()?;
        Some(ServiceReply {
            reply: call.reply,
            handle: call.handle,
            category: call.category,
        })
    } else {
        let call = crate::language_install::decode_flt_pattern_call(request).ok()?;
        Some(ServiceReply {
            reply: call.reply,
            handle: call.handle,
            category: call.category,
        })
    }
}

/// Whether `rendezvous` is a confined reply: its one channel is a recorded
/// reply name with one datum and one linear single-bind continuation, and the
/// name occurs nowhere else in the store.
fn is_confined_reply(
    rendezvous: &Rendezvous,
    replies: &[ServiceReply],
    state: &SpeculativeState,
) -> bool {
    let [channel] = rendezvous.channels.as_slice() else {
        return false;
    };
    let continuation = &rendezvous.continuation;
    replies.iter().any(|reply| reply.reply == *channel)
        // Only a private name can be confined: a program can compute a
        // public name at run time, so the store search below cannot find
        // every holder of it.
        && crate::language_install::single_private_name_id_ignoring_cache(channel).is_some()
        && !continuation.persist
        && continuation.peeks.is_empty()
        && continuation.patterns.len() == 1
        && rendezvous.data_candidates.len() == 1
        && state.data[shard_of(channel)]
            .get(channel)
            .map_or(0, Vec::len)
            == 1
        && user_waiting(state, channel) == 1
        && !name_occurs_elsewhere(state, channel)
}

/// The continuations of the program, not the installed system processes,
/// that wait on `channel` alone.
fn user_waiting(state: &SpeculativeState, channel: &Par) -> usize {
    let group = vec![channel.clone()];
    state.continuations[shard_of(&group)]
        .get(&group)
        .map_or(0, Vec::len)
}

/// Whether the store holds `name` anywhere but as the channel of its one
/// datum and of its one waiting continuation: in a datum, a continuation
/// pattern or body, another channel or a join. A term that the visitor
/// cannot read counts as an occurrence, so the check fails closed.
fn name_occurs_elsewhere(state: &SpeculativeState, name: &Par) -> bool {
    let mentions = |par: &Par| {
        let mut found = false;
        let read = visit_canonical_par_tree(par, |node| {
            found |= node
                .unforgeables
                .iter()
                .any(|unforgeable| name.unforgeables.contains(unforgeable));
        });
        found || read.is_err()
    };
    let group = vec![name.clone()];
    for (channel, data) in state.data.iter().flat_map(|shard| shard.iter()) {
        if (channel != name && mentions(channel))
            || data
                .iter()
                .any(|datum| datum.a.pars.iter().any(|par| mentions(par)))
        {
            return true;
        }
    }
    for (channels, waiting) in state.continuations.iter().flat_map(|shard| shard.iter()) {
        if *channels != group && channels.iter().any(|channel| mentions(channel)) {
            return true;
        }
        for continuation in waiting {
            let body = match &continuation.continuation.tagged_cont {
                Some(TaggedCont::ParBody(body)) => body.body.as_ref(),
                _ => None,
            };
            if continuation
                .patterns
                .iter()
                .flat_map(|pattern| pattern.patterns.iter())
                .any(|par| mentions(par))
                || body.is_some_and(|par| mentions(par))
            {
                return true;
            }
        }
    }
    state
        .joins
        .iter()
        .flat_map(|shard| shard.iter())
        .any(|(channel, joins)| {
            (channel != name && mentions(channel))
                || joins
                    .iter()
                    .any(|join| *join != group && join.iter().any(|par| mentions(par)))
        })
}

/// Tests of the administrative closure (record 14845).
#[cfg(test)]
mod administrative_closure_tests;

// ══════════════════════════════════════════════════════════════════════════
// State comparison
// ══════════════════════════════════════════════════════════════════════════

/// `state` with every empty entry dropped.
///
/// ★ A read materialises an entry: `HotStore::get_data` on a channel with no
/// data inserts an empty vector (the history-fill path), and
/// `remove_matched_datum_and_join` leaves an empty joins vector behind. So the
/// **number of channels** in a `HotStoreState` is not a meaningful observable —
/// two configurations that differ only in which channels have been *looked at*
/// are the same configuration.
///
/// Every comparison of two configurations must canonicalise first. This is that
/// canonicalisation: drop empty `data`, `continuations`, `joins` and
/// `installed_joins` entries. `installed_continuations` holds a single
/// continuation per key rather than a vector and cannot be empty.
pub fn canonicalize(state: &SpeculativeState) -> SpeculativeState {
    let mut canonical = SpeculativeState::default();
    for (target, source) in canonical.data.iter_mut().zip(state.data.iter()) {
        target.extend(
            source
                .iter()
                .filter(|(_, data)| !data.is_empty())
                .map(|(key, data)| (key.clone(), data.clone())),
        );
    }
    for (target, source) in canonical
        .continuations
        .iter_mut()
        .zip(state.continuations.iter())
    {
        target.extend(
            source
                .iter()
                .filter(|(_, continuations)| !continuations.is_empty())
                .map(|(key, continuations)| (key.clone(), continuations.clone())),
        );
    }
    for (target, source) in canonical.joins.iter_mut().zip(state.joins.iter()) {
        target.extend(
            source
                .iter()
                .filter(|(_, joins)| !joins.is_empty())
                .map(|(key, joins)| (key.clone(), joins.clone())),
        );
    }
    for (target, source) in canonical
        .installed_joins
        .iter_mut()
        .zip(state.installed_joins.iter())
    {
        target.extend(
            source
                .iter()
                .filter(|(_, joins)| !joins.is_empty())
                .map(|(key, joins)| (key.clone(), joins.clone())),
        );
    }
    canonical.installed_continuations = state.installed_continuations.clone();
    canonical
}

/// A stable, order-independent fingerprint of a configuration's **program
/// content** — the data resting on each channel and the continuations waiting on
/// each channel group, keyed by content hash.
///
/// This is the observable two configurations are compared on. It is built from
/// content hashes (`Datum::source`, `WaitingContinuation::source`) rather than
/// from encoded `Par`s, so it is exactly as discriminating as the tuplespace's
/// own identity notion and no more; and it is sorted, so `HashMap` iteration
/// order cannot leak into a comparison.
///
/// Installed (system) continuations are excluded: they are the runtime's, not
/// the program's, and they are identical in every sandbox by construction
/// (correction 4).
pub fn content_fingerprint(state: &SpeculativeState) -> Vec<String> {
    let canonical = canonicalize(state);
    let mut lines: Vec<String> = Vec::new();

    for (channel, data) in canonical.data.iter().flat_map(|shard| shard.iter()) {
        let mut sources: Vec<String> = Vec::with_capacity(data.len());
        sources.extend(data.iter().map(|datum| {
            format!(
                "{}:{}",
                hex(&datum.source.hash.bytes()),
                match datum.persist {
                    true => "persistent",
                    false => "linear",
                }
            )
        }));
        sources.sort();
        lines.push(format!(
            "data {} => [{}]",
            hex(&Blake2b256Hash::new(&protobuf_bytes(channel)).bytes()),
            sources.join(", ")
        ));
    }

    for (channels, continuations) in canonical
        .continuations
        .iter()
        .flat_map(|shard| shard.iter())
    {
        let mut sources: Vec<String> = Vec::with_capacity(continuations.len());
        sources.extend(continuations.iter().map(|waiting| {
            format!(
                "{}:{}{}",
                hex(&waiting.source.hash.bytes()),
                match waiting.persist {
                    true => "persistent",
                    false => "linear",
                },
                match waiting.peeks.is_empty() {
                    true => "",
                    false => "+peek",
                }
            )
        }));
        sources.sort();
        let mut group: Vec<String> = Vec::with_capacity(channels.len());
        group.extend(
            channels
                .iter()
                .map(|channel| hex(&Blake2b256Hash::new(&protobuf_bytes(channel)).bytes())),
        );
        lines.push(format!("cont [{}] => [{}]", group.join(" & "), sources.join(", ")));
    }

    lines.sort();
    lines
}

/// The exact [`content_fingerprint`] equivalence, retained as one 32-byte key.
///
/// This is the search/visited representation. It excludes empty materialised
/// buckets and installed system continuations exactly as the human-readable
/// fingerprint does, sorts the same channel and per-channel multisets, and
/// length-frames every component before hashing. It therefore changes only
/// representation and allocation cost, never which configurations compare
/// equal.
pub fn content_fingerprint_digest(state: &SpeculativeState) -> Blake2b256Hash {
    let mut lines: Vec<Vec<u8>> = Vec::new();

    for (channel, data) in state
        .data
        .iter()
        .flat_map(|shard| shard.iter())
        .filter(|(_, data)| !data.is_empty())
    {
        let mut records: Vec<[u8; 33]> = Vec::with_capacity(data.len());
        for datum in data {
            let mut record = [0u8; 33];
            record[..32].copy_from_slice(&datum.source.hash.bytes());
            record[32] = u8::from(datum.persist);
            records.push(record);
        }
        records.sort_unstable();

        let channel_body = protobuf_bytes(channel);
        let mut line = Vec::with_capacity(1 + 8 + channel_body.len() + 8 + 33 * records.len());
        line.push(b'd');
        line.extend_from_slice(&(channel_body.len() as u64).to_le_bytes());
        line.extend_from_slice(&channel_body);
        line.extend_from_slice(&(records.len() as u64).to_le_bytes());
        for record in records {
            line.extend_from_slice(&record);
        }
        lines.push(line);
    }

    for (channels, continuations) in state
        .continuations
        .iter()
        .flat_map(|shard| shard.iter())
        .filter(|(_, continuations)| !continuations.is_empty())
    {
        let mut records: Vec<[u8; 34]> = Vec::with_capacity(continuations.len());
        for waiting in continuations {
            let mut record = [0u8; 34];
            record[..32].copy_from_slice(&waiting.source.hash.bytes());
            record[32] = u8::from(waiting.persist);
            record[33] = u8::from(!waiting.peeks.is_empty());
            records.push(record);
        }
        records.sort_unstable();

        let mut line = Vec::new();
        line.push(b'c');
        line.extend_from_slice(&(channels.len() as u64).to_le_bytes());
        for channel in channels {
            let body = protobuf_bytes(channel);
            line.extend_from_slice(&(body.len() as u64).to_le_bytes());
            line.extend_from_slice(&body);
        }
        line.extend_from_slice(&(records.len() as u64).to_le_bytes());
        for record in records {
            line.extend_from_slice(&record);
        }
        lines.push(line);
    }

    lines.sort_unstable();
    let total = lines.iter().map(|line| 8 + line.len()).sum();
    let mut bytes = Vec::with_capacity(total);
    for line in lines {
        bytes.extend_from_slice(&(line.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&line);
    }
    Blake2b256Hash::new(&bytes)
}

fn protobuf_bytes(par: &Par) -> Vec<u8> {
    use prost::Message;
    par.encode_to_vec()
}

fn hex(bytes: &[u8]) -> String {
    let mut rendered = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        rendered.push_str(&format!("{byte:02x}"));
    }
    rendered
}

#[cfg(test)]
pub(crate) mod publication_tests {
    use super::*;
    use models::rust::utils::{new_freevar_par, new_gint_par, new_gstring_par};

    #[tokio::test]
    async fn standalone_constructor_selects_only_a_local_cost_v2_sandbox() {
        let legacy = SpeculativeSandbox::new().await.expect("legacy sandbox");
        assert_eq!(legacy.inner.codec_epoch(), EventCodecEpoch::Legacy);
        assert!(!legacy.standalone);

        let local = SpeculativeSandbox::new_standalone()
            .await
            .expect("standalone sandbox");
        assert_eq!(local.inner.codec_epoch(), EventCodecEpoch::CostV2);
        assert!(local.standalone);
    }

    #[tokio::test]
    async fn resting_comm_authority_comes_only_from_standalone_funding() {
        let host = RuntimeBudget::new(Cost::create(1_000_000, "authority test host"));
        let legacy = SpeculativeSandbox::new().await.expect("legacy sandbox");
        assert!(legacy.fund_from_standalone(&host).is_err());
        assert!(!legacy.runtime.cost().standalone_resting_comm_enabled());

        let local = SpeculativeSandbox::new_standalone()
            .await
            .expect("standalone sandbox");
        assert!(
            !local.runtime.cost().standalone_resting_comm_enabled(),
            "construction grants nothing"
        );
        local
            .fund_from_standalone(&host)
            .expect("fund local sandbox");
        assert!(local.runtime.cost().standalone_resting_comm_enabled());
        local.fund_from(&host);
        assert!(
            !local.runtime.cost().standalone_resting_comm_enabled(),
            "re-funding clears the authority"
        );
    }

    #[test]
    fn standalone_funding_preserves_local_authority_origin() {
        use proptest::prelude::*;
        use proptest::test_runner::{Config, TestRunner};

        let tokio = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .expect("standalone funding test runtime");
        TestRunner::new(Config::with_cases(64))
            .run(
                &(0_i64..1_000_001, prop::collection::vec(any::<bool>(), 1..17)),
                |(funding, transitions)| {
                    tokio.block_on(async {
                        let host = RuntimeBudget::new(Cost::create(funding, "authority property"));
                        let available = host.remaining();
                        let signature = host.signature();
                        let ordinary = SpeculativeSandbox::new().await.expect("ordinary sandbox");
                        let local = SpeculativeSandbox::new_standalone()
                            .await
                            .expect("local sandbox");
                        prop_assert_eq!(ordinary.inner.codec_epoch(), EventCodecEpoch::Legacy);
                        prop_assert_eq!(local.inner.codec_epoch(), EventCodecEpoch::CostV2);
                        prop_assert!(!ordinary.runtime.cost().standalone_resting_comm_enabled());
                        prop_assert!(!local.runtime.cost().standalone_resting_comm_enabled());

                        for grant_local in transitions {
                            prop_assert!(ordinary.fund_from_standalone(&host).is_err());
                            prop_assert!(!ordinary
                                .runtime
                                .cost()
                                .standalone_resting_comm_enabled());
                            prop_assert_eq!(ordinary.fund_from(&host), available.clone());
                            let funded = if grant_local {
                                local
                                    .fund_from_standalone(&host)
                                    .expect("local authority grant")
                            } else {
                                local.fund_from(&host)
                            };
                            prop_assert_eq!(funded, available.clone());
                            prop_assert_eq!(
                                local.runtime.cost().standalone_resting_comm_enabled(),
                                grant_local
                            );
                            prop_assert_eq!(local.runtime.cost().remaining().value, funding);
                            prop_assert_eq!(host.remaining(), available.clone());
                            prop_assert_eq!(host.signature(), signature.clone());
                        }

                        local
                            .fund_from_standalone(&host)
                            .expect("final local authority grant");
                        prop_assert!(local.runtime.cost().standalone_resting_comm_enabled());
                        local.fund_from(&host);
                        prop_assert!(!local.runtime.cost().standalone_resting_comm_enabled());
                        prop_assert_eq!(host.remaining(), available);
                        prop_assert_eq!(host.signature(), signature);
                        Ok(())
                    })
                },
            )
            .expect("standalone authority property");
    }

    pub(crate) struct TestGuard(pub bool);

    impl ProduceCommitGuard for TestGuard {
        fn with_commit(&self, commit: Box<dyn FnOnce() + '_>) -> Result<(), RSpaceError> {
            if !self.0 {
                return Err(RSpaceError::ProduceCommitDenied);
            }
            commit();
            Ok(())
        }
    }

    async fn new_space_for_epoch(epoch: EventCodecEpoch) -> Space {
        let mut manager = InMemoryStoreManager::new();
        let stores = manager.r_space_stores().await.expect("publication stores");
        Space::create_for_epoch(epoch, stores, Arc::new(Box::new(SubstrateGuardMatcher::new())))
            .expect("publication space")
    }

    pub(crate) async fn new_space() -> Space {
        new_space_for_epoch(EventCodecEpoch::Legacy).await
    }

    #[tokio::test]
    async fn staged_sources_match_live_codec_epoch_for_produce_and_consume() {
        for epoch in [EventCodecEpoch::Legacy, EventCodecEpoch::CostV1, EventCodecEpoch::CostV2] {
            let staged = StagedSpace::new(new_space_for_epoch(epoch).await);
            assert_eq!(staged.codec_epoch(), epoch);
            let channel = new_gstring_par("staged-epoch".to_owned(), Vec::new(), false);
            let data = ListParWithRandom {
                pars: vec![new_gint_par(42, Vec::new(), false)],
                random_state: vec![7; 32],
                ..ListParWithRandom::default()
            };
            let patterns = vec![BindPattern {
                patterns: vec![new_freevar_par(0, Vec::new())],
                remainder: None,
                free_count: 1,
            }];
            let continuation = TaggedContinuation {
                tagged_cont: Some(TaggedCont::ScalaBodyRef(777)),
                guard: None,
                cost_authority: None,
            };
            let channels = vec![channel.clone()];
            let expected_produce =
                Produce::create_for_epoch(epoch, &channel, &data, true).expect("produce identity");
            let expected_consume = WaitingContinuation::create_for_epoch(
                epoch,
                &channels,
                &patterns,
                &continuation,
                false,
                BTreeSet::new(),
            )
            .expect("consume identity");

            assert!(staged
                .consume(channels.clone(), patterns, continuation, false, BTreeSet::new())
                .await
                .expect("stage consume")
                .is_none());
            assert!(staged
                .produce(channel.clone(), data, true)
                .await
                .expect("stage produce")
                .is_none());
            let stored = staged.get_data(&channel).await.expect("stored datum");
            assert_eq!(stored.len(), 1);
            assert_eq!(stored[0].source.hash, expected_produce.hash);
            assert_eq!(stored[0].source.channel_hash, expected_produce.channel_hash);
            let waiting = staged
                .get_waiting_continuations(channels)
                .await
                .expect("stored continuation");
            assert_eq!(waiting.len(), 1);
            assert_eq!(waiting[0].source, expected_consume.source);
            assert!(staged.take_event_log().await.is_empty());
        }
    }

    #[tokio::test]
    async fn publication_staging_refuses_atomically_and_never_fires_comm() {
        for persistent in [false, true] {
            let staged = StagedSpace::new(new_space().await);
            let channel = new_gstring_par("publication".to_owned(), Vec::new(), false);
            let data = ListParWithRandom {
                pars: vec![new_gint_par(42, Vec::new(), false)],
                random_state: vec![7; 32],
                ..ListParWithRandom::default()
            };
            staged
                .consume(
                    vec![channel.clone()],
                    vec![BindPattern {
                        patterns: vec![new_freevar_par(0, Vec::new())],
                        remainder: None,
                        free_count: 1,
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
                .expect("stage waiting receiver");
            let result = staged
                .produce_guarded(channel.clone(), data.clone(), persistent, &TestGuard(false))
                .await;
            assert_eq!(result.expect_err("refused staging"), RSpaceError::ProduceCommitDenied);
            assert_eq!(staged.staged_produces(), 0);
            assert!(staged
                .get_data(&channel)
                .await
                .expect("staged read")
                .is_empty());
            assert_eq!(
                staged
                    .get_waiting_continuations(vec![channel.clone()])
                    .await
                    .expect("staged waiting read")
                    .len(),
                1
            );
            assert!(staged
                .produce_guarded(channel.clone(), data.clone(), persistent, &TestGuard(true))
                .await
                .expect("authorized staging")
                .is_none());
            assert_eq!(staged.staged_produces(), 1);
            let stored = staged.get_data(&channel).await.expect("staged read");
            assert_eq!(stored.len(), 1);
            assert_eq!(*stored[0].a, data);
            assert_eq!(stored[0].persist, persistent);
            assert_eq!(
                staged
                    .get_waiting_continuations(vec![channel])
                    .await
                    .expect("staged waiting read")
                    .len(),
                1
            );
            assert!(staged.take_event_log().await.is_empty());
        }
    }
}

#[cfg(test)]
mod reduction_trace_tests {
    use super::*;
    use models::rust::utils::new_gint_par;
    use proptest::prelude::*;
    use prost::Message;

    fn name(index: usize) -> RendezvousName {
        RendezvousName {
            consume: Blake2b256Hash::new(&(index as u64).to_le_bytes()),
            data: Vec::new(),
            continuation_index: index as i32,
            datum_indices: Vec::new(),
        }
    }

    #[test]
    fn trace_materialisation_is_the_full_process_path() {
        let input = new_gint_par(0, Vec::new(), false);
        let initial = new_gint_par(1, Vec::new(), false);
        let first = new_gint_par(2, Vec::new(), false);
        let second = new_gint_par(3, Vec::new(), false);
        let trace = ReductionTrace::from_input_and_configuration(input.clone(), initial.clone())
            .extend(name(0), first.clone())
            .extend(name(1), second.clone());

        assert_eq!(trace.len(), 2, "the bound counts COMM transitions");
        assert_eq!(trace.processes(), vec![input, initial, first, second]);
        assert_eq!(trace.rendezvous_names(), vec![name(0), name(1)]);
        assert_eq!(trace.public_nodes(), trace.processes(), "host-only public bytes are unchanged");
        let host_prefix = ReductionTrace::from_input_and_configuration(
            new_gint_par(0, Vec::new(), false),
            new_gint_par(1, Vec::new(), false),
        );
        let expected = trace_extend_digest(
            &trace_extend_digest(&host_prefix.digest(), &new_gint_par(2, Vec::new(), false)),
            &new_gint_par(3, Vec::new(), false),
        );
        assert_eq!(trace.digest(), expected, "host digest folding stays byte-for-byte intact");
    }

    fn guest(proof: u8) -> GuestRewriteIdentity {
        GuestRewriteIdentity::new(
            vec![0, 2],
            [3; 32],
            [4; 32],
            proof as u64,
            new_gint_par(i64::from(proof), Vec::new(), false),
        )
    }

    #[test]
    fn distinct_guest_proofs_of_one_target_have_distinct_public_paths_and_handles() {
        let terminal = new_gint_par(7, Vec::new(), false);
        let root = ReductionTrace::from_input_and_configuration(
            new_gint_par(0, Vec::new(), false),
            new_gint_par(1, Vec::new(), false),
        );
        let first = root.extend_guest(guest(10), terminal.clone());
        let second = root.extend_guest(guest(11), terminal.clone());
        assert_eq!(first.processes(), second.processes(), "the target is intentionally equal");
        assert_ne!(first, second, "typed proof identity survives process equality");
        assert_ne!(
            first.digest(),
            second.digest(),
            "guest proof material enters a separate digest domain"
        );
        assert_ne!(
            first
                .public_nodes()
                .iter()
                .map(Message::encode_to_vec)
                .collect::<Vec<_>>(),
            second
                .public_nodes()
                .iter()
                .map(Message::encode_to_vec)
                .collect::<Vec<_>>(),
        );
        assert_eq!(first.public_nodes().last(), Some(&terminal));
        assert_eq!(second.public_nodes().last(), Some(&terminal));
        assert_eq!(first.public_nodes().len(), first.processes().len() + 1);
        assert!(matches!(
            first.public_trace_nodes().as_slice(),
            [PublicTraceNode::Configuration(_), PublicTraceNode::Configuration(_),
             PublicTraceNode::GuestProofMarker(proof), PublicTraceNode::Configuration(_)]
                if proof == &guest(10)
        ));
        let joined = root
            .concatenate(
                &ReductionTrace::from_process(new_gint_par(1, Vec::new(), false))
                    .extend_guest(guest(10), terminal),
            )
            .expect("matching boundary");
        assert_eq!(joined, first, "resumption retains the guest proof edge");
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(128))]

        /// Executable extraction of the selected-edge and process-path laws
        /// in InstalledLookaheadEveryTrace.v. Each generated edge extends the
        /// immutable prefix by exactly its selected successor; a guest edge
        /// also inserts exactly one proof marker before that successor.
        #[test]
        fn generated_mixed_trace_preserves_every_edge_and_terminal_state(
            steps in proptest::collection::vec((any::<bool>(), any::<i16>()), 0..64),
        ) {
            let input = new_gint_par(0, Vec::new(), false);
            let saturated = new_gint_par(1, Vec::new(), false);
            let mut trace = ReductionTrace::from_input_and_configuration(input, saturated);
            let mut guest_count = 0;

            for (index, (is_guest, value)) in steps.iter().enumerate() {
                let before_processes = trace.processes();
                let before_public = trace.public_trace_nodes();
                let successor = new_gint_par(i64::from(*value), Vec::new(), false);
                if *is_guest {
                    guest_count += 1;
                    let proof = GuestRewriteIdentity::top_level_expr(
                        0,
                        [3; 32],
                        [4; 32],
                        index as u64,
                        new_gint_par(index as i64, Vec::new(), false),
                    );
                    trace = trace.extend_guest(proof.clone(), successor.clone());
                    let nodes = trace.public_trace_nodes();
                    prop_assert_eq!(&nodes[..before_public.len()], before_public.as_slice());
                    prop_assert_eq!(nodes.get(before_public.len()),
                        Some(&PublicTraceNode::GuestProofMarker(proof)));
                    prop_assert_eq!(nodes.last(),
                        Some(&PublicTraceNode::Configuration(successor.clone())));
                } else {
                    trace = trace.extend(name(index), successor.clone());
                    let nodes = trace.public_trace_nodes();
                    prop_assert_eq!(&nodes[..before_public.len()], before_public.as_slice());
                    prop_assert_eq!(nodes.last(),
                        Some(&PublicTraceNode::Configuration(successor.clone())));
                }
                let processes = trace.processes();
                prop_assert_eq!(&processes[..before_processes.len()], before_processes.as_slice());
                prop_assert_eq!(processes.last(), Some(&successor));
                prop_assert_eq!(processes.len(), 3 + index);
            }

            prop_assert_eq!(trace.len(), steps.len());
            prop_assert_eq!(trace.processes().len(), 2 + steps.len());
            prop_assert_eq!(trace.public_trace_nodes().len(), 2 + steps.len() + guest_count);
        }

        /// Host-only paths retain the exact legacy public process sequence.
        #[test]
        fn generated_host_only_trace_preserves_legacy_public_path(
            values in proptest::collection::vec(any::<i16>(), 0..64),
        ) {
            let mut trace = ReductionTrace::from_input_and_configuration(
                new_gint_par(0, Vec::new(), false),
                new_gint_par(1, Vec::new(), false),
            );
            for (index, value) in values.iter().enumerate() {
                trace = trace.extend(
                    name(index),
                    new_gint_par(i64::from(*value), Vec::new(), false),
                );
            }
            prop_assert_eq!(trace.public_nodes(), trace.processes());
        }

        /// Equal terminal processes do not collapse two checked proof paths.
        /// Digest uniqueness is a cryptographic assumption, so this property
        /// asserts the exact typed and public nodes rather than hash inequality.
        #[test]
        fn generated_equal_target_proofs_remain_distinct(
            ordinal in 0u64..1_000_000,
            value in any::<i16>(),
        ) {
            let root = ReductionTrace::from_input_and_configuration(
                new_gint_par(0, Vec::new(), false),
                new_gint_par(1, Vec::new(), false),
            );
            let target = new_gint_par(i64::from(value), Vec::new(), false);
            let receipt = new_gint_par(17, Vec::new(), false);
            let first = root.extend_guest(
                GuestRewriteIdentity::top_level_expr(
                    0, [3; 32], [4; 32], ordinal, receipt.clone(),
                ),
                target.clone(),
            );
            let second = root.extend_guest(
                GuestRewriteIdentity::top_level_expr(
                    0, [3; 32], [4; 32], ordinal + 1, receipt,
                ),
                target,
            );
            prop_assert_eq!(first.processes(), second.processes());
            prop_assert_ne!(first.public_trace_nodes(), second.public_trace_nodes());
            prop_assert_ne!(first.public_nodes(), second.public_nodes());
        }
    }

    #[test]
    fn deep_shared_trace_drop_is_iterative() {
        const DEPTH: usize = 20_000;
        let result = new_gint_par(1, Vec::new(), false);
        let mut trace = ReductionTrace::from_process(Par::default());
        for index in 0..DEPTH {
            trace = trace.extend(name(index), result.clone());
        }
        let shared = trace.clone();
        assert!(Arc::ptr_eq(
            trace.tail.as_ref().expect("non-empty tail"),
            shared.tail.as_ref().expect("non-empty tail"),
        ));
        std::mem::drop(trace);
        assert_eq!(shared.len(), DEPTH);
        // The final owner releases 20,000 links here. A derived Arc-list Drop
        // would recurse through them; ReductionTrace::drop unwraps in a loop.
        std::mem::drop(shared);
    }
}

// ══════════════════════════════════════════════════════════════════════════
// The consensus-visible free-text contract
// ══════════════════════════════════════════════════════════════════════════

/// What a published `GString` message is allowed to be: **source text, and bounded**.
///
/// The two halves are independent failures and each has its own cells here. Rendering a derived
/// `Debug` makes the bytes a function of the *compiler and dependency versions* rather than of
/// the program; leaving them unbounded makes their length a function of a program-controlled
/// term. Both are values two validators can disagree on without either being wrong.
#[cfg(test)]
mod published_message_tests {
    use super::*;
    use crate::observation::RENDER_BUDGET_CHARS;
    use crate::speculation::search::AbortedLeaf;

    /// A reducer error whose payload is `text` — the shape f1r3node itself produces when it
    /// interpolates `{:?}` of a `Par` (`reduce.rs:1574`, `:2370`).
    fn reducer_error(text: &str) -> SpeculationError {
        SpeculationError::Interpreter(InterpreterError::ReduceError(text.to_string()))
    }

    /// ★ [`SpeculationError`]'s `Display` renders the wrapped error's **hand-written**
    /// `Display`, never its derived `Debug`.
    ///
    /// The discriminator is exact rather than a smell test: `InterpreterError`'s hand-written
    /// `Display` writes `"Reduce error: …"` (`errors.rs:204`), while its derived `Debug` writes
    /// the *variant constructor*, `ReduceError("…")`. Asserting the presence of one and the
    /// absence of the other pins the choice in both directions, so neither a revert nor a
    /// "helpful" `{error:?} ({error})` composition can pass.
    #[test]
    fn the_display_is_source_text_not_a_derive() {
        let rendered = reducer_error("the payload").to_string();
        assert_eq!(
            rendered, "reducer: Reduce error: the payload",
            "★ the wrapped error must render through its hand-written Display"
        );
        assert!(
            !rendered.contains("ReduceError("),
            "★ `ReduceError(` is the DERIVED `Debug` spelling — generated code in a byte string \
             that `Publisher::publish` produces into the live tuplespace: {rendered}"
        );
    }

    /// …and the tuplespace arm too, which has its own hand-written `Display`
    /// (`rspace++/src/rspace/errors.rs:15-26`).
    #[test]
    fn the_tuplespace_arm_is_source_text_too() {
        let rendered =
            SpeculationError::Space(RSpaceError::BugFoundError("the payload".to_string()))
                .to_string();
        assert_eq!(rendered, "tuplespace: RSpace Bug Found Error: the payload");
        assert!(!rendered.contains("BugFoundError("), "the derived Debug spelling: {rendered}");
    }

    /// A message inside the budget passes through **verbatim** — the budget must not tax the
    /// ordinary case, or every diagnostic would carry an elision marker nobody needs.
    #[test]
    fn a_message_within_budget_is_untouched() {
        let message = "the named rendezvous did not fire";
        assert_eq!(budgeted_message(message), message);
    }

    /// ★ THE CLASS ASSERTION: no input, however large, puts an unbounded string into a datum.
    #[test]
    fn an_oversized_message_is_elided_within_the_budget() {
        let huge = "x".repeat(RENDER_BUDGET_CHARS * 40);
        let bounded = budgeted_message(&huge);
        assert!(bounded.contains("(elided,"), "an over-budget message must say so");
        assert!(
            bounded.chars().count() <= RENDER_BUDGET_CHARS + 128,
            "the elided image must stay within the budget plus its marker, got {} chars",
            bounded.chars().count()
        );
    }

    /// Truncation lands on a **character** boundary. The budget'th character here is the
    /// multi-byte `⟦`, so a byte index would split a code point and panic — turning a
    /// diagnostic into an abort, which is strictly worse than the defect being fixed.
    #[test]
    fn truncation_respects_character_boundaries() {
        let bounded = budgeted_message(&"⟦λ⟧".repeat(RENDER_BUDGET_CHARS));
        assert!(bounded.contains('⟦'), "the head must survive intact");
        assert!(bounded.contains("(elided,"));
    }

    /// Two different over-budget messages that share a prefix stay **distinguishable**, because
    /// the marker carries a digest of the whole message.
    ///
    /// ★ This is the cell that stops the elision from becoming the silence
    /// [`ErrorCode::GuestEvaluatorRefused`](search::ErrorCode::GuestEvaluatorRefused) exists to
    /// prevent: a plain truncation would map every long failure on one code path to one string,
    /// so a consumer could not tell two dead branches apart.
    #[test]
    fn two_over_budget_messages_stay_distinguishable() {
        let prefix = "y".repeat(RENDER_BUDGET_CHARS * 2);
        let left = budgeted_message(&format!("{prefix}: the first tail"));
        let right = budgeted_message(&format!("{prefix}: the second tail"));
        assert_ne!(
            left, right,
            "★ two branches that failed differently past the cut must not collapse to one \
             published string"
        );
    }

    /// ★★ **The two halves, composed at the site that actually mints the datum.**
    ///
    /// [`AbortedLeaf::of`] is what `^spec-failure` and the `failure` collection on
    /// `^spec-delivery` carry, so this is the cell that would go red for a real deploy. The
    /// input is the shape f1r3node produces on its own: a `ReduceError` whose payload is a
    /// `{:?}` dump of a large term.
    #[test]
    fn an_aborted_leaf_publishes_bounded_source_text() {
        // ~20 KB, the order of magnitude a prost `Debug` of a reflected redex reaches.
        let dump = "Par { sends: [], receives: [], ".repeat(700);
        let leaf = AbortedLeaf::of(ReductionTrace::empty(), &reducer_error(&dump));

        assert!(
            leaf.message
                .starts_with("reducer: Reduce error: Par { sends"),
            "the message must still SAY what happened: {}",
            &leaf.message[..leaf.message.len().min(120)]
        );
        assert!(
            leaf.message.chars().count() <= RENDER_BUDGET_CHARS + 128,
            "★ a {}-character reducer error became a {}-character consensus-visible datum",
            dump.chars().count(),
            leaf.message.chars().count()
        );
        assert!(
            !leaf.message.contains("ReduceError("),
            "★ and it is Display, not the derive: {}",
            &leaf.message[..leaf.message.len().min(120)]
        );
    }

    /// The budget is **shared** with [`crate::observation::render_par_text`] rather than
    /// re-chosen here, so widening one cannot silently leave the other behind.
    #[test]
    fn the_budget_is_the_one_the_renderer_uses() {
        let over = "z".repeat(RENDER_BUDGET_CHARS + 1);
        assert!(budgeted_message(&over).contains("(elided,"));
        assert_eq!(
            budgeted_message(&"z".repeat(RENDER_BUDGET_CHARS)),
            "z".repeat(RENDER_BUDGET_CHARS),
            "exactly at the budget is inside it"
        );
    }
}
