//! Checked installed one-step rewrites for lookahead's existing breadth-first search.
//!
//! The admitted slice is one closed root FLT, or k top-level FLTs beside
//! ordinary host processes (model `LookaheadMultiSlot.v`, M0b). Each slot
//! reduces under its own language handle. Host and guest state remain
//! separate: a rewrite changes only its own slot, never a tuplespace snapshot
//! and never another slot. Mixed states use the checked top-level split and
//! composite reifier; nested guests and ambiguous locators are refused.
//!
//! Each binding of this provider is a slot. Admission keeps a claimed `Data`
//! occurrence out of the slot list, so that occurrence stays inert and never
//! reaches this provider. A v4 request names the languages of its granted
//! `Data` occurrences, and the provider accepts an installed root of those
//! languages in a host value.
//!
//! A host step can also put an installed root in process position (design
//! report 27 section 3.3, record 14846). The provider admits each such
//! activation under the one grant of its language and appends its slot after
//! the slots of the request bindings, in activation order. Slots are a
//! multiset: each run of a body is a new instance, and no slot limit exists
//! beyond phlogiston (owner answer OQ13).

use std::sync::Arc;

use mettail_dovetail_runtime::{
    SemanticInputLimits, SemanticResourceReceipt, SemanticTransitionDecision,
    SemanticTransitionInput, SemanticTransitionLimits,
};
use mettail_grammar_core::{
    CategoryId, InstallCommitment, InstalledLanguage, LanguageRight, TheoryResourceProfileV1,
};
use mettail_rholang_codegen::{
    encode_dynamic_native_label, DynamicNativeRef, ReflectedCodecBudget, ReflectedPositionalContext,
};
use models::rhoapi::{expr::ExprInstance, tagged_continuation::TaggedCont, Par};
// Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
// use rholang::rust::interpreter::accounting::{costs::Cost, RuntimeBudget};
// use rholang::rust::interpreter::metering::MeteredMachine;
use rholang::rust::interpreter::accounting::RuntimeBudget;

use crate::installed_flt::InstalledFltAdapter;
use crate::language_install::{exact_expr, grammar_fingerprint_label, RholangLanguageRuntime};
use crate::semantic_service::InstalledSemanticBundle;
use crate::semantic_wire::encode_normalization_step_v1;

use super::activation::{holds_name, Activation, ActivationOrigin};
use super::occurrences::{
    installed_root_fingerprint, scan_top_level_reflected_exprs_granted,
    split_preflighted_top_level_exprs, validate_reifiable_host_par_granted,
};
use super::search::{CheckedGuestEdge, CheckedGuestProvider, HostEdge};
use super::server::{AdmittedLookaheadBinding, GrantSet};
use super::{
    CheckedGuestConfiguration, GuestRewriteIdentity, GuestSlotState, SpeculationError,
    SpeculativeState,
};

const SLOT_DESCRIPTOR_BYTES: usize = 24;
const COMPOSITE_REIFICATION_DEPTH: usize = 64;

fn refuse(message: &'static str) -> SpeculationError {
    SpeculationError::Bootstrap(message.into())
}

fn never_cancelled() -> bool {
    false
}

/// A kernel-produced roster is not, by itself, host funding authority. Check
/// that its opaque grade has the exact installed Cost(G) owner before retaining
/// a successor; host projection and live supply admission remain separate.
fn validate_roster_resource(
    profile: TheoryResourceProfileV1,
    commitment: &InstallCommitment,
    resource: &SemanticResourceReceipt,
) -> Result<(), SpeculationError> {
    match (profile, resource) {
        (TheoryResourceProfileV1::Uncosted, SemanticResourceReceipt::NoSemanticGrade) => Ok(()),
        (
            TheoryResourceProfileV1::Costed { grade_sort },
            SemanticResourceReceipt::Checked {
                grade_sort: actual_sort,
                cost_image_fingerprint,
                ..
            },
        ) if *actual_sort == grade_sort
            && commitment.cost_image_fingerprint == Some(*cost_image_fingerprint) =>
        {
            Ok(())
        },
        _ => Err(refuse("installed lookahead resource receipt has wrong owner or profile")),
    }
}

// Changed by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): was
// "All kernel and codec work is charged to `host`, even if the operation later refuses."
/// An operation-local bridge from sealed installed bindings to the searcher's
/// checked edge roster. Kernel and codec work is bounded by the installed
/// theory's limits; host work is not metered (DR-131 extension to F1R3Lang,
/// user decision 1). The host snapshot is never edited here.
pub(crate) struct InstalledCheckedGuestProvider {
    runtime: Arc<RholangLanguageRuntime>,
    /// The slots in locator order: one closed root binding, or closed
    /// top-level bindings with strictly increasing expression indexes. Slot
    /// `i` of every configuration belongs to binding `i`.
    bindings: Vec<AdmittedLookaheadBinding>,
    /// The fingerprint labels of the languages whose inert roots a host value
    /// may hold. Every other installed root in a host value is refused.
    data_fingerprints: Vec<String>,
    /// The grant set of the request, normalized at admission (record
    /// 14847). A pattern root is inert under the one grant of its language
    /// when that grant gives `Match`. An activated root is admitted under
    /// the one grant of its language (record 14846).
    grants: GrantSet,
    /// The owner records of the activated slots, one for each admitted
    /// activation, in admission order: the handle of the grant that the
    /// fingerprint of the root selected, and the category of the root (record
    /// 14846). Slot owner `bindings.len() + i` is record `i`.
    activated: Vec<AdmittedLookaheadBinding>,
    // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
    // host: RuntimeBudget,
    staged_guests: Option<Vec<Par>>,
}

impl InstalledCheckedGuestProvider {
    pub(crate) fn new(
        runtime: Arc<RholangLanguageRuntime>,
        bindings: Vec<AdmittedLookaheadBinding>,
        data_fingerprints: Vec<String>,
        grants: GrantSet,
        // Changed by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16):
        // the provider no longer charges the host. The parameter was `host`.
        _host: RuntimeBudget,
    ) -> Result<Self, SpeculationError> {
        let root = matches!(
            bindings.as_slice(),
            [binding] if binding.path.is_empty()
                && binding.top_level_expr.is_none()
                && binding.context == 0
        );
        let top_level = !bindings.is_empty()
            && bindings.iter().all(|binding| {
                binding.path.is_empty() && binding.top_level_expr.is_some() && binding.context == 0
            })
            && bindings
                .windows(2)
                .all(|pair| pair[0].top_level_expr < pair[1].top_level_expr);
        // A request with grants and no slot (record 14847).
        let grant_only = bindings.is_empty() && !grants.is_empty();
        if !(root || top_level || grant_only) {
            return Err(refuse(
                "installed lookahead requires one closed root binding, closed top-level \
                 bindings in expression order, or a grant",
            ));
        }
        Ok(Self {
            runtime,
            bindings,
            data_fingerprints,
            grants,
            activated: Vec::new(),
            // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
            // host,
            staged_guests: None,
        })
    }

    /// The owner record of slot owner `index`: a request binding, or the
    /// record of an admitted activation (record 14846).
    fn owner(&self, index: usize) -> Result<&AdmittedLookaheadBinding, SpeculationError> {
        match index.checked_sub(self.bindings.len()) {
            None => Ok(&self.bindings[index]),
            Some(record) => self
                .activated
                .get(record)
                .ok_or_else(|| refuse("installed lookahead slot names no owner record")),
        }
    }

    /// Whether the slots are top-level expressions beside host processes. A
    /// request with no slot is composite, with the whole subject as its host
    /// program.
    fn composite(&self) -> bool {
        self.bindings
            .first()
            .is_none_or(|binding| binding.top_level_expr.is_some())
    }

    /// Run one operation under one budget from the limits of `language`, the
    /// language of the slot. An operation on the whole configuration uses the
    /// language of the first request binding.
    fn metered<T>(
        &self,
        language: Option<&InstalledLanguage>,
        operation: impl FnOnce(
            &mut ReflectedCodecBudget<'_, fn() -> bool>,
            SemanticTransitionLimits,
        ) -> Result<T, SpeculationError>,
    ) -> Result<T, SpeculationError> {
        let policy = self.runtime.service().policy().semantic_service;
        // A request with no slot runs its whole-configuration operations
        // under the policy of the runtime alone (record 14847).
        let limits = match language {
            Some(language) => policy.effective(language.language_core().theory.limits, policy),
            None => policy,
        };
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // let available = self.host.remaining().value.max(0) as u64;
        // let ceiling = limits.execution.work.min(available);
        // if ceiling == 0 {
        //     return Err(refuse("installed lookahead has no funded host work"));
        // }
        let ceiling = limits.execution.work;
        let mut used = 0;
        let mut cancelled: fn() -> bool = never_cancelled;
        let mut budget = ReflectedCodecBudget::new(
            &mut used,
            ceiling,
            limits.boundary_payload_bytes,
            &mut cancelled,
        );
        let result =
            operation(&mut budget, SemanticTransitionLimits { work: ceiling, ..limits.execution });
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // let spent = budget.work_used();
        drop(budget);
        // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
        // if spent != 0 {
        //     let charge = i64::try_from(spent)
        //         .map_err(|_| refuse("installed lookahead work exceeds host charge domain"))?;
        //     MeteredMachine::new(self.host.clone())
        //         .reserve_primitive(Cost::create(charge, "installed lookahead guest operation"))
        //         .map_err(|_| refuse("installed lookahead exhausted host phlogiston"))?;
        // }
        result
    }

    fn live_owner<C: FnMut() -> bool>(
        &self,
        binding: &AdmittedLookaheadBinding,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<(), SpeculationError> {
        budget
            .charge(1, 0)
            .map_err(|_| refuse("installed lookahead owner check exhausted budget"))?;
        let live = self
            .runtime
            .service()
            .table()
            .authorize(&binding.handle, LanguageRight::Reduce)
            .map_err(|_| refuse("installed lookahead owner is revoked or lacks Reduce"))?;
        if !Arc::ptr_eq(&live, &binding.installed) {
            return Err(refuse("installed lookahead owner changed after admission"));
        }
        Ok(())
    }

    /// Check that a configuration has one slot for each request binding, in
    /// binding order, then one slot for each admitted activation, each naming
    /// an owner record (record 14846), and that a root configuration
    /// publishes its one slot.
    fn check_slots(
        &self,
        configuration: &CheckedGuestConfiguration,
    ) -> Result<(), SpeculationError> {
        let bound = self.bindings.len().min(configuration.slots.len());
        let (bindings, activated) = configuration.slots.split_at(bound);
        let ordered = bindings.len() == self.bindings.len()
            && bindings
                .iter()
                .enumerate()
                .all(|(index, slot)| slot.binding_index == index)
            && activated.iter().all(|slot| {
                slot.binding_index
                    .checked_sub(self.bindings.len())
                    .is_some_and(|record| record < self.activated.len())
            });
        let root_published = self.composite()
            || configuration
                .slots
                .first()
                .is_some_and(|slot| configuration.public_configuration == slot.value);
        if !(ordered && root_published) {
            return Err(refuse("installed lookahead slot configuration is inconsistent"));
        }
        Ok(())
    }

    fn require_empty_host(host: &SpeculativeState) -> Result<(), SpeculationError> {
        // The installed bootstrap tables are ambient, but any ordinary datum,
        // continuation or join means this is not a direct-root-only request.
        // Inspect the store maps without reifying (and allocating) a hostile
        // composite configuration before a budget is available.
        if !host
            .data
            .iter()
            .flat_map(|shard| shard.values())
            .all(Vec::is_empty)
            || !host
                .continuations
                .iter()
                .flat_map(|shard| shard.values())
                .all(Vec::is_empty)
            || !host
                .joins
                .iter()
                .flat_map(|shard| shard.values())
                .all(Vec::is_empty)
        {
            return Err(refuse("installed lookahead mixed host/guest state is not yet supported"));
        }
        Ok(())
    }

    fn checked_input<C: FnMut() -> bool>(
        &self,
        installed: &InstalledLanguage,
        category: CategoryId,
        value: &Par,
        adapter: &InstalledFltAdapter<'_>,
        limits: SemanticTransitionLimits,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<SemanticTransitionInput, SpeculationError> {
        let native = match exact_expr(value) {
            Some(ExprInstance::GString(text)) => Some(DynamicNativeRef::Text(text)),
            Some(ExprInstance::GInt(integer)) => {
                Some(DynamicNativeRef::Integer(i128::from(*integer)))
            },
            Some(ExprInstance::GBool(boolean)) => Some(DynamicNativeRef::Boolean(*boolean)),
            _ => None,
        };
        let reflected_native = if let Some(native) = native {
            let fingerprint =
                grammar_fingerprint_label(installed.commitment().language_fingerprint);
            let context = ReflectedPositionalContext::new(&fingerprint, budget)
                .map_err(|_| refuse("installed lookahead native reflection exhausted budget"))?;
            let label = encode_dynamic_native_label(native, budget)
                .map_err(|_| refuse("installed lookahead native reflection failed"))?;
            Some(
                context
                    .assemble(&label, Vec::new(), budget)
                    .map_err(|_| refuse("installed lookahead native reflection failed"))?
                    .0,
            )
        } else {
            None
        };
        adapter
            .to_kernel(
                reflected_native.as_ref().unwrap_or(value),
                category,
                SemanticInputLimits {
                    work: limits.work,
                    nodes: limits.term_nodes,
                    bytes: limits.term_bytes,
                },
                budget,
            )
            .map_err(|_| refuse("installed lookahead guest value failed exact re-admission"))
    }

    /// The public configuration: `reify(host)` with the slot expressions
    /// appended in locator order. A host datum, channel, guard or body may
    /// hold an installed root only of a granted `Data` language, and a host
    /// pattern holds none.
    fn composite_public<C: FnMut() -> bool>(
        &self,
        host: &SpeculativeState,
        guests: &[Par],
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Par, SpeculationError> {
        let granted = self.data_fingerprints.as_slice();
        let match_granted = self.grants.labels(Some(LanguageRight::Match));
        for (channel, data) in host.data.iter().flat_map(|shard| shard.iter()) {
            validate_reifiable_host_par_granted(
                channel,
                COMPOSITE_REIFICATION_DEPTH,
                granted,
                budget,
            )
            .map_err(|_| refuse("installed lookahead host channel is not safely reifiable"))?;
            for datum in data {
                budget
                    .charge(1, std::mem::size_of_val(datum))
                    .map_err(|_| refuse("installed lookahead host datum exceeds budget"))?;
                for value in &datum.a.pars {
                    validate_reifiable_host_par_granted(
                        value,
                        COMPOSITE_REIFICATION_DEPTH,
                        granted,
                        budget,
                    )
                    .map_err(|_| {
                        refuse("installed lookahead host datum hides a guest or exceeds budget")
                    })?;
                }
            }
        }
        for (channels, waiting) in host.continuations.iter().flat_map(|shard| shard.iter()) {
            for channel in channels {
                validate_reifiable_host_par_granted(
                    channel,
                    COMPOSITE_REIFICATION_DEPTH,
                    granted,
                    budget,
                )
                .map_err(|_| {
                    refuse("installed lookahead receive channel is not safely reifiable")
                })?;
            }
            for continuation in waiting {
                budget
                    .charge(1, std::mem::size_of_val(continuation))
                    .map_err(|_| refuse("installed lookahead continuation exceeds budget"))?;
                // A pattern root is inert under the one grant of its
                // language when that grant gives `Match` (owner answer
                // OQ14 (a)). Every other installed FLT in a host pattern is
                // refused.
                for pattern in continuation.patterns.iter() {
                    for value in &pattern.patterns {
                        validate_reifiable_host_par_granted(
                            value,
                            COMPOSITE_REIFICATION_DEPTH,
                            &match_granted,
                            budget,
                        )
                        .map_err(|_| {
                            refuse(
                                "installed lookahead host pattern hides a guest or exceeds budget",
                            )
                        })?;
                    }
                }
                if let Some(guard) = &continuation.continuation.guard {
                    validate_reifiable_host_par_granted(
                        guard,
                        COMPOSITE_REIFICATION_DEPTH,
                        granted,
                        budget,
                    )
                    .map_err(|_| {
                        refuse("installed lookahead host guard hides a guest or exceeds budget")
                    })?;
                }
                if let Some(TaggedCont::ParBody(body)) = &continuation.continuation.tagged_cont {
                    if let Some(process) = &body.body {
                        validate_reifiable_host_par_granted(
                            process,
                            COMPOSITE_REIFICATION_DEPTH,
                            granted,
                            budget,
                        )
                        .map_err(|_| {
                            refuse("installed lookahead host body hides a guest or exceeds budget")
                        })?;
                    }
                }
            }
        }
        for channel in host.joins.iter().flat_map(|shard| shard.keys()) {
            validate_reifiable_host_par_granted(
                channel,
                COMPOSITE_REIFICATION_DEPTH,
                granted,
                budget,
            )
            .map_err(|_| refuse("installed lookahead join channel is not safely reifiable"))?;
        }
        let mut public = super::delivery::reify(host)
            .map_err(|_| refuse("installed lookahead host state cannot be reified"))?;
        for guest in guests {
            budget
                .charge(1, std::mem::size_of::<Par>())
                .map_err(|_| refuse("installed lookahead composite assembly exceeds budget"))?;
            public = public.append(guest.clone());
        }
        Ok(public)
    }

    /// The rewrite roster of slot `slot`. Each successor replaces that slot
    /// only, keeps every other slot and the host, and gets a new public
    /// configuration. `host_exprs` is the number of host expressions of the
    /// public configuration, so the locator of the slot is
    /// `["expr", host_exprs + slot]`.
    fn slot_roster(
        &self,
        host: &SpeculativeState,
        current: &CheckedGuestConfiguration,
        slot: usize,
        host_exprs: usize,
    ) -> Result<Vec<CheckedGuestEdge>, SpeculationError> {
        let composite = self.composite();
        let checked = &current.slots[slot];
        let binding = self.owner(checked.binding_index)?;
        self.metered(Some(binding.installed.as_ref()), |budget, limits| {
            self.live_owner(binding, budget)?;
            let prepared = InstalledSemanticBundle::prepare_rewrite_roster(
                self.runtime.service().table(),
                &binding.handle,
                &[LanguageRight::Reduce],
                budget,
            )
            .map_err(|_| refuse("installed lookahead semantic image is unavailable"))?;
            if !Arc::ptr_eq(prepared.installed(), &binding.installed) {
                return Err(refuse("installed lookahead semantic owner changed"));
            }
            let adapter = InstalledFltAdapter::new(prepared.installed(), budget)
                .map_err(|_| refuse("installed lookahead FLT adapter could not be prepared"))?;
            let input = self.checked_input(
                &binding.installed,
                binding.category,
                &checked.value,
                &adapter,
                limits,
                budget,
            )?;
            if input.exact_key().as_bytes() != checked.exact_key {
                return Err(refuse("installed lookahead root changed under its binding"));
            }
            let admission = input.admission_work();
            let cost_image = prepared
                .prepare_costed_roster_image(self.runtime.service().policy().semantic_image, budget)
                .map_err(|_| refuse("installed lookahead cost image verification failed"))?;
            let executed = budget
                .run_accounted_stage(|remaining, cancel| {
                    let Some(ceiling) = admission.checked_add(remaining) else {
                        return (Err(refuse("installed lookahead kernel ceiling overflow")), 0);
                    };
                    match prepared.execute_step_roster_accounted(
                        binding.sort,
                        input,
                        cost_image,
                        SemanticTransitionLimits { work: ceiling, ..limits },
                        cancel,
                    ) {
                        Err(_) => {
                            (Err(refuse("installed lookahead rewrite kernel unavailable")), 0)
                        },
                        Ok((decision, aggregate)) => match aggregate.checked_sub(admission) {
                            Some(extra) => (Ok((decision, aggregate)), extra),
                            None => (
                                Err(refuse("installed lookahead kernel underreported admission")),
                                0,
                            ),
                        },
                    }
                })
                .map_err(|_| refuse("installed lookahead rewrite roster exhausted budget"))??;
            let (decision, aggregate) = executed;
            let proven = match decision {
                SemanticTransitionDecision::ProvenSteps(proven) => proven,
                SemanticTransitionDecision::Undetermined { .. } => {
                    return Err(refuse("installed lookahead rewrite roster is undetermined"));
                },
                SemanticTransitionDecision::Refuted { .. } => {
                    return Err(refuse("installed lookahead rewrite roster was refuted"));
                },
                _ => {
                    return Err(refuse("installed lookahead kernel returned the wrong roster kind"))
                },
            };
            let commitment = binding.installed.commitment();
            let roster_image =
                if cost_image.is_some() && binding.installed.projected_image().is_some() {
                    binding.installed.base_semantic_image()
                } else {
                    binding.installed.semantic_image()
                }
                .ok_or_else(|| refuse("installed lookahead semantic image disappeared"))?;
            let roster_fingerprint = if cost_image.is_some() {
                binding
                    .installed
                    .projected_image()
                    .map(|projected| projected.base_image_fingerprint)
                    .or(commitment.semantic_image_fingerprint)
            } else {
                commitment.semantic_image_fingerprint
            };
            if proven.work != aggregate
                || proven.language_fingerprint != roster_image.language_fingerprint
                || proven.theory_fingerprint != commitment.theory_fingerprint
                || Some(proven.image_fingerprint) != roster_fingerprint
                || proven.relation_sort != binding.sort
                || proven.input != checked.exact_key
            {
                return Err(refuse("installed lookahead rewrite roster has wrong owner or input"));
            }
            let outputs = adapter
                .reflect_rewrite_steps(&proven, binding.sort, budget)
                .map_err(|_| refuse("installed lookahead could not reflect the complete roster"))?;
            if outputs.len() != proven.occurrences.len() {
                return Err(refuse("installed lookahead reflected roster length changed"));
            }
            let bytes = outputs
                .len()
                .checked_mul(SLOT_DESCRIPTOR_BYTES)
                .ok_or_else(|| refuse("installed lookahead successor roster is too large"))?;
            budget
                .charge(outputs.len(), bytes)
                .map_err(|_| refuse("installed lookahead successor roster exceeds budget"))?;
            let mut edges = Vec::new();
            edges
                .try_reserve(outputs.len())
                .map_err(|_| refuse("installed lookahead successor roster allocation failed"))?;
            for (position, (occurrence, output)) in
                proven.occurrences.into_iter().zip(outputs).enumerate()
            {
                if occurrence.ordinal != position
                    || occurrence.output_sort != binding.sort
                    || occurrence.receipt.before != checked.exact_key
                {
                    return Err(refuse("installed lookahead rewrite occurrence is out of order"));
                }
                validate_roster_resource(
                    binding
                        .installed
                        .semantic_image()
                        .ok_or_else(|| refuse("installed lookahead semantic image disappeared"))?
                        .resource_profile,
                    commitment,
                    &occurrence.resource,
                )?;
                let admitted = self.checked_input(
                    &binding.installed,
                    binding.category,
                    &output,
                    &adapter,
                    limits,
                    budget,
                )?;
                let key = admitted.exact_key().as_bytes();
                budget
                    .charge(key.len(), key.len())
                    .map_err(|_| refuse("installed lookahead successor key exceeds budget"))?;
                if occurrence.receipt.after != key {
                    return Err(refuse("installed lookahead rewrite proof has wrong target"));
                }
                let receipt = encode_normalization_step_v1(occurrence.receipt, budget)
                    .map_err(|_| refuse("installed lookahead proof encoding failed"))?;
                let ordinal = u64::try_from(occurrence.ordinal)
                    .map_err(|_| refuse("installed lookahead proof ordinal overflow"))?;
                budget
                    .charge(2, key.len())
                    .map_err(|_| refuse("installed lookahead successor exceeds budget"))?;
                let identity = if composite {
                    let locator = host_exprs
                        .checked_add(slot)
                        .and_then(|locator| u32::try_from(locator).ok())
                        .ok_or_else(|| refuse("installed composite locator overflow"))?;
                    GuestRewriteIdentity::top_level_expr(
                        locator,
                        commitment.language_fingerprint,
                        proven.image_fingerprint,
                        ordinal,
                        receipt,
                    )
                } else {
                    GuestRewriteIdentity::new(
                        binding.path.clone(),
                        commitment.language_fingerprint,
                        proven.image_fingerprint,
                        ordinal,
                        receipt,
                    )
                };
                // Model `guest_step_frame`: the successor replaces this slot
                // only and keeps every other slot.
                let mut slots = current.slots.clone();
                slots[slot] = GuestSlotState {
                    binding_index: checked.binding_index,
                    value: output.clone(),
                    exact_key: key.to_vec(),
                };
                let public_configuration = if composite {
                    let guests: Vec<Par> = slots.iter().map(|state| state.value.clone()).collect();
                    self.composite_public(host, &guests, budget)?
                } else {
                    output
                };
                edges.push(CheckedGuestEdge {
                    identity,
                    successor: CheckedGuestConfiguration { slots, public_configuration },
                });
            }
            Ok(edges)
        })
    }

    /// Admit the installed roots that one host step activated and append
    /// their slots to `slots`, in activation order (design report 27 section
    /// 5.3, record 14846). A root that stays inert (owner answer OQ19) adds no
    /// slot. A refusal of any root refuses the whole step and keeps no record
    /// of it.
    fn admit_activations(
        &mut self,
        mut slots: Vec<GuestSlotState>,
        activated: &[Activation],
    ) -> Result<Vec<GuestSlotState>, SpeculationError> {
        match (activated, self.composite()) {
            ([], _) => return Ok(slots),
            // A root request has an empty host part, so nothing activates.
            (_, false) => return Err(refuse("installed lookahead root request activated a root")),
            (_, true) => {},
        }
        slots
            .try_reserve(activated.len())
            .map_err(|_| refuse("installed lookahead slot roster allocation failed"))?;
        self.activated
            .try_reserve(activated.len())
            .map_err(|_| refuse("installed lookahead owner record allocation failed"))?;
        let recorded = self.activated.len();
        for activation in activated {
            match self.admit_activation(activation) {
                Ok(Some(owner)) => {
                    slots.push(GuestSlotState {
                        binding_index: self.bindings.len() + self.activated.len(),
                        value: activation.root.clone(),
                        exact_key: owner.input.exact_key().as_bytes().to_vec(),
                    });
                    self.activated.push(owner);
                },
                Ok(None) => {},
                Err(refusal) => {
                    self.activated.truncate(recorded);
                    return Err(refusal);
                },
            }
        }
        Ok(slots)
    }

    /// Admit one activated root (design report 27 sections 4.1 and 5.3):
    ///
    /// 1. select the one grant of the language of the root; a construct
    ///    request must name that grant;
    /// 2. check that the grant is live; without `Reduce` the root stays inert
    ///    and `None` is the result (owner answer OQ19);
    /// 3. refuse a root that holds an unforgeable name (ruling 9290);
    /// 4. re-admit the root exactly under its category: the root category of
    ///    a construct request, else the category of the claim, else the
    ///    category of the root constructor (owner answer OQ1);
    /// 5. charge the retained bytes of its key.
    ///
    /// The result is the owner record of the new slot.
    fn admit_activation(
        &self,
        activation: &Activation,
    ) -> Result<Option<AdmittedLookaheadBinding>, SpeculationError> {
        let root = &activation.root;
        // The language of the root is known only after this read, so the
        // read runs under the policy of the runtime.
        let grant = self.metered(None, |budget, _limits| {
            let fingerprint = installed_root_fingerprint(root, budget)
                .map_err(|_| refuse("installed lookahead activated root could not be read"))?
                .ok_or_else(|| {
                    refuse("installed lookahead activated value is not an installed root")
                })?;
            self.grants
                .select(&fingerprint, None)
                .cloned()
                .ok_or_else(|| {
                    refuse("installed lookahead activation does not have exactly one grant")
                })
        })?;
        if let ActivationOrigin::Construct { handle, .. } = &activation.origin {
            let requested = self
                .runtime
                .resolve_all(handle, &[])
                .map_err(|_| refuse("installed lookahead construct handle is not live"))?;
            if requested != grant.handle {
                return Err(refuse("installed lookahead construct handle is not the root grant"));
            }
        }
        let table = self.runtime.service().table();
        table
            .authorize_all(&grant.handle, &[])
            .map_err(|_| refuse("installed lookahead activation grant is revoked"))?;
        if !grant.handle.rights().contains(LanguageRight::Reduce) {
            return Ok(None);
        }
        let installed = table
            .authorize(&grant.handle, LanguageRight::Reduce)
            .map_err(|_| refuse("installed lookahead activation grant lacks Reduce"))?;
        let (category, sort, input) =
            self.metered(Some(installed.as_ref()), |budget, limits| {
                if holds_name(root, budget)
                    .map_err(|_| refuse("installed lookahead activated root could not be read"))?
                {
                    return Err(refuse(
                        "installed lookahead activated root holds an unforgeable name",
                    ));
                }
                let adapter = InstalledFltAdapter::new(&installed, budget)
                    .map_err(|_| refuse("installed lookahead FLT adapter could not be prepared"))?;
                let declared = match &activation.origin {
                    ActivationOrigin::Construct { category, .. } => Some(category.as_str()),
                    ActivationOrigin::Value | ActivationOrigin::Direct => grant.category.as_deref(),
                };
                let (category, sort) = match declared {
                    Some(name) => adapter.select_category(name, budget).map_err(|_| {
                        refuse("installed lookahead activation category is not bound by its grant")
                    })?,
                    None => adapter
                        .root_category(root, budget)
                        .ok()
                        .flatten()
                        .ok_or_else(|| {
                            refuse(
                                "installed lookahead root constructor does not select one category",
                            )
                        })?,
                };
                let input =
                    self.checked_input(&installed, category, root, &adapter, limits, budget)?;
                let retained_bytes = input
                    .exact_key()
                    .as_bytes()
                    .len()
                    .checked_mul(2)
                    .ok_or_else(|| refuse("installed lookahead retained root is too large"))?;
                budget
                    .charge(2, retained_bytes)
                    .map_err(|_| refuse("installed lookahead retained root exceeds budget"))?;
                Ok((category, sort, input))
            })?;
        Ok(Some(AdmittedLookaheadBinding {
            path: Vec::new(),
            top_level_expr: None,
            handle: grant.handle,
            installed,
            sort,
            category,
            context: 0,
            input,
        }))
    }
}

impl CheckedGuestProvider for InstalledCheckedGuestProvider {
    fn prepare_host_program(&mut self, submitted: &Par) -> Result<Par, SpeculationError> {
        // A root subject is its one slot, so its host part is empty (model
        // `inject` of LookaheadLatentActivation.v reduces the host part). The
        // root never reaches the host evaluator, so the pre-scan of the
        // saturation does not report it as an activation (record 14846).
        if !self.composite() {
            return Ok(Par::default());
        }
        let first = self
            .bindings
            .first()
            .map(|binding| binding.installed.as_ref());
        let (host_program, guests) = self.metered(first, |budget, _limits| {
            for binding in &self.bindings {
                self.live_owner(binding, budget)?;
            }
            let occurrences =
                scan_top_level_reflected_exprs_granted(submitted, &self.data_fingerprints, budget)
                    .map_err(|_| {
                        refuse("installed composite subject scan failed or exceeded budget")
                    })?;
            if occurrences.len() != self.bindings.len() {
                return Err(refuse("installed composite slot count changed before saturation"));
            }
            let mut indexes = Vec::new();
            indexes
                .try_reserve_exact(occurrences.len())
                .map_err(|_| refuse("installed composite locator allocation failed"))?;
            for (occurrence, binding) in occurrences.iter().zip(&self.bindings) {
                if Some(occurrence.index) != binding.top_level_expr {
                    return Err(refuse("installed composite locator changed before saturation"));
                }
                let fingerprint =
                    grammar_fingerprint_label(binding.installed.commitment().language_fingerprint);
                if occurrence.fingerprint != fingerprint {
                    return Err(refuse("installed composite owner changed before saturation"));
                }
                indexes.push(occurrence.index);
            }
            // A request with no slot keeps its whole subject as the host
            // program (record 14847).
            if indexes.is_empty() {
                return Ok((submitted.clone(), Vec::new()));
            }
            split_preflighted_top_level_exprs(submitted, &indexes)
                .ok_or_else(|| refuse("installed composite locator disappeared after preflight"))
        })?;
        self.staged_guests = Some(guests);
        Ok(host_program)
    }

    fn initial(
        &mut self,
        submitted: &Par,
        saturated_host: &SpeculativeState,
        activated: &[Activation],
    ) -> Result<CheckedGuestConfiguration, SpeculationError> {
        let composite = self.composite();
        if !composite {
            Self::require_empty_host(saturated_host)?;
        }
        let guests = if composite {
            self.staged_guests
                .take()
                .ok_or_else(|| refuse("installed composite was not split before saturation"))?
        } else {
            vec![submitted.clone()]
        };
        if guests.len() != self.bindings.len() {
            return Err(refuse("installed composite slot count changed before saturation"));
        }
        let mut slots = Vec::new();
        slots
            .try_reserve_exact(guests.len())
            .map_err(|_| refuse("installed lookahead slot roster allocation failed"))?;
        for (slot, (guest, binding)) in guests.iter().zip(&self.bindings).enumerate() {
            let key = self.metered(Some(binding.installed.as_ref()), |budget, limits| {
                self.live_owner(binding, budget)?;
                let adapter = InstalledFltAdapter::new(&binding.installed, budget)
                    .map_err(|_| refuse("installed lookahead FLT adapter could not be prepared"))?;
                let checked = self.checked_input(
                    &binding.installed,
                    binding.category,
                    guest,
                    &adapter,
                    limits,
                    budget,
                )?;
                if checked.exact_key().as_bytes() != binding.input.exact_key().as_bytes() {
                    return Err(refuse(
                        "installed lookahead submitted root differs from admitted owner binding",
                    ));
                }
                let key = binding.input.exact_key().as_bytes();
                let copy_bytes = key
                    .len()
                    .checked_mul(3)
                    .ok_or_else(|| refuse("installed lookahead root key is too large"))?;
                budget
                    .charge(3, copy_bytes)
                    .map_err(|_| refuse("installed lookahead root exceeds budget"))?;
                Ok(key.to_vec())
            })?;
            slots.push(GuestSlotState {
                binding_index: slot,
                value: guest.clone(),
                exact_key: key,
            });
        }
        // A refused activation of the subject refuses the request (model
        // `host_projection_complete`, second outcome).
        let slots = self.admit_activations(slots, activated)?;
        let public_configuration = if composite {
            let guests: Vec<Par> = slots.iter().map(|slot| slot.value.clone()).collect();
            let first = self
                .bindings
                .first()
                .map(|binding| binding.installed.as_ref());
            self.metered(first, |budget, _limits| {
                self.composite_public(saturated_host, &guests, budget)
            })?
        } else {
            submitted.clone()
        };
        Ok(CheckedGuestConfiguration { slots, public_configuration })
    }

    fn complete_roster(
        &mut self,
        host: &SpeculativeState,
        current: &CheckedGuestConfiguration,
    ) -> Result<Vec<CheckedGuestEdge>, SpeculationError> {
        let composite = self.composite();
        if !composite {
            Self::require_empty_host(host)?;
        }
        self.check_slots(current)?;
        let host_exprs = if composite {
            let guests: Vec<Par> = current
                .slots
                .iter()
                .map(|slot| slot.value.clone())
                .collect();
            let first = self
                .bindings
                .first()
                .map(|binding| binding.installed.as_ref());
            self.metered(first, |budget, _limits| {
                if self.composite_public(host, &guests, budget)? != current.public_configuration {
                    return Err(refuse(
                        "installed composite public state differs from checked host and guest",
                    ));
                }
                Ok(())
            })?;
            current
                .public_configuration
                .exprs
                .len()
                .checked_sub(current.slots.len())
                .ok_or_else(|| refuse("installed composite public state lost its slots"))?
        } else {
            0
        };
        // Model `roster_is_union`: every guest edge of every slot, slot by
        // slot in locator order. Search adds the host COMMs.
        let mut edges = Vec::new();
        for slot in 0..current.slots.len() {
            let slot_edges = self.slot_roster(host, current, slot, host_exprs)?;
            edges
                .try_reserve(slot_edges.len())
                .map_err(|_| refuse("installed lookahead successor roster allocation failed"))?;
            edges.extend(slot_edges);
        }
        Ok(edges)
    }

    fn after_host_comm(
        &mut self,
        previous: &CheckedGuestConfiguration,
        host: &SpeculativeState,
        activated: &[Activation],
    ) -> Result<HostEdge, SpeculationError> {
        let composite = self.composite();
        if !composite {
            Self::require_empty_host(host)?;
        }
        self.check_slots(previous)?;
        for state in &previous.slots {
            let binding = self.owner(state.binding_index)?;
            self.metered(Some(binding.installed.as_ref()), |budget, limits| {
                self.live_owner(binding, budget)?;
                let adapter = InstalledFltAdapter::new(&binding.installed, budget)
                    .map_err(|_| refuse("installed lookahead FLT adapter could not be prepared"))?;
                let input = self.checked_input(
                    &binding.installed,
                    binding.category,
                    &state.value,
                    &adapter,
                    limits,
                    budget,
                )?;
                if input.exact_key().as_bytes() != state.exact_key {
                    return Err(refuse("installed lookahead root changed after host COMM"));
                }
                let retained_bytes = state
                    .exact_key
                    .len()
                    .checked_mul(2)
                    .ok_or_else(|| refuse("installed lookahead retained root is too large"))?;
                budget
                    .charge(2, retained_bytes)
                    .map_err(|_| refuse("installed lookahead retained root exceeds budget"))
            })?;
        }
        // Owner answer OQ3: a refused activation makes this host edge one
        // failure leaf, and the search goes on.
        let slots = match self.admit_activations(previous.slots.clone(), activated) {
            Ok(slots) => slots,
            Err(refusal) => return Ok(Err(refusal)),
        };
        if composite {
            let guests: Vec<Par> = slots.iter().map(|slot| slot.value.clone()).collect();
            let first = self
                .bindings
                .first()
                .map(|binding| binding.installed.as_ref());
            let public_configuration = self
                .metered(first, |budget, _limits| self.composite_public(host, &guests, budget))?;
            Ok(Ok(CheckedGuestConfiguration { slots, public_configuration }))
        } else {
            Ok(Ok(previous.clone()))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rholang::rust::interpreter::accounting::costs::Cost;
    use std::collections::BTreeMap;

    use crypto::rust::hash::blake2b512_random::Blake2b512Random;
    use mettail_grammar_core::{RuntimeTemplatePiece, TheorySortId};

    use crate::speculation::search::{Explorer, Lookahead};
    use crate::speculation::service::{LeafProjection, LookaheadRequest, LookaheadService};
    use crate::speculation::TraceStepIdentity;

    use models::rhoapi::{ReceiveBind, Send};
    use models::rust::utils::{new_freevar_par, new_gint_par, new_gstring_par, new_receive_par};

    #[test]
    fn costed_roster_receipt_checks_owner_but_does_not_project_host_funding() {
        let (_, _, installed) = crate::language_install::tests::installed_flt_adapter_fixture();
        let mut commitment = installed.commitment().clone();
        let grade_sort = TheorySortId(9);
        let fingerprint = [7; 32];
        commitment.cost_image_fingerprint = Some(fingerprint);
        let profile = TheoryResourceProfileV1::Costed { grade_sort };
        let checked = SemanticResourceReceipt::Checked {
            grade_sort,
            // Opaque grade bytes are never interpreted as a host purse here.
            grade: vec![1, 2, 3],
            cost_image_fingerprint: fingerprint,
        };
        assert!(validate_roster_resource(profile, &commitment, &checked).is_ok());
        assert!(
            validate_roster_resource(TheoryResourceProfileV1::Uncosted, &commitment, &checked,)
                .is_err()
        );
        assert!(validate_roster_resource(
            profile,
            &commitment,
            &SemanticResourceReceipt::NoSemanticGrade,
        )
        .is_err());
        let wrong_sort = SemanticResourceReceipt::Checked {
            grade_sort: TheorySortId(10),
            grade: vec![1, 2, 3],
            cost_image_fingerprint: fingerprint,
        };
        assert!(validate_roster_resource(profile, &commitment, &wrong_sort).is_err());
        let wrong_image = SemanticResourceReceipt::Checked {
            grade_sort,
            grade: vec![1, 2, 3],
            cost_image_fingerprint: [8; 32],
        };
        assert!(validate_roster_resource(profile, &commitment, &wrong_image).is_err());
        commitment.cost_image_fingerprint = None;
        assert!(validate_roster_resource(profile, &commitment, &checked).is_err());
    }

    fn one_host_comm(value: i64) -> Par {
        let channel = new_gstring_par("installed-composite-host".into(), Vec::new(), false);
        let send = Par::default().with_sends(vec![Send {
            chan: Some(channel.clone()),
            data: vec![new_gint_par(value, Vec::new(), false)],
            persistent: false,
            locally_free: Vec::new(),
            connective_used: false,
        }]);
        let receive = new_receive_par(
            vec![ReceiveBind {
                patterns: vec![new_freevar_par(0, Vec::new())],
                source: Some(channel),
                remainder: None,
                free_count: 1,
                cost_signature: None,
            }],
            Par::default(),
            false,
            false,
            1,
            Vec::new(),
            false,
            Vec::new(),
            false,
        );
        send.append(receive)
    }

    fn mixed_regex_fixture(
        host_value: i64,
    ) -> (Arc<RholangLanguageRuntime>, Par, Par, AdmittedLookaheadBinding) {
        let (runtime, token, installed) =
            crate::language_install::tests::installed_flt_adapter_fixture();
        let runtime = Arc::new(runtime);
        let guest = runtime
            .construct_template(
                &token,
                &[RuntimeTemplatePiece::Text("a+".into())],
                &[],
                Some("Pattern"),
                &BTreeMap::new(),
            )
            .expect("installed Regex FLT");
        let handle = runtime
            .resolve(&token, LanguageRight::Reduce)
            .expect("Reduce grant");
        let mut work = 0;
        let mut cancelled = || false;
        let mut budget =
            ReflectedCodecBudget::new(&mut work, 10_000_000, 10_000_000, &mut cancelled);
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).expect("checked adapter");
        let (category, sort) = adapter
            .select_category("Pattern", &mut budget)
            .expect("Pattern");
        let input = adapter
            .to_kernel(
                &guest,
                category,
                SemanticInputLimits {
                    work: 1_000_000,
                    nodes: 10_000,
                    bytes: 1_000_000,
                },
                &mut budget,
            )
            .expect("checked guest term");
        drop(budget);
        let subject = guest.append(one_host_comm(host_value));
        let binding = AdmittedLookaheadBinding {
            path: Vec::new(),
            top_level_expr: Some(0),
            handle,
            installed,
            sort,
            category,
            context: 0,
            input,
        };
        (runtime, token, subject, binding)
    }

    #[test]
    fn empty_history_buckets_are_inert_but_occupied_host_buckets_refuse() {
        let mut host = SpeculativeState::default();
        let channel = Par::default();
        let group = vec![channel.clone()];
        let channel_shard = rspace_plus_plus::rspace::hot_store::shard_of(&channel);
        let group_shard = rspace_plus_plus::rspace::hot_store::shard_of(&group);
        host.data[channel_shard].insert(channel.clone(), Vec::new());
        host.continuations[group_shard].insert(group.clone(), Vec::new());
        host.joins[channel_shard].insert(channel.clone(), Vec::new());
        InstalledCheckedGuestProvider::require_empty_host(&host)
            .expect("empty history-cache buckets carry no host process");

        host.data[channel_shard]
            .get_mut(&channel)
            .unwrap()
            .push(Default::default());
        assert!(InstalledCheckedGuestProvider::require_empty_host(&host).is_err());
        host.data[channel_shard].get_mut(&channel).unwrap().clear();

        host.continuations[group_shard]
            .get_mut(&group)
            .unwrap()
            .push(Arc::new(Default::default()));
        assert!(InstalledCheckedGuestProvider::require_empty_host(&host).is_err());
        host.continuations[group_shard]
            .get_mut(&group)
            .unwrap()
            .clear();

        host.joins[channel_shard]
            .get_mut(&channel)
            .unwrap()
            .push(group);
        assert!(InstalledCheckedGuestProvider::require_empty_host(&host).is_err());
    }

    #[test]
    fn installed_regex_root_uses_checked_rewrite_roster_and_retains_proofs() {
        let (runtime, token, installed) =
            crate::language_install::tests::installed_flt_adapter_fixture();
        let subject = runtime
            .construct_template(
                &token,
                &[RuntimeTemplatePiece::Text("a+".into())],
                &[],
                Some("Pattern"),
                &BTreeMap::new(),
            )
            .expect("actual installed Regex FLT");
        let handle = runtime
            .resolve(&token, LanguageRight::Reduce)
            .expect("Reduce grant");
        let mut work = 0;
        let mut cancelled = || false;
        let mut budget =
            ReflectedCodecBudget::new(&mut work, 10_000_000, 10_000_000, &mut cancelled);
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).expect("checked adapter");
        let (category, sort) = adapter
            .select_category("Pattern", &mut budget)
            .expect("Pattern");
        let input = adapter
            .to_kernel(
                &subject,
                category,
                SemanticInputLimits {
                    work: 1_000_000,
                    nodes: 10_000,
                    bytes: 1_000_000,
                },
                &mut budget,
            )
            .expect("checked root");
        let host = RuntimeBudget::new(Cost::create(10_000_000, "installed lookahead test"));
        let mut provider = InstalledCheckedGuestProvider::new(
            Arc::new(runtime),
            vec![AdmittedLookaheadBinding {
                path: Vec::new(),
                top_level_expr: None,
                handle,
                installed,
                sort,
                category,
                context: 0,
                input,
            }],
            Vec::new(),
            GrantSet::default(),
            host,
        )
        .expect("direct root is supported");
        let empty = SpeculativeState::default();
        let root = provider
            .initial(&subject, &empty, &[])
            .expect("checked initial root");
        let edges = provider
            .complete_roster(&empty, &root)
            .expect("complete Regex step roster");
        assert!(!edges.is_empty(), "ExpandPlus supplies a directed rewrite");
        for (position, edge) in edges.iter().enumerate() {
            assert_eq!(edge.identity.ordinal, position as u64);
            assert!(edge.identity.location.is_empty());
            assert_eq!(edge.successor.slots.len(), 1);
            assert_eq!(edge.successor.public_configuration, edge.successor.slots[0].value);
            assert_ne!(edge.successor.public_configuration, subject);
        }
    }

    #[test]
    fn generated_one_slot_roster_matches_the_shared_kernel_occurrence_for_occurrence() {
        use proptest::prelude::*;
        use proptest::test_runner::{Config, TestRunner};

        let (runtime, token, installed) =
            crate::language_install::tests::installed_flt_adapter_fixture();
        let runtime = Arc::new(runtime);
        let handle = runtime
            .resolve(&token, LanguageRight::Reduce)
            .expect("live Reduce grant");
        let policy = runtime.service().policy().semantic_service;
        let limits = policy.effective(installed.language_core().theory.limits, policy);
        let commitment = installed.commitment();
        let mut runner = TestRunner::new(Config::with_cases(128));
        runner
            .run(&(any::<u8>(), 0u8..3), |(letter, form)| {
                let suffix = match form {
                    0 => "+",
                    1 => "?",
                    _ => "*",
                };
                let pattern = format!("{}{suffix}", char::from(b'a' + letter % 26));
                let subject = runtime
                    .construct_template(
                        &token,
                        &[RuntimeTemplatePiece::Text(pattern)],
                        &[],
                        Some("Pattern"),
                        &BTreeMap::new(),
                    )
                    .map_err(|error| {
                        TestCaseError::fail(format!(
                            "generated Regex construction failed: {error:?}"
                        ))
                    })?;
                let mut work = 0;
                let mut cancelled = || false;
                let mut codec = ReflectedCodecBudget::new(
                    &mut work,
                    10_000_000,
                    limits.boundary_payload_bytes,
                    &mut cancelled,
                );
                let adapter = InstalledFltAdapter::new(&installed, &mut codec)
                    .map_err(|error| TestCaseError::fail(format!("adapter: {error:?}")))?;
                let (category, sort) = adapter
                    .select_category("Pattern", &mut codec)
                    .map_err(|error| TestCaseError::fail(format!("Pattern sort: {error:?}")))?;
                let admit = |codec: &mut ReflectedCodecBudget<'_, _>| {
                    adapter.to_kernel(
                        &subject,
                        category,
                        SemanticInputLimits {
                            work: limits.execution.work,
                            nodes: limits.execution.term_nodes,
                            bytes: limits.execution.term_bytes,
                        },
                        codec,
                    )
                };
                let binding_input = admit(&mut codec)
                    .map_err(|error| TestCaseError::fail(format!("binding input: {error:?}")))?;
                let expected_input = binding_input.exact_key().as_bytes().to_vec();
                let kernel_input = admit(&mut codec)
                    .map_err(|error| TestCaseError::fail(format!("kernel input: {error:?}")))?;
                let prepared = InstalledSemanticBundle::prepare(
                    runtime.service().table(),
                    &handle,
                    &[LanguageRight::Reduce],
                    &mut codec,
                )
                .map_err(|error| TestCaseError::fail(format!("kernel preparation: {error:?}")))?;
                let cost_image = prepared
                    .prepare_costed_roster_image(
                        runtime.service().policy().semantic_image,
                        &mut codec,
                    )
                    .map_err(|error| {
                        TestCaseError::fail(format!("cost-image preparation: {error:?}"))
                    })?;
                let (decision, aggregate) = prepared
                    .execute_step_roster_accounted(
                        sort,
                        kernel_input,
                        cost_image,
                        limits.execution,
                        || false,
                    )
                    .map_err(|error| TestCaseError::fail(format!("kernel roster: {error:?}")))?;
                let SemanticTransitionDecision::ProvenSteps(proven) = decision else {
                    return Err(TestCaseError::fail("kernel did not prove complete step roster"));
                };
                prop_assert_eq!(proven.work, aggregate);
                prop_assert_eq!(&proven.input, &expected_input);
                prop_assert_eq!(proven.language_fingerprint, commitment.language_fingerprint);
                prop_assert_eq!(proven.theory_fingerprint, commitment.theory_fingerprint);
                prop_assert_eq!(proven.relation_sort, sort);
                let reflected = adapter
                    .reflect_rewrite_steps(&proven, sort, &mut codec)
                    .map_err(|error| {
                        TestCaseError::fail(format!("kernel reflection: {error:?}"))
                    })?;
                prop_assert_eq!(reflected.len(), proven.occurrences.len());
                let image = proven.image_fingerprint;
                let mut expected = Vec::new();
                for (occurrence, output) in proven.occurrences.into_iter().zip(reflected) {
                    let receipt =
                        encode_normalization_step_v1(occurrence.receipt.clone(), &mut codec)
                            .map_err(|error| {
                                TestCaseError::fail(format!("proof receipt: {error:?}"))
                            })?;
                    expected.push((occurrence.ordinal, output, receipt, occurrence.receipt.after));
                }
                drop(codec);

                let host = RuntimeBudget::new(Cost::create(10_000_000, "roster property"));
                let mut provider = InstalledCheckedGuestProvider::new(
                    Arc::clone(&runtime),
                    vec![AdmittedLookaheadBinding {
                        path: Vec::new(),
                        top_level_expr: None,
                        handle: handle.clone(),
                        installed: Arc::clone(&installed),
                        sort,
                        category,
                        context: 0,
                        input: binding_input,
                    }],
                    Vec::new(),
                    GrantSet::default(),
                    host.clone(),
                )
                .map_err(|error| TestCaseError::fail(format!("provider: {error:?}")))?;
                let empty = SpeculativeState::default();
                let root = provider
                    .initial(&subject, &empty, &[])
                    .map_err(|error| TestCaseError::fail(format!("provider root: {error:?}")))?;
                let remaining_before_roster = host.remaining().value;
                let prior_charges = host.get_log();
                let edges = provider
                    .complete_roster(&empty, &root)
                    .map_err(|error| TestCaseError::fail(format!("provider roster: {error:?}")))?;
                // Changed by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): was
                // "Primitive work is a diagnostic cost in cost-accounted Rholang; only COMM
                // consumes source-token units. Compare the exact additional primitive receipt,
                // not remaining phlogiston."
                // Only COMM consumes source-token units, and installed lookahead host work is
                // not metered: the roster adds no receipt and leaves remaining phlogiston as is.
                prop_assert_eq!(host.remaining().value, remaining_before_roster);
                let mut additional_charges = host.get_log();
                for prior in prior_charges {
                    let Some(position) = additional_charges.iter().position(|cost| cost == &prior)
                    else {
                        return Err(TestCaseError::fail("prior host cost receipt disappeared"));
                    };
                    additional_charges.remove(position);
                }
                // Changed by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16):
                // the roster no longer writes a host receipt.
                // prop_assert_eq!(additional_charges.len(), 1);
                // prop_assert_eq!(
                //     additional_charges[0].operation.as_ref(),
                //     "installed lookahead guest operation"
                // );
                // prop_assert!(
                //     additional_charges[0].value
                //         >= i64::try_from(aggregate).expect("bounded kernel aggregate")
                // );
                prop_assert!(
                    additional_charges.is_empty(),
                    "installed lookahead host work is not metered"
                );
                prop_assert_eq!(edges.len(), expected.len());
                for (edge, (ordinal, output, receipt, after)) in edges.iter().zip(&expected) {
                    prop_assert_eq!(edge.identity.ordinal, *ordinal as u64);
                    prop_assert_eq!(edge.identity.owner, commitment.language_fingerprint);
                    prop_assert_eq!(edge.identity.image, image);
                    prop_assert!(edge.identity.location.is_empty());
                    prop_assert_eq!(edge.identity.top_level_expr, None);
                    prop_assert_eq!(&edge.identity.receipt, receipt);
                    prop_assert_eq!(&edge.successor.public_configuration, output);
                    prop_assert_eq!(&edge.successor.slots[0].value, output);
                    prop_assert_eq!(&edge.successor.slots[0].exact_key, after);
                }
                Ok(())
            })
            .expect("complete one-slot provider roster refines the shared kernel");
    }

    #[tokio::test]
    async fn service_replies_with_a_real_installed_regex_rewrite_not_the_inert_root() {
        let (runtime, token, installed) =
            crate::language_install::tests::installed_flt_adapter_fixture();
        let subject = runtime
            .construct_template(
                &token,
                &[RuntimeTemplatePiece::Text("a+".into())],
                &[],
                Some("Pattern"),
                &BTreeMap::new(),
            )
            .expect("actual installed Regex FLT");
        let handle = runtime
            .resolve(&token, LanguageRight::Reduce)
            .expect("Reduce grant");
        let mut work = 0;
        let mut cancelled = || false;
        let mut budget =
            ReflectedCodecBudget::new(&mut work, 10_000_000, 10_000_000, &mut cancelled);
        let adapter = InstalledFltAdapter::new(&installed, &mut budget).expect("checked adapter");
        let (category, sort) = adapter
            .select_category("Pattern", &mut budget)
            .expect("Pattern");
        let input = adapter
            .to_kernel(
                &subject,
                category,
                SemanticInputLimits {
                    work: 1_000_000,
                    nodes: 10_000,
                    bytes: 1_000_000,
                },
                &mut budget,
            )
            .expect("checked root");
        let binding = AdmittedLookaheadBinding {
            path: Vec::new(),
            top_level_expr: None,
            handle,
            installed,
            sort,
            category,
            context: 0,
            input,
        };
        let host = RuntimeBudget::new(Cost::create(10_000_000, "installed lookahead service test"));
        let response = LookaheadService::serve(
            LookaheadRequest::new(subject.clone(), Lookahead::Unbounded)
                .with_projection(LeafProjection::InstalledGuestRoot)
                .with_installed_bindings(Arc::new(runtime), vec![binding]),
            Blake2b512Random::create_from_length(128),
            &host,
        )
        .await
        .settle(&host, Cost::create(1, "installed lookahead test charge"))
        .expect("the host can pay for the exploration")
        .expect("bounded installed service request");
        assert!(response.error.is_none());
        assert!(response.failure.is_empty());
        assert!(response.truncated.is_empty());
        assert!(!response.reply.is_empty(), "a+ has a checked successor");
        assert!(response.reply.iter().all(|result| result != &subject));
        assert!(response.exploration.success.iter().all(|leaf| {
            leaf.trace.len() == 1
                && matches!(
                    leaf.trace.step_identities().as_slice(),
                    [TraceStepIdentity::GuestRewrite(_)]
                )
        }));
    }

    #[tokio::test]
    async fn top_level_installed_guest_and_host_comm_share_one_every_trace_search() {
        let (runtime, _, subject, binding) = mixed_regex_fixture(1);
        let host = RuntimeBudget::new(Cost::create(10_000_000, "mixed lookahead test"));
        // Changed by the merge of feature/cost-accounted-rho: the node now refuses a
        // resting commit in a space that is not CostV2 (rspace++ `ops_resting.rs`), so
        // a search that fires a host COMM takes the standalone path. The call was
        // `LookaheadService::serve(`.
        let response = LookaheadService::serve_local(
            LookaheadRequest::new(subject.clone(), Lookahead::Steps(2))
                .with_projection(LeafProjection::Configuration)
                .with_installed_bindings(runtime, vec![binding]),
            Blake2b512Random::create_from_length(128),
            &host,
        )
        .await
        .settle(&host, Cost::create(1, "installed lookahead test charge"))
        .expect("the host can pay for the exploration")
        .expect("mixed installed search is admitted");
        assert!(response.error.is_none());
        assert!(response.failure.is_empty());
        assert!(response.truncated.is_empty());
        assert_eq!(
            response.exploration.success.len(),
            2,
            "one guest edge and one host COMM have both orders"
        );
        let identities: Vec<_> = response
            .exploration
            .success
            .iter()
            .map(|leaf| leaf.trace.step_identities())
            .chain(
                response
                    .exploration
                    .truncated
                    .iter()
                    .map(|leaf| leaf.branch.trace.step_identities()),
            )
            .collect();
        assert!(identities.iter().any(|trace| matches!(
            trace.as_slice(),
            [TraceStepIdentity::HostComm(_), TraceStepIdentity::GuestRewrite(_)]
        )));
        assert!(identities.iter().any(|trace| matches!(
            trace.as_slice(),
            [TraceStepIdentity::GuestRewrite(_), TraceStepIdentity::HostComm(_)]
        )));
    }

    /// The Regex fixture owner and one installed `Pattern` FLT for each
    /// source.
    fn regex_guests(
        sources: &[&str],
    ) -> (
        Arc<RholangLanguageRuntime>,
        Par,
        Arc<mettail_grammar_core::InstalledLanguage>,
        Vec<Par>,
    ) {
        let (runtime, token, installed) =
            crate::language_install::tests::installed_flt_adapter_fixture();
        let mut guests = Vec::with_capacity(sources.len());
        for source in sources {
            guests.push(
                runtime
                    .construct_template(
                        &token,
                        &[RuntimeTemplatePiece::Text((*source).into())],
                        &[],
                        Some("Pattern"),
                        &BTreeMap::new(),
                    )
                    .expect("installed Regex FLT"),
            );
        }
        (Arc::new(runtime), token, installed, guests)
    }

    /// The admitted binding of one Regex `Pattern` slot at top-level
    /// expression `index`.
    fn regex_slot_binding(
        runtime: &RholangLanguageRuntime,
        token: &Par,
        installed: &Arc<mettail_grammar_core::InstalledLanguage>,
        guest: &Par,
        index: usize,
    ) -> AdmittedLookaheadBinding {
        let handle = runtime
            .resolve(token, LanguageRight::Reduce)
            .expect("Reduce grant");
        let mut work = 0;
        let mut cancelled = || false;
        let mut budget =
            ReflectedCodecBudget::new(&mut work, 10_000_000, 10_000_000, &mut cancelled);
        let adapter = InstalledFltAdapter::new(installed, &mut budget).expect("checked adapter");
        let (category, sort) = adapter
            .select_category("Pattern", &mut budget)
            .expect("Pattern");
        let input = adapter
            .to_kernel(
                guest,
                category,
                SemanticInputLimits {
                    work: 1_000_000,
                    nodes: 10_000,
                    bytes: 1_000_000,
                },
                &mut budget,
            )
            .expect("checked guest term");
        AdmittedLookaheadBinding {
            path: Vec::new(),
            top_level_expr: Some(index),
            handle,
            installed: Arc::clone(installed),
            sort,
            category,
            context: 0,
            input,
        }
    }

    /// Model `guest_step_frame` and `host_step_preserves_slots`: at the root
    /// of a two-slot subject each guest edge changes its own slot only and
    /// keeps the host state, and the host COMM keeps both slots. The locator
    /// of slot `i` is `["expr", i]`.
    #[tokio::test]
    async fn slot_step_changes_one_slot() {
        let (runtime, token, installed, guests) = regex_guests(&["a+", "b+"]);
        let bindings = guests
            .iter()
            .enumerate()
            .map(|(index, guest)| regex_slot_binding(&runtime, &token, &installed, guest, index))
            .collect();
        let subject = guests[0]
            .clone()
            .append(guests[1].clone())
            .append(one_host_comm(5));
        let host = RuntimeBudget::new(Cost::create(10_000_000, "two-slot frame test"));
        let sandbox = crate::speculation::SpeculativeSandbox::new_standalone()
            .await
            .expect("speculative sandbox");
        sandbox
            .fund_from_standalone(&host)
            .expect("fund local sandbox");
        let provider = InstalledCheckedGuestProvider::new(
            Arc::clone(&runtime),
            bindings,
            Vec::new(),
            GrantSet::default(),
            host,
        )
        .expect("two closed top-level slots");
        let mut explorer = Explorer::with_checked_guest_provider(&sandbox, provider);
        let cut = explorer
            .explore(subject, Blake2b512Random::create_from_bytes(&[23; 128]), Lookahead::Steps(1))
            .await
            .expect("one two-slot search level");
        assert!(cut.failure.is_empty());
        let host_part = |configuration: &Par| {
            let mut host = configuration.clone();
            host.exprs.clear();
            host
        };
        let mut guest_edges = [0usize; 2];
        let mut guest_hosts = Vec::new();
        let mut comm_hosts = Vec::new();
        for leaf in &cut.truncated {
            let guest = leaf
                .branch
                .guest
                .as_ref()
                .expect("every branch keeps its slots");
            assert_eq!(guest.slots.len(), 2);
            let slot_exprs: Vec<_> = guest
                .slots
                .iter()
                .map(|slot| slot.value.exprs[0].clone())
                .collect();
            assert_eq!(guest.public_configuration.exprs, slot_exprs);
            let changed: Vec<usize> = guest
                .slots
                .iter()
                .zip(&guests)
                .enumerate()
                .filter(|(_, (slot, before))| slot.value != **before)
                .map(|(index, _)| index)
                .collect();
            match leaf.trace().step_identities().as_slice() {
                [TraceStepIdentity::GuestRewrite(identity)] => {
                    let [slot] = changed.as_slice() else {
                        panic!("a guest edge changes exactly one slot: {changed:?}");
                    };
                    assert_eq!(identity.top_level_expr, u32::try_from(*slot).ok());
                    guest_edges[*slot] += 1;
                    guest_hosts.push(host_part(&guest.public_configuration));
                },
                [TraceStepIdentity::HostComm(_)] => {
                    assert!(changed.is_empty(), "a host COMM keeps both slots");
                    comm_hosts.push(host_part(&guest.public_configuration));
                },
                other => panic!("one step for each branch: {other:?}"),
            }
        }
        assert!(guest_edges.iter().all(|edges| *edges > 0), "each slot has guest edges");
        assert!(
            guest_hosts.windows(2).all(|pair| pair[0] == pair[1]),
            "guest edges keep the host state"
        );
        assert_eq!(comm_hosts.len(), 1);
        assert_ne!(comm_hosts[0], guest_hosts[0], "the host COMM changes the host state");
    }

    /// Model `roster_is_union` and `roster_lists_each_proof_once`: the roster
    /// of a two-slot configuration is the roster of slot 0 and then the
    /// roster of slot 1. Each proof appears once, under the locator of its
    /// slot, and its successor keeps the other slot.
    #[test]
    fn roster_has_every_slot_proof() {
        let (runtime, token, installed, guests) = regex_guests(&["a+", "b+"]);
        let host = RuntimeBudget::new(Cost::create(10_000_000, "two-slot roster test"));
        let empty = SpeculativeState::default();
        let roster = |subject: &Par, slots: &[&Par]| {
            let bindings = slots
                .iter()
                .enumerate()
                .map(|(index, guest)| {
                    regex_slot_binding(&runtime, &token, &installed, guest, index)
                })
                .collect();
            let mut provider = InstalledCheckedGuestProvider::new(
                Arc::clone(&runtime),
                bindings,
                Vec::new(),
                GrantSet::default(),
                host.clone(),
            )
            .expect("closed top-level slots");
            let host_program = provider
                .prepare_host_program(subject)
                .expect("split at every slot");
            assert!(host_program.exprs.is_empty(), "every expression is a slot");
            let initial = provider
                .initial(subject, &empty, &[])
                .expect("checked slots");
            let edges = provider
                .complete_roster(&empty, &initial)
                .expect("complete roster");
            (initial, edges)
        };
        let both = guests[0].clone().append(guests[1].clone());
        let (initial, edges) = roster(&both, &[&guests[0], &guests[1]]);
        let (_, first) = roster(&guests[0], &[&guests[0]]);
        let (_, second) = roster(&guests[1], &[&guests[1]]);
        assert!(!first.is_empty() && !second.is_empty(), "ExpandPlus rewrites each slot");
        assert_eq!(edges.len(), first.len() + second.len());
        for (slot, offset, alone) in [(0usize, 0, &first), (1, first.len(), &second)] {
            for (position, single) in alone.iter().enumerate() {
                let edge = &edges[offset + position];
                assert_eq!(edge.identity.top_level_expr, u32::try_from(slot).ok());
                assert_eq!(edge.identity.ordinal, single.identity.ordinal);
                assert_eq!(edge.identity.receipt, single.identity.receipt);
                assert_eq!(edge.successor.slots[slot].value, single.successor.slots[0].value);
                assert_eq!(
                    edge.successor.slots[slot].exact_key,
                    single.successor.slots[0].exact_key
                );
                assert_eq!(edge.successor.slots[1 - slot], initial.slots[1 - slot]);
            }
        }
        let mut proofs: Vec<_> = edges
            .iter()
            .map(|edge| (edge.identity.top_level_expr, edge.identity.ordinal))
            .collect();
        proofs.sort_unstable();
        proofs.dedup();
        assert_eq!(proofs.len(), edges.len(), "each proof appears once");
    }

    #[tokio::test]
    async fn revoked_installed_owner_refuses_retained_host_comm_resume_before_firing() {
        let (runtime, token, subject, binding) = mixed_regex_fixture(7);
        let host = RuntimeBudget::new(Cost::create(10_000_000, "revoked mixed lookahead test"));
        let sandbox = crate::speculation::SpeculativeSandbox::new_standalone()
            .await
            .expect("speculative sandbox");
        sandbox
            .fund_from_standalone(&host)
            .expect("fund local sandbox");
        let provider = InstalledCheckedGuestProvider::new(
            Arc::clone(&runtime),
            vec![binding],
            Vec::new(),
            GrantSet::default(),
            host,
        )
        .expect("one checked top-level guest");
        let mut explorer = Explorer::with_checked_guest_provider(&sandbox, provider);
        let cut = explorer
            .explore(subject, Blake2b512Random::create_from_bytes(&[41; 128]), Lookahead::Steps(1))
            .await
            .expect("one mixed search level");
        let host_branch = cut
            .truncated
            .iter()
            .find(|leaf| {
                matches!(
                    leaf.trace().step_identities().as_slice(),
                    [TraceStepIdentity::HostComm(_)]
                )
            })
            .expect("host-only first step retains the installed guest")
            .branch
            .clone();
        assert!(host_branch.guest.is_some());
        let committed_before = sandbox.consumed().value;
        runtime
            .revoke(&token)
            .expect("revoke installed Reduce owner");
        let resumed = explorer.resume(&[host_branch], Lookahead::Steps(1)).await;
        assert!(matches!(resumed,
            Err(SpeculationError::Bootstrap(message))
                if message == "installed lookahead owner is revoked or lacks Reduce"));
        assert_eq!(
            sandbox.consumed().value,
            committed_before,
            "revoked resume cannot fire another host or guest edge"
        );
    }

    #[test]
    fn generated_retained_resume_rechecks_live_owner_without_an_extra_charge() {
        use proptest::prelude::*;
        use proptest::test_runner::{Config, TestRunner};

        let tokio = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .expect("resume property runtime");
        TestRunner::new(Config::with_cases(32))
            .run(&(any::<i16>(), any::<u8>(), any::<bool>()), |(value, seed, revoke)| {
                tokio.block_on(async {
                    let (runtime, token, subject, binding) = mixed_regex_fixture(i64::from(value));
                    let host = RuntimeBudget::new(Cost::create(10_000_000, "resume property"));
                    let sandbox = crate::speculation::SpeculativeSandbox::new_standalone()
                        .await
                        .expect("standalone sandbox");
                    sandbox
                        .fund_from_standalone(&host)
                        .expect("standalone funding");
                    let provider = InstalledCheckedGuestProvider::new(
                        Arc::clone(&runtime),
                        vec![binding],
                        Vec::new(),
                        GrantSet::default(),
                        host.clone(),
                    )
                    .expect("installed provider");
                    let mut explorer = Explorer::with_checked_guest_provider(&sandbox, provider);
                    let cut = explorer
                        .explore(
                            subject,
                            Blake2b512Random::create_from_bytes(&[seed; 128]),
                            Lookahead::Steps(1),
                        )
                        .await
                        .expect("one mixed level");
                    let branch = cut
                        .truncated
                        .iter()
                        .find(|leaf| {
                            matches!(
                                leaf.trace().step_identities().as_slice(),
                                [TraceStepIdentity::HostComm(_)]
                            )
                        })
                        .expect("retained host-first branch")
                        .branch
                        .clone();
                    prop_assert!(branch.guest.is_some());
                    let before = sandbox.consumed().value;
                    let host_before = host.remaining();
                    let host_only = LookaheadService::resume(
                        std::slice::from_ref(&branch),
                        Lookahead::Steps(1),
                        &LeafProjection::Configuration,
                        crate::speculation::search::TraceMode::EveryTrace,
                        Vec::new(),
                        &host,
                    )
                    .await
                    .settle(&host, Cost::create(1, "host-only resume refusal"))
                    .expect("pre-sandbox refusal has no charge");
                    prop_assert!(matches!(host_only, Err(SpeculationError::Bootstrap(message))
                        if message.contains("live checked provider")));
                    prop_assert_eq!(&host.remaining(), &host_before);
                    if revoke {
                        runtime.revoke(&token).expect("revoke owner after cut");
                    }
                    let resumed = explorer.resume(&[branch], Lookahead::Steps(1)).await;
                    if revoke {
                        prop_assert!(matches!(resumed, Err(SpeculationError::Bootstrap(message))
                            if message == "installed lookahead owner is revoked or lacks Reduce"));
                    } else {
                        let resumed = resumed.expect("live owner resumes the retained guest");
                        prop_assert!(resumed.failure.is_empty());
                        prop_assert!(resumed.truncated.is_empty());
                        prop_assert_eq!(resumed.success.len(), 1);
                        prop_assert!(matches!(
                            resumed.success[0].trace.step_identities().as_slice(),
                            [TraceStepIdentity::HostComm(_), TraceStepIdentity::GuestRewrite(_)]
                        ));
                    }
                    prop_assert_eq!(sandbox.consumed().value, before);
                    prop_assert_eq!(&host.remaining(), &host_before);
                    Ok(())
                })
            })
            .expect("live authority controls retained resume without an extra COMM");
    }

    #[test]
    fn generated_installed_guest_and_host_comm_keep_both_bfs_interleavings() {
        use proptest::prelude::*;
        use proptest::test_runner::{Config, TestRunner};

        let tokio = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .expect("lookahead test runtime");
        let (runtime, token, installed) =
            crate::language_install::tests::installed_flt_adapter_fixture();
        let runtime = Arc::new(runtime);
        let handle = runtime
            .resolve(&token, LanguageRight::Reduce)
            .expect("live Reduce grant");
        let commitment = installed.commitment();
        let mut runner = TestRunner::new(Config::with_cases(128));
        runner
            .run(&(any::<u8>(), any::<bool>(), any::<i16>()), |(letter, optional, value)| {
                let suffix = if optional { "?" } else { "+" };
                let pattern = format!("{}{suffix}", char::from(b'a' + letter % 26));
                let guest = runtime
                    .construct_template(
                        &token,
                        &[RuntimeTemplatePiece::Text(pattern)],
                        &[],
                        Some("Pattern"),
                        &BTreeMap::new(),
                    )
                    .map_err(|error| TestCaseError::fail(format!("guest: {error:?}")))?;
                let mut work = 0;
                let mut cancelled = || false;
                let mut budget =
                    ReflectedCodecBudget::new(&mut work, 10_000_000, 10_000_000, &mut cancelled);
                let adapter = InstalledFltAdapter::new(&installed, &mut budget)
                    .map_err(|error| TestCaseError::fail(format!("adapter: {error:?}")))?;
                let (category, sort) = adapter
                    .select_category("Pattern", &mut budget)
                    .map_err(|error| TestCaseError::fail(format!("category: {error:?}")))?;
                let input = adapter
                    .to_kernel(
                        &guest,
                        category,
                        SemanticInputLimits {
                            work: 1_000_000,
                            nodes: 10_000,
                            bytes: 1_000_000,
                        },
                        &mut budget,
                    )
                    .map_err(|error| TestCaseError::fail(format!("guest input: {error:?}")))?;
                drop(budget);

                let subject = guest.append(one_host_comm(i64::from(value)));
                let binding = AdmittedLookaheadBinding {
                    path: Vec::new(),
                    top_level_expr: Some(0),
                    handle: handle.clone(),
                    installed: Arc::clone(&installed),
                    sort,
                    category,
                    context: 0,
                    input,
                };
                let host = RuntimeBudget::new(Cost::create(10_000_000, "mixed trace property"));
                // Changed by the merge of feature/cost-accounted-rho: the node now refuses a
                // resting commit in a space that is not CostV2 (rspace++ `ops_resting.rs`),
                // so a search that fires a host COMM takes the standalone path. The call was
                // `LookaheadService::serve(`.
                let response = tokio
                    .block_on(LookaheadService::serve_local(
                        LookaheadRequest::new(subject, Lookahead::Steps(2))
                            .with_projection(LeafProjection::Configuration)
                            .with_installed_bindings(Arc::clone(&runtime), vec![binding]),
                        Blake2b512Random::create_from_length(128),
                        &host,
                    ))
                    .settle(&host, Cost::create(1, "mixed trace property COMM"))
                    .map_err(|error| TestCaseError::fail(format!("settlement: {error:?}")))?
                    .map_err(|error| TestCaseError::fail(format!("mixed search: {error:?}")))?;
                prop_assert!(response.error.is_none());
                prop_assert!(response.failure.is_empty());
                prop_assert!(response.truncated.is_empty());
                prop_assert_eq!(response.exploration.success.len(), 2);

                let mut host_then_guest = None;
                let mut guest_then_host = None;
                for leaf in &response.exploration.success {
                    let terminal = leaf.trace.public_nodes().last().cloned();
                    match leaf.trace.step_identities().as_slice() {
                        [TraceStepIdentity::HostComm(host_id), TraceStepIdentity::GuestRewrite(guest_id)] => {
                            host_then_guest = Some((host_id.clone(), guest_id.clone(), terminal));
                        },
                        [TraceStepIdentity::GuestRewrite(guest_id), TraceStepIdentity::HostComm(host_id)] => {
                            guest_then_host = Some((host_id.clone(), guest_id.clone(), terminal));
                        },
                        _ => return Err(TestCaseError::fail("mixed BFS omitted or added an edge")),
                    }
                }
                let (Some(host_then_guest), Some(guest_then_host)) =
                    (host_then_guest, guest_then_host)
                else {
                    return Err(TestCaseError::fail("mixed BFS lost one interleaving"));
                };
                prop_assert_eq!(&host_then_guest.0, &guest_then_host.0);
                prop_assert_eq!(&host_then_guest.1, &guest_then_host.1);
                prop_assert_eq!(&host_then_guest.2, &guest_then_host.2);
                prop_assert_eq!(host_then_guest.1.owner, commitment.language_fingerprint);
                prop_assert_eq!(host_then_guest.1.top_level_expr, Some(0));
                Ok(())
            })
            .expect("generated installed Regex and host COMM preserve both BFS paths");
    }
}
