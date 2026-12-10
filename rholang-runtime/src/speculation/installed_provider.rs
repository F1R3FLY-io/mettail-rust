//! Checked installed one-step rewrites for lookahead's existing breadth-first search.
//!
//! The admitted slice is one closed root FLT or one exact top-level FLT beside
//! ordinary host processes. Host and guest state remain separate: a rewrite
//! changes only the checked guest slot, never a tuplespace snapshot. Mixed
//! states use the checked top-level split and composite reifier; nested guests
//! and ambiguous locators are refused.
//!
//! Each binding of this provider is a slot. Admission keeps a claimed `Data`
//! occurrence out of the slot list, so that occurrence stays inert and never
//! reaches this provider.

use std::sync::Arc;

use mettail_dovetail_runtime::{
    SemanticInputLimits, SemanticResourceReceipt, SemanticTransitionDecision,
    SemanticTransitionInput, SemanticTransitionLimits,
};
use mettail_grammar_core::{InstallCommitment, LanguageRight, TheoryResourceProfileV1};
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

use super::occurrences::{
    scan_top_level_reflected_exprs, split_preflighted_top_level_expr, validate_reifiable_host_par,
};
use super::search::{CheckedGuestEdge, CheckedGuestProvider};
use super::server::AdmittedLookaheadBinding;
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
    bindings: Vec<AdmittedLookaheadBinding>,
    // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
    // host: RuntimeBudget,
    staged_guest: Option<Par>,
}

impl InstalledCheckedGuestProvider {
    pub(crate) fn new(
        runtime: Arc<RholangLanguageRuntime>,
        bindings: Vec<AdmittedLookaheadBinding>,
        // Changed by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16):
        // the provider no longer charges the host. The parameter was `host`.
        _host: RuntimeBudget,
    ) -> Result<Self, SpeculationError> {
        if bindings.len() != 1 || !bindings[0].path.is_empty() || bindings[0].context != 0 {
            return Err(refuse("installed lookahead currently requires one closed root binding"));
        }
        Ok(Self {
            runtime,
            bindings,
            // Disabled by the DR-131 extension to F1R3Lang (user decision 1 of 2026-10-16): host work is not metered.
            // host,
            staged_guest: None,
        })
    }

    fn binding(&self) -> &AdmittedLookaheadBinding {
        &self.bindings[0]
    }

    fn metered<T>(
        &self,
        operation: impl FnOnce(
            &mut ReflectedCodecBudget<'_, fn() -> bool>,
            SemanticTransitionLimits,
        ) -> Result<T, SpeculationError>,
    ) -> Result<T, SpeculationError> {
        let policy = self.runtime.service().policy().semantic_service;
        let limits =
            policy.effective(self.binding().installed.language_core().theory.limits, policy);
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
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<(), SpeculationError> {
        budget
            .charge(1, 0)
            .map_err(|_| refuse("installed lookahead owner check exhausted budget"))?;
        let binding = self.binding();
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
            let fingerprint = grammar_fingerprint_label(
                self.binding().installed.commitment().language_fingerprint,
            );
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
                self.binding().category,
                SemanticInputLimits {
                    work: limits.work,
                    nodes: limits.term_nodes,
                    bytes: limits.term_bytes,
                },
                budget,
            )
            .map_err(|_| refuse("installed lookahead guest value failed exact re-admission"))
    }

    fn composite_public<C: FnMut() -> bool>(
        &self,
        host: &SpeculativeState,
        guest: &Par,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Par, SpeculationError> {
        for (channel, data) in host.data.iter().flat_map(|shard| shard.iter()) {
            validate_reifiable_host_par(channel, COMPOSITE_REIFICATION_DEPTH, budget)
                .map_err(|_| refuse("installed lookahead host channel is not safely reifiable"))?;
            for datum in data {
                budget
                    .charge(1, std::mem::size_of_val(datum))
                    .map_err(|_| refuse("installed lookahead host datum exceeds budget"))?;
                for value in &datum.a.pars {
                    validate_reifiable_host_par(value, COMPOSITE_REIFICATION_DEPTH, budget)
                        .map_err(|_| {
                            refuse("installed lookahead host datum hides a guest or exceeds budget")
                        })?;
                }
            }
        }
        for (channels, waiting) in host.continuations.iter().flat_map(|shard| shard.iter()) {
            for channel in channels {
                validate_reifiable_host_par(channel, COMPOSITE_REIFICATION_DEPTH, budget).map_err(
                    |_| refuse("installed lookahead receive channel is not safely reifiable"),
                )?;
            }
            for continuation in waiting {
                budget
                    .charge(1, std::mem::size_of_val(continuation))
                    .map_err(|_| refuse("installed lookahead continuation exceeds budget"))?;
                for pattern in continuation.patterns.iter() {
                    for value in &pattern.patterns {
                        validate_reifiable_host_par(value, COMPOSITE_REIFICATION_DEPTH, budget)
                            .map_err(|_| refuse("installed lookahead host pattern hides a guest or exceeds budget"))?;
                    }
                }
                if let Some(guard) = &continuation.continuation.guard {
                    validate_reifiable_host_par(guard, COMPOSITE_REIFICATION_DEPTH, budget)
                        .map_err(|_| {
                            refuse("installed lookahead host guard hides a guest or exceeds budget")
                        })?;
                }
                if let Some(TaggedCont::ParBody(body)) = &continuation.continuation.tagged_cont {
                    if let Some(process) = &body.body {
                        validate_reifiable_host_par(process, COMPOSITE_REIFICATION_DEPTH, budget)
                            .map_err(|_| {
                            refuse("installed lookahead host body hides a guest or exceeds budget")
                        })?;
                    }
                }
            }
        }
        for channel in host.joins.iter().flat_map(|shard| shard.keys()) {
            validate_reifiable_host_par(channel, COMPOSITE_REIFICATION_DEPTH, budget)
                .map_err(|_| refuse("installed lookahead join channel is not safely reifiable"))?;
        }
        let reified = super::delivery::reify(host)
            .map_err(|_| refuse("installed lookahead host state cannot be reified"))?;
        budget
            .charge(1, std::mem::size_of::<Par>())
            .map_err(|_| refuse("installed lookahead composite assembly exceeds budget"))?;
        Ok(reified.append(guest.clone()))
    }
}

impl CheckedGuestProvider for InstalledCheckedGuestProvider {
    fn prepare_host_program(&mut self, submitted: &Par) -> Result<Par, SpeculationError> {
        let Some(index) = self.binding().top_level_expr else {
            return Ok(submitted.clone());
        };
        let (host_program, guest) = self.metered(|budget, _limits| {
            self.live_owner(budget)?;
            let occurrences = scan_top_level_reflected_exprs(submitted, budget).map_err(|_| {
                refuse("installed composite subject scan failed or exceeded budget")
            })?;
            let [occurrence] = occurrences.as_slice() else {
                return Err(refuse("installed composite requires exactly one top-level guest"));
            };
            if occurrence.index != index {
                return Err(refuse("installed composite locator changed before saturation"));
            }
            let fingerprint = grammar_fingerprint_label(
                self.binding().installed.commitment().language_fingerprint,
            );
            if occurrence.fingerprint != fingerprint {
                return Err(refuse("installed composite owner changed before saturation"));
            }
            split_preflighted_top_level_expr(submitted, index)
                .ok_or_else(|| refuse("installed composite locator disappeared after preflight"))
        })?;
        self.staged_guest = Some(guest);
        Ok(host_program)
    }

    fn initial(
        &mut self,
        submitted: &Par,
        saturated_host: &SpeculativeState,
    ) -> Result<CheckedGuestConfiguration, SpeculationError> {
        let composite = self.binding().top_level_expr.is_some();
        if !composite {
            Self::require_empty_host(saturated_host)?;
        }
        let guest = if composite {
            self.staged_guest
                .take()
                .ok_or_else(|| refuse("installed composite was not split before saturation"))?
        } else {
            submitted.clone()
        };
        self.metered(|budget, limits| {
            self.live_owner(budget)?;
            let binding = self.binding();
            let adapter = InstalledFltAdapter::new(&binding.installed, budget)
                .map_err(|_| refuse("installed lookahead FLT adapter could not be prepared"))?;
            let checked = self.checked_input(&guest, &adapter, limits, budget)?;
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
            let public_configuration = if composite {
                self.composite_public(saturated_host, &guest, budget)?
            } else {
                guest.clone()
            };
            Ok(CheckedGuestConfiguration {
                slots: vec![GuestSlotState {
                    binding_index: 0,
                    value: guest,
                    exact_key: key.to_vec(),
                }],
                public_configuration,
            })
        })
    }

    fn complete_roster(
        &mut self,
        host: &SpeculativeState,
        current: &CheckedGuestConfiguration,
    ) -> Result<Vec<CheckedGuestEdge>, SpeculationError> {
        let composite = self.binding().top_level_expr.is_some();
        if !composite {
            Self::require_empty_host(host)?;
        }
        let [slot] = current.slots.as_slice() else {
            return Err(refuse("installed lookahead lost its single checked root slot"));
        };
        if slot.binding_index != 0 || (!composite && current.public_configuration != slot.value) {
            return Err(refuse("installed lookahead root configuration is inconsistent"));
        }
        self.metered(|budget, limits| {
            self.live_owner(budget)?;
            if composite
                && self.composite_public(host, &slot.value, budget)? != current.public_configuration
            {
                return Err(refuse(
                    "installed composite public state differs from checked host and guest",
                ));
            }
            let binding = self.binding();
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
            let input = self.checked_input(&slot.value, &adapter, limits, budget)?;
            if input.exact_key().as_bytes() != slot.exact_key {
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
                || proven.input != slot.exact_key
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
                    || occurrence.receipt.before != slot.exact_key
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
                let checked = self.checked_input(&output, &adapter, limits, budget)?;
                let key = checked.exact_key().as_bytes();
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
                let identity = match binding.top_level_expr {
                    Some(index) => GuestRewriteIdentity::top_level_expr(
                        u32::try_from(index)
                            .map_err(|_| refuse("installed composite locator overflow"))?,
                        commitment.language_fingerprint,
                        proven.image_fingerprint,
                        ordinal,
                        receipt,
                    ),
                    None => GuestRewriteIdentity::new(
                        binding.path.clone(),
                        commitment.language_fingerprint,
                        proven.image_fingerprint,
                        ordinal,
                        receipt,
                    ),
                };
                edges.push(CheckedGuestEdge {
                    identity,
                    successor: CheckedGuestConfiguration {
                        slots: vec![GuestSlotState {
                            binding_index: 0,
                            value: output.clone(),
                            exact_key: key.to_vec(),
                        }],
                        public_configuration: if composite {
                            self.composite_public(host, &output, budget)?
                        } else {
                            output
                        },
                    },
                });
            }
            Ok(edges)
        })
    }

    fn after_host_comm(
        &mut self,
        previous: &CheckedGuestConfiguration,
        host: &SpeculativeState,
    ) -> Result<CheckedGuestConfiguration, SpeculationError> {
        let composite = self.binding().top_level_expr.is_some();
        if !composite {
            Self::require_empty_host(host)?;
        }
        let [slot] = previous.slots.as_slice() else {
            return Err(refuse("installed lookahead lost its single checked root slot"));
        };
        if slot.binding_index != 0 || (!composite && previous.public_configuration != slot.value) {
            return Err(refuse("installed lookahead root configuration is inconsistent"));
        }
        self.metered(|budget, limits| {
            self.live_owner(budget)?;
            let adapter = InstalledFltAdapter::new(&self.binding().installed, budget)
                .map_err(|_| refuse("installed lookahead FLT adapter could not be prepared"))?;
            let input = self.checked_input(&slot.value, &adapter, limits, budget)?;
            if input.exact_key().as_bytes() != slot.exact_key {
                return Err(refuse("installed lookahead root changed after host COMM"));
            }
            let retained_bytes = slot
                .exact_key
                .len()
                .checked_mul(2)
                .ok_or_else(|| refuse("installed lookahead retained root is too large"))?;
            budget
                .charge(2, retained_bytes)
                .map_err(|_| refuse("installed lookahead retained root exceeds budget"))?;
            if composite {
                Ok(CheckedGuestConfiguration {
                    slots: previous.slots.clone(),
                    public_configuration: self.composite_public(host, &slot.value, budget)?,
                })
            } else {
                Ok(previous.clone())
            }
        })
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
            host,
        )
        .expect("direct root is supported");
        let empty = SpeculativeState::default();
        let root = provider
            .initial(&subject, &empty)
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
                    host.clone(),
                )
                .map_err(|error| TestCaseError::fail(format!("provider: {error:?}")))?;
                let empty = SpeculativeState::default();
                let root = provider
                    .initial(&subject, &empty)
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
        let provider =
            InstalledCheckedGuestProvider::new(Arc::clone(&runtime), vec![binding], host)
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
