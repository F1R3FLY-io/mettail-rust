//! Capability-authorized execution of installed semantic theories.
//!
//! Kernel execution ceilings and cumulative boundary payload reservations are
//! different measures. In particular, a kernel output-size ceiling is not an
//! allocation budget, and logical work is not a semantic Cost(G) grade.

use crate::installed_flt::{InstalledFltAdapter, InstalledFltBindingError, InstalledFltError};
use crate::language_install::{LanguageRuntimeError, RholangLanguageRuntime};
use mettail_dovetail_runtime::{
    theory_positional_native_view, ProjectedMatcherRestoreError, ProvenSemanticRewriteSteps,
    RuntimeLiteralRef, SemanticActionExecutionRequest, SemanticInputDecision, SemanticInputLimits,
    SemanticMatchRefutation, SemanticMatchUndetermined, SemanticNormalizationHopReceiptV1,
    SemanticPremiseReceipt, SemanticProjectionDecision, SemanticProjectionEvidence,
    SemanticProjectionExecutionRequest, SemanticProjectionReceipt,
    SemanticRelationExecutionRequest, SemanticRelationNormalFormReceipt, SemanticResourceReceipt,
    SemanticTransition, SemanticTransitionDecision, SemanticTransitionInput,
    SemanticTransitionLimits, SemanticTransitionMatcher, SemanticTransitionReceipt,
    TheoryPatternRestoreError, TheoryPositionalNativeView,
};
use mettail_grammar_core::{
    BuiltinCarrier, Carrier, InstallCommitment, InstalledHostProfileHandle, InstalledLanguage,
    InstalledLanguageHandle, InstalledLanguageTable, LanguageAccessError,
    LanguageAndHostAccessError, LanguageRight, ProjectionDirectionV1, TheoryActionExecutionImageV1,
    TheoryActionId, TheoryActionImageV1, TheoryImageAdmissionLimits, TheoryImageOperatorV1,
    TheoryLimitsV1, TheoryLiteralCarrierV1, TheoryLiteralV1, TheoryPatternStateFormV1,
    TheoryPatternStateV1, TheoryResourceProfileV1, TheoryRuleDispositionV1, TheorySemanticImageV1,
    TheorySortId, TheorySortKindImageV1, TheorySortKindV1, TheoryVariableId, VerifiedCostImageV1,
};
use mettail_languages::rholang::{
    reconstruct_host_proc_v2_with_meter, RholangHostReconstructErrorV2,
};
use mettail_rholang_codegen::{DynamicReflectionError, ReflectedCodecBudget};
use models::rhoapi::Par;
use rspace_plus_plus::rspace::{errors::RSpaceError, rspace_interface::ProduceCommitGuard};
use std::sync::Arc;

mod display;
mod funding_projection;
#[cfg(test)]
mod funding_roster_tests;
mod graph_step;
pub(crate) mod predicate;
mod projection;
mod relation_observation;
mod wire;
use display::PreparedDisplayReport;
pub use display::{DisplayServiceReport, DisplayServiceRequest};
use graph_step::PreparedSemanticStepReport;
pub use graph_step::{SemanticStepReport, SemanticStepRequest, SemanticStepResult};
use projection::PreparedProjectionReport;
pub use projection::{
    ProjectionResultPolicy, ProjectionServiceOutput, ProjectionServiceReport,
    ProjectionServiceRequest, ProjectionServiceResult,
};
use relation_observation::PreparedRelationObservationReport;
pub use relation_observation::{
    RelationObservationReport, RelationObservationRequest, RelationObservationResult,
};
pub use wire::{
    semantic_runtime_definitions, LANGUAGE_SEMANTIC_ABI_V1, LANGUAGE_SEMANTIC_ABI_V2,
    LANGUAGE_SEMANTIC_ABI_V3, LANGUAGE_SEMANTIC_ABI_V4, LANGUAGE_SEMANTIC_DISPLAY_URN,
    LANGUAGE_SEMANTIC_OBSERVE_RELATION_URN, LANGUAGE_SEMANTIC_OBSERVE_URN,
    LANGUAGE_SEMANTIC_PROJECT_URN, LANGUAGE_SEMANTIC_REDUCE_URN, LANGUAGE_SEMANTIC_STEP_URN,
};

const SEMANTIC_SETUP_SCHEDULE_V1: u128 = 1;
const SEMANTIC_RECEIPT_SCHEDULE_V1: u128 = 1;
const DEFAULT_BOUNDARY_PAYLOAD_BYTES: usize = 16 * 1024 * 1024;

/// Host ceilings or caller-requested attenuation for a semantic operation.
/// Execution meets all three installed/host/request policies. The separate
/// boundary payload allowance meets host/request only: TheoryCore has no
/// cumulative boundary-allocation coordinate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SemanticServiceLimits {
    pub execution: SemanticTransitionLimits,
    pub boundary_payload_bytes: usize,
}

impl Default for SemanticServiceLimits {
    fn default() -> Self {
        Self {
            execution: TheoryLimitsV1::default().into(),
            boundary_payload_bytes: DEFAULT_BOUNDARY_PAYLOAD_BYTES,
        }
    }
}

impl SemanticServiceLimits {
    /// Compute only attenuation; no authority is conferred by a limit value.
    pub fn effective(self, installed: TheoryLimitsV1, requested: Self) -> Self {
        Self {
            execution: meet_execution(
                installed.into(),
                meet_execution(self.execution, requested.execution),
            ),
            boundary_payload_bytes: self
                .boundary_payload_bytes
                .min(requested.boundary_payload_bytes),
        }
    }

    /// Fixed-order numeric words, subsequently encoded as sixteen-byte big-
    /// endian values by the installation policy writer. Native pointer widths
    /// and allocator capacities never enter the commitment.
    pub(crate) fn commitment_words(self) -> [u128; 13] {
        let e = self.execution;
        [
            SEMANTIC_SETUP_SCHEDULE_V1,
            u128::from(e.work),
            e.normalization_steps as u128,
            e.outputs as u128,
            e.frontier as u128,
            e.proofs as u128,
            e.proof_nodes as u128,
            e.term_nodes as u128,
            e.term_bytes as u128,
            e.output_nodes as u128,
            e.output_bytes as u128,
            self.boundary_payload_bytes as u128,
            SEMANTIC_RECEIPT_SCHEDULE_V1,
        ]
    }
}

fn meet_execution(
    a: SemanticTransitionLimits,
    b: SemanticTransitionLimits,
) -> SemanticTransitionLimits {
    SemanticTransitionLimits {
        work: a.work.min(b.work),
        normalization_steps: a.normalization_steps.min(b.normalization_steps),
        outputs: a.outputs.min(b.outputs),
        frontier: a.frontier.min(b.frontier),
        proofs: a.proofs.min(b.proofs),
        proof_nodes: a.proof_nodes.min(b.proof_nodes),
        term_nodes: a.term_nodes.min(b.term_nodes),
        term_bytes: a.term_bytes.min(b.term_bytes),
        output_nodes: a.output_nodes.min(b.output_nodes),
        output_bytes: a.output_bytes.min(b.output_bytes),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InstalledSemanticError {
    InvalidHandleShape,
    UnknownHandle,
    Access(LanguageAccessError),
    MissingSemanticImage,
    UnknownAction,
    UnknownObservation,
    InvalidSelection(&'static str),
    InvalidEvidence(&'static str),
    AmbiguousTerminalQuery,
    Refuted(SemanticMatchRefutation),
    Undetermined(SemanticMatchUndetermined),
    Resource(DynamicReflectionError),
    Restore(TheoryPatternRestoreError),
    ProjectedRestore(ProjectedMatcherRestoreError),
    PredicateRole(mettail_dovetail_runtime::TheoryImageCompileError),
}

impl From<DynamicReflectionError> for InstalledSemanticError {
    fn from(error: DynamicReflectionError) -> Self {
        Self::Resource(error)
    }
}

/// Names identify declarations only within the already authorized owner. An
/// observation selects its declared action; it is not an alias for Reduce.
#[derive(Clone, Copy, Debug)]
pub enum SemanticOperation<'a> {
    Reduce(&'a str),
    Observe(&'a str),
    /// Guard-only query of the exact authored category, not a named action.
    Predicate(&'a str),
}

/// A structural invocation of an installed theory, never guest source text.
pub struct SemanticServiceRequest<'a> {
    pub handle: &'a Par,
    pub operation: SemanticOperation<'a>,
    pub input: &'a Par,
    pub limits: SemanticServiceLimits,
}

/// One complete reflected result and its original, unmodified kernel receipt.
/// Temporary e-graph and substitution coordinates are deliberately absent.
#[derive(Debug)]
pub struct SemanticServiceResult {
    pub term: Par,
    pub receipt: SemanticTransitionReceipt,
}

/// All outcomes retain their consumed logical work. A negative outcome contains
/// no successful prefix. This service commit does not commit node effects or
/// settle funding; those remain the host's separately authorized transaction.
#[derive(Debug)]
pub struct SemanticServiceReport {
    pub outcome: Result<Vec<SemanticServiceResult>, InstalledSemanticError>,
    pub work: u64,
    pub kernel_work: Option<u64>,
    pub effective_limits: Option<SemanticServiceLimits>,
    pub remaining_boundary_payload_bytes: usize,
}

impl From<InstalledFltError> for InstalledSemanticError {
    fn from(error: InstalledFltError) -> Self {
        match error {
            InstalledFltError::Resource(error)
            | InstalledFltError::Binding(InstalledFltBindingError::Resource(error)) => {
                Self::Resource(error)
            },
            InstalledFltError::Kernel(reason) => Self::Undetermined(reason),
            InstalledFltError::Refuted(reason) => Self::Refuted(reason),
            InstalledFltError::UnsupportedOrMalformed(reason) => Self::InvalidSelection(reason),
            InstalledFltError::Binding(InstalledFltBindingError::MissingSemanticImage) => {
                Self::MissingSemanticImage
            },
            InstalledFltError::Binding(InstalledFltBindingError::InconsistentBinding(reason)) => {
                Self::InvalidEvidence(reason)
            },
            InstalledFltError::Binding(InstalledFltBindingError::ConflictingGrammarLabel(_)) => {
                Self::InvalidEvidence("conflicting constructor binding")
            },
            InstalledFltError::Binding(InstalledFltBindingError::ReservedConstructorLabel(_)) => {
                Self::InvalidSelection("reserved constructor label")
            },
        }
    }
}

/// Retained authority, not an authorization lease. Every commit rechecks the
/// sealed handle and the complete selected-right roster under the table lock.
/// The host invokes this only after candidate preparation and releases it
/// before observers or receiver dispatch, as modeled by GuardedReplyPublication.
struct InstalledSemanticPublication {
    table: Arc<InstalledLanguageTable>,
    handle: InstalledLanguageHandle,
    required: Vec<LanguageRight>,
    host_profile: Option<InstalledHostProfileHandle>,
}

impl InstalledSemanticPublication {
    fn authorize<R>(&self, commit: impl FnOnce() -> R) -> Result<R, LanguageAccessError> {
        self.table
            .with_authorized_batch_and_hosts(
                [(
                    &self.handle,
                    self.required.as_slice(),
                    self.host_profile
                        .as_ref()
                        .map(|host| (host, &[LanguageRight::Bridge][..])),
                )],
                commit,
            )
            .map_err(|error| match error {
                LanguageAndHostAccessError::Language(error) => error,
                LanguageAndHostAccessError::Host(_) => LanguageAccessError::HostProfileUnavailable,
            })
    }
}

impl ProduceCommitGuard for InstalledSemanticPublication {
    fn with_commit(&self, commit: Box<dyn FnOnce() + '_>) -> Result<(), RSpaceError> {
        self.authorize(commit)
            .map_err(|_| RSpaceError::ProduceCommitDenied)
    }
}

#[derive(Default)]
struct SemanticServicePrefix {
    work: u64,
    payload_bytes: usize,
}

struct SemanticServiceUsage {
    work: u64,
    kernel_work: Option<u64>,
    effective_limits: Option<SemanticServiceLimits>,
    remaining_boundary_payload_bytes: usize,
}

struct PredicateReceiptGroup {
    source_index: usize,
    normalization: Option<SemanticRelationNormalFormReceipt>,
    projections: Vec<SemanticProjectionReceipt>,
}

fn retain_predicate_group<C: FnMut() -> bool>(
    groups: &mut Vec<PredicateReceiptGroup>,
    group: PredicateReceiptGroup,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledSemanticError> {
    budget.charge(1, std::mem::size_of::<PredicateReceiptGroup>())?;
    groups
        .try_reserve(1)
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    groups.push(group);
    Ok(())
}

struct PreparedSemanticReport {
    outcome: Result<PreparedSemanticOutput, InstalledSemanticError>,
    publication: Option<InstalledSemanticPublication>,
    predicate_verdict: Option<mettail_prattail::algebra_tower::Sat3>,
    predicate_receipts: Vec<PredicateReceiptGroup>,
    usage: SemanticServiceUsage,
}

#[derive(Debug)]
enum PreparedSemanticOutput {
    Action(Vec<SemanticServiceResult>),
    /// Retain the complete original relation receipts through COMM.
    PredicateRelation(Vec<SemanticRelationNormalFormReceipt>),
}

impl PreparedSemanticReport {
    fn commit(self) -> SemanticServiceReport {
        let outcome = self.outcome.and_then(|output| {
            let PreparedSemanticOutput::Action(results) = output else {
                return Err(InstalledSemanticError::InvalidEvidence(
                    "predicate relation cannot be published as an action",
                ));
            };
            let publication = self
                .publication
                .ok_or(InstalledSemanticError::InvalidEvidence(
                    "prepared success has no publication context",
                ))?;
            // Move already prepared results only; no user callback, directory
            // access, encoding or receiver dispatch runs under this table lock.
            publication
                .authorize(|| results)
                .map_err(InstalledSemanticError::Access)
        });
        SemanticServiceReport {
            outcome,
            work: self.usage.work,
            kernel_work: self.usage.kernel_work,
            effective_limits: self.usage.effective_limits,
            remaining_boundary_payload_bytes: self.usage.remaining_boundary_payload_bytes,
        }
    }
}

impl RholangLanguageRuntime {
    fn bind_boolean_carrier<C: FnMut() -> bool>(
        &self,
        installed: &InstalledLanguage,
        selected: &mut predicate::SelectedBooleanProjection,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Option<InstalledHostProfileHandle>, InstalledSemanticError> {
        if !selected.carrier {
            return Ok(None);
        }
        let host_handle = installed
            .projected_host_profile()
            .ok_or(InstalledSemanticError::InvalidSelection("projection host profile is absent"))?;
        let host = self
            .service()
            .table()
            .authorize_host_profile(host_handle, &[LanguageRight::Bridge])
            .map_err(|_| {
                InstalledSemanticError::Access(LanguageAccessError::HostProfileUnavailable)
            })?;
        let declaration = installed
            .projected_core()
            .and_then(|core| core.projections.get(selected.projection as usize))
            .ok_or(InstalledSemanticError::InvalidEvidence("projection source coordinate"))?;
        let (compiled, comparison_work) = self.service().compiled_scalar_host_profile().ok_or(
            InstalledSemanticError::InvalidSelection("compiled host codec is unavailable"),
        )?;
        let (binding, required) = projection::checked_scalar_binding(
            installed,
            &host,
            compiled,
            comparison_work,
            &declaration.name,
            ProjectionDirectionV1::GuestToHost,
            budget,
        )?;
        let image = installed
            .projected_image()
            .ok_or(InstalledSemanticError::MissingSemanticImage)?;
        let relation = binding.relation();
        budget.charge(6, 0)?;
        if !binding.is_carrier()
            || !binding.same_image(image)
            || binding.relation_index() != selected.relation_index
            || relation.projection != selected.projection
            || relation.direction != ProjectionDirectionV1::GuestToHost
            || relation.input_sort != selected.input_sort
            || relation.output_sort != selected.output_sort
            || binding.scalar_entry().carrier != TheoryLiteralCarrierV1::Boolean
        {
            return Err(InstalledSemanticError::InvalidEvidence(
                "selected Boolean carrier binding",
            ));
        }
        selected.required = required;
        selected.scalar_binding = Some(binding);
        Ok(Some(host_handle.clone()))
    }

    /// Execute one exact installed action or declared observation using the
    /// existing semantic kernel. Input is an already constructed structural FLT.
    pub fn execute_semantic<C: FnMut() -> bool>(
        &self,
        request: SemanticServiceRequest<'_>,
        is_cancelled: C,
    ) -> SemanticServiceReport {
        self.prepare_semantic(request, SemanticServicePrefix::default(), is_cancelled)
            .commit()
    }

    fn prepare_semantic<C: FnMut() -> bool>(
        &self,
        request: SemanticServiceRequest<'_>,
        prefix: SemanticServicePrefix,
        is_cancelled: C,
    ) -> PreparedSemanticReport {
        self.prepare_semantic_mode(request, prefix, is_cancelled, false)
    }

    fn prepare_semantic_mode<C: FnMut() -> bool>(
        &self,
        request: SemanticServiceRequest<'_>,
        prefix: SemanticServicePrefix,
        mut is_cancelled: C,
        predicate: bool,
    ) -> PreparedSemanticReport {
        let mut work = prefix.work;
        let mut kernel_work = None;
        let mut effective_limits = None;
        let mut publication = None;
        let mut predicate_verdict = None;
        let mut predicate_receipts = Vec::new();
        let host = self.service().policy().semantic_service;
        let mut remaining = 0;
        let outcome = (|| {
            remaining = host
                .boundary_payload_bytes
                .min(request.limits.boundary_payload_bytes)
                .checked_sub(prefix.payload_bytes)
                .ok_or(DynamicReflectionError::PayloadByteLimit)?;
            let handle = self
                .resolve(request.handle, request.operation.right())
                .map_err(|error| match error {
                    LanguageRuntimeError::InvalidHandleShape => {
                        InstalledSemanticError::InvalidHandleShape
                    },
                    LanguageRuntimeError::UnknownHandle => InstalledSemanticError::UnknownHandle,
                    LanguageRuntimeError::Access(error) => InstalledSemanticError::Access(error),
                    LanguageRuntimeError::Poisoned => {
                        InstalledSemanticError::Access(LanguageAccessError::Poisoned)
                    },
                    _ => InstalledSemanticError::InvalidEvidence(
                        "unexpected capability resolution failure",
                    ),
                })?;
            let table = self.service().table();
            let installed = table
                .authorize_all(&handle, &[request.operation.right()])
                .map_err(InstalledSemanticError::Access)?;
            let limits = host.effective(installed.language_core().theory.limits, request.limits);
            effective_limits = Some(limits);
            let mut budget = ReflectedCodecBudget::new(
                &mut work,
                limits.execution.work,
                remaining,
                &mut is_cancelled,
            );
            let prepared = (|| {
                let predicate_category = if predicate {
                    match request.operation {
                        SemanticOperation::Predicate(category) => Some(category),
                        _ => {
                            return Err(InstalledSemanticError::InvalidSelection(
                                "where predicate requires an exact category",
                            ));
                        },
                    }
                } else {
                    None
                };
                let projected_observation = predicate_category
                    .map(|category| {
                        predicate::select_projected_observation(
                            &installed,
                            request.input,
                            category,
                            &mut budget,
                        )
                    })
                    .transpose()?
                    .flatten();
                let selected_role = if predicate && projected_observation.is_none() {
                    predicate::select_role(&installed, request.input, &mut budget)?
                } else {
                    None
                };
                let selected_observation = projected_observation.or(selected_role);
                let category_sort = if selected_observation.is_none() {
                    predicate_category
                        .map(|category| {
                            predicate::predicate_category_sort(&installed, category, &mut budget)
                        })
                        .transpose()?
                } else {
                    None
                };
                let authored_projection = match category_sort.as_ref() {
                    Some((sort, _)) => {
                        predicate::select_boolean_projection(&installed, *sort, &mut budget)?
                    },
                    _ => None,
                };
                let native_sort = match category_sort {
                    Some((sort, true)) if authored_projection.is_none() => Some(sort),
                    Some((_, false)) if authored_projection.is_none() => {
                        return Err(InstalledSemanticError::InvalidSelection(
                            "predicate category has no installed Boolean projection",
                        ));
                    },
                    _ => None,
                };
                let mut selection = if native_sort.is_none() && authored_projection.is_none() {
                    let operation = selected_observation.map_or(request.operation, |index| {
                        SemanticOperation::Observe(
                            &installed.language_core().theory.observations[index].name,
                        )
                    });
                    Some(select_semantic_operation(&installed, operation, &mut budget)?)
                } else {
                    None
                };
                let mut selected_projection = if predicate && selected_observation.is_some() {
                    selection
                        .as_ref()
                        .map(|selected| {
                            predicate::select_boolean_projection(
                                &installed,
                                selected.action.codomain,
                                &mut budget,
                            )
                        })
                        .transpose()?
                        .flatten()
                } else {
                    authored_projection
                };
                if projected_observation.is_some() && selected_projection.is_none() {
                    return Err(InstalledSemanticError::InvalidEvidence(
                        "selected projected observation lost its Boolean relation",
                    ));
                }
                let projection_host = selected_projection
                    .as_mut()
                    .map(|selected| self.bind_boolean_carrier(&installed, selected, &mut budget))
                    .transpose()?
                    .flatten();
                let mut required = if let Some(selected) = &mut selection {
                    if let Some(category) = predicate_category {
                        let actual = &installed.language_core().theory.sorts
                            [selected.input_sort.0 as usize]
                            .name;
                        budget.charge(
                            actual
                                .len()
                                .checked_add(category.len())
                                .ok_or(DynamicReflectionError::WorkLimit)?,
                            0,
                        )?;
                        if actual != category {
                            return Err(InstalledSemanticError::InvalidSelection(
                                "predicate role input category mismatch",
                            ));
                        }
                    }
                    std::mem::take(&mut selected.required)
                } else {
                    budget.charge(3, 3)?;
                    vec![LanguageRight::Observe, LanguageRight::Reduce, LanguageRight::Construct]
                };
                if predicate && !required.contains(&LanguageRight::Construct) {
                    budget.charge(1, 1)?;
                    required.push(LanguageRight::Construct);
                }
                if let Some(projection) = &selected_projection {
                    budget.charge(projection.required.len(), projection.required.len())?;
                    required
                        .try_reserve(projection.required.len())
                        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
                    for right in &projection.required {
                        if !required.contains(right) {
                            required.push(*right);
                        }
                    }
                }
                let authorized = table
                    .authorize_all(&handle, &required)
                    .map_err(InstalledSemanticError::Access)?;
                let native_host_profile = if native_sort.is_some() {
                    let (host_handle, host) =
                        self.service().builtin_host_profile_binding().map_err(|_| {
                            InstalledSemanticError::Access(
                                LanguageAccessError::HostProfileUnavailable,
                            )
                        })?;
                    if !host.record().payload.sorts.iter().any(|sort| {
                        sort.name == "Bool"
                            && sort.kind
                                == TheorySortKindV1::Syntax {
                                    literal: Some(TheoryLiteralCarrierV1::Boolean),
                                }
                    }) {
                        return Err(InstalledSemanticError::InvalidEvidence(
                            "selected host profile has no exact Boolean fragment",
                        ));
                    }
                    Some(host_handle)
                } else {
                    None
                };
                let retained = publication.insert(InstalledSemanticPublication {
                    table: Arc::clone(table),
                    handle,
                    required,
                    host_profile: projection_host.or(native_host_profile),
                });
                if !Arc::ptr_eq(&authorized, &installed) {
                    return Err(InstalledSemanticError::InvalidEvidence("installed owner changed"));
                }
                let source_cost_action = selection.is_some()
                    && selected_projection.is_none()
                    && authorized.language_core().theory.cost.is_some();
                let bundle = InstalledSemanticBundle::prepare_authorized_with_route(
                    authorized,
                    &retained.handle,
                    &mut budget,
                    source_cost_action,
                )?;
                let keys = match selected_role.filter(|_| selected_projection.is_none()) {
                    Some(index) => {
                        Some(predicate::role_keys(&installed, index, limits, &mut budget)?)
                    },
                    None => None,
                };
                if let Some(selected) = selection {
                    let results = prepare_semantic_results(
                        &bundle,
                        SelectedSemanticExecution {
                            action: selected.action,
                            input_sort: selected.input_sort,
                        },
                        request.input,
                        limits,
                        self.service().policy().semantic_image,
                        &mut budget,
                        &mut kernel_work,
                    )?;
                    if let Some(keys) = keys {
                        predicate_verdict =
                            Some(predicate::classify_results(&results, &keys, &mut budget)?);
                    }
                    if let Some(projection) = selected_projection {
                        let (receipts, verdict) = prepare_projected_predicate_results(
                            &bundle,
                            &results,
                            &projection,
                            limits,
                            &mut budget,
                            &mut kernel_work,
                        )?;
                        predicate_receipts = receipts;
                        predicate_verdict = Some(verdict);
                    }
                    Ok(PreparedSemanticOutput::Action(results))
                } else if let Some(projection) = selected_projection {
                    let (sort, _) =
                        category_sort.ok_or(InstalledSemanticError::InvalidEvidence(
                            "authored predicate lost its category",
                        ))?;
                    let (receipts, groups, verdict) =
                        relation_observation::prepare_authored_predicate_results(
                            &bundle,
                            sort,
                            request.input,
                            &projection,
                            limits,
                            &mut budget,
                            &mut kernel_work,
                        )?;
                    predicate_receipts = groups;
                    predicate_verdict = Some(verdict);
                    Ok(PreparedSemanticOutput::PredicateRelation(receipts))
                } else {
                    let sort = native_sort.ok_or(InstalledSemanticError::InvalidEvidence(
                        "missing native predicate sort",
                    ))?;
                    let (receipts, verdict) = prepare_native_predicate_results(
                        &bundle,
                        sort,
                        request.input,
                        limits,
                        &mut budget,
                        &mut kernel_work,
                    )?;
                    predicate_verdict = Some(verdict);
                    Ok(PreparedSemanticOutput::PredicateRelation(receipts))
                }
            })();
            remaining = budget.finish();
            prepared
        })();
        PreparedSemanticReport {
            outcome,
            publication,
            predicate_verdict,
            predicate_receipts,
            usage: SemanticServiceUsage {
                work,
                kernel_work,
                effective_limits,
                remaining_boundary_payload_bytes: remaining,
            },
        }
    }
}

fn prepare_semantic_results<C: FnMut() -> bool>(
    prepared: &InstalledSemanticBundle<'_>,
    selection: SelectedSemanticExecution<'_>,
    input: &Par,
    limits: SemanticServiceLimits,
    image_limits: TheoryImageAdmissionLimits,
    budget: &mut ReflectedCodecBudget<'_, C>,
    kernel_work: &mut Option<u64>,
) -> Result<Vec<SemanticServiceResult>, InstalledSemanticError> {
    let installed = prepared.installed();
    let adapter = InstalledFltAdapter::new(prepared.installed(), budget)?;
    let input = adapter.to_kernel_at_sort(
        input,
        selection.input_sort,
        SemanticInputLimits {
            work: limits.execution.work,
            nodes: limits.execution.term_nodes,
            bytes: limits.execution.term_bytes,
        },
        budget,
    )?;
    let admission = input.admission_work();
    budget.charge(1, 8)?; // one shared key handle, not a key/tree copy
    let expected_input = input.exact_key().clone();
    let cost_image = prepared.prepare_costed_roster_image(image_limits, budget)?;
    let decision = budget.run_accounted_stage(|remaining, cancel| {
        let Some(ceiling) = admission.checked_add(remaining) else {
            return (Err(InstalledSemanticError::InvalidEvidence("admission ceiling overflow")), 0);
        };
        let execution = prepared.execute_accounted(
            selection.action.id,
            input,
            cost_image,
            SemanticTransitionLimits { work: ceiling, ..limits.execution },
            cancel,
        );
        match execution {
            Err(error) => (Err(error), 0),
            Ok((decision, aggregate)) => {
                *kernel_work = Some(aggregate);
                match aggregate.checked_sub(admission) {
                    Some(increment) => (Ok(decision), increment),
                    None => (
                        Err(InstalledSemanticError::InvalidEvidence(
                            "kernel underreported admission",
                        )),
                        0,
                    ),
                }
            },
        }
    })??;
    let proven = match decision {
        SemanticTransitionDecision::Proven(proven) => proven,
        SemanticTransitionDecision::ProvenRelation(_)
        | SemanticTransitionDecision::ProvenSteps(_) => {
            return Err(InstalledSemanticError::InvalidEvidence(
                "named action returned a different execution result",
            ));
        },
        SemanticTransitionDecision::Refuted { reason, .. } => {
            return Err(InstalledSemanticError::Refuted(reason));
        },
        SemanticTransitionDecision::Undetermined { reason, .. } => {
            return Err(InstalledSemanticError::Undetermined(reason));
        },
    };
    if Some(proven.work) != *kernel_work || proven.work < admission || proven.transitions.is_empty()
    {
        return Err(InstalledSemanticError::InvalidEvidence("kernel result aggregate"));
    }
    // This helper sees only the immediate fresh kernel result above, never an
    // externally supplied or mutated ProvenSemanticTransitions. The shared key
    // already has its byte cache populated by successful kernel execution.
    let expected_input = expected_input.as_bytes();
    for (index, transition) in proven.transitions.iter().enumerate() {
        validate_fresh_receipt(
            installed,
            selection.action,
            expected_input,
            proven.work,
            transition,
            budget,
        )?;
        if cost_image.is_some() {
            let (admitted, grade_work) = budget.run_accounted_stage(|remaining, cancel| {
                let (admitted, used) = proven.admit_grade_at(
                    index,
                    SemanticInputLimits {
                        work: remaining,
                        nodes: limits.execution.output_nodes,
                        bytes: limits.execution.output_bytes,
                    },
                    cancel,
                );
                ((admitted, used), used)
            })?;
            *kernel_work = Some(
                kernel_work
                    .unwrap_or(0)
                    .checked_add(grade_work)
                    .ok_or(InstalledSemanticError::InvalidEvidence("grade work overflow"))?,
            );
            match admitted {
                SemanticInputDecision::Proven(_) => {},
                SemanticInputDecision::Refuted(_) => {
                    return Err(InstalledSemanticError::InvalidEvidence(
                        "checked action grade readmission refuted",
                    ));
                },
                SemanticInputDecision::Undetermined { reason, .. } => {
                    return Err(InstalledSemanticError::Undetermined(reason));
                },
            }
        }
        charge_receipt_transport(&transition.receipt, budget)?;
    }
    let terms = adapter.reflect_transitions(&proven, selection.action.codomain, budget)?;
    let (_graph, transitions) = proven.into_parts();
    pair_semantic_results(terms, transitions, budget)
}

/// Every candidate retains its own checked projection occurrence and receipt.
pub(crate) struct PreparedHostDemandCandidateV2 {
    par: Par,
    projection_receipt: SemanticProjectionReceipt,
}

/// A complete prepared roster carries one retained guest grade. It grants no
/// purse or settlement authority and preserves equal-output occurrences.
pub(crate) struct PreparedHostDemandRosterV2<'a> {
    grade_receipt: &'a SemanticResourceReceipt,
    candidates: Vec<PreparedHostDemandCandidateV2>,
}

impl PreparedHostDemandCandidateV2 {
    pub(crate) fn par(&self) -> &Par {
        &self.par
    }

    pub(crate) fn projection_receipt(&self) -> &SemanticProjectionReceipt {
        &self.projection_receipt
    }
}

impl<'a> PreparedHostDemandRosterV2<'a> {
    pub(crate) fn grade_receipt(&self) -> &'a SemanticResourceReceipt {
        self.grade_receipt
    }

    pub(crate) fn candidates(&self) -> &[PreparedHostDemandCandidateV2] {
        &self.candidates
    }
}

fn prepare_complete_funding_candidates<T, C: FnMut() -> bool>(
    count: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
    mut prepare: impl FnMut(
        usize,
        &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<T, InstalledSemanticError>,
) -> Result<Vec<T>, InstalledSemanticError> {
    if count == 0 {
        return Err(InstalledSemanticError::InvalidEvidence(
            "funding projection returned an empty complete roster",
        ));
    }
    let bytes = count
        .checked_mul(std::mem::size_of::<T>())
        .ok_or(DynamicReflectionError::PayloadByteLimit)?;
    budget.charge(count, bytes)?;
    let mut candidates = Vec::new();
    candidates
        .try_reserve_exact(count)
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    for index in 0..count {
        candidates.push(prepare(index, budget)?);
    }
    budget.charge(0, 0)?;
    Ok(candidates)
}

/// Interpret one retained Cost(G) grade through the *installed* selected
/// GuestToHost relation. Every traversal shares `budget`; a base rewrite
/// matcher is never reused as a projected matcher. This does not verify the
/// authored projection's conservative funding law or admit live supply: those
/// require the separately installed proof verifier and host resource logic.
pub(crate) fn prepare_checked_host_demand_v2<'a, C: FnMut() -> bool>(
    table: &InstalledLanguageTable,
    handle: &InstalledLanguageHandle,
    roster: &'a ProvenSemanticRewriteSteps,
    index: usize,
    limits: SemanticTransitionLimits,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<PreparedHostDemandRosterV2<'a>, InstalledSemanticError> {
    budget.charge(1, 0)?;
    let occurrence = roster
        .occurrences
        .get(index)
        .ok_or(InstalledSemanticError::InvalidEvidence("funding grade occurrence is absent"))?;
    let prepared = InstalledSemanticBundle::prepare(
        table,
        handle,
        &[LanguageRight::Reduce, LanguageRight::Bridge],
        budget,
    )?;
    let installed = prepared.installed();
    let commitment = installed.commitment();
    let projected_image = installed
        .projected_image()
        .ok_or(InstalledSemanticError::InvalidEvidence("funding projection image is absent"))?;
    let binding = installed
        .funding_projection_v2()
        .ok_or(InstalledSemanticError::InvalidEvidence("funding selector is not installed"))?;
    let base_image = installed
        .base_semantic_image()
        .ok_or(InstalledSemanticError::MissingSemanticImage)?;
    budget.charge(4, 0)?;
    if roster.language_fingerprint != base_image.language_fingerprint
        || roster.theory_fingerprint != base_image.theory_fingerprint
        || roster.image_fingerprint != projected_image.base_image_fingerprint
    {
        return Err(InstalledSemanticError::InvalidEvidence(
            "funding grade roster is not from the installed base image",
        ));
    }
    match (&base_image.resource_profile, &occurrence.resource) {
        (
            TheoryResourceProfileV1::Costed { grade_sort },
            SemanticResourceReceipt::Checked {
                grade_sort: actual_sort,
                cost_image_fingerprint,
                ..
            },
        ) if actual_sort == grade_sort
            && commitment.cost_image_fingerprint == Some(*cost_image_fingerprint) => {},
        _ => {
            return Err(InstalledSemanticError::InvalidEvidence(
                "funding grade receipt is not from the installed cost image",
            ));
        },
    }
    let host_handle = installed
        .projected_host_profile()
        .ok_or(InstalledSemanticError::InvalidEvidence("funding host handle is absent"))?;
    let host = table
        .authorize_compound_host_profile_v2(host_handle, &[LanguageRight::Bridge])
        .map_err(|_| InstalledSemanticError::InvalidEvidence("funding host handle was revoked"))?;

    let grade = budget.run_accounted_stage(|remaining, cancel| {
        roster.admit_grade_at(
            index,
            SemanticInputLimits {
                work: remaining,
                nodes: limits.output_nodes,
                bytes: limits.output_bytes,
            },
            cancel,
        )
    })?;
    let grade = match grade {
        SemanticInputDecision::Proven(input) => input,
        SemanticInputDecision::Refuted(_) => {
            return Err(InstalledSemanticError::InvalidEvidence(
                "retained funding grade root was refuted",
            ));
        },
        SemanticInputDecision::Undetermined { reason, .. } => {
            return Err(InstalledSemanticError::Undetermined(reason));
        },
    };
    let admission = grade.admission_work();
    let key = grade.exact_key().as_bytes();
    budget.charge(key.len(), key.len())?;
    let mut expected_input = Vec::new();
    expected_input
        .try_reserve_exact(key.len())
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    expected_input.extend_from_slice(key);

    let (decision, aggregate) = budget.run_accounted_stage(|remaining, cancel| {
        let Some(ceiling) = admission.checked_add(remaining) else {
            return (
                Err(InstalledSemanticError::InvalidEvidence("funding projection ceiling overflow")),
                0,
            );
        };
        let (decision, aggregate) = prepared.matcher.execute_rule_projection_accounted(
            SemanticProjectionExecutionRequest {
                scalar_binding: None,
                image: projected_image,
                projection: binding.projection,
                direction: ProjectionDirectionV1::GuestToHost,
                granted_rights: handle.rights(),
                input: grade,
                limits: SemanticTransitionLimits { work: ceiling, ..limits },
            },
            cancel,
        );
        match aggregate.checked_sub(admission) {
            Some(increment) => (Ok((decision, aggregate)), increment),
            None => (
                Err(InstalledSemanticError::InvalidEvidence(
                    "funding projection underreported grade admission",
                )),
                0,
            ),
        }
    })??;
    let proven = match decision {
        SemanticProjectionDecision::Proven(proven) => proven,
        SemanticProjectionDecision::Refuted(reason) => {
            return Err(InstalledSemanticError::Refuted(reason));
        },
        SemanticProjectionDecision::Undetermined { reason, .. } => {
            return Err(InstalledSemanticError::Undetermined(reason));
        },
    };
    if proven.work != aggregate {
        return Err(InstalledSemanticError::InvalidEvidence(
            "funding projection work differs from complete roster",
        ));
    }
    let terms = prepare_complete_funding_candidates(
        proven.values.len(),
        budget,
        |candidate_index, budget| {
            let checked = funding_projection::project_checked_host_value_v2(
                installed,
                &host,
                &proven,
                candidate_index,
                &expected_input,
                SemanticInputLimits {
                    work: limits.work,
                    nodes: limits.output_nodes,
                    bytes: limits.output_bytes,
                },
                budget,
            )?;
            let typed = reconstruct_host_proc_v2_with_meter(&checked.value, |work, bytes| {
                budget.charge(work, bytes)
            })
            .map_err(|error| match error {
                RholangHostReconstructErrorV2::Meter(error) => {
                    InstalledSemanticError::Resource(error)
                },
                RholangHostReconstructErrorV2::Allocation => {
                    InstalledSemanticError::Resource(DynamicReflectionError::AllocationFailed)
                },
                _ => InstalledSemanticError::InvalidEvidence("typed funding host route refused"),
            })?;
            let par = crate::rholang_ast::lower_rholang_host_proc_with_budget(&typed, budget)
                .map_err(|error| match error {
                    crate::rholang_ast::RholangAstLowerError::Preparation(resource) => {
                        InstalledSemanticError::Resource(resource)
                    },
                    _ => InstalledSemanticError::InvalidEvidence(
                        "canonical funding host lowering refused",
                    ),
                })?;
            charge_projection_receipt_transport(checked.receipt, budget)?;
            Ok(par)
        },
    )?;
    let (_graph, values) = proven.into_parts();
    if terms.len() != values.len() {
        return Err(InstalledSemanticError::InvalidEvidence(
            "funding result/receipt count mismatch",
        ));
    }
    let bytes = values
        .len()
        .checked_mul(std::mem::size_of::<PreparedHostDemandCandidateV2>())
        .ok_or(DynamicReflectionError::PayloadByteLimit)?;
    budget.charge(values.len(), bytes)?;
    let mut candidates = Vec::new();
    candidates
        .try_reserve_exact(values.len())
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    for (par, value) in terms.into_iter().zip(values) {
        candidates.push(PreparedHostDemandCandidateV2 { par, projection_receipt: value.receipt });
    }
    // This is still only a prepared demand. Recheck both revocable owners at
    // the operation boundary; a later supply admission must check them again.
    budget.charge(2, 0)?;
    let live_language = table
        .authorize_all(handle, &[LanguageRight::Reduce, LanguageRight::Bridge])
        .map_err(InstalledSemanticError::Access)?;
    if !Arc::ptr_eq(&live_language, installed) {
        return Err(InstalledSemanticError::InvalidEvidence(
            "funding language owner changed during projection",
        ));
    }
    table
        .authorize_compound_host_profile_v2(host_handle, &[LanguageRight::Bridge])
        .map_err(|_| InstalledSemanticError::InvalidEvidence("funding host handle was revoked"))?;
    budget.charge(0, 0)?;
    Ok(PreparedHostDemandRosterV2 {
        grade_receipt: &occurrence.resource,
        candidates,
    })
}

/// Compose each complete ordinary action result with one selected, installed
/// guest-to-host Boolean relation. This uses the existing structural FLT
/// adapter and the projected matcher; no source parser or second evaluator is
/// involved. An absent, non-Boolean, or conflicting candidate is unknown, not
/// an early rejection or a first-result selection.
fn prepare_projected_predicate_results<C: FnMut() -> bool>(
    prepared: &InstalledSemanticBundle<'_>,
    results: &[SemanticServiceResult],
    projection: &predicate::SelectedBooleanProjection,
    limits: SemanticServiceLimits,
    budget: &mut ReflectedCodecBudget<'_, C>,
    kernel_work: &mut Option<u64>,
) -> Result<
    (Vec<PredicateReceiptGroup>, mettail_prattail::algebra_tower::Sat3),
    InstalledSemanticError,
> {
    use mettail_prattail::algebra_tower::Sat3;
    let adapter = InstalledFltAdapter::new(prepared.installed(), budget)?;
    let mut groups = Vec::new();
    let mut verdict = None;
    for (source_index, result) in results.iter().enumerate() {
        budget.charge(1, 0)?;
        let current = if projection.carrier {
            let (normalizations, current_groups, current) =
                relation_observation::prepare_authored_predicate_results(
                    prepared,
                    projection.input_sort,
                    &result.term,
                    projection,
                    limits,
                    budget,
                    kernel_work,
                )?;
            if normalizations.len() != current_groups.len() {
                return Err(InstalledSemanticError::InvalidEvidence(
                    "predicate normalization group count",
                ));
            }
            for (normalization, mut group) in normalizations.into_iter().zip(current_groups) {
                group.source_index = source_index;
                group.normalization = Some(normalization);
                retain_predicate_group(&mut groups, group, budget)?;
            }
            current
        } else {
            let input = adapter.to_kernel_at_sort(
                &result.term,
                projection.input_sort,
                SemanticInputLimits {
                    work: limits.execution.work,
                    nodes: limits.execution.term_nodes,
                    bytes: limits.execution.term_bytes,
                },
                budget,
            )?;
            let (current, projections) = relation_observation::execute_terminal_projection(
                prepared,
                projection,
                input,
                limits,
                budget,
                kernel_work,
            )?;
            let current = if projections.is_empty() {
                Sat3::DontKnow
            } else {
                current
            };
            retain_predicate_group(
                &mut groups,
                PredicateReceiptGroup {
                    source_index,
                    normalization: None,
                    projections,
                },
                budget,
            )?;
            current
        };
        verdict = predicate::fold_uniform_candidate(verdict, current);
    }
    budget.charge(0, 0)?;
    Ok((groups, verdict.unwrap_or(Sat3::DontKnow)))
}

/// The action predicate and authored terminal query inspect the same fresh
/// projected-image receipt and Boolean carrier. Keeping this one check avoids
/// divergent trust boundaries between the v1 and actionless routes.
fn classify_fresh_projection_value<C: FnMut() -> bool>(
    installed: &InstalledLanguage,
    image: &mettail_grammar_core::ProjectedTheorySemanticImageV1,
    projection: &predicate::SelectedBooleanProjection,
    proven: &mettail_dovetail_runtime::ProvenSemanticProjections,
    index: usize,
    expected_input: &[u8],
    limits: SemanticInputLimits,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<mettail_prattail::algebra_tower::Sat3, InstalledSemanticError> {
    use mettail_prattail::algebra_tower::Sat3;
    projection::check_candidate(
        installed,
        projection.relation_index,
        projection.scalar_binding.as_ref(),
        proven,
        index,
        expected_input,
        limits,
        budget,
    )?;
    let value = proven
        .values
        .get(index)
        .ok_or(InstalledSemanticError::InvalidEvidence("projection output index is absent"))?;
    let viewed = budget
        .run_accounted_stage(|limit, cancel| {
            let mut used = 0;
            let viewed = theory_positional_native_view(
                &image.execution,
                proven.egraph(),
                value.output,
                projection.output_sort,
                &mut used,
                limit,
                cancel,
            );
            (viewed, used)
        })?
        .map_err(InstalledSemanticError::Undetermined)?;
    Ok(match viewed {
        Some(TheoryPositionalNativeView::Literal {
            sort: actual,
            value: RuntimeLiteralRef::Boolean(true),
        }) if actual == projection.output_sort => Sat3::Sat,
        Some(TheoryPositionalNativeView::Literal {
            sort: actual,
            value: RuntimeLiteralRef::Boolean(false),
        }) if actual == projection.output_sort => Sat3::Unsat,
        _ => Sat3::DontKnow,
    })
}

/// Classify only the complete roster returned by the installed theory's
/// actionless normalization path. A guest constructor is never truthy by name;
/// only a checked literal in the declared Boolean carrier is a Boolean result.
fn prepare_native_predicate_results<C: FnMut() -> bool>(
    prepared: &InstalledSemanticBundle<'_>,
    sort: TheorySortId,
    input: &Par,
    limits: SemanticServiceLimits,
    budget: &mut ReflectedCodecBudget<'_, C>,
    kernel_work: &mut Option<u64>,
) -> Result<
    (Vec<SemanticRelationNormalFormReceipt>, mettail_prattail::algebra_tower::Sat3),
    InstalledSemanticError,
> {
    use mettail_prattail::algebra_tower::Sat3;
    let installed = prepared.installed();
    let image = installed
        .semantic_image()
        .ok_or(InstalledSemanticError::MissingSemanticImage)?;
    let adapter = InstalledFltAdapter::new(installed, budget)?;
    let input = adapter.to_kernel_at_sort(
        input,
        sort,
        SemanticInputLimits {
            work: limits.execution.work,
            nodes: limits.execution.term_nodes,
            bytes: limits.execution.term_bytes,
        },
        budget,
    )?;
    let admission = input.admission_work();
    budget.charge(1, 8)?;
    let expected_input = input.exact_key().clone();
    let decision = budget.run_accounted_stage(|remaining, cancel| {
        let Some(ceiling) = admission.checked_add(remaining) else {
            return (Err(InstalledSemanticError::InvalidEvidence("admission ceiling overflow")), 0);
        };
        match prepared.execute_relation_accounted(
            sort,
            input,
            SemanticTransitionLimits { work: ceiling, ..limits.execution },
            cancel,
        ) {
            Err(error) => (Err(error), 0),
            Ok((decision, aggregate)) => {
                *kernel_work = Some(aggregate);
                match aggregate.checked_sub(admission) {
                    Some(increment) => (Ok(decision), increment),
                    None => (
                        Err(InstalledSemanticError::InvalidEvidence(
                            "kernel underreported admission",
                        )),
                        0,
                    ),
                }
            },
        }
    })??;
    let proven = match decision {
        SemanticTransitionDecision::ProvenRelation(proven) => proven,
        SemanticTransitionDecision::Proven(_) | SemanticTransitionDecision::ProvenSteps(_) => {
            return Err(InstalledSemanticError::InvalidEvidence(
                "whole relation returned a different execution result",
            ));
        },
        SemanticTransitionDecision::Refuted { reason, .. } => {
            return Err(InstalledSemanticError::Refuted(reason));
        },
        SemanticTransitionDecision::Undetermined { reason, .. } => {
            return Err(InstalledSemanticError::Undetermined(reason));
        },
    };
    if Some(proven.work) != *kernel_work
        || proven.work < admission
        || proven.normal_forms().is_empty()
    {
        return Err(InstalledSemanticError::InvalidEvidence("relation result aggregate"));
    }
    let mut verdict = None;
    for form in proven.normal_forms() {
        validate_fresh_relation_receipt(
            installed,
            sort,
            expected_input.as_bytes(),
            proven.work,
            &form.receipt,
            form.output_sort,
            budget,
        )?;
        charge_relation_receipt_transport(&form.receipt, budget)?;
        let current = budget
            .run_accounted_stage(|limit, cancel| {
                let mut used = 0;
                let viewed = theory_positional_native_view(
                    image,
                    proven.egraph(),
                    form.output,
                    sort,
                    &mut used,
                    limit,
                    cancel,
                );
                (viewed, used)
            })?
            .map_err(InstalledSemanticError::Undetermined)?;
        let current = match current {
            Some(TheoryPositionalNativeView::Literal {
                sort: actual,
                value: RuntimeLiteralRef::Boolean(true),
            }) if actual == sort => Sat3::Sat,
            Some(TheoryPositionalNativeView::Literal {
                sort: actual,
                value: RuntimeLiteralRef::Boolean(false),
            }) if actual == sort => Sat3::Unsat,
            _ => Sat3::DontKnow,
        };
        verdict = predicate::fold_uniform_candidate(verdict, current);
    }
    budget.charge(0, 0)?;
    let (_, forms) = proven.into_parts();
    budget.charge(
        forms.len(),
        forms
            .len()
            .checked_mul(8)
            .ok_or(DynamicReflectionError::PayloadByteLimit)?,
    )?;
    let mut receipts = Vec::new();
    receipts
        .try_reserve_exact(forms.len())
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    for form in forms {
        budget.charge(1, 0)?;
        receipts.push(form.receipt);
    }
    Ok((receipts, verdict.unwrap_or(Sat3::DontKnow)))
}

/// Whole-record move refinement of SemanticReceiptTransport.pair_results.
/// The caller owns the complete fresh kernel roster and reflected output list.
fn pair_semantic_results<C: FnMut() -> bool>(
    terms: Vec<Par>,
    transitions: Vec<SemanticTransition>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Vec<SemanticServiceResult>, InstalledSemanticError> {
    if terms.len() != transitions.len() {
        return Err(InstalledSemanticError::InvalidEvidence("result/receipt count mismatch"));
    }
    let slots = terms
        .len()
        .checked_mul(16)
        .ok_or(DynamicReflectionError::PayloadByteLimit)?;
    budget.charge(terms.len(), slots)?;
    let mut results = Vec::new();
    results
        .try_reserve_exact(terms.len())
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    // Vec lengths are checked above; this zip cannot discard an unmatched tail.
    for (term, transition) in terms.into_iter().zip(transitions) {
        budget.charge(1, 0)?;
        results.push(SemanticServiceResult { term, receipt: transition.receipt });
    }
    budget.charge(0, 0)?;
    Ok(results)
}

fn validate_fresh_receipt<C: FnMut() -> bool>(
    installed: &InstalledLanguage,
    action: &TheoryActionImageV1,
    expected_input: &[u8],
    aggregate: u64,
    transition: &SemanticTransition,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledSemanticError> {
    budget.charge(1, 0)?;
    budget.charge(96, 0)?;
    let receipt = &transition.receipt;
    let commitment = installed.commitment();
    let costed = installed.language_core().theory.cost.is_some();
    let image = if costed {
        installed.base_semantic_image()
    } else {
        installed.semantic_image()
    }
    .ok_or(InstalledSemanticError::MissingSemanticImage)?;
    let expected_image_fingerprint = if costed {
        installed
            .projected_image()
            .map(|projected| projected.base_image_fingerprint)
            .or(commitment.semantic_image_fingerprint)
    } else {
        commitment.semantic_image_fingerprint
    };
    if receipt.language_fingerprint != commitment.language_fingerprint
        || receipt.theory_fingerprint != commitment.theory_fingerprint
        || Some(receipt.image_fingerprint) != expected_image_fingerprint
        || receipt.action != action.id
        || receipt.work != aggregate
        || transition.output_sort != action.codomain
        || receipt.effect != action.effect
        || receipt.effect_class != action.effect_class
    {
        return Err(InstalledSemanticError::InvalidEvidence("receipt envelope"));
    }
    budget.charge(expected_input.len(), 0)?;
    if receipt.input != expected_input {
        return Err(InstalledSemanticError::InvalidEvidence("receipt input key"));
    }
    let mut selected_rule = false;
    for rule in &action.transitions {
        budget.charge(1, 0)?;
        if *rule == receipt.rule {
            selected_rule = true;
            break;
        }
    }
    if !selected_rule
        || !image
            .rules
            .get(receipt.rule.0 as usize)
            .is_some_and(|rule| {
                rule.id == receipt.rule && rule.disposition == TheoryRuleDispositionV1::Executable
            })
    {
        return Err(InstalledSemanticError::InvalidEvidence("receipt entry rule"));
    }
    match (image.resource_profile, &receipt.resource) {
        (TheoryResourceProfileV1::Uncosted, SemanticResourceReceipt::NoSemanticGrade) => {},
        (
            TheoryResourceProfileV1::Costed { grade_sort },
            SemanticResourceReceipt::Checked {
                grade_sort: actual_sort,
                cost_image_fingerprint,
                ..
            }
            | SemanticResourceReceipt::CheckedTraceV2 {
                grade_sort: actual_sort,
                cost_image_fingerprint,
                ..
            },
        ) if *actual_sort == grade_sort
            && commitment.cost_image_fingerprint == Some(*cost_image_fingerprint) => {},
        (TheoryResourceProfileV1::Costed { .. }, _) => {
            return Err(InstalledSemanticError::InvalidEvidence("checked cost action grade"));
        },
        _ => return Err(InstalledSemanticError::InvalidEvidence("receipt resource profile")),
    }
    if matches!(action.execution, TheoryActionExecutionImageV1::OneStep)
        && !receipt.normalization_hops.is_empty()
    {
        return Err(InstalledSemanticError::InvalidEvidence("unexpected normalization hops"));
    }
    if let SemanticResourceReceipt::CheckedTraceV2 { hops, .. } = &receipt.resource {
        if hops.len() != receipt.normalization_hops.len() {
            return Err(InstalledSemanticError::InvalidEvidence(
                "graded normalization trace length",
            ));
        }
        for (graded, plain) in hops.iter().zip(&receipt.normalization_hops) {
            let endpoint_work = graded
                .before
                .len()
                .max(plain.before.len())
                .checked_add(graded.after.len().max(plain.after.len()))
                .and_then(|work| work.checked_add(1))
                .ok_or(DynamicReflectionError::WorkLimit)?;
            budget.charge(endpoint_work, 0)?;
            if graded.before != plain.before
                || graded.after != plain.after
                || graded.charged_work != plain.charged_work
                || graded.exhaustive_proofs.len() != plain.exhaustive_proofs.len()
                || graded.selected_proof >= graded.exhaustive_proofs.len()
            {
                return Err(InstalledSemanticError::InvalidEvidence("graded normalization hop"));
            }
            for (proof, plain_proof) in graded
                .exhaustive_proofs
                .iter()
                .zip(&plain.exhaustive_proofs)
            {
                let proof_work = proof
                    .proof
                    .before
                    .len()
                    .max(plain_proof.before.len())
                    .checked_add(proof.proof.after.len().max(plain_proof.after.len()))
                    .and_then(|work| work.checked_add(1))
                    .ok_or(DynamicReflectionError::WorkLimit)?;
                budget.charge(proof_work, 0)?;
                charge_receipt_premises(&proof.proof.premises, budget)?;
                charge_receipt_premises(&plain_proof.premises, budget)?;
                if proof.proof != *plain_proof {
                    return Err(InstalledSemanticError::InvalidEvidence(
                        "graded normalization roster",
                    ));
                }
            }
        }
    }
    let mut previous: Option<&[u8]> = None;
    for hop in &receipt.normalization_hops {
        budget.charge(1, 0)?;
        if let Some(before) = previous {
            budget.charge(before.len(), 0)?;
            if before != hop.before {
                return Err(InstalledSemanticError::InvalidEvidence("normalization chain"));
            }
        }
        previous = Some(&hop.after);
    }
    if let Some(last) = previous {
        budget.charge(last.len(), 0)?;
        if last != receipt.output {
            return Err(InstalledSemanticError::InvalidEvidence("normalization final output"));
        }
    }
    Ok(())
}

fn require_cost_image_admission_profile(
    commitment: &InstallCommitment,
    limits: TheoryImageAdmissionLimits,
) -> Result<(), InstalledSemanticError> {
    if commitment.semantic_limits_fingerprint == Some(limits.fingerprint()) {
        Ok(())
    } else {
        Err(InstalledSemanticError::InvalidEvidence("cost image admission profile"))
    }
}

fn validate_fresh_relation_receipt<C: FnMut() -> bool>(
    installed: &InstalledLanguage,
    sort: TheorySortId,
    expected_input: &[u8],
    aggregate: u64,
    receipt: &SemanticRelationNormalFormReceipt,
    output_sort: TheorySortId,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledSemanticError> {
    budget.charge(1, 0)?;
    let commitment = installed.commitment();
    if receipt.language_fingerprint != commitment.language_fingerprint
        || receipt.theory_fingerprint != commitment.theory_fingerprint
        || Some(receipt.image_fingerprint) != commitment.semantic_image_fingerprint
        || receipt.relation_sort != sort
        || output_sort != sort
        || receipt.work != aggregate
    {
        return Err(InstalledSemanticError::InvalidEvidence("relation receipt envelope"));
    }
    budget.charge(expected_input.len(), 0)?;
    if receipt.input != expected_input {
        return Err(InstalledSemanticError::InvalidEvidence("relation receipt input key"));
    }
    let mut previous = expected_input;
    for hop in &receipt.normalization_hops {
        budget.charge(
            previous
                .len()
                .checked_add(1)
                .ok_or(DynamicReflectionError::WorkLimit)?,
            0,
        )?;
        if hop.before != previous {
            return Err(InstalledSemanticError::InvalidEvidence("relation normalization chain"));
        }
        previous = &hop.after;
    }
    budget.charge(previous.len(), 0)?;
    if previous != receipt.output {
        return Err(InstalledSemanticError::InvalidEvidence("relation final output"));
    }
    Ok(())
}

impl SemanticOperation<'_> {
    pub(crate) fn right(self) -> LanguageRight {
        match self {
            Self::Reduce(_) => LanguageRight::Reduce,
            Self::Observe(_) | Self::Predicate(_) => LanguageRight::Observe,
        }
    }
}

pub(crate) struct SelectedSemanticOperation<'a> {
    pub(crate) action: &'a TheoryActionImageV1,
    pub(crate) input_sort: TheorySortId,
    pub(crate) required: Vec<LanguageRight>,
}

struct SelectedSemanticExecution<'a> {
    action: &'a TheoryActionImageV1,
    input_sort: TheorySortId,
}

fn find_exact_name<'a, C: FnMut() -> bool>(
    names: impl Iterator<Item = &'a str>,
    requested: &str,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Option<usize>, DynamicReflectionError> {
    budget.charge(requested.len(), 0)?;
    for (index, name) in names.enumerate() {
        budget.charge(1, 0)?;
        budget.charge(name.len(), 0)?;
        if name == requested {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

pub(crate) fn select_semantic_operation<'a, C: FnMut() -> bool>(
    installed: &'a InstalledLanguage,
    operation: SemanticOperation<'_>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<SelectedSemanticOperation<'a>, InstalledSemanticError> {
    budget.charge(1, 0)?;
    let theory = &installed.language_core().theory;
    let image = installed
        .semantic_image()
        .ok_or(InstalledSemanticError::MissingSemanticImage)?;
    let (action_name, observation_result) = match operation {
        SemanticOperation::Reduce(name) => (name, None),
        SemanticOperation::Observe(name) => {
            let index =
                find_exact_name(theory.observations.iter().map(|o| o.name.as_str()), name, budget)?
                    .ok_or(InstalledSemanticError::UnknownObservation)?;
            let observation = &theory.observations[index];
            (observation.action.as_str(), Some(observation.result.as_str()))
        },
        SemanticOperation::Predicate(_) => {
            return Err(InstalledSemanticError::InvalidSelection(
                "predicate query has no named action",
            ));
        },
    };
    let index = find_exact_name(theory.actions.iter().map(|a| a.id.as_str()), action_name, budget)?
        .ok_or(InstalledSemanticError::UnknownAction)?;
    let source = &theory.actions[index];
    let action = image
        .actions
        .get(index)
        .filter(|a| a.id.0 as usize == index)
        .ok_or(InstalledSemanticError::InvalidSelection("action source/image coordinate"))?;
    budget.charge(1, 0)?;
    let ([input_sort], [input_name]) = (action.domain.as_slice(), source.domain.as_slice()) else {
        return Err(InstalledSemanticError::InvalidSelection(
            "rule-backed action must have one input",
        ));
    };
    for (sort, name) in
        [(*input_sort, input_name.as_str()), (action.codomain, source.codomain.as_str())]
    {
        budget.charge(1, 0)?;
        let source_sort = theory
            .sorts
            .get(sort.0 as usize)
            .ok_or(InstalledSemanticError::InvalidSelection("action sort coordinate"))?;
        budget.charge(source_sort.name.len(), 0)?;
        if source_sort.name != name {
            return Err(InstalledSemanticError::InvalidSelection("action sort name"));
        }
    }
    if let Some(result) = observation_result {
        budget.charge(result.len(), 0)?;
        if result != source.codomain {
            return Err(InstalledSemanticError::InvalidSelection("observation result sort"));
        }
    }
    // Rights are a closed twelve-variant set. This count is bounded by the
    // carrier, not by source text. Reserve once before collecting the slice
    // consumed by the existing table's single-lock authorize_all operation.
    let count = 1 + source.required_rights.iter().count();
    budget.charge(count, count)?;
    if action.required_rights != source.required_rights {
        return Err(InstalledSemanticError::InvalidSelection("action required rights"));
    }
    let mut required = Vec::new();
    required
        .try_reserve_exact(count)
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    required.push(operation.right());
    required.extend(source.required_rights.iter());
    Ok(SelectedSemanticOperation {
        action,
        input_sort: *input_sort,
        required,
    })
}

/// The matcher and its immutable source owner cannot be independently supplied.
/// This is an operation-local preparation, not authority to publish a result:
/// the service must recheck the same handle and required rights at publication.
pub(crate) struct InstalledSemanticBundle<'a> {
    installed: Arc<InstalledLanguage>,
    matcher: SemanticTransitionMatcher,
    /// Costed rewrite rosters use the original source-exact matcher when a
    /// projected image also exists. Projection queries keep the appended one.
    base_rewrite_roster: bool,
    handle: &'a InstalledLanguageHandle,
}

impl<'a> InstalledSemanticBundle<'a> {
    pub(crate) fn prepare<C: FnMut() -> bool>(
        table: &InstalledLanguageTable,
        handle: &'a InstalledLanguageHandle,
        required: &[LanguageRight],
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Self, InstalledSemanticError> {
        let installed = table
            .authorize_all(handle, required)
            .map_err(InstalledSemanticError::Access)?;
        Self::prepare_authorized(installed, handle, budget)
    }

    pub(crate) fn prepare_rewrite_roster<C: FnMut() -> bool>(
        table: &InstalledLanguageTable,
        handle: &'a InstalledLanguageHandle,
        required: &[LanguageRight],
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Self, InstalledSemanticError> {
        let installed = table
            .authorize_all(handle, required)
            .map_err(InstalledSemanticError::Access)?;
        Self::prepare_authorized_with_route(installed, handle, budget, true)
    }

    fn prepare_authorized<C: FnMut() -> bool>(
        installed: Arc<InstalledLanguage>,
        handle: &'a InstalledLanguageHandle,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Self, InstalledSemanticError> {
        Self::prepare_authorized_with_route(installed, handle, budget, false)
    }

    fn prepare_authorized_with_route<C: FnMut() -> bool>(
        installed: Arc<InstalledLanguage>,
        handle: &'a InstalledLanguageHandle,
        budget: &mut ReflectedCodecBudget<'_, C>,
        rewrite_roster: bool,
    ) -> Result<Self, InstalledSemanticError> {
        let image = installed
            .semantic_image()
            .ok_or(InstalledSemanticError::MissingSemanticImage)?;
        // Direct low-level table installation does not invoke the upper
        // runtime's native checker. Keep the operation-local factory closed
        // over the authoritative owner and absorb all actual checker work.
        let bytes = budget.remaining_bytes();
        budget
            .run_accounted_stage(|work, cancelled| {
                mettail_dovetail_runtime::validate_observation_predicate_roles(
                    installed.language_core(),
                    image,
                    SemanticInputLimits {
                        work,
                        nodes: installed.language_core().theory.limits.max_output_nodes as usize,
                        bytes,
                    },
                    cancelled,
                )
            })?
            .map_err(InstalledSemanticError::PredicateRole)?;
        // Restoring a projected matcher retains the appended host signature
        // and projection rules, so its complete image must be charged here.
        let base_rewrite_roster = rewrite_roster
            && installed.projected_image().is_some()
            && matches!(image.resource_profile, TheoryResourceProfileV1::Costed { .. });
        let setup_image = if base_rewrite_roster {
            installed
                .base_semantic_image()
                .ok_or(InstalledSemanticError::MissingSemanticImage)?
        } else {
            installed
                .projected_image()
                .map_or(image, |projected| &projected.execution)
        };
        charge_matcher_setup(setup_image, budget)?;
        let matcher = match installed.projected_image().filter(|_| !base_rewrite_roster) {
            Some(projected) => {
                let witness = installed.verified_projected_image().ok_or(
                    InstalledSemanticError::InvalidEvidence(
                        "projected image lacks its sealed installation fingerprint",
                    ),
                )?;
                if !witness.same_image(projected) {
                    return Err(InstalledSemanticError::InvalidEvidence(
                        "projected image is not the installed Arc",
                    ));
                }
                SemanticTransitionMatcher::restore_projected_verified(witness)
                    .map_err(InstalledSemanticError::ProjectedRestore)?
            },
            None => SemanticTransitionMatcher::restore(setup_image)
                .map_err(InstalledSemanticError::Restore)?,
        };
        // The existing restorer has no cancellation callback. Never expose its
        // completed preparation if cancellation arrived during restoration.
        budget.charge(0, 0)?;
        Ok(Self {
            installed,
            matcher,
            base_rewrite_roster,
            handle,
        })
    }

    pub(crate) fn installed(&self) -> &Arc<InstalledLanguage> {
        &self.installed
    }

    /// This reports the kernel's aggregate, INCLUDING input admission. The
    /// outer service absorbs only the increment beyond that admitted prefix.
    /// No caller can pair this matcher with another image or amplify its grant.
    pub(crate) fn execute_accounted<C: FnMut() -> bool>(
        &self,
        action: TheoryActionId,
        input: SemanticTransitionInput,
        cost_image: Option<VerifiedCostImageV1<'_>>,
        limits: SemanticTransitionLimits,
        is_cancelled: C,
    ) -> Result<(SemanticTransitionDecision, u64), InstalledSemanticError> {
        let image = if self.base_rewrite_roster {
            self.installed.base_semantic_image()
        } else {
            self.installed.semantic_image()
        }
        .ok_or(InstalledSemanticError::MissingSemanticImage)?;
        let request = SemanticActionExecutionRequest {
            image,
            action,
            granted_rights: self.handle.rights(),
            input,
            limits,
        };
        match (image.resource_profile, cost_image) {
            (TheoryResourceProfileV1::Uncosted, None) => {
                Ok(self.matcher.execute_action_accounted(request, is_cancelled))
            },
            (TheoryResourceProfileV1::Costed { .. }, Some(cost))
                if std::ptr::eq(cost.language(), self.installed.language_core())
                    && std::ptr::eq(cost.semantic_image(), image) =>
            {
                Ok(self
                    .matcher
                    .execute_costed_action_accounted(request, cost, is_cancelled))
            },
            _ => Err(InstalledSemanticError::InvalidEvidence("cost action image owner")),
        }
    }

    pub(crate) fn execute_relation_accounted<C: FnMut() -> bool>(
        &self,
        sort: TheorySortId,
        input: SemanticTransitionInput,
        limits: SemanticTransitionLimits,
        is_cancelled: C,
    ) -> Result<(SemanticTransitionDecision, u64), InstalledSemanticError> {
        let image = if self.base_rewrite_roster {
            self.installed.base_semantic_image()
        } else {
            self.installed.semantic_image()
        }
        .ok_or(InstalledSemanticError::MissingSemanticImage)?;
        Ok(self.matcher.execute_rewrite_relation_accounted(
            SemanticRelationExecutionRequest {
                image,
                relation_sort: sort,
                granted_rights: self.handle.rights(),
                input,
                limits,
            },
            is_cancelled,
        ))
    }

    /// Borrow the sealed install-time Cost(G) validation witness under the
    /// exact admitted profile. This performs constant-time commitment checks,
    /// not another full semantic-image validation on each roster call. The
    /// result is grade evidence, never a host funding purse.
    pub(crate) fn prepare_costed_roster_image<C: FnMut() -> bool>(
        &self,
        image_limits: TheoryImageAdmissionLimits,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Option<VerifiedCostImageV1<'_>>, InstalledSemanticError> {
        let image = if self.base_rewrite_roster {
            self.installed.base_semantic_image()
        } else {
            self.installed.semantic_image()
        }
        .ok_or(InstalledSemanticError::MissingSemanticImage)?;
        if matches!(image.resource_profile, TheoryResourceProfileV1::Uncosted) {
            return Ok(None);
        }
        require_cost_image_admission_profile(self.installed.commitment(), image_limits)?;
        // The matcher was already prepared with charged structural setup.
        // Conservatively reserve the dense grade table's work and bytes for
        // this call before the kernel can consult its checked roots.
        let cost_image = self
            .installed
            .cost_image()
            .ok_or(InstalledSemanticError::InvalidEvidence("missing cost image"))?;
        let row_bytes = cost_image
            .rules
            .len()
            .checked_mul(8)
            .ok_or(InstalledSemanticError::InvalidEvidence("cost image row length"))?;
        budget.charge(cost_image.rules.len(), row_bytes)?;
        self.installed
            .verified_cost_image(image_limits)
            .map_err(|_| InstalledSemanticError::InvalidEvidence("installed cost image"))?
            .ok_or(InstalledSemanticError::InvalidEvidence("missing cost image"))
            .map(Some)
    }

    /// Enumerate complete, ungrouped one-step rewrite proofs for installed
    /// lookahead. The matcher is the same restored image used by the normal
    /// relation service; this boundary supplies neither a second evaluator nor
    /// authority beyond the prepared handle. The caller must recheck that
    /// handle before publishing any branch.
    pub(crate) fn execute_step_roster_accounted<C: FnMut() -> bool>(
        &self,
        sort: TheorySortId,
        input: SemanticTransitionInput,
        cost_image: Option<VerifiedCostImageV1<'_>>,
        limits: SemanticTransitionLimits,
        is_cancelled: C,
    ) -> Result<(SemanticTransitionDecision, u64), InstalledSemanticError> {
        let image = if self.base_rewrite_roster {
            self.installed.base_semantic_image()
        } else {
            self.installed.semantic_image()
        }
        .ok_or(InstalledSemanticError::MissingSemanticImage)?;
        let request = SemanticRelationExecutionRequest {
            image,
            relation_sort: sort,
            granted_rights: self.handle.rights(),
            input,
            limits,
        };
        match (image.resource_profile, cost_image) {
            (TheoryResourceProfileV1::Uncosted, None) => Ok(self
                .matcher
                .execute_rewrite_step_roster_accounted(request, is_cancelled)),
            (TheoryResourceProfileV1::Costed { .. }, Some(cost))
                if std::ptr::eq(cost.language(), self.installed.language_core())
                    && std::ptr::eq(cost.semantic_image(), image) =>
            {
                Ok(self.matcher.execute_costed_rewrite_step_roster_accounted(
                    request,
                    cost,
                    is_cancelled,
                ))
            },
            _ => Err(InstalledSemanticError::InvalidEvidence("cost roster image owner")),
        }
    }
}

/// Setup schedule v1. These are logical image coordinates/payload reservations,
/// not a second image encoding, allocator sizes, or a physical resource bound.
/// The fixed descriptor covers every operator variant, including non-positional
/// forms; only String/Bytes have variable payload. Restoration/encoding remains
/// entirely owned by the existing SemanticTransitionMatcher implementation.
fn charge_matcher_setup<C: FnMut() -> bool>(
    image: &TheorySemanticImageV1,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    charge_pattern_states(&image.patterns.states, budget)?;
    for entry in &image.patterns.entries {
        charge_pattern_entry(&entry.slot_variables, budget)?;
    }
    charge_pattern_states(&image.judgment_patterns.states, budget)?;
    for entry in &image.judgment_patterns.entries {
        charge_pattern_entry(&entry.slot_variables, budget)?;
    }
    budget.charge(0, 0)
}

fn charge_pattern_states<C: FnMut() -> bool>(
    states: &[TheoryPatternStateV1],
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    // Two 64-bit roster counts; charged even for an empty automaton.
    budget.charge(1, 16)?;
    for state in states {
        // id, slot count, form tag, argument count (4 + 4 + 1 + 8).
        budget.charge(1, 17)?;
        if let TheoryPatternStateFormV1::Apply { operator, arguments } = &state.form {
            budget.charge(1, 32)?;
            let payload = match operator {
                TheoryImageOperatorV1::Literal { value: TheoryLiteralV1::String(s), .. } => s.len(),
                TheoryImageOperatorV1::Literal { value: TheoryLiteralV1::Bytes(b), .. } => b.len(),
                _ => 0,
            };
            budget.charge(payload, payload)?;
            for invocation in arguments {
                budget.charge(1, 12)?; // target coordinate and slot count
                for _ in &invocation.parent_slots {
                    budget.charge(1, 4)?;
                }
            }
        }
    }
    Ok(())
}

fn charge_pattern_entry<C: FnMut() -> bool>(
    variables: &[TheoryVariableId],
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    budget.charge(1, 20)?; // id, rule, root, 64-bit slot count
    for _ in variables {
        // u32 coordinate + length + at most eleven UTF-8 bytes for "v{u32}".
        // A fixed maximum avoids allocating or formatting in the planning pass.
        budget.charge(12, 23)?;
    }
    Ok(())
}

/// Receipt export schedule v1, matching SemanticReceiptTransport.receipt_events.
/// This borrows the whole fresh receipt; it neither clones evidence nor encodes
/// the future wire reply. Finite nesting uses bounded loops, not recursive calls.
fn charge_receipt_transport<C: FnMut() -> bool>(
    receipt: &SemanticTransitionReceipt,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    budget.charge(1, 117)?; // fingerprints, action/rule/effect, class, work
    charge_receipt_payload(&receipt.input, budget)?;
    charge_receipt_payload(&receipt.output, budget)?;
    match &receipt.resource {
        SemanticResourceReceipt::NoSemanticGrade => budget.charge(1, 1)?,
        SemanticResourceReceipt::Checked { grade, .. } => {
            budget.charge(1, 37)?; // tag, sort, cost-image commitment
            charge_receipt_payload(grade, budget)?;
        },
        SemanticResourceReceipt::CheckedTraceV2 { grade, entry_grade, hops, .. } => {
            budget.charge(1, 37)?;
            charge_receipt_payload(grade, budget)?;
            charge_receipt_payload(entry_grade, budget)?;
            budget.charge(1, 8)?;
            for hop in hops {
                budget.charge(1, 16)?;
                charge_receipt_payload(&hop.before, budget)?;
                charge_receipt_payload(&hop.after, budget)?;
                budget.charge(1, 8)?;
                for proof in &hop.exhaustive_proofs {
                    budget.charge(1, 4)?;
                    charge_receipt_payload(&proof.proof.before, budget)?;
                    charge_receipt_payload(&proof.proof.after, budget)?;
                    charge_receipt_premises(&proof.proof.premises, budget)?;
                    charge_receipt_payload(&proof.grade, budget)?;
                }
            }
        },
    }
    charge_receipt_premises(&receipt.premises, budget)?;
    charge_normalization_hops(&receipt.normalization_hops, budget)
}

fn charge_relation_receipt_transport<C: FnMut() -> bool>(
    receipt: &SemanticRelationNormalFormReceipt,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    budget.charge(1, 108)?; // fingerprints, relation sort, and aggregate work
    charge_receipt_payload(&receipt.input, budget)?;
    charge_receipt_payload(&receipt.output, budget)?;
    charge_normalization_hops(&receipt.normalization_hops, budget)
}

fn charge_projection_receipt_transport<C: FnMut() -> bool>(
    receipt: &SemanticProjectionReceipt,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    let fixed_bytes = match &receipt.evidence {
        SemanticProjectionEvidence::Rule { .. } => 189,
        SemanticProjectionEvidence::Carrier { .. } => 183,
    };
    budget.charge(1, fixed_bytes)?;
    charge_receipt_payload(&receipt.input, budget)?;
    charge_receipt_payload(&receipt.output, budget)?;
    let SemanticProjectionEvidence::Rule { resource, premises, .. } = &receipt.evidence else {
        return Ok(());
    };
    match resource {
        SemanticResourceReceipt::NoSemanticGrade => budget.charge(1, 1)?,
        SemanticResourceReceipt::Checked { grade, .. } => {
            budget.charge(1, 37)?;
            charge_receipt_payload(grade, budget)?;
        },
        SemanticResourceReceipt::CheckedTraceV2 { grade, entry_grade, hops, .. } => {
            budget.charge(1, 37)?;
            charge_receipt_payload(grade, budget)?;
            charge_receipt_payload(entry_grade, budget)?;
            budget.charge(1, 8)?;
            for hop in hops {
                budget.charge(1, 16)?;
                charge_receipt_payload(&hop.before, budget)?;
                charge_receipt_payload(&hop.after, budget)?;
                budget.charge(1, 8)?;
                for proof in &hop.exhaustive_proofs {
                    budget.charge(1, 4)?;
                    charge_receipt_payload(&proof.proof.before, budget)?;
                    charge_receipt_payload(&proof.proof.after, budget)?;
                    charge_receipt_premises(&proof.proof.premises, budget)?;
                    charge_receipt_payload(&proof.grade, budget)?;
                }
            }
        },
    }
    charge_receipt_premises(premises, budget)
}

fn charge_normalization_hops<C: FnMut() -> bool>(
    hops: &[SemanticNormalizationHopReceiptV1],
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    budget.charge(1, 8)?; // hop count
    for hop in hops {
        budget.charge(1, 8)?; // hop's work is data, not another execution charge
        charge_receipt_payload(&hop.before, budget)?;
        charge_receipt_payload(&hop.after, budget)?;
        budget.charge(1, 8)?; // exhaustive proof count
        for proof in &hop.exhaustive_proofs {
            budget.charge(1, 4)?;
            charge_receipt_payload(&proof.before, budget)?;
            charge_receipt_payload(&proof.after, budget)?;
            charge_receipt_premises(&proof.premises, budget)?;
        }
    }
    Ok(())
}

fn charge_receipt_payload<C: FnMut() -> bool>(
    bytes: &[u8],
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    let work = bytes
        .len()
        .checked_add(1)
        .ok_or(DynamicReflectionError::WorkLimit)?;
    let payload = bytes
        .len()
        .checked_add(8)
        .ok_or(DynamicReflectionError::PayloadByteLimit)?;
    budget.charge(work, payload)
}

fn charge_receipt_premises<C: FnMut() -> bool>(
    premises: &[SemanticPremiseReceipt],
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), DynamicReflectionError> {
    budget.charge(1, 8)?;
    for premise in premises {
        budget.charge(1, 9)?; // tag, owning rule, premise coordinate
        match premise {
            SemanticPremiseReceipt::Freshness { .. } => {},
            SemanticPremiseReceipt::Transition { .. } | SemanticPremiseReceipt::ForAll { .. } => {
                budget.charge(1, 4)?;
            },
            SemanticPremiseReceipt::Judgment { .. } => budget.charge(1, 12)?,
            SemanticPremiseReceipt::JudgmentProof { proof, .. } => {
                // The whole proof is evidence, not a second execution charge.
                // Reserve its concrete boundary payload iteratively before
                // exposing any part of the semantic result.
                budget.charge(1, 8)?; // proof tuple
                for fingerprint in [
                    &proof.language_fingerprint,
                    &proof.theory_fingerprint,
                    &proof.image_fingerprint,
                ] {
                    charge_receipt_payload(fingerprint, budget)?;
                }
                budget.charge(1, 4)?; // judgment coordinate
                budget.charge(1, 8)?; // argument roster
                for argument in &proof.arguments {
                    charge_receipt_payload(argument, budget)?;
                }
                budget.charge(1, 8)?; // proof-step roster
                for step in &proof.steps {
                    budget.charge(1, 14)?; // activation, rule, two option tags
                    if step.parent_activation.is_some() {
                        budget.charge(1, 8)?;
                    }
                    if step.premise_index.is_some() {
                        budget.charge(1, 4)?;
                    }
                }
                budget.charge(1, 8)?; // proof-search work, recorded as data
            },
            SemanticPremiseReceipt::Guard { .. } => budget.charge(1, 64)?,
            SemanticPremiseReceipt::Intrinsic { receipt, .. } => {
                budget.charge(1, 9)?; // opcode and intrinsic-local work
                for keys in [&receipt.inputs, &receipt.outputs] {
                    budget.charge(1, 8)?;
                    for key in keys {
                        charge_receipt_payload(key, budget)?;
                    }
                }
            },
        }
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use mettail_dovetail_runtime::{
        SemanticIntrinsicOpcodeV1, SemanticIntrinsicReceiptV1, SemanticNormalizationHopReceiptV1,
        SemanticNormalizationStepReceiptV1,
    };
    use mettail_grammar_core::{
        CollectionKind, PathMapModeV1, SemanticEffectClassV1, TheoryConstructorId, TheoryEffectId,
        TheoryJudgmentId, TheoryJudgmentPatternAutomatonV1, TheoryJudgmentPatternEntryV1,
        TheoryJudgmentRuleProgramId, TheoryPatternAutomatonV1, TheoryPatternEntryId,
        TheoryPatternEntryV1, TheoryPatternInvocationV1, TheoryPatternStateId,
        TheoryResourceProfileV1, TheoryRuleProgramId, TheorySortId,
    };

    mod funding_roster {
        use super::*;
        use proptest::prelude::*;

        #[test]
        fn empty_and_overflowing_rosters_refuse_before_preparation() {
            let mut work = 0;
            let mut cancel = || panic!("invalid roster must fail before reservation");
            let mut budget =
                ReflectedCodecBudget::new(&mut work, u64::MAX, usize::MAX, &mut cancel);
            assert_eq!(
                prepare_complete_funding_candidates::<u16, _>(0, &mut budget, |_, _| {
                    panic!("empty roster has no candidate")
                }),
                Err(InstalledSemanticError::InvalidEvidence(
                    "funding projection returned an empty complete roster"
                ))
            );
            assert_eq!(
                prepare_complete_funding_candidates::<u16, _>(usize::MAX, &mut budget, |_, _| {
                    panic!("overflowing reservation must not prepare candidates")
                }),
                Err(InstalledSemanticError::Resource(DynamicReflectionError::PayloadByteLimit))
            );
            assert_eq!(budget.work_used(), 0);
        }

        #[test]
        fn equal_outputs_retain_distinct_source_occurrences() {
            let mut work = 0;
            let mut cancel = || false;
            let mut budget = ReflectedCodecBudget::new(&mut work, 10, 1024, &mut cancel);
            let prepared = prepare_complete_funding_candidates(2, &mut budget, |index, budget| {
                budget.charge(1, 0)?;
                Ok((7u8, index))
            })
            .unwrap();
            assert_eq!(prepared, vec![(7, 0), (7, 1)]);
            assert_eq!(budget.work_used(), 4);
        }

        proptest! {
            #[test]
            fn complete_roster_preserves_order_receipts_and_cumulative_budget(
                entries in prop::collection::vec((0u8..4, 0usize..32, 0usize..32), 1..40),
                prefix in 0u64..128,
                spare_work in 0u64..128,
                spare_bytes in 0usize..128,
            ) {
                let count = entries.len();
                let used = count as u64 + entries.iter().map(|e| e.1 as u64).sum::<u64>();
                let bytes = count * std::mem::size_of::<(u8, usize)>()
                    + entries.iter().map(|e| e.2).sum::<usize>();
                let mut work = prefix;
                let mut cancel = || false;
                let mut budget = ReflectedCodecBudget::new(
                    &mut work, prefix + used + spare_work, bytes + spare_bytes, &mut cancel,
                );
                let prepared = prepare_complete_funding_candidates(count, &mut budget, |index, budget| {
                    let (value, units, payload) = entries[index];
                    budget.charge(units, payload)?;
                    Ok((value, index))
                }).unwrap();
                let expected: Vec<_> = entries.iter().enumerate().map(|(i, e)| (e.0, i)).collect();
                prop_assert_eq!(prepared, expected);
                prop_assert_eq!(budget.work_used(), prefix + used);
                prop_assert_eq!(budget.remaining_bytes(), spare_bytes);
            }

            #[test]
            fn insufficient_shared_budget_never_returns_a_prefix(
                costs in prop::collection::vec((1usize..32, 1usize..32), 2..40),
                exhaust_work in any::<bool>(),
            ) {
                let count = costs.len();
                let total_work = count as u64 + costs.iter().map(|e| e.0 as u64).sum::<u64>();
                let total_bytes = count * std::mem::size_of::<usize>()
                    + costs.iter().map(|e| e.1).sum::<usize>();
                let limit = total_work - u64::from(exhaust_work);
                let bytes = total_bytes - usize::from(!exhaust_work);
                let mut work = 0;
                let mut cancel = || false;
                let mut budget = ReflectedCodecBudget::new(&mut work, limit, bytes, &mut cancel);
                let mut visited = Vec::new();
                let result = prepare_complete_funding_candidates(count, &mut budget, |index, budget| {
                    visited.push(index);
                    budget.charge(costs[index].0, costs[index].1)?;
                    Ok(index)
                });
                let expected = if exhaust_work {
                    DynamicReflectionError::WorkLimit
                } else {
                    DynamicReflectionError::PayloadByteLimit
                };
                prop_assert_eq!(result, Err(InstalledSemanticError::Resource(expected)));
                prop_assert_eq!(visited, (0..count).collect::<Vec<_>>());
                prop_assert_eq!(budget.work_used(), total_work - costs[count - 1].0 as u64);
                prop_assert_eq!(budget.remaining_bytes(), costs[count - 1].1 - usize::from(!exhaust_work));
            }

            #[test]
            fn any_refused_candidate_refuses_the_whole_roster(
                count in 1usize..40,
                failed_seed in any::<usize>(),
            ) {
                let failed = failed_seed % count;
                let mut work = 0;
                let mut cancel = || false;
                let mut budget = ReflectedCodecBudget::new(&mut work, 1000, 4096, &mut cancel);
                let mut visited = Vec::new();
                let result = prepare_complete_funding_candidates(count, &mut budget, |index, budget| {
                    visited.push(index);
                    budget.charge(1, 0)?;
                    if index == failed {
                        Err(InstalledSemanticError::InvalidEvidence("candidate refused"))
                    } else {
                        Ok(index)
                    }
                });
                prop_assert_eq!(result, Err(InstalledSemanticError::InvalidEvidence("candidate refused")));
                prop_assert_eq!(visited, (0..=failed).collect::<Vec<_>>());
                prop_assert_eq!(budget.work_used(), (count + failed + 1) as u64);
            }

            #[test]
            fn cancellation_at_any_stage_prevents_publication(count in 1usize..40) {
                for stop in 1..=count + 2 {
                    let mut work = 0;
                    let mut calls = 0;
                    let mut cancel = || { calls += 1; calls == stop };
                    let mut budget = ReflectedCodecBudget::new(&mut work, 1000, 4096, &mut cancel);
                    let result = prepare_complete_funding_candidates(count, &mut budget, |index, budget| {
                        budget.charge(1, 0)?;
                        Ok(index)
                    });
                    prop_assert_eq!(result, Err(InstalledSemanticError::Resource(DynamicReflectionError::Cancelled)));
                }
            }
        }
    }

    #[test]
    fn semantic_service_preparation_preserves_wire_prefixes_and_delays_publication() {
        use mettail_grammar_core::RuntimeTemplatePiece;
        use std::collections::BTreeMap;

        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let input = runtime
            .construct_template(
                &token,
                &[RuntimeTemplatePiece::Text("a+".into())],
                &[],
                Some("Pattern"),
                &BTreeMap::new(),
            )
            .expect("actual installed guest parser");
        let request = |limits| SemanticServiceRequest {
            handle: &token,
            operation: SemanticOperation::Reduce("expand-plus"),
            input: &input,
            limits,
        };
        let baseline =
            runtime.execute_semantic(request(SemanticServiceLimits::default()), || false);
        let baseline_results = baseline.outcome.expect("baseline reduction");
        let payload = baseline
            .effective_limits
            .expect("effective limits")
            .boundary_payload_bytes
            - baseline.remaining_boundary_payload_bytes;
        let mut limits = SemanticServiceLimits::default();
        limits.execution.work = baseline.work + 7;
        limits.boundary_payload_bytes = payload + 11;
        let prefix = || SemanticServicePrefix { work: 7, payload_bytes: 11 };
        let prepared = runtime.prepare_semantic(request(limits), prefix(), || false);
        assert_eq!(prepared.usage.work, baseline.work + 7);
        assert_eq!(prepared.usage.kernel_work, baseline.kernel_work);
        assert_eq!(prepared.usage.remaining_boundary_payload_bytes, 0);
        let results = prepared.commit().outcome.expect("commit");
        assert_eq!(results.len(), baseline_results.len());
        for (actual, expected) in results.iter().zip(&baseline_results) {
            assert_eq!(actual.term, expected.term);
            assert_eq!(actual.receipt, expected.receipt);
        }

        for (work_delta, byte_delta, expected) in [
            (1, 0, DynamicReflectionError::WorkLimit),
            (0, 1, DynamicReflectionError::PayloadByteLimit),
        ] {
            let mut short = limits;
            short.execution.work -= work_delta;
            short.boundary_payload_bytes -= byte_delta;
            let rejected = runtime.prepare_semantic(request(short), prefix(), || false);
            assert!(matches!(rejected.outcome,
                Err(InstalledSemanticError::Resource(actual)) if actual == expected));
            assert!(rejected.usage.work >= 7 && rejected.usage.work <= short.execution.work);
            assert_eq!(rejected.usage.kernel_work, baseline.kernel_work);
            assert!(rejected.publication.is_some(), "late failure retains full authority context");
        }

        let mut overdrawn = limits;
        overdrawn.boundary_payload_bytes = 10;
        let rejected = runtime.prepare_semantic(request(overdrawn), prefix(), || {
            panic!("overdrawn payload must fail before preparation")
        });
        assert!(matches!(
            rejected.outcome,
            Err(InstalledSemanticError::Resource(DynamicReflectionError::PayloadByteLimit))
        ));
        assert_eq!(rejected.usage.work, 7);
        assert_eq!(rejected.usage.remaining_boundary_payload_bytes, 0);
        assert_eq!(rejected.usage.kernel_work, None);

        overdrawn = limits;
        overdrawn.execution.work = 6;
        let rejected = runtime.prepare_semantic(request(overdrawn), prefix(), || false);
        assert!(matches!(
            rejected.outcome,
            Err(InstalledSemanticError::Resource(DynamicReflectionError::WorkLimit))
        ));
        assert_eq!(rejected.usage.work, 7, "retain, do not reset or saturate the prior usage");
        assert_eq!(rejected.usage.kernel_work, None);

        let cancelled = runtime.prepare_semantic(request(limits), prefix(), || true);
        assert!(matches!(
            cancelled.outcome,
            Err(InstalledSemanticError::Resource(DynamicReflectionError::Cancelled))
        ));
        assert_eq!(cancelled.usage.work, 7);
        assert_eq!(cancelled.usage.remaining_boundary_payload_bytes, payload);
        assert_eq!(cancelled.usage.kernel_work, None);
        assert!(cancelled.publication.is_none(), "selection never completed");

        let pending = runtime.prepare_semantic(request(limits), prefix(), || false);
        assert!(pending.outcome.is_ok(), "private prepared results");
        assert_eq!(pending.usage.kernel_work, baseline.kernel_work);
        runtime
            .revoke(&token)
            .expect("preparation retains no authority lock");
        assert!(matches!(
            pending.commit().outcome,
            Err(InstalledSemanticError::Access(LanguageAccessError::StaleHandle))
        ));
    }

    #[test]
    fn semantic_service_retains_context_before_setup_but_not_before_full_authorization() {
        use crate::language_install::tests::MemoryRegistry;
        use crate::language_install::{
            InstallCandidate, LanguageInstallPolicy, LanguageInstallService,
            LANGUAGE_CAPABILITY_ABI_V1,
        };
        use mettail_grammar_core::{LanguageRights, RuntimePolicy, RuntimeTemplatePiece};
        use std::collections::BTreeMap;

        let (runtime, token, installed) =
            crate::language_install::tests::installed_flt_adapter_fixture();
        let input = runtime
            .construct_template(
                &token,
                &[RuntimeTemplatePiece::Text("a+".into())],
                &[],
                Some("Pattern"),
                &BTreeMap::new(),
            )
            .expect("actual guest parser");
        let operation = SemanticOperation::Reduce("expand-plus");
        let mut work = 7;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
        let selected =
            select_semantic_operation(&installed, operation, &mut budget).expect("selection");
        let selection_bytes = 1_000_000 - budget.finish();
        let mut limits = SemanticServiceLimits::default();
        limits.execution.work = work;
        let report = runtime.prepare_semantic(
            SemanticServiceRequest {
                handle: &token,
                operation,
                input: &input,
                limits,
            },
            SemanticServicePrefix { work: 7, payload_bytes: 11 },
            || false,
        );
        assert_eq!(
            report.outcome.unwrap_err(),
            // The paid observation-roster visit now precedes matcher setup.
            // A selection-only ceiling refuses there without spending a new
            // unit or losing the already retained publication context.
            InstalledSemanticError::PredicateRole(
                mettail_dovetail_runtime::TheoryImageCompileError::PredicateRole {
                    observation: String::new(),
                    reason: SemanticMatchUndetermined::WorkBudgetExhausted,
                }
            )
        );
        let retained = report
            .publication
            .expect("context retained before setup fails");
        assert_eq!(retained.required, selected.required);
        assert_eq!(report.usage.work, work);
        assert_eq!(report.usage.kernel_work, None);
        assert_eq!(
            report.usage.remaining_boundary_payload_bytes,
            limits.boundary_payload_bytes - 11 - selection_bytes
        );

        let report = runtime.prepare_semantic(
            SemanticServiceRequest {
                handle: &token,
                operation: SemanticOperation::Reduce("not-an-action"),
                input: &input,
                limits: SemanticServiceLimits::default(),
            },
            SemanticServicePrefix::default(),
            || false,
        );
        assert_eq!(report.outcome.unwrap_err(), InstalledSemanticError::UnknownAction);
        assert!(report.publication.is_none());
        assert_eq!(report.usage.kernel_work, None);

        let value = mettail_elab::core_value::language_core_to_value(installed.language_core())
            .expect("canonical source");
        let attenuated = RholangLanguageRuntime::new(Arc::new(LanguageInstallService::new(
            Arc::new(MemoryRegistry::default()),
            LanguageInstallPolicy::new(
                LanguageRights::from_rights([
                    LanguageRight::Parse,
                    LanguageRight::Construct,
                    LanguageRight::Observe,
                ]),
                RuntimePolicy::default(),
                LANGUAGE_CAPABILITY_ABI_V1,
            ),
        )));
        let other = attenuated
            .install(InstallCandidate::Canonical(value))
            .expect("attenuated installation");
        let report = attenuated.prepare_semantic(
            SemanticServiceRequest {
                handle: &other,
                operation: SemanticOperation::Observe("ExpandedPlus"),
                input: &input,
                limits: SemanticServiceLimits::default(),
            },
            SemanticServicePrefix::default(),
            || false,
        );
        assert_eq!(
            report.outcome.unwrap_err(),
            InstalledSemanticError::Access(LanguageAccessError::MissingRight(
                LanguageRight::Reduce
            ))
        );
        assert!(report.publication.is_none(), "operation right alone is insufficient");
        assert_eq!(report.usage.kernel_work, None);
    }

    #[test]
    fn semantic_service_negative_context_rechecks_authority_without_changing_typed_error() {
        use mettail_grammar_core::RuntimeTemplatePiece;
        use rspace_plus_plus::rspace::rspace_interface::commit_produce;
        use std::collections::BTreeMap;

        for undetermined in [false, true] {
            let (runtime, token, _) =
                crate::language_install::tests::installed_flt_adapter_fixture();
            let source = if undetermined { "a+" } else { "a" };
            let input = runtime
                .construct_template(
                    &token,
                    &[RuntimeTemplatePiece::Text(source.into())],
                    &[],
                    Some("Pattern"),
                    &BTreeMap::new(),
                )
                .expect("actual guest parser");
            let mut limits = SemanticServiceLimits::default();
            if undetermined {
                limits.execution.outputs = 0;
            }
            let report = runtime.prepare_semantic(
                SemanticServiceRequest {
                    handle: &token,
                    operation: SemanticOperation::Reduce("expand-plus"),
                    input: &input,
                    limits,
                },
                SemanticServicePrefix::default(),
                || false,
            );
            let error = report
                .outcome
                .as_ref()
                .expect_err("negative judgment")
                .clone();
            if undetermined {
                assert!(matches!(error, InstalledSemanticError::Undetermined(_)), "{error:?}");
            } else {
                assert_eq!(
                    error,
                    InstalledSemanticError::Refuted(SemanticMatchRefutation::NoTransition)
                );
            }
            let retained = report
                .publication
                .as_ref()
                .expect("negative retains publication context");
            assert!(retained.required.contains(&LanguageRight::Reduce));
            assert!(report
                .usage
                .kernel_work
                .is_some_and(|w| w > 0 && w < report.usage.work));
            let mut calls = 0;
            assert_eq!(commit_produce(Some(retained), || calls += 1), Ok(()));
            assert_eq!(calls, 1);
            runtime
                .revoke(&token)
                .expect("context holds no registry lock");
            assert_eq!(
                commit_produce(Some(retained), || calls += 1),
                Err(RSpaceError::ProduceCommitDenied)
            );
            assert_eq!(calls, 1, "revoked negative cannot mutate");
            let work = report.usage.work;
            let kernel = report.usage.kernel_work;
            let typed = report.commit();
            assert_eq!(
                typed.outcome.unwrap_err(),
                error,
                "typed negative is not replaced by a stale-handle error"
            );
            assert_eq!((typed.work, typed.kernel_work), (work, kernel));
        }
    }

    #[test]
    fn semantic_service_publication_rechecks_every_required_right_and_table_identity() {
        use mettail_grammar_core::LanguageRights;
        use rspace_plus_plus::rspace::rspace_interface::commit_produce;

        let (runtime, token, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        let handle = runtime
            .resolve(&token, LanguageRight::Reduce)
            .expect("installed handle");
        let required = vec![LanguageRight::Reduce, LanguageRight::ReflectAst];
        let mut publication = InstalledSemanticPublication {
            table: Arc::clone(runtime.service().table()),
            handle: handle.attenuate(&LanguageRights::from_rights([LanguageRight::Reduce])),
            required,
            host_profile: None,
        };
        let mut calls = 0;
        assert_eq!(
            commit_produce(Some(&publication), || calls += 1),
            Err(RSpaceError::ProduceCommitDenied)
        );
        assert_eq!(calls, 0, "the operation right alone cannot authorize reflection");

        publication.handle = handle;
        assert_eq!(commit_produce(Some(&publication), || calls += 1), Ok(()));
        assert_eq!(calls, 1);

        let (foreign, _, _) = crate::language_install::tests::installed_flt_adapter_fixture();
        publication.table = Arc::clone(foreign.service().table());
        assert_eq!(
            commit_produce(Some(&publication), || calls += 1),
            Err(RSpaceError::ProduceCommitDenied)
        );
        assert_eq!(calls, 1, "an identical language in another table is not authority");

        publication.table = Arc::clone(runtime.service().table());
        runtime
            .revoke(&token)
            .expect("no authority lock retained after commit");
        assert_eq!(
            commit_produce(Some(&publication), || calls += 1),
            Err(RSpaceError::ProduceCommitDenied)
        );
        assert_eq!(calls, 1, "a previous successful commit cannot renew stale authority");
    }

    #[tokio::test]
    async fn semantic_service_publication_guards_actual_matched_and_unmatched_space_mutation() {
        use models::rhoapi::{
            tagged_continuation::TaggedCont, BindPattern, ListParWithRandom, TaggedContinuation,
        };
        use models::rust::utils::{new_freevar_par, new_gint_par, new_gstring_par};
        use rspace_plus_plus::rspace::rspace_interface::ISpace;
        use std::collections::BTreeSet;

        for matched in [false, true] {
            for revoke_before_poll in [false, true] {
                let (runtime, token, _) =
                    crate::language_install::tests::installed_flt_adapter_fixture();
                let publication = InstalledSemanticPublication {
                    table: Arc::clone(runtime.service().table()),
                    handle: runtime
                        .resolve(&token, LanguageRight::Reduce)
                        .expect("handle"),
                    required: vec![LanguageRight::Reduce, LanguageRight::ReflectAst],
                    host_profile: None,
                };
                let space = crate::speculation::publication_tests::new_space().await;
                let channel = new_gstring_par("semantic-publication".into(), Vec::new(), false);
                let data = ListParWithRandom {
                    pars: vec![new_gint_par(42, Vec::new(), false)],
                    random_state: vec![7; 32],
                    ..ListParWithRandom::default()
                };
                if matched {
                    space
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
                        .expect("waiting receiver");
                }
                let pending =
                    space.produce_guarded(channel.clone(), data.clone(), false, &publication);
                if revoke_before_poll {
                    runtime
                        .revoke(&token)
                        .expect("revoke after future creation");
                }
                let result = pending.await;
                if revoke_before_poll {
                    assert_eq!(
                        result.expect_err("stale authority"),
                        RSpaceError::ProduceCommitDenied
                    );
                    assert!(space
                        .get_data(&channel)
                        .await
                        .expect("read data")
                        .is_empty());
                    assert_eq!(
                        space
                            .get_waiting_continuations(vec![channel.clone()])
                            .await
                            .expect("read waiting continuations")
                            .len(),
                        usize::from(matched),
                    );
                } else {
                    let result = result.expect("authorized actual publication");
                    assert_eq!(result.is_some(), matched);
                    if let Some((_, results, _)) = result {
                        assert_eq!(results.len(), 1);
                        assert_eq!(results[0].matched_datum, data);
                    } else {
                        let stored = space.get_data(&channel).await.expect("read data");
                        assert_eq!(stored.len(), 1);
                        assert_eq!(*stored[0].a, data);
                    }
                    runtime
                        .revoke(&token)
                        .expect("release before later revocation");
                }
                assert_eq!(
                    space
                        .produce_guarded(channel.clone(), data, false, &publication)
                        .await
                        .expect_err("revoked next reply"),
                    RSpaceError::ProduceCommitDenied,
                );
            }
        }
    }

    fn installed_transition_fixture() -> (Arc<InstalledLanguage>, SemanticTransition) {
        use mettail_grammar_core::RuntimeTemplatePiece;
        use std::collections::BTreeMap;
        let (runtime, token, installed) =
            crate::language_install::tests::installed_flt_adapter_fixture();
        let reflected = runtime
            .construct_template(
                &token,
                &[RuntimeTemplatePiece::Text("a+".into())],
                &[],
                Some("Pattern"),
                &BTreeMap::new(),
            )
            .expect("actual installed guest parser");
        let handle = runtime
            .resolve(&token, LanguageRight::Reduce)
            .expect("reduce authority");
        let mut work = 0;
        let mut cancel = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
        let bundle = InstalledSemanticBundle::prepare(
            runtime.service().table(),
            &handle,
            &[LanguageRight::Reduce],
            &mut budget,
        )
        .expect("same-owner bundle");
        let selected = select_semantic_operation(
            &installed,
            SemanticOperation::Reduce("expand-plus"),
            &mut budget,
        )
        .expect("exact action");
        let adapter =
            InstalledFltAdapter::new(&installed, &mut budget).expect("same-owner adapter");
        let category = adapter
            .input_category(selected.input_sort, &mut budget)
            .expect("input category");
        let input = adapter
            .to_kernel(
                &reflected,
                category,
                SemanticInputLimits {
                    work: 1_000_000,
                    nodes: 10_000,
                    bytes: 1_000_000,
                },
                &mut budget,
            )
            .expect("structural input");
        let (decision, _) = bundle
            .execute_accounted(
                selected.action.id,
                input,
                None,
                installed.language_core().theory.limits.into(),
                || false,
            )
            .expect("existing kernel");
        let SemanticTransitionDecision::Proven(proven) = decision else {
            panic!("fixture reduction")
        };
        let (_, mut transitions) = proven.into_parts();
        assert_eq!(transitions.len(), 1);
        (installed, transitions.pop().expect("one transition"))
    }

    #[test]
    fn cost_image_admission_uses_exact_custom_install_profile() {
        use crate::language_install::{LanguageInstallPolicy, LANGUAGE_CAPABILITY_ABI_CURRENT};
        use mettail_grammar_core::{LanguageRights, RuntimePolicy};

        let default_limits = TheoryImageAdmissionLimits::default();
        let mut custom_limits = default_limits;
        custom_limits.max_rules += 1;
        let policy = LanguageInstallPolicy::with_language_and_semantic_limits(
            LanguageRights::all(),
            RuntimePolicy::default(),
            custom_limits,
            1_024,
            LANGUAGE_CAPABILITY_ABI_CURRENT,
        )
        .with_host_profile_grants(LanguageRights::from_rights([
            LanguageRight::Bridge,
            LanguageRight::ReflectAst,
        ]));
        let (_, _, installed) =
            crate::language_install::tests::installed_flt_adapter_fixture_with_policy(policy);
        let mut commitment = installed.commitment().clone();
        assert_eq!(commitment.semantic_limits_fingerprint, Some(custom_limits.fingerprint()));

        assert_eq!(require_cost_image_admission_profile(&commitment, custom_limits), Ok(()));
        assert!(matches!(
            require_cost_image_admission_profile(&commitment, default_limits),
            Err(InstalledSemanticError::InvalidEvidence("cost image admission profile"))
        ));
        commitment.semantic_limits_fingerprint = None;
        assert!(require_cost_image_admission_profile(&commitment, custom_limits).is_err());
    }

    #[test]
    fn semantic_service_checks_every_fresh_receipt_envelope_coordinate() {
        let (installed, transition) = installed_transition_fixture();
        let action = &installed.semantic_image().expect("image").actions[0];
        let validate = |candidate: &SemanticTransition| {
            let mut work = 0;
            let mut cancel = || false;
            let mut budget =
                ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
            validate_fresh_receipt(
                &installed,
                action,
                &transition.receipt.input,
                transition.receipt.work,
                candidate,
                &mut budget,
            )
        };
        assert_eq!(validate(&transition), Ok(()));
        // Mutation is deliberately confined to this private check test. The
        // production helper accepts only its own immediate kernel result.
        let mutations: &[fn(&mut SemanticTransition)] = &[
            |t| t.receipt.language_fingerprint[0] ^= 1,
            |t| t.receipt.theory_fingerprint[0] ^= 1,
            |t| t.receipt.image_fingerprint[0] ^= 1,
            |t| t.receipt.action = TheoryActionId(u32::MAX),
            |t| t.receipt.work += 1,
            |t| t.output_sort = TheorySortId(u32::MAX),
            |t| t.receipt.effect = TheoryEffectId(u32::MAX),
            |t| t.receipt.effect_class = SemanticEffectClassV1::External,
            |t| t.receipt.input.push(0),
            |t| t.receipt.rule = TheoryRuleProgramId(u32::MAX),
            |t| {
                t.receipt.resource = SemanticResourceReceipt::Checked {
                    grade_sort: TheorySortId(0),
                    grade: vec![],
                    cost_image_fingerprint: [0; 32],
                }
            },
            |t| t.receipt.normalization_hops = transport_receipt().normalization_hops,
        ];
        for (index, mutate) in mutations.iter().enumerate() {
            let mut candidate = transition.clone();
            mutate(&mut candidate);
            assert!(
                matches!(validate(&candidate), Err(InstalledSemanticError::InvalidEvidence(_))),
                "mutation {index} must fail before export"
            );
        }
    }

    #[test]
    fn semantic_service_normalization_chain_starts_after_the_entry_rewrite() {
        let (installed, mut transition) = installed_transition_fixture();
        let mut action = installed.semantic_image().expect("image").actions[0].clone();
        action.execution = TheoryActionExecutionImageV1::Normalize {
            relation_sort: action.codomain,
            terminal_constructors: vec![],
            branching: mettail_grammar_core::SemanticNormalizationBranchingV1::FairAllNormalForms,
        };
        let validate = |candidate: &SemanticTransition| {
            let mut work = 0;
            let mut cancel = || false;
            let mut budget =
                ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut cancel);
            validate_fresh_receipt(
                &installed,
                &action,
                &candidate.receipt.input,
                candidate.receipt.work,
                candidate,
                &mut budget,
            )
        };
        assert_eq!(validate(&transition), Ok(()), "zero-hop terminal is permitted");
        let synthetic = transport_receipt();
        transition.receipt.output = synthetic.output;
        transition.receipt.normalization_hops = synthetic.normalization_hops;
        assert_ne!(transition.receipt.normalization_hops[0].before, transition.receipt.input);
        assert_eq!(validate(&transition), Ok(()), "chain check is not a second proof verifier");
        let mut broken = transition.clone();
        broken.receipt.normalization_hops[1].before.push(0);
        assert_eq!(
            validate(&broken),
            Err(InstalledSemanticError::InvalidEvidence("normalization chain"))
        );
        broken = transition;
        broken.receipt.output.push(0);
        assert_eq!(
            validate(&broken),
            Err(InstalledSemanticError::InvalidEvidence("normalization final output"))
        );
    }

    #[test]
    fn semantic_service_pairs_whole_receipts_and_never_returns_a_partial_prefix() {
        let (_, mut transition) = installed_transition_fixture();
        // Every nested field, repeated proof and intrinsic key is retained by
        // transport; this test does not assert semantic validity of synthesis.
        transition.receipt = transport_receipt();
        let mut distinct = transition.clone();
        distinct.receipt.rule = TheoryRuleProgramId(42);
        let transitions = vec![transition.clone(), distinct, transition];
        let terms = vec![
            Par::default(),
            models::rust::utils::new_gint_par(7, Vec::new(), false),
            Par::default(),
        ];
        for (limit, bytes, expected) in [
            (6, 48, None),
            (5, 48, Some(DynamicReflectionError::WorkLimit)),
            (6, 47, Some(DynamicReflectionError::PayloadByteLimit)),
        ] {
            let mut work = 0;
            let mut cancel = || false;
            let mut budget = ReflectedCodecBudget::new(&mut work, limit, bytes, &mut cancel);
            let paired = pair_semantic_results(terms.clone(), transitions.clone(), &mut budget);
            match expected {
                None => {
                    let paired = paired.expect("complete pairing");
                    assert_eq!(paired.len(), 3, "retain duplicates and distinct ordered entries");
                    for (index, result) in paired.iter().enumerate() {
                        assert_eq!(result.term, terms[index]);
                        assert_eq!(result.receipt, transitions[index].receipt);
                    }
                    assert_eq!(budget.work_used(), 6);
                    assert_eq!(budget.remaining_bytes(), 0);
                },
                Some(expected) => assert!(matches!(paired,
                    Err(InstalledSemanticError::Resource(actual)) if actual == expected)),
            }
        }
        for (term_count, receipt_count) in [(0, 1), (1, 0), (1, 2), (2, 1)] {
            let mut work = 0;
            let mut cancel = || panic!("mismatch must fail before pairing allocation");
            let mut budget = ReflectedCodecBudget::new(&mut work, 6, 48, &mut cancel);
            assert!(matches!(
                pair_semantic_results(
                    terms[..term_count].to_vec(),
                    transitions[..receipt_count].to_vec(),
                    &mut budget,
                ),
                Err(InstalledSemanticError::InvalidEvidence("result/receipt count mismatch"))
            ));
        }
        for stop in 1..=5 {
            let mut work = 0;
            let mut calls = 0;
            let mut cancel = || {
                calls += 1;
                calls == stop
            };
            let mut budget = ReflectedCodecBudget::new(&mut work, 6, 48, &mut cancel);
            assert!(matches!(
                pair_semantic_results(terms.clone(), transitions.clone(), &mut budget),
                Err(InstalledSemanticError::Resource(DynamicReflectionError::Cancelled))
            ));
        }
    }

    pub(crate) fn transport_receipt() -> SemanticTransitionReceipt {
        let rule = TheoryRuleProgramId(9); // nested premise, not the entry rule
        let premises = vec![
            SemanticPremiseReceipt::Freshness { rule, premise: 0 },
            SemanticPremiseReceipt::Transition {
                rule,
                premise: 1,
                child_rule: TheoryRuleProgramId(10),
            },
            SemanticPremiseReceipt::Judgment {
                rule,
                premise: 2,
                judgment: TheoryJudgmentId(3),
                proofs: 4,
                proof_steps: 5,
            },
            SemanticPremiseReceipt::ForAll { rule, premise: 3, elements: 6 },
            SemanticPremiseReceipt::Intrinsic {
                rule,
                premise: 4,
                receipt: SemanticIntrinsicReceiptV1 {
                    opcode: SemanticIntrinsicOpcodeV1::Utf8Slice,
                    inputs: vec![vec![1, 2], vec![]],
                    outputs: vec![vec![3]],
                    work: u64::MAX,
                },
            },
            SemanticPremiseReceipt::Guard {
                rule,
                premise: 5,
                guard_commitment: [6; 32],
                evidence_commitment: [7; 32],
            },
        ];
        let first = SemanticNormalizationStepReceiptV1 {
            rule: TheoryRuleProgramId(11),
            before: vec![1, 2, 3, 4],
            after: vec![2, 3, 4],
            premises: premises.clone(),
        };
        let second = SemanticNormalizationStepReceiptV1 {
            rule: TheoryRuleProgramId(12),
            before: vec![2, 3, 4],
            after: vec![3, 4, 5],
            premises: premises.clone(),
        };
        SemanticTransitionReceipt {
            language_fingerprint: [1; 32],
            theory_fingerprint: [2; 32],
            image_fingerprint: [3; 32],
            action: TheoryActionId(0),
            rule: TheoryRuleProgramId(1),
            input: vec![1, 2],
            output: vec![3, 4, 5],
            effect: TheoryEffectId(0),
            effect_class: SemanticEffectClassV1::Pure,
            resource: SemanticResourceReceipt::NoSemanticGrade,
            premises,
            normalization_hops: vec![
                SemanticNormalizationHopReceiptV1 {
                    before: first.before.clone(),
                    after: first.after.clone(),
                    exhaustive_proofs: vec![first.clone(), first],
                    charged_work: u64::MAX,
                },
                SemanticNormalizationHopReceiptV1 {
                    before: second.before.clone(),
                    after: second.after.clone(),
                    exhaustive_proofs: vec![second.clone(), second],
                    charged_work: u64::MAX,
                },
            ],
            work: u64::MAX,
        }
    }

    #[test]
    fn semantic_service_receipt_walk_covers_all_evidence_without_recharging_execution() {
        let mut receipt = transport_receipt();
        // Includes two hops, two proofs per hop, all six premise variants in
        // the top receipt AND each proof, empty and nonempty intrinsic keys.
        // The first hop deliberately starts after the entry rewrite.
        assert_ne!(receipt.normalization_hops[0].before, receipt.input);
        for (resource, expected_work, expected_bytes) in [
            (SemanticResourceReceipt::NoSemanticGrade, 169, 1320),
            (
                SemanticResourceReceipt::Checked {
                    grade_sort: TheorySortId(4),
                    grade: vec![5; 5],
                    cost_image_fingerprint: [6; 32],
                },
                175,
                1369,
            ),
        ] {
            receipt.resource = resource;
            let mut work = 7;
            let mut checkpoints = 0;
            let mut cancel = || {
                checkpoints += 1;
                false
            };
            let mut budget = ReflectedCodecBudget::new(
                &mut work,
                7 + expected_work,
                expected_bytes,
                &mut cancel,
            );
            charge_receipt_transport(&receipt, &mut budget).expect("complete receipt walk");
            assert_eq!(budget.work_used(), 7 + expected_work);
            assert_eq!(budget.remaining_bytes(), 0);
            budget.finish();
            for (limit, bytes, expected) in [
                (7 + expected_work - 1, expected_bytes, DynamicReflectionError::WorkLimit),
                (7 + expected_work, expected_bytes - 1, DynamicReflectionError::PayloadByteLimit),
            ] {
                let mut work = 7;
                let mut cancel = || false;
                let mut budget = ReflectedCodecBudget::new(&mut work, limit, bytes, &mut cancel);
                assert_eq!(charge_receipt_transport(&receipt, &mut budget), Err(expected));
            }
            for stop in 1..=checkpoints {
                let mut work = 7;
                let mut calls = 0;
                let mut cancel = || {
                    calls += 1;
                    calls == stop
                };
                let mut budget = ReflectedCodecBudget::new(
                    &mut work,
                    7 + expected_work,
                    expected_bytes,
                    &mut cancel,
                );
                assert_eq!(
                    charge_receipt_transport(&receipt, &mut budget),
                    Err(DynamicReflectionError::Cancelled)
                );
                assert!(budget.work_used() < 7 + expected_work);
                assert!(budget.remaining_bytes() > 0);
            }
            // Neither the aggregate nor the hop/intrinsic counters are added
            // again; only their fixed-width field reservation contributes.
            receipt.work = 1;
            for hop in &mut receipt.normalization_hops {
                hop.charged_work = 1;
            }
            let mut work = 7;
            let mut cancel = || false;
            let mut budget = ReflectedCodecBudget::new(
                &mut work,
                7 + expected_work,
                expected_bytes,
                &mut cancel,
            );
            charge_receipt_transport(&receipt, &mut budget)
                .expect("same field sizes regardless of recorded work");
            assert_eq!(budget.work_used(), 7 + expected_work);
            assert_eq!(budget.remaining_bytes(), 0);
        }
    }

    // This fixture tests the setup schedule, not semantic-image admission.
    // Both rosters deliberately have the same shape, with a three-byte literal.
    fn setup_image() -> TheorySemanticImageV1 {
        let states = vec![
            TheoryPatternStateV1 {
                id: TheoryPatternStateId(0),
                slot_count: 1,
                form: TheoryPatternStateFormV1::Bind,
            },
            TheoryPatternStateV1 {
                id: TheoryPatternStateId(1),
                slot_count: 1,
                form: TheoryPatternStateFormV1::Apply {
                    operator: TheoryImageOperatorV1::Literal {
                        sort: TheorySortId(0),
                        value: TheoryLiteralV1::String("λ\0".into()),
                    },
                    arguments: vec![TheoryPatternInvocationV1 {
                        state: TheoryPatternStateId(0),
                        parent_slots: vec![0],
                    }],
                },
            },
        ];
        TheorySemanticImageV1 {
            stored_layouts: Vec::new(),
            rewrite_registrations: Vec::new(),
            abi: 0,
            compiler_abi: 0,
            primitive_substrate_abi: 0,
            language_fingerprint: [0; 32],
            grammar_fingerprint: [0; 32],
            theory_fingerprint: [0; 32],
            resource_profile: TheoryResourceProfileV1::Uncosted,
            sorts: vec![],
            constructors: vec![],
            rules: vec![],
            judgments: vec![],
            judgment_rules: vec![],
            actions: vec![],
            patterns: TheoryPatternAutomatonV1 {
                states: states.clone(),
                entries: vec![TheoryPatternEntryV1 {
                    id: TheoryPatternEntryId(0),
                    rule: TheoryRuleProgramId(0),
                    root: TheoryPatternStateId(1),
                    slot_variables: vec![TheoryVariableId(u32::MAX)],
                }],
            },
            judgment_patterns: TheoryJudgmentPatternAutomatonV1 {
                states,
                entries: vec![TheoryJudgmentPatternEntryV1 {
                    id: TheoryPatternEntryId(0),
                    rule: TheoryJudgmentRuleProgramId(0),
                    root: TheoryPatternStateId(1),
                    slot_variables: vec![TheoryVariableId(0)],
                }],
            },
        }
    }

    #[test]
    fn semantic_service_setup_preserves_exact_prefix_and_charges_both_automata() {
        let image = setup_image();
        for (limit, bytes, expected) in [
            (51, 288, Ok(())),
            (50, 288, Err(DynamicReflectionError::WorkLimit)),
            (51, 287, Err(DynamicReflectionError::PayloadByteLimit)),
            (7, 288, Err(DynamicReflectionError::WorkLimit)),
        ] {
            let mut work = 7;
            let mut cancel = || false;
            let mut budget = ReflectedCodecBudget::new(&mut work, limit, bytes, &mut cancel);
            let result = charge_matcher_setup(&image, &mut budget);
            assert_eq!(result, expected);
            if result.is_ok() {
                assert_eq!(budget.work_used(), 51);
                assert_eq!(budget.remaining_bytes(), 0);
            }
        }
        // Every cancellation checkpoint preserves precisely the accepted prefix.
        let charges =
            [(1, 16), (1, 17), (1, 17), (1, 32), (3, 3), (1, 12), (1, 4), (1, 20), (12, 23)];
        let events: Vec<(u64, usize)> =
            charges.into_iter().chain(charges).chain([(0, 0)]).collect();
        for stop in 0..events.len() {
            let mut calls = 0;
            let mut cancel = || {
                let current = calls;
                calls += 1;
                current == stop
            };
            let mut work = 7;
            let mut budget = ReflectedCodecBudget::new(&mut work, 51, 288, &mut cancel);
            assert_eq!(
                charge_matcher_setup(&image, &mut budget),
                Err(DynamicReflectionError::Cancelled)
            );
            assert_eq!(budget.work_used(), 7 + events[..stop].iter().map(|c| c.0).sum::<u64>());
            assert_eq!(
                budget.remaining_bytes(),
                288 - events[..stop].iter().map(|c| c.1).sum::<usize>()
            );
        }
    }

    #[test]
    fn semantic_service_setup_accepts_all_operator_forms_without_an_encoding_fork() {
        let sort = TheorySortId(0);
        let operators = vec![
            TheoryImageOperatorV1::Constructor(TheoryConstructorId(0)),
            TheoryImageOperatorV1::Abstraction { sort },
            TheoryImageOperatorV1::Substitution { sort, function: sort },
            TheoryImageOperatorV1::Collection {
                sort,
                element: sort,
                kind: CollectionKind::Map,
            },
            TheoryImageOperatorV1::Product { sort },
            TheoryImageOperatorV1::Judgment { judgment: TheoryJudgmentId(0) },
            TheoryImageOperatorV1::PathMapMode { sort, mode: PathMapModeV1::Map },
        ];
        let literals = [
            TheoryLiteralV1::String("λ\0".into()),
            TheoryLiteralV1::Bytes(vec![0, 255, 1]),
            TheoryLiteralV1::Integer(i128::MIN),
            TheoryLiteralV1::FloatBits(u64::MAX),
            TheoryLiteralV1::Boolean(true),
            TheoryLiteralV1::Unit,
        ];
        for operator in operators.into_iter().chain(
            literals
                .into_iter()
                .map(|value| TheoryImageOperatorV1::Literal { sort, value }),
        ) {
            let payload = match &operator {
                TheoryImageOperatorV1::Literal {
                    value: TheoryLiteralV1::String(_) | TheoryLiteralV1::Bytes(_),
                    ..
                } => 3,
                _ => 0,
            };
            let states = [TheoryPatternStateV1 {
                id: TheoryPatternStateId(0),
                slot_count: 0,
                form: TheoryPatternStateFormV1::Apply { operator, arguments: vec![] },
            }];
            let mut work = 0;
            let mut cancel = || false;
            let mut budget = ReflectedCodecBudget::new(
                &mut work,
                3 + payload,
                65 + payload as usize,
                &mut cancel,
            );
            charge_pattern_states(&states, &mut budget)
                .expect("every existing operator has a setup schedule");
            assert_eq!(budget.work_used(), 3 + payload);
            assert_eq!(budget.remaining_bytes(), 0);
        }
    }

    fn uniform(value: usize, payload: usize) -> SemanticServiceLimits {
        SemanticServiceLimits {
            execution: SemanticTransitionLimits {
                work: value as u64,
                normalization_steps: value,
                outputs: value,
                frontier: value,
                proofs: value,
                proof_nodes: value,
                term_nodes: value,
                term_bytes: value,
                output_nodes: value,
                output_bytes: value,
            },
            boundary_payload_bytes: payload,
        }
    }

    #[test]
    fn semantic_service_limits_meet_each_coordinate_without_relabeling_payload() {
        let installed = TheoryLimitsV1 {
            max_steps: 31,
            max_frontier: 29,
            max_proof_nodes: 23,
            max_term_nodes: 19,
            max_output_nodes: 17,
            max_output_bytes: 13,
            ..TheoryLimitsV1::default()
        };
        let source = SemanticServiceLimits {
            execution: installed.into(),
            boundary_payload_bytes: usize::MAX,
        }
        .commitment_words();
        for host_bound in [0, 7, 21, 100] {
            for request_bound in [0, 11, 27, 100] {
                let host = uniform(host_bound, 101);
                let request = uniform(request_bound, 67);
                let actual = host.effective(installed, request).commitment_words();
                let h = host.commitment_words();
                let r = request.commitment_words();
                assert_eq!(actual[0], SEMANTIC_SETUP_SCHEDULE_V1);
                for index in 1..11 {
                    assert_eq!(actual[index], source[index].min(h[index]).min(r[index]));
                }
                assert_eq!(actual[11], 67, "not the installed thirteen-byte output ceiling");
                assert_eq!(actual[12], SEMANTIC_RECEIPT_SCHEDULE_V1);
            }
        }
    }

    #[test]
    fn semantic_service_commitment_words_preserve_order_and_full_width() {
        let limits = SemanticServiceLimits {
            execution: SemanticTransitionLimits {
                work: u64::MAX,
                normalization_steps: 2,
                outputs: 3,
                frontier: 4,
                proofs: 5,
                proof_nodes: 6,
                term_nodes: 7,
                term_bytes: 8,
                output_nodes: 9,
                output_bytes: 10,
            },
            boundary_payload_bytes: usize::MAX,
        };
        assert_eq!(
            limits.commitment_words(),
            [1, u128::from(u64::MAX), 2, 3, 4, 5, 6, 7, 8, 9, 10, usize::MAX as u128, 1]
        );
        for word in limits.commitment_words() {
            assert_eq!(u128::from_be_bytes(word.to_be_bytes()), word);
        }
    }
}
