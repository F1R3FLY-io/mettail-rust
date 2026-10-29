use super::*;
use crate::host_profile::RholangHostProfileProvider;
use crate::language_install::exact_expr;
use dovetail::egraph::{EGraph, EGraphConfig, ENode};
use mettail_dovetail_runtime::{
    ProvenSemanticProjections, SemanticProjectionValue, TheoryPositionalNativeEncoding,
};
use mettail_grammar_core::{
    CheckedScalarProjectionV1, InstalledHostProfileSnapshot, ProjectionRelationBodyImageV1,
    ProjectionRelationImageV1, ScalarProjectionSelectionError,
};
use models::rhoapi::expr::ExprInstance;

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProjectionResultPolicy {
    Relation,
    UniqueValue,
}

pub struct ProjectionServiceRequest<'a> {
    pub handle: &'a Par,
    pub projection: &'a str,
    pub direction: ProjectionDirectionV1,
    pub input: &'a Par,
    pub result_policy: ProjectionResultPolicy,
    pub limits: SemanticServiceLimits,
}

#[derive(Debug)]
pub struct ProjectionServiceResult {
    pub term: Par,
    pub receipt: SemanticProjectionReceipt,
}

#[derive(Debug)]
pub enum ProjectionServiceOutput {
    Unmapped,
    Ambiguous,
    Selected {
        results: Vec<ProjectionServiceResult>,
        selected_index: Option<usize>,
    },
}

#[derive(Debug)]
pub struct ProjectionServiceReport {
    pub outcome: Result<ProjectionServiceOutput, InstalledSemanticError>,
    pub work: u64,
    pub kernel_work: Option<u64>,
    pub effective_limits: Option<SemanticServiceLimits>,
    pub remaining_boundary_payload_bytes: usize,
}

pub(super) struct PreparedProjectionReport {
    pub(super) outcome: Result<ProjectionServiceOutput, InstalledSemanticError>,
    pub(super) publication: Option<InstalledSemanticPublication>,
    pub(super) usage: SemanticServiceUsage,
}

impl PreparedProjectionReport {
    fn commit(self) -> ProjectionServiceReport {
        let outcome = self.outcome.and_then(|output| {
            let publication = self
                .publication
                .ok_or(InstalledSemanticError::InvalidEvidence(
                    "prepared projection has no publication context",
                ))?;
            publication
                .authorize(|| output)
                .map_err(InstalledSemanticError::Access)
        });
        ProjectionServiceReport {
            outcome,
            work: self.usage.work,
            kernel_work: self.usage.kernel_work,
            effective_limits: self.usage.effective_limits,
            remaining_boundary_payload_bytes: self.usage.remaining_boundary_payload_bytes,
        }
    }
}

#[derive(Clone, Copy)]
enum ScalarCodec {
    Boolean,
    String,
}

struct SelectedProjection<'a> {
    binding: CheckedScalarProjectionV1,
    relation: &'a ProjectionRelationImageV1,
    scalar: ScalarCodec,
    required: Vec<LanguageRight>,
}

pub(super) fn checked_scalar_binding<C: FnMut() -> bool>(
    installed: &InstalledLanguage,
    host: &InstalledHostProfileSnapshot,
    compiled: &InstalledHostProfileSnapshot,
    comparison_work: usize,
    name: &str,
    direction: ProjectionDirectionV1,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(CheckedScalarProjectionV1, Vec<LanguageRight>), InstalledSemanticError> {
    CheckedScalarProjectionV1::select(
        installed,
        host,
        compiled,
        comparison_work,
        name,
        direction,
        |work, bytes| budget.charge(work, bytes),
    )
    .map_err(|error| match error {
        ScalarProjectionSelectionError::InvalidSelection(reason) => {
            InstalledSemanticError::InvalidSelection(reason)
        },
        ScalarProjectionSelectionError::InvalidEvidence(reason) => {
            InstalledSemanticError::InvalidEvidence(reason)
        },
        ScalarProjectionSelectionError::MissingSemanticImage => {
            InstalledSemanticError::MissingSemanticImage
        },
        ScalarProjectionSelectionError::AllocationFailed => {
            DynamicReflectionError::AllocationFailed.into()
        },
        ScalarProjectionSelectionError::Resource(error) => error.into(),
    })
}

fn select_projection<'a, C: FnMut() -> bool>(
    installed: &'a InstalledLanguage,
    host: &InstalledHostProfileSnapshot,
    compiled: &InstalledHostProfileSnapshot,
    comparison_work: usize,
    name: &str,
    direction: ProjectionDirectionV1,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<SelectedProjection<'a>, InstalledSemanticError> {
    let (binding, required) = checked_scalar_binding(
        installed,
        host,
        compiled,
        comparison_work,
        name,
        direction,
        budget,
    )?;
    let scalar = match binding.scalar_entry().carrier {
        TheoryLiteralCarrierV1::Boolean => ScalarCodec::Boolean,
        TheoryLiteralCarrierV1::String => ScalarCodec::String,
        _ => {
            return Err(InstalledSemanticError::InvalidEvidence("unsupported checked scalar codec"))
        },
    };
    let relation = installed
        .projected_image()
        .filter(|image| binding.same_image(image))
        .and_then(|image| image.relations.get(binding.relation_index()))
        .ok_or(InstalledSemanticError::InvalidEvidence("checked projection owner changed"))?;
    Ok(SelectedProjection { binding, relation, scalar, required })
}

impl RholangLanguageRuntime {
    pub fn execute_projection<C: FnMut() -> bool>(
        &self,
        request: ProjectionServiceRequest<'_>,
        is_cancelled: C,
    ) -> ProjectionServiceReport {
        self.prepare_projection(request, SemanticServicePrefix::default(), is_cancelled)
            .commit()
    }

    pub(super) fn prepare_projection<C: FnMut() -> bool>(
        &self,
        request: ProjectionServiceRequest<'_>,
        prefix: SemanticServicePrefix,
        mut is_cancelled: C,
    ) -> PreparedProjectionReport {
        let mut work = prefix.work;
        let mut kernel_work = None;
        let mut effective_limits = None;
        let mut publication = None;
        let mut remaining = 0;
        let policy = self.service().policy().semantic_service;
        let outcome = (|| {
            remaining = policy
                .boundary_payload_bytes
                .min(request.limits.boundary_payload_bytes)
                .checked_sub(prefix.payload_bytes)
                .ok_or(DynamicReflectionError::PayloadByteLimit)?;
            let handle = self
                .resolve(request.handle, LanguageRight::Match)
                .map_err(|error| match error {
                    LanguageRuntimeError::InvalidHandleShape => {
                        InstalledSemanticError::InvalidHandleShape
                    },
                    LanguageRuntimeError::UnknownHandle => InstalledSemanticError::UnknownHandle,
                    LanguageRuntimeError::Access(error) => InstalledSemanticError::Access(error),
                    LanguageRuntimeError::Poisoned => {
                        InstalledSemanticError::Access(LanguageAccessError::Poisoned)
                    },
                    _ => {
                        InstalledSemanticError::InvalidEvidence("projection capability resolution")
                    },
                })?;
            let table = self.service().table();
            let installed = table
                .authorize_all(&handle, &[LanguageRight::Match])
                .map_err(InstalledSemanticError::Access)?;
            let limits = policy.effective(installed.language_core().theory.limits, request.limits);
            effective_limits = Some(limits);
            let mut budget = ReflectedCodecBudget::new(
                &mut work,
                limits.execution.work,
                remaining,
                &mut is_cancelled,
            );
            let prepared = (|| {
                let host_handle = installed.projected_host_profile().ok_or(
                    InstalledSemanticError::InvalidSelection("projection host profile is absent"),
                )?;
                let host = table
                    .authorize_host_profile(host_handle, &[LanguageRight::Bridge])
                    .map_err(|_| {
                        InstalledSemanticError::Access(LanguageAccessError::HostProfileUnavailable)
                    })?;
                let (compiled, comparison_work) = self
                    .service()
                    .compiled_scalar_host_profile()
                    .ok_or(InstalledSemanticError::InvalidSelection(
                        "compiled host codec is unavailable",
                    ))?;
                let mut selected = select_projection(
                    &installed,
                    &host,
                    compiled,
                    comparison_work,
                    request.projection,
                    request.direction,
                    &mut budget,
                )?;
                let required = std::mem::take(&mut selected.required);
                let authorized = table
                    .authorize_all(&handle, &required)
                    .map_err(InstalledSemanticError::Access)?;
                if !Arc::ptr_eq(&authorized, &installed) {
                    return Err(InstalledSemanticError::InvalidEvidence(
                        "installed projection owner changed",
                    ));
                }
                let retained = publication.insert(InstalledSemanticPublication {
                    table: Arc::clone(table),
                    handle,
                    required,
                    host_profile: Some(host_handle.clone()),
                });
                let bundle = InstalledSemanticBundle::prepare_authorized(
                    authorized,
                    &retained.handle,
                    &mut budget,
                )?;
                run_projection(
                    &bundle,
                    &selected,
                    request.input,
                    request.result_policy,
                    limits,
                    &mut budget,
                    &mut kernel_work,
                )
            })();
            remaining = budget.finish();
            prepared
        })();
        PreparedProjectionReport {
            outcome,
            publication,
            usage: SemanticServiceUsage {
                work,
                kernel_work,
                effective_limits,
                remaining_boundary_payload_bytes: remaining,
            },
        }
    }
}

fn admitted<C: FnMut() -> bool>(
    decision: SemanticInputDecision,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<SemanticTransitionInput, InstalledSemanticError> {
    budget.charge(0, 0)?;
    match decision {
        SemanticInputDecision::Proven(input) => Ok(input),
        SemanticInputDecision::Refuted(reason) => Err(InstalledSemanticError::Refuted(reason)),
        SemanticInputDecision::Undetermined { reason, .. } => {
            Err(InstalledSemanticError::Undetermined(reason))
        },
    }
}

fn admit_host_input<C: FnMut() -> bool>(
    scalar: ScalarCodec,
    sort: TheorySortId,
    input: &Par,
    limits: SemanticInputLimits,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<SemanticTransitionInput, InstalledSemanticError> {
    budget.charge(1, 0)?;
    if !input.locally_free.is_empty() || input.connective_used {
        return Err(InstalledSemanticError::InvalidSelection("host scalar input is not ground"));
    }
    let value =
        match (scalar, exact_expr(input)) {
            (ScalarCodec::Boolean, Some(ExprInstance::GBool(_))) => {
                budget.charge(1, 1)?;
                TheoryLiteralV1::Boolean(RholangHostProfileProvider::bool_from_host(input).ok_or(
                    InstalledSemanticError::InvalidSelection("host Boolean decoder refused"),
                )?)
            },
            (ScalarCodec::String, Some(ExprInstance::GString(text))) => {
                let bytes = text
                    .len()
                    .checked_mul(2)
                    .ok_or(DynamicReflectionError::PayloadByteLimit)?;
                budget.charge(bytes, bytes)?;
                TheoryLiteralV1::String(RholangHostProfileProvider::string_from_host(input).ok_or(
                    InstalledSemanticError::InvalidSelection("host String decoder refused"),
                )?)
            },
            _ => {
                return Err(InstalledSemanticError::InvalidSelection(
                    "host input does not inhabit the selected endpoint",
                ))
            },
        };
    let operator = TheoryImageOperatorV1::Literal { sort, value };
    let encoding = TheoryPositionalNativeEncoding::new(&operator)
        .map_err(InstalledSemanticError::Undetermined)?
        .ok_or(InstalledSemanticError::InvalidEvidence("host scalar encoding is unavailable"))?;
    let bytes = encoding
        .fresh_node_payload_bytes(0)
        .map_err(InstalledSemanticError::Undetermined)?;
    budget.charge(bytes, bytes)?;
    let mut graph = EGraph::with_config(EGraphConfig { max_nodes: limits.nodes });
    let root = graph
        .try_add_with_budget(ENode::leaf(
            encoding
                .encode()
                .map_err(InstalledSemanticError::Undetermined)?,
        ))
        .ok_or(InstalledSemanticError::Undetermined(
            SemanticMatchUndetermined::InputLimitExceeded,
        ))?;
    let decision = budget.run_accounted_stage(|remaining, cancel| {
        SemanticTransitionInput::admit_accounted(
            graph,
            root,
            SemanticInputLimits {
                work: limits.work.min(remaining),
                ..limits
            },
            cancel,
        )
    })?;
    admitted(decision, budget)
}

fn reflect_host_output<C: FnMut() -> bool>(
    selected: &SelectedProjection<'_>,
    image: &mettail_grammar_core::ProjectedTheorySemanticImageV1,
    proven: &ProvenSemanticProjections,
    value: &SemanticProjectionValue,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Par, InstalledSemanticError> {
    let viewed = budget
        .run_accounted_stage(|limit, cancel| {
            let mut used = 0;
            let result = theory_positional_native_view(
                &image.execution,
                proven.egraph(),
                value.output,
                selected.relation.output_sort,
                &mut used,
                limit,
                cancel,
            );
            (result, used)
        })?
        .map_err(InstalledSemanticError::Undetermined)?;
    let host = match (selected.scalar, viewed) {
        (
            ScalarCodec::Boolean,
            Some(TheoryPositionalNativeView::Literal {
                sort,
                value: RuntimeLiteralRef::Boolean(value),
            }),
        ) if sort == selected.relation.output_sort => {
            budget.charge(1, 1)?;
            RholangHostProfileProvider::bool_to_host(value)
        },
        (
            ScalarCodec::String,
            Some(TheoryPositionalNativeView::Literal {
                sort,
                value: RuntimeLiteralRef::String(value),
            }),
        ) if sort == selected.relation.output_sort => {
            let bytes = value
                .len()
                .checked_mul(2)
                .ok_or(DynamicReflectionError::PayloadByteLimit)?;
            budget.charge(bytes, bytes)?;
            RholangHostProfileProvider::string_to_host(value)
        },
        _ => {
            return Err(InstalledSemanticError::InvalidEvidence(
                "projection output is outside the host codec domain",
            ))
        },
    };
    host.map_err(|_| {
        InstalledSemanticError::InvalidEvidence("compiled host scalar reconstruction refused")
    })
}

pub(super) fn check_candidate<C: FnMut() -> bool>(
    installed: &InstalledLanguage,
    relation_index: usize,
    binding: Option<&CheckedScalarProjectionV1>,
    proven: &ProvenSemanticProjections,
    index: usize,
    expected_input: &[u8],
    limits: SemanticInputLimits,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), InstalledSemanticError> {
    let image = installed
        .projected_image()
        .ok_or(InstalledSemanticError::MissingSemanticImage)?;
    let value = proven
        .values
        .get(index)
        .ok_or(InstalledSemanticError::InvalidEvidence("projection output index is absent"))?;
    let receipt = &value.receipt;
    let relation = image
        .relations
        .get(relation_index)
        .ok_or(InstalledSemanticError::InvalidEvidence("projection relation index is absent"))?;
    let bytes = receipt
        .input
        .len()
        .checked_add(receipt.output.len())
        .ok_or(DynamicReflectionError::WorkLimit)?;
    budget.charge(bytes, 0)?;
    if receipt.projected_language_fingerprint != image.projected_language_fingerprint
        || receipt.base_image_fingerprint != image.base_image_fingerprint
        || Some(receipt.image_fingerprint) != installed.commitment().semantic_image_fingerprint
        || receipt.host_signature_fingerprint != image.host_signature_fingerprint
        || receipt.host_codec_profile_fingerprint != image.host_codec_profile_fingerprint
        || receipt.projection != relation.projection
        || receipt.direction != relation.direction
        || receipt.input_sort != relation.input_sort
        || receipt.output_sort != relation.output_sort
        || value.output_sort != relation.output_sort
        || receipt.input != expected_input
        || receipt.work != proven.work
    {
        return Err(InstalledSemanticError::InvalidEvidence("projection receipt envelope"));
    }
    match (&relation.body, &receipt.evidence) {
        (
            ProjectionRelationBodyImageV1::Rules(rows),
            SemanticProjectionEvidence::Rule { source_occurrence, rule, .. },
        ) => {
            budget.charge(rows.len(), 0)?;
            if !rows
                .iter()
                .any(|row| row.program == *rule && row.source_occurrence == *source_occurrence)
            {
                return Err(InstalledSemanticError::InvalidEvidence(
                    "projection receipt source occurrence",
                ));
            }
        },
        (
            ProjectionRelationBodyImageV1::Carrier,
            SemanticProjectionEvidence::Carrier { carrier },
        ) => {
            budget.charge(1, 0)?;
            let binding = binding.ok_or(InstalledSemanticError::InvalidEvidence(
                "projection carrier binding is absent",
            ))?;
            if relation.dispatch_action.is_some()
                || *carrier != binding.scalar_entry().carrier
                || binding.relation_index() != relation_index
                || !binding.same_image(image)
            {
                return Err(InstalledSemanticError::InvalidEvidence("projection carrier evidence"));
            }
        },
        _ => return Err(InstalledSemanticError::InvalidEvidence("projection evidence kind")),
    }
    let decision = budget.run_accounted_stage(|remaining, cancel| {
        proven.admit_output_at(
            index,
            SemanticInputLimits {
                work: limits.work.min(remaining),
                ..limits
            },
            cancel,
        )
    })?;
    admitted(decision, budget)?;
    charge_projection_receipt_transport(receipt, budget)?;
    Ok(())
}

fn run_projection<C: FnMut() -> bool>(
    bundle: &InstalledSemanticBundle<'_>,
    selected: &SelectedProjection<'_>,
    source: &Par,
    policy: ProjectionResultPolicy,
    limits: SemanticServiceLimits,
    budget: &mut ReflectedCodecBudget<'_, C>,
    kernel_work: &mut Option<u64>,
) -> Result<ProjectionServiceOutput, InstalledSemanticError> {
    let installed = bundle.installed();
    let image = installed
        .projected_image()
        .ok_or(InstalledSemanticError::MissingSemanticImage)?;
    let relation = selected.relation;
    let adapter = InstalledFltAdapter::new(installed, budget)?;
    let input_limits = SemanticInputLimits {
        work: limits.execution.work,
        nodes: limits.execution.term_nodes,
        bytes: limits.execution.term_bytes,
    };
    let input = match relation.direction {
        ProjectionDirectionV1::GuestToHost => {
            let category = adapter.input_category(relation.input_sort, budget)?;
            adapter.to_kernel(source, category, input_limits, budget)?
        },
        ProjectionDirectionV1::HostToGuest => {
            admit_host_input(selected.scalar, relation.input_sort, source, input_limits, budget)?
        },
    };
    let admission = input.admission_work();
    budget.charge(1, 8)?;
    let expected_input = input.exact_key().clone();
    let (decision, aggregate) = budget.run_accounted_stage(|remaining, cancel| {
        let Some(ceiling) = admission.checked_add(remaining) else {
            return (
                Err(InstalledSemanticError::InvalidEvidence("projection work ceiling overflow")),
                0,
            );
        };
        let (decision, aggregate) = bundle.matcher.execute_rule_projection_accounted(
            SemanticProjectionExecutionRequest {
                scalar_binding: selected.binding.is_carrier().then_some(&selected.binding),
                image,
                projection: relation.projection,
                direction: relation.direction,
                granted_rights: bundle.handle.rights(),
                input,
                limits: SemanticTransitionLimits { work: ceiling, ..limits.execution },
            },
            cancel,
        );
        match aggregate.checked_sub(admission) {
            Some(increment) => (Ok((decision, aggregate)), increment),
            None => (
                Err(InstalledSemanticError::InvalidEvidence(
                    "projection underreported input admission",
                )),
                0,
            ),
        }
    })??;
    *kernel_work = Some(aggregate);
    budget.charge(0, 0)?;
    let proven = match decision {
        SemanticProjectionDecision::Proven(proven) => proven,
        SemanticProjectionDecision::Refuted(SemanticMatchRefutation::NoTransition) => {
            return Ok(ProjectionServiceOutput::Unmapped);
        },
        SemanticProjectionDecision::Refuted(reason) => {
            return Err(InstalledSemanticError::Refuted(reason))
        },
        SemanticProjectionDecision::Undetermined { reason, .. } => {
            return Err(InstalledSemanticError::Undetermined(reason))
        },
    };
    if proven.work != aggregate {
        return Err(InstalledSemanticError::InvalidEvidence("projection aggregate work mismatch"));
    }
    let output_limits = SemanticInputLimits {
        work: limits.execution.work,
        nodes: limits.execution.output_nodes,
        bytes: limits.execution.output_bytes,
    };
    for index in 0..proven.values.len() {
        check_candidate(
            installed,
            selected.binding.relation_index(),
            Some(&selected.binding),
            &proven,
            index,
            expected_input.as_bytes(),
            output_limits,
            budget,
        )?;
    }
    let terms = match relation.direction {
        ProjectionDirectionV1::HostToGuest => {
            adapter.reflect_projections(&proven, relation.output_sort, budget)?
        },
        ProjectionDirectionV1::GuestToHost => {
            let bytes = proven
                .values
                .len()
                .checked_mul(8)
                .ok_or(DynamicReflectionError::PayloadByteLimit)?;
            budget.charge(proven.values.len(), bytes)?;
            let mut terms = Vec::new();
            terms
                .try_reserve_exact(proven.values.len())
                .map_err(|_| DynamicReflectionError::AllocationFailed)?;
            for value in &proven.values {
                terms.push(reflect_host_output(selected, image, &proven, value, budget)?);
            }
            terms
        },
    };
    if terms.len() != proven.values.len() {
        return Err(InstalledSemanticError::InvalidEvidence("projection reconstruction arity"));
    }
    if proven.values.is_empty() {
        budget.charge(0, 0)?;
        return Ok(ProjectionServiceOutput::Unmapped);
    }
    let mut uniform = true;
    if policy == ProjectionResultPolicy::UniqueValue {
        let first = &proven.values[0].receipt.output;
        for value in &proven.values {
            let bytes = first
                .len()
                .checked_add(value.receipt.output.len())
                .ok_or(DynamicReflectionError::WorkLimit)?;
            budget.charge(bytes, 0)?;
            uniform &= first == &value.receipt.output;
        }
    }
    budget.charge(0, 0)?;
    if !uniform {
        return Ok(ProjectionServiceOutput::Ambiguous);
    }
    let bytes = proven
        .values
        .len()
        .checked_mul(16)
        .ok_or(DynamicReflectionError::PayloadByteLimit)?;
    budget.charge(proven.values.len(), bytes)?;
    let mut results = Vec::new();
    results
        .try_reserve_exact(proven.values.len())
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    let (_, values) = proven.into_parts();
    for (term, value) in terms.into_iter().zip(values) {
        results.push(ProjectionServiceResult { term, receipt: value.receipt });
    }
    Ok(ProjectionServiceOutput::Selected {
        results,
        selected_index: (policy == ProjectionResultPolicy::UniqueValue).then_some(0),
    })
}
