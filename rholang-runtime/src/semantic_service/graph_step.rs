//! One step of one named rewrite graph (F1R3Lang M1, rewrite syntax design, batch 2d).
//!
//! A step request names a rewrite graph of the installed theory, for example `R` of
//! `Rewrites R(Proc) { .. }`. The service converts the input at the graph's endpoint sort and
//! asks the shared kernel matcher for the complete roster of one-step rewrites whose rule is a
//! member of that graph. The graph sort identifies the graph, never the endpoint sort: two graphs
//! over one endpoint have disjoint rosters, and the unnamed rewrite relation contributes nothing.
//! Each occurrence keeps its complete kernel step receipt; equal successors with distinct rules or
//! premises stay distinct. An empty roster is checked evidence that the input has no successor in
//! the graph. This service adds no composition law for derivations.

use super::*;
use mettail_dovetail_runtime::SemanticNormalizationStepReceiptV1;
use mettail_grammar_core::TheoryRuleOriginV1;

/// A graph step needs the same right as a named rewrite action.
const STEP_RIGHTS: [LanguageRight; 1] = [LanguageRight::Reduce];

/// A structural invocation of one named rewrite graph, never guest source text.
pub struct SemanticStepRequest<'a> {
    pub handle: &'a Par,
    /// The declared name of a rewrite graph of the installed theory.
    pub graph: &'a str,
    /// A closed term of the graph's endpoint sort.
    pub input: &'a Par,
    pub limits: SemanticServiceLimits,
}

/// One reflected successor and its original, unmodified kernel step receipt.
#[derive(Debug)]
pub struct SemanticStepResult {
    pub term: Par,
    pub receipt: SemanticNormalizationStepReceiptV1,
}

/// The complete one-step roster in kernel ordinal order. All outcomes retain their consumed
/// logical work. A negative outcome contains no successful prefix.
#[derive(Debug)]
pub struct SemanticStepReport {
    pub outcome: Result<Vec<SemanticStepResult>, InstalledSemanticError>,
    pub work: u64,
    pub kernel_work: Option<u64>,
    pub effective_limits: Option<SemanticServiceLimits>,
    pub remaining_boundary_payload_bytes: usize,
}

pub(super) struct PreparedSemanticStepReport {
    pub(super) outcome: Result<Vec<SemanticStepResult>, InstalledSemanticError>,
    pub(super) publication: Option<InstalledSemanticPublication>,
    pub(super) usage: SemanticServiceUsage,
}

impl PreparedSemanticStepReport {
    fn commit(self) -> SemanticStepReport {
        let outcome = self.outcome.and_then(|results| {
            let publication = self
                .publication
                .ok_or(InstalledSemanticError::InvalidEvidence(
                    "prepared graph step has no publication context",
                ))?;
            // Move already prepared results only; no user callback, directory access, encoding
            // or receiver dispatch runs under this table lock.
            publication
                .authorize(|| results)
                .map_err(InstalledSemanticError::Access)
        });
        SemanticStepReport {
            outcome,
            work: self.usage.work,
            kernel_work: self.usage.kernel_work,
            effective_limits: self.usage.effective_limits,
            remaining_boundary_payload_bytes: self.usage.remaining_boundary_payload_bytes,
        }
    }
}

impl RholangLanguageRuntime {
    /// Execute one step of one named rewrite graph with the shared kernel matcher. Input is an
    /// already constructed structural FLT of the graph's endpoint sort. This standalone entry
    /// performs the same final capability recheck as the guarded wire endpoint, but does not
    /// commit node effects.
    pub fn execute_semantic_step<C: FnMut() -> bool>(
        &self,
        request: SemanticStepRequest<'_>,
        is_cancelled: C,
    ) -> SemanticStepReport {
        self.prepare_semantic_step(request, SemanticServicePrefix::default(), is_cancelled)
            .commit()
    }

    pub(super) fn prepare_semantic_step<C: FnMut() -> bool>(
        &self,
        request: SemanticStepRequest<'_>,
        prefix: SemanticServicePrefix,
        mut is_cancelled: C,
    ) -> PreparedSemanticStepReport {
        let mut work = prefix.work;
        let mut kernel_work = None;
        let mut effective_limits = None;
        let mut publication = None;
        let host = self.service().policy().semantic_service;
        let mut remaining = 0;
        let outcome = (|| {
            remaining = host
                .boundary_payload_bytes
                .min(request.limits.boundary_payload_bytes)
                .checked_sub(prefix.payload_bytes)
                .ok_or(DynamicReflectionError::PayloadByteLimit)?;
            let handle = self
                .resolve(request.handle, LanguageRight::Reduce)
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
                        "unexpected graph step capability resolution failure",
                    ),
                })?;
            let table = self.service().table();
            let installed = table
                .authorize_all(&handle, &STEP_RIGHTS)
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
                // One logical slot per retained right, as for the action roster.
                budget.charge(STEP_RIGHTS.len(), STEP_RIGHTS.len())?;
                let retained = publication.insert(InstalledSemanticPublication {
                    table: Arc::clone(table),
                    handle,
                    required: STEP_RIGHTS.to_vec(),
                    host_profile: None,
                });
                let bundle = InstalledSemanticBundle::prepare_rewrite_roster(
                    table,
                    &retained.handle,
                    &STEP_RIGHTS,
                    &mut budget,
                )?;
                if !Arc::ptr_eq(bundle.installed(), &installed) {
                    return Err(InstalledSemanticError::InvalidEvidence("installed owner changed"));
                }
                prepare_step_results(
                    &bundle,
                    request.graph,
                    request.input,
                    limits,
                    self.service().policy().semantic_image,
                    &mut budget,
                    &mut kernel_work,
                )
            })();
            remaining = budget.finish();
            prepared
        })();
        PreparedSemanticStepReport {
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

/// The selected graph: its sort, its endpoint sort and its sorted member roster. A member is
/// the source index of a rewrite (`TheoryRuleOriginV1::Rewrite { source }`).
struct SelectedRewriteGraph<'b> {
    graph: TheorySortId,
    endpoint: TheorySortId,
    members: &'b [u32],
}

impl InstalledSemanticBundle<'_> {
    /// The image whose rule roster the rewrite step matcher uses. This is the same choice as in
    /// `execute_step_roster_accounted`.
    fn rewrite_roster_image(&self) -> Result<&TheorySemanticImageV1, InstalledSemanticError> {
        if self.base_rewrite_roster {
            self.installed.base_semantic_image()
        } else {
            self.installed.semantic_image()
        }
        .ok_or(InstalledSemanticError::MissingSemanticImage)
    }

    /// Resolve a declared sort name to a rewrite graph of the roster image. Theory sorts and
    /// image sorts share coordinates. An unknown name and a sort that is not a rewrite graph
    /// are refused selections.
    fn select_rewrite_graph<C: FnMut() -> bool>(
        &self,
        name: &str,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<SelectedRewriteGraph<'_>, InstalledSemanticError> {
        let image = self.rewrite_roster_image()?;
        let sorts = &self.installed.language_core().theory.sorts;
        budget.charge(sorts.len(), 0)?;
        budget.charge(name.len(), 0)?;
        let index = sorts
            .iter()
            .position(|sort| sort.name == name)
            .ok_or(InstalledSemanticError::InvalidSelection("unknown rewrite graph"))?;
        let sort = image
            .sorts
            .get(index)
            .ok_or(InstalledSemanticError::InvalidEvidence("rewrite graph sort coordinate"))?;
        match &sort.kind {
            TheorySortKindImageV1::RewriteGraph { endpoint, rewrites } => {
                Ok(SelectedRewriteGraph {
                    graph: sort.id,
                    endpoint: *endpoint,
                    members: rewrites,
                })
            },
            _ => Err(InstalledSemanticError::InvalidSelection(
                "the named sort is not a rewrite graph",
            )),
        }
    }

    /// Enumerate the complete, ungrouped one-step rewrite roster of one named graph. The matcher
    /// is the restored image of `execute_step_roster_accounted`; the kernel checks that the
    /// graph's endpoint is the relation sort and keeps only the graph's member rules.
    pub(crate) fn execute_graph_step_roster_accounted<C: FnMut() -> bool>(
        &self,
        graph: TheorySortId,
        sort: TheorySortId,
        input: SemanticTransitionInput,
        cost_image: Option<VerifiedCostImageV1<'_>>,
        limits: SemanticTransitionLimits,
        is_cancelled: C,
    ) -> Result<(SemanticTransitionDecision, u64), InstalledSemanticError> {
        let image = self.rewrite_roster_image()?;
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
                .execute_graph_step_roster_accounted(request, graph, is_cancelled)),
            (TheoryResourceProfileV1::Costed { .. }, Some(cost))
                if std::ptr::eq(cost.language(), self.installed.language_core())
                    && std::ptr::eq(cost.semantic_image(), image) =>
            {
                Ok(self.matcher.execute_costed_graph_step_roster_accounted(
                    request,
                    graph,
                    cost,
                    is_cancelled,
                ))
            },
            _ => Err(InstalledSemanticError::InvalidEvidence("cost roster image owner")),
        }
    }
}

fn prepare_step_results<C: FnMut() -> bool>(
    bundle: &InstalledSemanticBundle<'_>,
    graph_name: &str,
    input: &Par,
    limits: SemanticServiceLimits,
    image_limits: TheoryImageAdmissionLimits,
    budget: &mut ReflectedCodecBudget<'_, C>,
    kernel_work: &mut Option<u64>,
) -> Result<Vec<SemanticStepResult>, InstalledSemanticError> {
    let selected = bundle.select_rewrite_graph(graph_name, budget)?;
    let installed = bundle.installed();
    let adapter = InstalledFltAdapter::new(installed, budget)?;
    let input = adapter.to_kernel_at_sort(
        input,
        selected.endpoint,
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
    let cost_image = bundle.prepare_costed_roster_image(image_limits, budget)?;
    let decision = budget.run_accounted_stage(|remaining, cancel| {
        let Some(ceiling) = admission.checked_add(remaining) else {
            return (Err(InstalledSemanticError::InvalidEvidence("admission ceiling overflow")), 0);
        };
        let execution = bundle.execute_graph_step_roster_accounted(
            selected.graph,
            selected.endpoint,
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
        SemanticTransitionDecision::ProvenSteps(proven) => proven,
        SemanticTransitionDecision::Proven(_) | SemanticTransitionDecision::ProvenRelation(_) => {
            return Err(InstalledSemanticError::InvalidEvidence(
                "graph step returned a different execution result",
            ));
        },
        SemanticTransitionDecision::Refuted { reason, .. } => {
            return Err(InstalledSemanticError::Refuted(reason));
        },
        SemanticTransitionDecision::Undetermined { reason, .. } => {
            return Err(InstalledSemanticError::Undetermined(reason));
        },
    };
    // The owner and input checks of the installed lookahead roster
    // (`speculation/installed_provider.rs`), with the endpoint as the relation sort.
    let commitment = installed.commitment();
    let roster_image = if cost_image.is_some() && installed.projected_image().is_some() {
        installed.base_semantic_image()
    } else {
        installed.semantic_image()
    }
    .ok_or(InstalledSemanticError::MissingSemanticImage)?;
    let roster_fingerprint = if cost_image.is_some() {
        installed
            .projected_image()
            .map(|projected| projected.base_image_fingerprint)
            .or(commitment.semantic_image_fingerprint)
    } else {
        commitment.semantic_image_fingerprint
    };
    let expected_input = expected_input.as_bytes();
    if Some(proven.work) != *kernel_work
        || proven.language_fingerprint != roster_image.language_fingerprint
        || proven.theory_fingerprint != commitment.theory_fingerprint
        || Some(proven.image_fingerprint) != roster_fingerprint
        || proven.relation_sort != selected.endpoint
        || proven.input.as_slice() != expected_input
    {
        return Err(InstalledSemanticError::InvalidEvidence("graph step roster owner or input"));
    }
    for (position, occurrence) in proven.occurrences.iter().enumerate() {
        budget.charge(1, 0)?;
        let member = roster_image
            .rules
            .get(occurrence.receipt.rule.0 as usize)
            .filter(|program| program.id == occurrence.receipt.rule)
            .map(|program| match program.origin {
                TheoryRuleOriginV1::Rewrite { source } => {
                    selected.members.binary_search(&source).is_ok()
                },
                TheoryRuleOriginV1::Equation { .. } => false,
            });
        if occurrence.ordinal != position
            || occurrence.output_sort != selected.endpoint
            || occurrence.receipt.before.as_slice() != expected_input
            || member != Some(true)
        {
            return Err(InstalledSemanticError::InvalidEvidence(
                "graph step occurrence is outside the selected graph",
            ));
        }
        if cost_image.is_some() {
            let (admitted, grade_work) = budget.run_accounted_stage(|remaining, cancel| {
                let (admitted, used) = proven.admit_grade_at(
                    position,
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
                        "checked graph step grade readmission refuted",
                    ));
                },
                SemanticInputDecision::Undetermined { reason, .. } => {
                    return Err(InstalledSemanticError::Undetermined(reason));
                },
            }
        }
        charge_receipt_payload(&occurrence.receipt.before, budget)?;
        charge_receipt_payload(&occurrence.receipt.after, budget)?;
        charge_receipt_premises(&occurrence.receipt.premises, budget)?;
    }
    let terms = adapter.reflect_rewrite_steps(&proven, selected.endpoint, budget)?;
    if terms.len() != proven.occurrences.len() {
        return Err(InstalledSemanticError::InvalidEvidence("reflected graph step roster length"));
    }
    let (_graph, occurrences) = proven.into_parts();
    let mut results = Vec::new();
    results
        .try_reserve_exact(terms.len())
        .map_err(|_| DynamicReflectionError::AllocationFailed)?;
    results.extend(
        terms
            .into_iter()
            .zip(occurrences)
            .map(|(term, occurrence)| SemanticStepResult { term, receipt: occurrence.receipt }),
    );
    Ok(results)
}
