# Task 8995: kernel refusal evidence

Task `mettail-m1-lookahead-kernel-evidence` retains existing premise evidence when the one-step API refuses. Progress 31675, 31678, and 31679 define this component. The agent is `codex-m1-kernel-evidence`.

The three local laws passed before Rust changes. The receipt records compilation, closed assumptions, and independent kernel checking under a 512 MiB limit.

The Rust implementation and four properties are applied. The shared batch records each scoped result separately. Final campaign acceptance remains deferred.

The receipt is `formal/rocq/runtime_grammar/evidence/20261202-kernel-refusal-evidence-r1/proof-before-rust.json`. Its SHA-256 is `51d5ce6a1cbf5290a9b20d74ae8834611f36ac2b3f655513c1e4b738583d407b`. Progress 31692 records the passing gate. Progress 31693 records implementation start.

## Exact ownership boundary

The implementation adds one opaque `SemanticFailureEvidence` owner. Its private phase uses the existing owned row types. It adds no receipt variant, evaluator, or journal.

All fields below are owned. None has a request, graph, or image lifetime.

| Private phase | Exact Rust storage |
| --- | --- |
| No evidence | `None` before any phase container is owned |
| Entry | `active: Option<ActionBranch>`, `fork: Option<ActionBranch>`, `frontier: VecDeque<ActionBranch>`, `completed: Vec<CompletedActionBranch>`, `pending: Option<SemanticPremiseReceipt>`, `judgments: Option<(TheoryRuleProgramId, u32, std::vec::IntoIter<SemanticJudgmentProofReceipt>)>` |
| Preparation | `remaining: std::vec::IntoIter<CompletedActionBranch>`, `current: Option<CompletedActionBranch>`, `steps: Vec<NormalizationSuccessorStep>` |
| Publication | `remaining: std::vec::IntoIter<NormalizationSuccessorStep>`, `current: Option<NormalizationSuccessorStep>`, `occurrences: Vec<SemanticRewriteStepOccurrence>` |

Existing private rows contain local `EClassId` scalars. The failure owner retains no `EGraph`, admitted input, projection map, or executable publication handle. No public method returns those rows or coordinates. Dropping the separate graphs makes these private coordinates inert.

The `Refuted` decision is a named-field variant with `reason` and `evidence: Option<SemanticFailureEvidence>`. `Undetermined` gains the same optional evidence field. The three successful variants remain unchanged. Early failures use `None`. Failures outside `RewriteStep` preserve their behavior and use `None`.

The visitor uses existing borrowed receipt types:

```rust
pub fn visit_receipts<P, S, J>(&self, premise_group: P, step: S, judgment_group: J)
where
    P: FnMut(&[SemanticPremiseReceipt]),
    S: FnMut(&SemanticNormalizationStepReceiptV1),
    J: FnMut(TheoryRuleProgramId, u32, &[SemanticJudgmentProofReceipt]);
```

The visitor does not allocate or clone. Pending premise access uses `std::slice::from_ref`. Remaining judgment access uses `IntoIter::as_slice` and the retained rule and premise coordinates. Each callback receives one complete group. Empty owned groups remain distinct callback calls.

Entry visits completed groups, active, fork, frontier order, pending premise, and remaining judgment proofs. Preparation visits prepared steps, the current row, and remaining rows. Publication visits assembled occurrence receipts, the current step, and remaining steps. Each container retains its internal order and multiplicity. This order describes storage phases. It does not describe a chronological execution history.

## Consuming worker correspondence

| Existing worker or branch | Required ownership recovery |
| --- | --- |
| `execute_entry_with_guards_accounted` | Keep the phase owner outside the early-return closure. Store each popped branch in `active`. Store each successfully cloned child in `fork` until enqueue succeeds. Attach the owner only when `RewriteStep` returns a failure. A semantic branch rejection still discards that branch as before. |
| `push_action_branch` | Return `(reason, branch)` on limit or reservation failure. Restore that branch to its active or fork slot before the terminal transfer. Other callers may explicitly discard the recovered branch. Preserve the existing check and enqueue order. |
| `push_premise_receipt` | Return `(reason, receipt)` on proof-node or reservation failure. Put the receipt into the pending slot before transfer. Preserve the existing branch vector. All seven existing receipt variants use this worker. |
| Intrinsic result | After `Ok(Some(evaluated))`, move its existing receipt into `pending` before installing bindings. Keep binding installation unchanged. An intrinsic error has no new receipt. |
| Judgment result | Move returned `proven.proofs.into_iter()` into the owner before `absorb_matcher_accounting`. Keep coordinates. Move each yielded proof into the pending `JudgmentProof` before the fallible child clone. Clear that slot only after successful insertion. Keep the unconsumed iterator suffix. |
| Proven guard | Move the returned evidence commitment into the pending `Guard` before `absorb_reported_work`. Keep accounting unchanged. Refuted and undetermined guards create no new receipt. |
| `clone_action_branch` and `clone_premise_receipts` | Keep the original branch borrowed and owned. A failed partial clone creates no validated receipt. Do not retain temporary incomplete copies. |
| Entry completion | Check the completed limit and reservation before taking the active premise vector. Keep the active owner on failure. Move the vector once into the completed row on success. |
| `normalization_successor_steps` | Keep the current completed row until all fallible key and byte copies succeed. Move it into the existing step once. Keep prepared steps and the unconsumed iterator suffix on failure. Return the owned preparation phase with the reason. Preserve sorting and emission order. |
| `normalization_successor_groups` | Reuse the same step worker. Discard only the returned failure owner at this existing non-step boundary. Preserve the reason. Do not duplicate the step loop. |
| `publish_rewrite_step_roster` | Transition from prepared steps to the publication iterator without allocation. Borrow the current grade for remap checks. Take the current step only after all fallible checks. On failure, retain step receipts and assembled occurrence receipts. Drop graphs, roots, and remap separately. |

The phase transition itself uses moves and empty containers. It performs no reservation, receipt clone, key calculation, admission call, or cancellation poll. It cannot change the first failure reason. Existing work and statistics remain unchanged.

The source review must cover every failure return between a receipt-producing operation and its next container insertion. This includes failed child enqueue and failed publication allocation. The local proof does not establish this source review automatically.

The receipt owner is not an attempt journal. It retains the evidence still owned at the terminal failure. It does not reconstruct evidence from branches that the existing executor already rejected. It does not expose unfinished Horn prover state. Complete returned judgment proofs are retained. Internal incomplete proof rows are not converted into receipts.

## Three local laws

`SemanticFailureEvidenceTransfer.v` is polymorphic over `Premise`, `Step`, and `JudgmentProofWitness`. No statement reads a receipt field. Instantiate these types with the existing complete receipt records. Its phase fields model only receipt projections of the concrete buffers above.

1. `failure_transfer_preserves_exact_owned_receipts` preserves the exact phase owner and every borrowed visitor observation.
2. `evidence_erasure_preserves_the_existing_decision` returns the original decision after evidence removal. Success remains unchanged.
3. `failure_transfer_is_terminal_and_effect_free` retains the first failure, emits no transfer effect, and provides no successful result.

The local model does not prove the executor, allocator, comparator, graph projection, keys, or limits. It does not derive an execution schedule. It models only the final ownership transfer. Source review must verify that each Rust failure supplies the complete current phase owner.

The unchanged `SemanticNormalization` laws establish exhaustive empty-roster evidence and reject incomplete enumeration. Source SHA-256 is `65b9b6882d3452967f15cf941c824c4555e8a3c33427a251d04cf107c7a88e51`. Task 8992 note 16449 records the matching checked commit `cc564f75c2564b328504952c02c98f90e3f41ade`.

The unchanged receipt transport source matches the G01 receipt. Its SHA-256 is `ead9980b6fff23279e3bd1c550702378008197c035f361325f6930a535a7c539`. Reuse whole-record receipt meaning and ordered-list preservation. Those laws do not establish failure transfer.

The unchanged intrinsic source also matches G01. Its SHA-256 is `0c99f12bb942767a1e0e4aa7bd3fda03900024ce66a7a658f50999c4f2649a03`. Reuse its existing receipt and purity contract. No new host cost meter is part of this task.

The local model imports only Stdlib. The runner checks the new model, its three assumptions, and its compiled object. It does not restore or compile any prior project proof. Prior proof receipts remain source correspondence references.

## Four property oracles

| Implemented property | Independent check |
| --- | --- |
| `generated_step_evidence_requires_exhaustive_no_successor` | Compare complete empty and enabled rosters with a later incomplete premise. Check exact source, image, and sort. Incomplete execution cannot return an empty proven roster. |
| `generated_step_refusal_retains_owned_premise_receipts` | Vary intrinsic values and judgment alternatives. Fail after producing evidence. Compare complete fields, groups, pending proofs, and repetitions. Include proven guard evidence before a later accounting refusal where reachable. No prefix becomes successful. |
| `generated_step_cancellation_retains_owned_evidence` | Record an actual cancellation poll after the selected receipt exists. Check that cancellation was observed. Compare retained evidence and the refusal reason. Do not borrow callback counts from another graph run. |
| `generated_step_allocation_refusal_moves_existing_evidence` | Use a real capacity-overflow `TryReserveError` at the same private recovery boundary. Compare buffer pointers and capacities. Check the terminal decision. This does not simulate process-wide allocator exhaustion. |

The first three properties use `theory_image_compiler/tests/evidence.rs`. They compile admitted fixture images and call the public one-step API. The fourth uses `semantic_transition_kernel/tests/evidence.rs` to inspect private buffer ownership. Each property uses 64 generated cases. Keep the nine existing task 8994 regressions. Their retained receipts are `batch-r4-5.log` and `batch-r4-6.log` under `formal/rocq/rewrite_extension/evidence/20261120-field-layout-syntax-r1`. They are previous results, not new task 8995 results.

## Implementation and completion

The source change is limited to the existing kernel workers, their decision matches, and focused tests. The service one-step method forwards the enriched decision unchanged. Existing action, relation, and speculation error mappings keep their current public contracts. They cannot publish failure evidence as successor rows. The recorded caller inventory supplies all mechanical failure-pattern updates.

The new local proof passed compilation, closed-assumption inspection, and independent kernel checking before Rust changes. All proof attempts and logs belong in `formal/rocq/runtime_grammar/evidence/20261202-kernel-refusal-evidence-r1`. Generated objects can stay in scratch. The property map records the exact source and object hashes.

Complete this leaf when all named failure sites retain their owned evidence and the four scoped properties pass. Preserve existing success and no-successor behavior. Keep task 14780 and task 14781 files unchanged. Defer the final campaign audit.


## Applied source checks

Rustfmt parses the kernel and both new test modules. The external caller patch preserves the existing one-step decision forwarding byte for byte. All changed patterns retain their original error behavior. The map lists the exact base and draft hashes.

The cancellation property arms its cancellation callback from the actual guard call in the same execution. It requires an observed cancellation before it checks failure evidence. It does not reuse poll counts from another graph.

The allocation property preserves pointers and capacities across each private phase transfer. It also checks exact input recovery from the premise and frontier limit helpers. The test uses a real capacity overflow without a global allocator hook.

The scoped batch contains four new properties and nine existing task 8994 controls. The receipt table below states the recorded results.

## Scoped Rust results

All 13 scoped tests passed. The four new properties each ran 64 cases. The caller type check also passed. Final campaign acceptance remains deferred.

| Receipt | Passed | Failed tests | Result |
| --- | ---: | ---: | --- |
| `rust-r1-check-4.json` | 0 | 0 | failed |
| `rust-r1-check-5.json` | 0 | 0 | failed |
| `rust-r1-check-6.json` | 0 | 0 | failed |
| `rust-r1-check-7.json` | 0 | 0 | failed |
| `rust-r1-check-8.json` | 0 | 0 | failed |
| `rust-r2-check-3.json` | 0 | 0 | failed |
| `rust-r2-check-4.json` | 0 | 0 | failed |
| `rust-r2-check-5.json` | 0 | 0 | failed |
| `rust-r2-check-6.json` | 5 | 0 | passed |
| `rust-r2-check-7.json` | 0 | 0 | failed |
| `rust-r3-check-1.json` | 3 | 0 | passed |
| `rust-r3-check-2.json` | 1 | 0 | passed |
| `rust-r3-check-3.json` | 4 | 0 | passed |
| `rust-r3-check-4.json` | 0 | 0 | passed |

All listed receipts are under `formal/rocq/rewrite_extension/evidence/20261202-source-kernel-batch-r1`. Each receipt pins its input manifest and log hash.

R1 stopped at the independent source-layout Display error. R2 library checks stopped at the stored-fields test's old tuple pattern. The one-pattern correction preserves its diagnostic and assertion. Progress 31709 records that correction.

The prior proof receipt and its input manifest remain unchanged. No new proof or broader validation claim is part of this update.

The isolated task commit includes only the evidence hook and mechanical refusal patterns from `theory_image_compiler.rs`. It omits the independent task 14781 compiler hunk. The immutable shared manifests retain their exact combined source hashes.

The applied source snapshot includes the corrected `semantic_transition_kernel/tests/stored_fields.rs` pattern. Its diagnostic and oracle remain unchanged.
