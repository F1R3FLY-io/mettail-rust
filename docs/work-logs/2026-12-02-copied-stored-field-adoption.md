# Copied stored field adoption

Task 14746 adopts a copied reflected `Par` into the existing installed semantic graph.
The implementation and scoped tests are applied.
The copied-field boundary has 22 distinct passing tests across R3 and R4.
Four producer controls still fail before adapter adoption.
Tasks 14586 and 14785 retain those producer requirements.
Task 14745 supplies the checked stored-head codec and shared typed validator.

The API keeps `to_kernel(par, CategoryId, limits, budget)`.
That entry resolves the category through checked `sort_for_category` delegation.
The sole conversion worker is `to_kernel_at_sort(par, TheorySortId, limits, budget)`.
A physical category does not replace an authoritative nominal sort.

Five callers pass their exact sort:

| Source | Caller | Sort |
| --- | --- | --- |
| `semantic_service.rs` | `prepare_semantic_results` | `selection.input_sort` |
| `semantic_service.rs` | `prepare_projected_predicate_results` | `projection.input_sort` |
| `semantic_service.rs` | `prepare_native_predicate_results` | Supplied `sort` |
| `semantic_service/relation_observation.rs` | `prepare_authored_predicate_results` | Supplied `sort` |
| `semantic_service/relation_observation.rs` | `run_selected_relation_query` | `selected.relation_sort` |

GuestToHost projection, display, and speculation retain their checked category route.
Their contracts require a declared guest syntax category.
Existing physical category checks remain where the operation requires them.

The existing reflected context checks the owner before stored-field decoding.
Canonical labels, child widths, and completed child markers must agree.
A Scope retains its multiple flag and full arity.
Only its body receives the exact Function codomain.
A Bound retains its depth, slot, and inherited expected sort.
Bound requires its false hereditary marker.
Scope inherits the marker of its one body.
An ordinary constructor uses the conjunction of its completed child markers.
A false hereditary marker does not establish an invalid lexical reference.

The worker reuses the existing occurrence stack and private insertion body.
Stored fields use the shared `StoredFieldHead` encoding and payload sizing.
Ordinary operators retain `TheoryPositionalNativeEncoding`.
Reservations, copies, and insertion retain their existing work charges.

Ordinary constructors keep the checked `WholeArguments` mapping.
Reordered and repeated physical fields must produce the complete semantic argument roster.
Repeated occurrences of one semantic ordinal must agree.
Fresh-child checks and complete argument coverage remain required.
The worker must not zip incomplete fields to a signature.

The graph remains private through structural admission and typed validation.
The same `validate_ground_term_accounted` entry serves adoption and the matcher.
The adapter adds no lexical frame walk.
Both stages start at zero and share the `SemanticInputLimits.work` cap.
Typed validation receives the checked remainder after structural `admission_work`, bounded by the outer remaining work.
`ReflectedCodecBudget::run_accounted_stage` debits returned work on success and failure.
Typed work does not enter the structural `admission_work` field or receive another charge during later execution.
Late refusal or cancellation must return no partial input.
The corrected refusal property passed in R4, including the saved cancellation regression.

The [reuse map](../../formal/rocq/rewrite_extension/property-maps/CopiedStoredFieldAdoption.json) records the existing laws and their premises.
It reuses stored-field transport, checked frame validation, argument join/inverse, and installed value adoption.
Checkpoint 31567 records the checked source identities before the Rust draft.
The map binds the applied source and test selectors to these existing receipts.
No model or proof family was added.

Four 64-case properties specify copied scope adoption, complete argument mapping, registered `C(f)->D(f)` forwarding, and refusal.
The adoption, mapping, and forwarding properties passed in R3.
Their results cover serialization copies, nested and empty scopes, native bodies, distinct nominal sorts, and complete field forwarding.
The refusal property passed in R4 after a test-only correction.
It covers exact and one-under inner work, outer work, and byte limits.
It also checks early, intermediate, and late cancellation, malformed fields, and no partial input.
The retained task 14745 frame property supplies the existing invalid single Scope arity controls.

Progress 31615 identifies the omitted `Binding(Resource(Cancelled))` result from `InstalledFltBindings::sort`.
The saved seed selects callback 14 at that lookup.
The corrected assertion accepts this existing wrapper and retains the exact callback-count check.
[R4 check 1](../../formal/rocq/rewrite_extension/evidence/20261202-copied-stored-field-r1/rust-r4-check-1.json) passed 64 cases and the saved regression.
The test runtime was 71.24 seconds.
No production code or formal model changed for this correction.

The [R3 summary](../../formal/rocq/rewrite_extension/evidence/20261202-copied-stored-field-r1/rust-r3-summary.json) retains all 12 command results.
The map binds each result to its exact receipt, log, source manifest, and observed test names.
All 12 R3 receipts report unchanged source hashes during their commands.
The R4 receipt also reports unchanged source hashes during its command.

| Run and check | Boundary | Passed | Failed |
| --- | --- | ---: | ---: |
| R3: 1 | Copied-field properties | R3: 3 | R3: 1 |
| R3: 2 | Argument plans | 6 | 0 |
| R3: 3 | Optional grammar | R3: 4 | 0 |
| R3: 4 | Positional controls | R3: 4 | 0 |
| R3: 5, 7, 9, 11 | Installed source publication | 0 | R3: 4 |
| R3: 6, 8, 10 | Native, deep traversal, and operator controls | R3: 3 | 0 |
| R3: 12 | Boundary wire diagnostics | R3: 1 | 0 |

Checks 5, 7, 9, and 11 fail with `Reflection(SourceValuePublication)` during installed parser setup.
Those failures occur before adapter adoption and the dependent semantic-service assertions.
The failed receipts remain evidence for tasks 14586 and 14785.
They do not establish successful retained-source publication.

The [scoped evidence manifest](../../formal/rocq/rewrite_extension/evidence/20261202-copied-stored-field-r1/scoped-results.json) records exact command, receipt, log, and source hashes.
It preserves the full R3 result of 21 passes and five failures.
It adds the one passing R4 result without counting any test twice.
The aggregate has 22 distinct passes and four open producer failures.

Production, Cargo inputs, and the other manifested tests match R3.
The first three copied-field property bodies are identical.
Replacing only the corrected assertion block in memory reproduces the complete R3 test-file hash.
This source comparison supports reuse of the earlier passing results.
No passing control was rerun.

Task 14586 still owns actual retained-source-to-Par publication and complete Apply/MApply transport.
The `whole = None` gate remains until selected Scope groups, Optional fields, and captures have complete publication.
This copied-field boundary does not complete that producer work.
Plan 31608 divides the existing parent requirements into tasks 14780 through 14785.
Those six tasks add no new scope.

The runtime compile check exposed a missing wire mapping for `SourceValuePublication`.
The repair adds boundary error code 14 and preserves codes 0 through 13.
The new error uses status 3, boundary domain 4, and code 14.
Existing outcome classes and reply versions 1 through 3 remain unchanged.
The reply decoder uses the existing canonical unsigned scalar format without a diagnostic-code whitelist.

Progress 31599 records reuse of the checked `SemanticReplyCompletion` model before the repair.
Its source hash matches the earlier checked receipt linked in the map.
The existing laws preserve the versioned reply shell, accounting, and prepaid bounds.
The finite diagnostic table remains an explicit Rust refinement premise.
A 64-case property checks all 15 error variants through three routes and all three reply versions.
The property checks exact codes, refusal classes, usage, and cancellation without a successful reply.
The property is the fifth generated property in this task.
The wire property passed in R3 check 12.
Its exact code table remains a Rust refinement, separate from the generic reply-shell proof.
