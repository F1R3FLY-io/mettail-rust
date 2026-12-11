# Installed-lookahead proof-to-property map

Status: complete for the admitted single-guest Regex demo scope of task 9694.
The map identifies formal declarations, implementation properties, example regressions, and conditional assumptions.
The broader executable correspondence remains under `mettail-m2-lookahead-executable-correspondence`.

The principal source model is [InstalledLookaheadEveryTrace.v](../../../formal/rocq/runtime_grammar/theories/InstalledLookaheadEveryTrace.v).
[LookaheadTraceDelivery.v](../../../formal/rocq/rho_bridge/theories/LookaheadTraceDelivery.v) and [LookaheadUnsignedBound.v](../../../formal/rocq/rho_bridge/theories/LookaheadUnsignedBound.v) state adjacent public-wire obligations.
The admitted runtime domain is one closed installed root, or closed top-level reflected expressions beside ordinary Rholang processes (batch S1).
Version 3 claims and version 4 grants admit several active guest slots (batch S1).
A claim or a grant keeps a nested or transported guest inert (batches P2, S1 and L3).
The campaign property maps [LookaheadOccurrenceAdmission.json](../../../formal/rocq/runtime_grammar/property-maps/LookaheadOccurrenceAdmission.json), [LookaheadMultiSlot.json](../../../formal/rocq/runtime_grammar/property-maps/LookaheadMultiSlot.json) and [LookaheadLatentActivation.json](../../../formal/rocq/runtime_grammar/property-maps/LookaheadLatentActivation.json) link these laws to their tests.

The public host-only resume API refuses retained installed guests.
The same `Explorer` can resume a retained guest with its live checked provider.
The generated resume property tests that path and refusal after owner revocation.
The broader model's multiple-slot statements do not establish that those shapes work in Rust.
The [integration contract](../plans/installed-gslt-lookahead-integration.md) describes the public boundary and its diagram.

## Reading the evidence

An executable property below means a generated test that calls production code, not a second implementation of the matcher. An example is useful regression evidence but does not exhaust an input family. A Rocq theorem is conditional on its stated hypotheses: in particular, `CompleteRoster` asserts that enumeration is complete, and the abstract `HostChecker` is not a proof of RSpace matching.

The formal gate compiled the eight-file dependency closure and checked all 164 declarations without global axioms. Independent kernel checking also passed. The bounded-lookahead revision of `InstalledLookaheadEveryTrace.v` and `LookaheadTraceDelivery.v` (owner rulings Q2-FIPS and ZERO-BOUND, 2026-12-09) has its own receipt, [model-check.json](../../../formal/rocq/runtime_grammar/evidence/20261209-lookahead-bounded-traces-r1/model-check.json), with no local or standard-library axiom. The model hashes in the [evidence file](installed-lookahead-demo-proof-property-evidence.json) are the hashes of that revision.

The one-step semantic validator checks witness shape and bounds; concrete receipt production and host charge correspondence require separate implementation evidence.

## Declaration inventory and runtime correspondence

### Request channel and legacy separation

Model declarations: `legacy_installed_subject_is_never_authorized`, `legacy_host_or_static_request_is_preserved`, and `request_channel_separates_legacy_data_from_v2_envelopes`.

Production seam: [lookahead request encoding](../../../rholang-runtime/src/lookahead.rs) and [request parsing/admission](../../../rholang-runtime/src/speculation/server.rs). `generated_request_channels_keep_legacy_host_and_installed_authority_disjoint` exercises 128 generated host-expression bags and guest placements. It checks ordinary host preservation on the legacy and v2 channels, refusal of an installed guest without an owner claim, and disjoint v2/v3 decoding in both directions. `request_operands_are_read_or_refused`, `versioned_request_enforces_exact_ordered_binding_paths`, and the public Regex application test remain complementary examples. This property establishes channel separation for the admitted one-top-level-guest domain, not arbitrary multi-slot envelopes.

### Binding paths, authority, and request examples

Model declarations: `path_eqb_eq`, `binding_matches_preserves_path`, `bindings_match_exact_paths`, `admitted_installed_envelope_has_exact_canonical_paths`, `admitted_binding_has_unique_live_authority`, `direct_lexical_request_admits_exact_selector`, `received_request_needs_explicit_owner_binding`, `composite_children_need_exact_distinct_paths`, `forged_ambiguous_and_mismatched_bindings_refuse`, and `revoked_and_unfunded_rights_refuse`.

Production seam: [exact occurrence scanning](../../../rholang-runtime/src/speculation/occurrences.rs), `server::admit_binding`, and the installed language table's live authorization. The generated `exact_top_level_locator_splits_and_rejoins` and `nested_reflected_guest_never_disappears_from_the_scan` properties cover exact v3 location and fail-closed nested scanning.

`generated_top_level_admission_requires_exact_live_owner_and_locator` checks 128 placements with valid and forged handles, exact and wrong indices, categories, contexts, and reflected-language commitments. It also refuses missing, duplicated, and nested guests. `generated_native_owner_admission_requires_exact_handle_sort_path_and_context` checks 128 native String values with valid and forged handles, wrong category and carrier sort, non-root, duplicate and overlapping paths, nonzero context, and zero host funding. `generated_native_admission_rechecks_reduce_right_and_revocation_generation` checks 128 generated values before revocation against full and attenuated rights, then 128 values after reinstallation against stale and fresh generations. The `admission` test group passed 16/16 after these additions.

Admission does not charge host work under decision DR131.
Zero host funding does not by itself refuse admission.
Semantic-policy limits remain enforced.

Task 8997 retains this request ABI boundary without a production change.
Its [component evidence](task-8997-lookahead-request-abi-evidence.json) maps the exact authority requirements to twelve existing tests.
The current run passed ten tests and failed two fixture constructions.
Both failures report `SourceValuePublication` for the fixed Regex source `a+`.
The failures occur before generated cases or ABI admission.
Task 14785 owns this live source-publication boundary under parent 14586.
Task 8997 remains open and depends on 14785 reaching `claimed_done`.
Retain the ten passing checks.
Rerun the two failed checks after the producer repair, unless relevant source changes require further checks.
The record reuses the prior checked model and states the limits of the retained historical evidence.

`native_root_rejects_forged_and_revoked_installed_owner_handles`, `top_level_guest_admission_requires_exact_locator_and_live_owner`, and `versioned_request_enforces_exact_ordered_binding_paths` remain complementary examples. The model's two-child *acceptance* example is outside the admitted demo domain; the demo refuses it, and multi-slot acceptance requires the later locator/provenance refinement. The model's `need_observe` parameter is not proof that every published Rust result currently checks `Observe`; the precise `Reduce`/`Observe` publication policy remains a separate authority obligation.

### Checked guest firing and effects

Model declarations: `nth_error_replace_nth`, `guest_fire_preserves_owner_sort_and_host`, `guest_fire_requires_live_reduce_binding_and_pure_step`, `guest_fire_preserves_authority_snapshot`, and `guest_fire_has_no_committable_effects`.

Production seams are the [installed provider](../../../rholang-runtime/src/speculation/installed_provider.rs), `InstalledFltAdapter`, and [SemanticTransitionKernel](../../../dovetail-runtime/src/semantic_transition_kernel.rs).
`generated_one_slot_roster_matches_the_shared_kernel_occurrence_for_occurrence` compares the exact input commitment, relation sort, owner, target, ordinal, and receipt against the shared kernel.
`generated_installed_guest_and_host_comm_keep_both_bfs_interleavings` requires both edge orders to preserve the same host identity, guest identity, and final configuration.
The admission properties above reject wrong owners, sorts, categories, and locations.
`generated_retained_resume_rechecks_live_owner_without_an_extra_charge` checks actual revocation before a retained guest step.

`installed_regex_root_uses_checked_rewrite_roster_and_retains_proofs` and `top_level_installed_guest_and_host_comm_share_one_every_trace_search` remain complementary examples.
`semantic_service_checks_every_fresh_receipt_envelope_coordinate` rejects altered owner, image, input, output sort, and effect fields at the shared receipt validator.
That test is an example with a fixed mutation set.
The admitted provider returns configurations from the existing pure rewrite roster.
These tests do not establish arbitrary effectful guest execution.
`nth_error_replace_nth` is a proof-local list lemma whose applicable behavior is preservation of the unchanged host and exact guest location.

### Complete roster, receipts, and work

Model declarations: `fired_roster_retains_exact_occurrences`, `fired_roster_receipts_and_work_are_exact`, `fired_roster_has_no_guest_committable_effects`, and `guest_occurrence_has_positive_logical_work`.

Production seam: [installed provider](../../../rholang-runtime/src/speculation/installed_provider.rs) `complete_roster`, the existing one-step kernel's `ProvenSteps`, and [Explorer](../../../rholang-runtime/src/speculation/search.rs). `generated_one_slot_roster_matches_the_shared_kernel_occurrence_for_occurrence` checks 128 generated Regex patterns over plus, optional, and star shapes. For each pattern it calls the established kernel and provider independently, compares roster cardinality, every ordinal, owner/image commitment, exact target key, and encoded proof receipt, and checks the kernel's aggregate-work report. The property also requires unchanged host funding and no additional host receipt under DR-131. Kernel logical work and encoded proof receipts remain separate from host funding. `checked_equal_target_proofs_survive_existing_bfs_as_distinct_paths` remains an example of BFS retention. Full Rust-to-Rocq grade, effects, and component-work refinement is not established by this model and belongs to the broader correspondence.

### Kernel roster properties for task 8994

Status: both generated properties and all scoped regression tests passed.
The [task evidence](task-8994-kernel-roster-evidence.json) records source hashes, proof reuse, exact commands, and retained logs.
The integration group passed five tests. The roster unit group passed four tests.
Final campaign verification remains deferred.

The [semantic model](../../../formal/rocq/runtime_grammar/theories/SemanticNormalization.v) supplies `checked_roster_is_complete_ordered_and_bound`.
That theorem preserves each supplied witness, its ordinal, its owner, its source, and its sort.
The theorem assumes a complete supplied enumeration.
It does not prove complete Rust enumeration or the Rust comparator.
The current model hash matches the checked proof-step commit recorded in task 8992, note 16449.
This source check preceded the new Rust test edits.

The existing kernel selects `RewriteStep` in the checked executor.
Each judgment proof produces a separate branch.
The publisher orders occurrences by target key, rule, premise receipt, and emission order.
The publisher applies the output limits before it returns the complete roster.

`generated_rewrite_roster_preserves_exact_order_multiplicity_and_bounds` constructs expected target keys without the matcher.
It compares the complete ordered tuple list and retains rules with equal targets.
It also checks exact allowances, one-under limits, repeated receipts, and cancellation.
`generated_rewrite_step_roster_retains_each_judgment_proof` varies one rewrite across one to four judgment proof rules.
It requires each proof rule exactly once and checks premise order, repeated receipts, and output refusal.
Both properties use the existing executor.
These properties do not establish arbitrary theory completeness or per-occurrence host charges.

### Host-only refinement and trace extension

Model declarations: `host_only_public_path_keeps_process_nodes`, `trace_last_edge_extend`, `map_trace_last_edge_extend`, `last_snoc`, `selected_edge_appends_exactly_one_configuration`, `host_only_roster_orders`, `increasing_seq`, `host_only_roster_is_canonical`, `host_only_roster_refines_checked_host_successors`, and `host_only_expansion_refines_one_every_trace_level`.

Production seam: `ReductionTrace` in [speculation.rs](../../../rholang-runtime/src/speculation.rs) and host rendezvous enumeration in [search.rs](../../../rholang-runtime/src/speculation/search.rs). The generated `generated_mixed_trace_preserves_every_edge_and_terminal_state` and `generated_host_only_trace_preserves_legacy_public_path` properties cover exact trace extension and legacy public-path identity. `generated_installed_guest_and_host_comm_keep_both_bfs_interleavings` additionally runs 128 installed Regex/host-COMM combinations through the production search, requiring both edge orders, identical host and guest edge identities across orders, and the same terminal configuration. `generated_host_roster_refines_every_trace_first_level_on_finite_stores` compares production host enumeration with one-step EveryTrace expansion on 64 generated finite stores with independent and competing COMMs. Each source and search run uses the same explicit random seed; the property requires one leaf per enabled rendezvous, no merge or pruning, and exactly one matching first-step identity and successor-store fingerprint for every enumerated occurrence. `trace_last_edge_extend`, `map_trace_last_edge_extend`, and `last_snoc` are proof-local steps discharged by the generated extension property. `host_only_roster_orders` and `increasing_seq` are proof-local order lemmas. The abstract `HostChecker` does not discharge the concrete correspondence by itself; the generated production comparison provides evidence for this admitted finite-store domain, not a proof for every possible host store.

### Complete expansion, zero bound, refusal, and publication

Model declarations: `rejected_current_authority_cannot_publish`, `every_complete_occurrence_gets_one_trace`, `published_complete_roster_has_no_partial_prefix`, `mixed_host_guest_roster_keeps_two_occurrences`, `zero_step_empty_roster_succeeds`, `zero_step_enabled_roster_is_truncated`, `zero_step_incomplete_cannot_succeed`, `zero_step_revoked_is_refused`, `incomplete_roster_cannot_certify_success_or_no_successor`, `failed_roster_never_publishes_a_partial_prefix`, `published_traces_rechecked_live`, `refusal_and_incomplete_never_publish_success`, `truncated_traces_publish_as_success`, `zero_step_publishes_its_root_trace`, `revoked_at_publication_discards_complete_traces`, and `process_path_retains_every_successor`.

Production seam: `Explorer::explore`, [service response assembly](../../../rholang-runtime/src/speculation/service.rs), and guarded [server publication](../../../rholang-runtime/src/speculation/server.rs). The generated mixed-trace property covers `process_path_retains_every_successor`. `generated_zero_bound_requires_complete_guest_roster_before_classification` checks 64 generated combinations of empty/enabled/refused guest rosters and an optional host COMM: zero steps yield success only for an empty complete roster, a cut with its exact frontier for an enabled roster, and no result for an incomplete roster. It also compares cost with an identically saturated, unfired baseline; administrative send/receive installation is not incorrectly counted as a fired edge. `generated_incomplete_successor_roster_never_returns_a_partial_prefix` checks 32 generated rosters whose later successor refuses after at least one earlier successor completed; the whole exploration returns an error rather than that successful prefix. `revoked_installed_owner_refuses_retained_host_comm_resume_before_firing` is an actual installed-Regex example: after a host-only first edge retains a guest slot, revoking its `Reduce` owner makes `Explorer::resume` refuse before another edge or charge. `checked_guest_cut_retains_slots_and_resume_revalidates_before_firing`, `refused_complete_guest_roster_never_returns_partial_exploration`, `installed_publication_commits_once_only_while_every_owner_is_live`, and the public Regex application route remain complementary examples. `generated_retained_resume_rechecks_live_owner_without_an_extra_charge` checks live and revoked installed owners after a host COMM. It also requires the host-only resume service to refuse the retained guest without a charge. `generated_installed_publication_checks_live_owner_at_the_rspace_commit` checks the installed owner at actual publication. A revoked owner leaves the reply, receiver, and report channels unchanged. `truncated_traces_publish_as_success` and `zero_step_publishes_its_root_trace` state that a running branch is a `success` member and that `[0]` publishes the one root trace `[P, S]`. `versioned_bound_includes_finished_and_running_branches` and `versioned_zero_bound_returns_the_subject_trace` are the host-only server examples, and the zero and one-step assertions of the public Regex application test are the installed examples. The resource properties below cover exhausted settlement and provider refusal. The model does not itself prove atomicity of the real RSpace produce or its guarded commit.

### Equal targets and public proof identity

Model declarations: `equal_target_different_rule_counterexample`, `equal_target_distinct_proofs_collide_in_process_path`, and `proof_markers_separate_equal_targets_and_leave_terminal_state_last`.

Production seam: `ReductionTrace::extend_guest` and [PathMap delivery](../../../rholang-runtime/src/speculation/delivery.rs). The generated `generated_equal_target_proofs_remain_distinct` property checks exact typed/public nodes. At delivery, `generated_equal_target_proof_ordinals_are_distinct_pathmap_members` checks 128 generated neighboring proof ordinals and terminal values: despite equal process sequences, both proof-marked entries remain distinct members of the published set-mode PathMap. `pathmap_retains_equal_terminal_guest_proofs_as_two_entries` remains a fixed example. Do not claim mathematical digest injectivity: exact proof markers preserve identity, while the digest is a cryptographic commitment.

### Typed top-level locator

Model declarations: `path_eqb_refl`, `locator_eqb_exact`, `locator_domains_disjoint`, and `exact_split_rejoin` in `CompositeLocator`.

Production seam: v2/v3 envelope decoding in [server.rs](../../../rholang-runtime/src/speculation/server.rs) and [the bounded scanner/split helper](../../../rholang-runtime/src/speculation/occurrences.rs). `exact_top_level_locator_splits_and_rejoins` and `generated_top_level_admission_requires_exact_live_owner_and_locator` are generated properties; `typed_top_level_scan_names_exact_expression_and_rejects_nested_guest` is an example. `generated_request_channels_keep_legacy_host_and_installed_authority_disjoint` rejects cross-version envelopes in both directions. `generated_v3_locator_decodes_only_canonical_single_expression_claims` generates canonical indices and subjects, then refuses malformed claim cardinality, locator kind or shape, negative and non-integer indices, empty category, and out-of-range context through the production decoder. `path_eqb_refl` is proof-local. The model's exact locator equality is a structural law, not a claim that arbitrary nested guests are admitted.

### Resource settlement on response and refusal

Model declarations: `refusal_retains_identical_comm_charge`, `completed_publication_requires_full_charge`, `refusal_never_publishes_but_retains_partial_charge`, and `over_budget_never_publishes` in `ChargeSettlement`.

Production seam: `LookaheadAttempt::settle` and `charge_host_comms`. The generated `comm_settlement_charges_exact_affordable_prefix` property checks 128 affordable and unaffordable count/capacity cases against the production charge loop; `refusal_after_host_comm_retains_and_settles_the_comm_receipt` demonstrates a real post-COMM provider refusal and insufficient-host withholding. The feature-enabled public Regex route passed after the settlement change. The Rocq `capacity` is the number of affordable `reserve_comm` calls at the selected weight, not raw phlogiston. This covers the admitted service settlement boundary, not complete multi-slot work attribution.

### Public trace and reply wire

Related model: [LookaheadTraceDelivery.v](../../../formal/rocq/rho_bridge/theories/LookaheadTraceDelivery.v). Its `published_trace_starts_with_submitted_input`, `published_trace_ends_with_terminal_configuration`, `published_trace_has_two_roots_and_every_successor`, `success_report_retains_the_complete_process_path`, `success_delivery_contains_the_complete_process_path`, `success_delivery_contains_only_the_complete_process_path`, `published_trace_never_substitutes_a_digest_for_a_process`, and `truncated_handle_is_a_name_not_a_trace_node` are represented by `generated_mixed_trace_preserves_every_edge_and_terminal_state`, `generated_host_only_trace_preserves_legacy_public_path`, and the production PathMap property `generated_equal_target_proof_ordinals_are_distinct_pathmap_members`. `last_map_nonempty` is a proof-local list step. Guest paths carry an additional proof marker before each guest successor; the model's two-root-plus-successors length law corresponds directly to host-only paths and to the configuration projection of mixed paths.

For the same file's reply declarations, `render_all_preserves_branch_count`, `published_reply_has_exactly_two_pathmap_names`, `failed_render_publishes_no_reply`, `refused_guard_publishes_no_reply`, and `published_reply_contains_every_prepared_branch`, the production seams are `delivery::deliver` and `server::publish_response`. `versioned_reply_is_one_two_pathmap_datum`, `versioned_zero_bound_returns_the_subject_trace`, `versioned_bound_includes_finished_and_running_branches`, and `installed_publication_commits_once_only_while_every_owner_is_live` are example regressions. `generated_delivery_preserves_complete_rosters_and_refuses_late_invalid_leaves` checks exact membership and cardinality for the three internal collections and for the reply's `success` name, which holds the quiescent and the running traces. It requires total refusal when a later success or truncated leaf cannot be rendered. `generated_installed_publication_checks_live_owner_at_the_rspace_commit` checks the two-payload publication through the real guarded producer. The Rocq file models the guard decision. It does not prove the concrete RSpace implementation.

### Full unsigned lookahead bound

The [bound model](../../../formal/rocq/rho_bridge/theories/LookaheadUnsignedBound.v) specifies admitted values and carrier selection.
The [scalar model](../../../formal/rocq/runtime_grammar/theories/SemanticWireScalar.v) specifies canonical signed-byte encoding.
The depth theorem covers the bounded explorer's local successor guard.

The following properties exercise the existing parser, source lowerer, scalar codec, request decoder, and explorer.
Their test names identify runnable cases in [source tests](../../../rholang-runtime/src/rholang_ast/session_tests.rs), [request tests](../../../rholang-runtime/src/speculation/server.rs), [scalar tests](../../../rholang-runtime/src/semantic_wire.rs), and [search tests](../../../rholang-runtime/src/speculation/search.rs).

| Bound declaration | Implementation property or example |
|---|---|
| `admitted_bound_round_trips`, `admitted_source_bound_round_trips`, `decoded_bound_is_unsigned` | `generated_lookahead_source_bounds_preserve_range_and_wire` and `generated_unsigned_lookahead_bounds_round_trip_through_the_request_wire` preserve exact values and complete requests. |
| `old_wire_is_preserved`, `upper_unsigned_half_uses_big_integer` | The same generated properties check the original small-integer carrier and the versioned big-integer request. |
| `negative_source_bound_is_refused`, `overflowing_source_bound_is_refused` | `generated_lookahead_source_bounds_preserve_range_and_wire` parses negative and overflowing literals before requiring the exact lowering error. |
| `first_big_integer_bound_round_trips`, `maximum_unsigned_bound_round_trips` | `lookahead_bound_admits_exact_unsigned_range_without_narrowing`, `full_unsigned_lookahead_bounds_use_existing_source_parser_and_exact_wire`, and `request_bound_accepts_full_u64_and_rejects_noncanonical_wide_values` exercise both endpoints. |
| `admitted_bounded_depth_successor_is_representable` | `generated_bounded_depth_guard_preserves_unsigned_successors` checks the production guard against independent `u128` arithmetic and requires a representable successor. |

`signed_max_below_unsigned_max` is a proof-local arithmetic lemma.
The endpoint examples also exercise the carrier boundary in Rust.
The source property generates 32 value pairs and checks both decimal and explicit `n` spellings.
The wire and depth properties each generate 256 cases.
Depth checks include the bound itself, its predecessor, and both final unsigned values.
The depth theorem does not establish safety for every resumed or unbounded absolute depth.

| Scalar declaration | Implementation property or example |
|---|---|
| `uint_round_trip` | `generated_unsigned_lookahead_bounds_round_trip_through_the_request_wire` and `semantic_wire_scalar_full_width_round_trips` check full unsigned transport. |
| `accepted_scalar_is_canonical` | `generated_bigint_request_bounds_are_canonical_and_bounded` compares production decoding with an independent signed-byte integer oracle and requires exact re-encoding. |
| `uint_encoding_is_injective` | The same property compares encodings of two generated unsigned values. Equal encodings must imply equal values. |
| `large_encoding_has_nine_bytes` | The generated property checks canonical upper-half bytes. `semantic_wire_scalar_full_width_round_trips` also asserts the nine-byte width and required zero sign byte. |
| `negative_small_is_refused` | The generated property sends negative `i64` values through the scalar decoder and request parser. It requires `IntegerRange` and one decoding work unit. |

`encoded_width`, `decode_encode_be`, and `encode_decode_be` are proof-local byte lemmas.
The scalar properties exercise their eight-byte payload instance through production encoding and decoding.
The generated codec property also tests arbitrary byte vectors, altered signs, truncated bytes, redundant leading bytes, trailing bytes, and small values in big-integer envelopes.
Each case checks actual request acceptance against the independent canonical-value oracle.
The subject and reply channel must retain their exact values.
Decoding must consume at most ten work units.

`full_unsigned_bounds_preserve_finite_search_and_funding_refusal` runs the actual explorer with bounds `2`, `2^63`, and `u64::MAX`.
Each funded run executes one host communication and returns the same public trace and terminal state fingerprint.
Each zero-budget run returns `OutOfPhlogistons`, with no successful or truncated branch and no completed transition.
`semantic_wire_scalar_preserves_limits_and_cancellation` checks exact resource refusal and cancellation.
The scalar round-trip and refusal examples also check exact allowance, oversized input, and bounded decoding work.
These tests establish resource behavior for these cases. The two integer models do not prove resource settlement.
The separate `ChargeSettlement` laws above cover the service's communication-charge boundary.

Both models passed Rocq compilation and kernel checking before the new Rust properties.
The added depth theorem also passed compilation and kernel checking before its implementation property.
The focused run passed all 14 source, wire, depth, and finite-search tests.
The generated codec property passed again after adding the negative-small-integer cases.

## Boundary property contract

These generated families exercise the existing implementation without adding a parser, evaluator, or publication path.
Each case uses the installed Regex fixture or the existing typed trace and RSpace fixtures.

| Property | Generated inputs | Required behavior |
|---|---|---|
| `generated_retained_resume_rechecks_live_owner_without_an_extra_charge` | 32 host values, random seeds, and revocation choices | Live owners retain the host edge and complete the guest edge. Revoked owners cannot resume. Neither guest resume nor host-only refusal adds a charge. |
| `generated_delivery_preserves_complete_rosters_and_refuses_late_invalid_leaves` | 128 nonempty rosters, values, refusal kinds, and success/truncation locations | Every complete path remains in its PathMap. Permutation preserves delivery. A late invalid leaf refuses the entire delivery. |
| `generated_installed_publication_checks_live_owner_at_the_rspace_commit` | 32 native Scalar values, seeds, receiver states, and revocation choices | The live producer stores or dispatches exactly one two-payload reply. Revocation before commit prevents all publication and receiver execution. |
| `generated_post_comm_refusal_settles_before_exposing_any_outcome` | 32 execution seeds and host capacities | A provider refusal retains the actual committed COMM receipt. Insufficient settlement withholds the outcome and charges only the affordable prefix. |

The delivery property checks terminal mismatch, retained cost authority, and unreifiable system continuations.
Each invalid leaf follows valid leaves, so an implementation that returns an earlier successful prefix fails the property.
The publication property calls `LookaheadEngine::publish_response`, `Publisher`, `ContractCall`, and the real RSpace commit guard.
A waiting receiver records each received datum through the normal dispatcher.
The property also checks the resting-datum route and all lookahead report channels after refusal.

Revocation occurs before the first guarded commit.
This property does not establish concurrent atomicity across the reply and later report publications.

`generated_post_comm_refusal_settles_before_exposing_any_outcome` complements `comm_settlement_charges_exact_affordable_prefix`.
The former preserves the receipt from an actual sandbox COMM through provider refusal.
The latter checks 128 independent count and capacity combinations against the settlement loop.
Neither property treats guest logical work as a host COMM charge.
The post-COMM fixture supplies a controlled provider refusal.
The retained-resume property separately checks revocation of an actual installed owner.

The installed provider has no caller cancellation input.
Its `metered` method supplies `never_cancelled` to the existing codec boundary.
`cancellation_at_any_stage_prevents_publication` exercises the cancellable semantic-service candidate preparation function.
`insufficient_shared_budget_never_returns_a_prefix` checks work and byte exhaustion at that same function.
These properties establish the helper contract, not externally cancellable installed lookahead.

`semantic_service_preparation_preserves_wire_prefixes_and_delays_publication` checks actual installed preparation, late work/byte exhaustion, cancellation, and revocation before commit.
`semantic_service_pairs_whole_receipts_and_never_returns_a_partial_prefix` checks complete receipt transport and refusal under insufficient limits or cancellation.
Both tests are complementary examples with fixed boundary cases.

`semantic_wire_scalar_preserves_limits_and_cancellation` separately checks the scalar codec boundary.
The provider-refusal properties establish that an error cannot become a complete search result.

The focused speculation run passed all 110 tests.
The supporting staging, semantic-service, and scalar-codec runs passed ten tests.
These runs used `cargo test --locked -p rholang-runtime --no-default-features --features rholang-runtime --lib` with the corresponding test filters.

## Evidence ledger

The [evidence manifest](installed-lookahead-demo-proof-property-evidence.json) records the source hashes, formal declaration inventory, and passing test receipts.
Its Rust source revision is `8ed311239da464c195258fdc969def90632cbafa`.
The manifest includes each executed test name, so an empty test selection cannot satisfy this record.

| Model | Mapped declarations | Evidence |
|---|---:|---|
| `InstalledLookaheadEveryTrace` | 57 | Current source matches the compiled and independently kernel-checked closure. |
| `LookaheadTraceDelivery` | 15 | Current source matches the same verified closure. |
| `LookaheadUnsignedBound` | 11 | Current source matches the prior compiled and kernel-checked source. The source and wire properties passed again. |
| `SemanticWireScalar` | 8 | Current source matches the prior compiled and kernel-checked source. Canonical encoding, limits, and cancellation checks pass. |
| Total | 91 | Every declaration appears in the correspondence sections above. |

The current verification runs passed 124 tests with no failures or ignored tests.
They comprise 110 speculation tests, ten semantic-service and codec checks, and four source and scalar checks.
The test command uses `--locked`, `--no-default-features`, `--features rholang-runtime`, and `--lib` for package `rholang-runtime`.
The evidence manifest records the test filters and exact local log hashes.
The logs reside under `f1r3node-rust-f1r3lang/target/verification/resume-253006b4/logs` in the integration workspace.

The assumptions audit queries 133 declarations from `InstalledLookaheadEveryTrace` and 31 from `LookaheadTraceDelivery`.
These 164 queries include definitions, inductives, and other declarations in addition to theorem, lemma, and example statements.
The six dependency modules compile as part of the closure. They do not account for the additional query count.
`CompleteRoster`, the pure-step condition, and `HostChecker` remain theorem hypotheses.
Kernel verification does not replace the concrete implementation properties or extend their tested domain.

## Verification boundary

The property names above identify runnable tests.
Their passing results establish the stated cases, not completion of the campaign.
The full unsigned-bound checks described above have passed.
The boundary families above cover generated revocation, delivery, publication, and settlement cases.
Cancellation evidence applies only to the callable codec and semantic-service boundaries described above.

Broader obligations include multiple guest slots, unrestricted enumeration completeness, host-store transport, full receipt/work refinement, and cross-language authority policy.
Those obligations retain their separate proofs and implementation tasks.
The boundary properties reuse the existing parser, matcher, automata, and rewrite relations.
