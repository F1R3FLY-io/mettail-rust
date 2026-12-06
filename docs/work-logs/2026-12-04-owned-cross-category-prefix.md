# Owned cross-category unary dispatch

Task: 14800, `mettail-m1-owned-cross-category-prefix`.
Owner: `codex-m1-cross-category-unary`.
Status: all eight component tests passed across the retained and corrected runs. The shared host control also passed.

## Diagnosis

The three R4 failures expose an existing owned-engine dispatch gap. They are not a task 14799 token-metadata regression.
The failing fixture declares `Named(name: Name)` in result category `Expr`, with syntax `"named" name`.
Its `Expr` roster starts with `Atom`, `Other`, and `Named`. Thus the rejected coordinates are category 0, rule 2.

`complete_value` retains this declaration at `rholang-runtime/src/installed_flt/complete_stored_tests.rs:151`.
The original classifier recognizes this exact two-item, one-parameter, different-category form at `prattail/src/wpda_rule_analysis/atomic.rs:190`.
`prefix_bucket.rs:265` emits `CrossCatPrefixUnary { rule_idx, source_src_idx, operand_bp }` using the original source-category lookup and prefix binding power.
The authored action observer already produces one exact `Term(Name)` input at `authored_action.rs:335`.
The owned provider already admits this ordinary one-input reduction at `actions/provider.rs:362`.

`OwnedWpdaEngine::new` rejects the descriptor at `wpda_owned/engine.rs:513` before the walker starts.
The same refusal exists in committed HEAD. Task 14799 changed no engine, descriptor, action, or transition body.
Its complete token table permits this fixture to reach the preexisting refusal.

The original generated parser supports this descriptor on all required routes:

- `macros/src/gen/runtime/wpda_codegen/prefix.rs:2098` calls `singleton_crosscat_unary`.
- The fork branch at `prefix.rs:2456` calls `push_crosscat_unary` at the original declaration ordinal.
- `kind_dispatch.rs:2012` emits `LexAltRuleKind::CrossCatPrefixUnary` with the same source category and operand binding power.
- `kind_dispatch.rs:1259` includes the trigger in the non-atom prefix predicate.
- `semantic_actions.rs:825` uses the original one-child cross-category wrapper action.

The shared transition workers already preserve the result return marker, caller floor, source floor, trigger-only consumption, weight, and branch action.
The existing lexical fork worker handles both primary and secondary cross-category unary alternatives.
The existing owned `CrossCatDelegate` state dispatch already calls the original control worker.

## Minimal component

Task 14800 is the finite owned-engine dispatch prerequisite under parent 14785. Task 14792 depends on its completion.
Task 14799 remains independently complete.
The engine connection changes `prattail/src/wpda_owned/engine.rs`. The R7 correction also changes one callback in `prattail/src/wpda_rule_analysis/authored_prefix.rs`.

1. Include `CrossCatPrefixUnary` in the existing represented-row and fork-ordinal registration.
2. Admit that descriptor after the existing complete action and descriptor checks.
3. Call `singleton_crosscat_unary` in the existing singleton dispatcher.
4. Call `push_crosscat_unary` in the existing fork dispatcher, including structural-opener unions.
5. Emit the existing lexical-alternative descriptor from `lexical_prefix`.
6. Include this descriptor in the existing non-atom trigger predicate using the borrowed descriptor metadata.

Use the descriptor's exact category, rule, source, and operand binding power at every call.
Keep original bucket order, duplicate branches, static ordinals, and callback order.
Do not substitute the caller floor for the operand floor.
Do not add a classifier, parser, transition body, action implementation, persistent routing table, or fallback.
Other cross-category LHS/operator refusals remain outside this component.
The existing action and routing admission remains cumulative. Any added storage must have an explicit existing admission charge.
The proposed borrowed-descriptor connection adds no stored rows or payload copies.

## Prior proof correspondence

The exact current descriptor and bucket models match the archived checked source/object inventory.
`OriginalPrefixBucketDriverProjection.complete_original_driver_source_projection` preserves the source lookup, prefix binding power, complete ordered buckets, and descriptor payload.
`AtomicPrefixDescriptorProjection.descriptor_identity` and `descriptor_composition` retain the unary descriptor's rule/source/floor fields.
`UnifiedPrefixDescriptorProjection.finite_bucket_sequence_preserves_maps_order_and_events` preserves branch order and duplicates.
Its `member_observation_preserves_static_position_and_tag` supplies the static ordinal premise.

`TransitionBodyRelocation.original_body_is_called_unchanged` and `equal_observations_preserve_complete_output` apply to the unchanged shared transition calls.
`relocation_preserves_order_and_duplicates` applies to the existing ordered fork fold.
These laws require actual Rust argument and callback correspondence. They do not prove an arbitrary new dispatcher.
The canonical binder-dispatch receipt also checked the unchanged transition model as a dependency.

`OwnedActionAdapter.owned_reduction_calls_the_original_composition` and `argument_projection_preserves_each_position` cover the unchanged one-child reduction.
The current atomic model differs from its archived source only in a proof-pattern adjustment for an added syntax constructor.
The cross-category definitions and theorem statements are unchanged. The archived object is not evidence for the entire current file.
The source classifier is not changed by this plan, so no replacement atomic-classifier proof is needed.

No new theorem is currently necessary. Gate 32083 reviewed the exact existing calls and descriptor fields before this Rust draft.
If implementation requires a new transition, action, policy table, or reordered observation, stop and return that precise gap for review.

## Focused behavior coverage

Use the existing generated/owned engine parity fixture helpers and the original generated engine as an independent oracle.
Keep the publication fixture and all its assertions unchanged.

1. A 64-case property compares singleton, shared-prefix fork, and structural-opener-union routes, including original static ordinals and exact returned action data.
2. A 64-case property compares primary and secondary lexical alternatives, distinct source/result categories, explicit/default operand floors, complete values, weights, and spans.
3. Extend an existing admission control with missing action, wrong category, and exact/one-under capacity refusal. Retain unrelated unsupported-row refusal.

Reuse the five existing `cross_category_prefix_frame` tests for generated floor and grouping behavior.
Rerun the three unchanged publication properties that stopped at this preparation error.
Their later behavior is not claimed until those tests finish.

The historical five-test receipt is behavior evidence for the original generated worker, not evidence that the owned connection already works.
`source-reuse.json` pins the model, receipt, implementation, fixture, and R4 failure sources inspected for this plan.

## Applied correspondence

The applied engine connects all six reviewed sites. It adds no routing field, table, transition worker, or action implementation.
The existing borrowed bucket scan supplies the non-atom predicate. It performs no allocation or external callback.
The original worker receives the caller floor and operand floor as separate arguments.
The ordinary fork helper also serves structural-opener unions, so that connection uses the existing route order.

The test agent owns the separate parity and admission changes. The original five generated-parser controls remain required.
The scoped results below retain the original and corrected test receipts.

`reuse-before-rust.json` retains the reviewed model and receipt limits.
`source-correspondence.json` records the exact six source connections and unchanged bodies.
`implementation-source.json` pins the reviewed input and the formatted engine draft.

## R7 prefix-observation correction

The two parity properties found different operand floors: the owned descriptor supplied zero, while the original generated descriptor supplied two.
The authored prefix callback applied category-level ranking to the raw optional prefix annotation.
That conversion also changed an explicit value of 220 to ranked entry one.

Gate 32158 approved a direct source read in `TryPrefixBucketContext::try_explicit_prefix_bp`.
The callback now preserves the optional source value through the existing checked byte conversion.
It preserves absent annotations, explicit zero, explicit 220, and overflow refusal.
The separate ranked leading and infix paths remain unchanged.

The checked `OriginalPrefixBucketDriverProjection` laws retain this exact optional metadata before the original prefix worker.
The checked `TransitionBodyRelocation` law requires equal observations at the unchanged transition call.
No new proof or parser policy is required.
The R8 route property and the later corrected lexical property passed.

The `r7-prefix-observation/plan-before-edit.json` and `correction.json` records retain the reviewed source hashes, failed R7 receipt, and correction boundary.
The original proof inputs and R7 records remain unchanged.

## R8 lexical source correction

The original and owned engines return the same complete action before the failed assertion.
The fixture uses `MultiTokenSource`, which gives every alternative the same next position.
Different `end_byte` values do not change that linear source contract.
The original lexical worker compares next positions and permits keyword dispatch when those positions match.

The reviewed test correction uses the existing `LatticeTokenSource` and `LexDag` records.
The fixed edge targets node one, and the identifier edge targets node two.
Each case orders the longer edge first and retains exact byte offsets and sibling indices.
A shorter identifier makes the fixed edge primary. A longer identifier makes the fixed edge secondary.

Every assertion, both primary positions, 64 cases, and the actual realization checks remain.
The existing transition correspondence laws apply because both engines receive the same original lattice observations.
No production change or new proof is required.
The corrected lexical property passed in the later shared run. The failed R8 receipt, log, and inputs remain unchanged.

The `r8-lattice-source/plan-before-edit.json`, `review-before-edit.json`, and `correction.json` records retain the exact source and proof correspondence.

R5 passed the five original generated-engine controls.
R7 passed the admission control and shared host control.
R8 passed the 64-case unary route property.
The later shared run passed the corrected 64-case lexical property.
R9, R10, and R11 stopped during compilation and executed no tests.
The earlier failed receipts and inputs remain unchanged.
The capture source is already committed at `90e9481365fb752b6267473ace0a09d9cbb02624`.
This completion stages only the remaining unary source connection and its evidence.

The scoped result is `formal/rocq/prattail_wpda_runtime/evidence/20261204-owned-cross-category-prefix-r1/result.json`.
The prior proof inputs and failed receipts remain unchanged.
