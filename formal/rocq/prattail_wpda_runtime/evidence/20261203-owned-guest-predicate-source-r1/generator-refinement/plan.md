# Task 14788: required Guard field in depth-zero generation

Status: root approved the prior reuse and the bounded draft. No build or proof run occurred.

## Cause

`Guarded . ?guard:Guard |- "guard" "(" guard ")" : Expr` has one physical predicate field.
The AST generator emits `Expr::Guarded(BehavioralPred)` from that field.
The legacy `GrammarRule.items` list omits GuardBody parameters.

Both depth-zero generators first call `capture_only_construction`.
That helper rejects every required `FieldSlotSource::Param`, including GuardBody.
The later legacy item count is zero, so both generators incorrectly emit `Expr::Guarded` without its field.

Exact source points:

- `macros/src/gen/term_gen/mod.rs:332`: the helper rejects the required GuardBody slot.
- `macros/src/gen/term_gen/exhaustive.rs:205,281`: the shared helper precedes the incorrect nullary fallback.
- `macros/src/gen/term_gen/random.rs:148,200`: the same sequence causes the random-generation defect.
- `macros/src/gen/generatability.rs:553`: depth-zero classification precedes the mandatory-guard gap.

This is a source generator defect. The guest/predicate fixture exposes it without changing the AST contract.

## Existing positive worker

The tape generator already supplies `mettail_runtime::BehavioralPred::Top` for an unspecified required Guard field.
Its regular-field branch is `macros/src/gen/test_gen/strategies.rs:1343`.
Its pre-scope branch is `strategies.rs:1589`.
Its existing `pre_scope_optional_pred_tape_builds_both_arms` control checks both required Top and Optional presence.

Top is an existing valid predicate value. This repair does not evaluate a predicate or enumerate all predicates.
The term generators already use one fixed representative for captures and None for Optional fields.

## Smallest source correction

Change only the shared helpers in `macros/src/gen/term_gen/mod.rs`:

1. Add the required GuardBody case to `fixed_field_value`, using the existing Top expression.
2. Allow that exact parameter kind through `capture_only_construction`'s fixed-field eligibility check.
3. Let `required_field_categories` omit that fixed GuardBody from recursive term-category requests.
4. Keep the original ordered layout loop, error handling, and constructor assembly.

The third step preserves the existing interleaved-capture capability check.
That check calls `complete_term_layout` before either emitter runs.
Without the third step, a Guard field with token siblings still fails that check.
GuardBody contributes one fixed physical value but no recursively sampled term category.
The existing recursive `term_guard_slot_gap` remains active. No capability gate is bypassed.

The Optional check remains first and returns None without sampling its child.
Every required Guard occurrence receives one Top in its original physical position.
Token and guest captures retain their existing samplers and errors.
The two generators reach the same shared helper without changing their fallback or selection logic.

This change does not skip the Guarded constructor, disable generation, change the fixture, or edit generated target files.
The existing recursive mandatory-guard capability boundary remains unchanged.
No new predicate sampler, generator, parser, or evaluator is required.

## Prior proof reuse

The inspected model hashes match the existing receipts exactly.
`RewriteVariantFieldLayout.v` SHA256 is `8031763e5d6f36cabc9b2586a5924445458adadc4869e964638e28c0dbec7340`.
Its `slot_info` already maps `SGuardBody` to the predicate field and preserves Optional state.
Reuse `complete_metadata_projection_retains_each_exact_slot` and `metadata_projection_cannot_reorder_or_deduplicate_sources`.
Receipt: `formal/rocq/rewrite_extension/evidence/20261112-field-layout-consumers-r1/restored-consumers-proof-before-rust.json`.

`RewriteFieldSamplingDispatch.v` SHA256 is `d7727aad3a1538a3bf3c9095db61e7bef655ad07621748f367529c1f436fd477`.
Reuse `optional_dispatch_preserves_position_without_sampling` and `required_dispatch_retains_the_exact_original_call`.
The existing ParameterSource carries the original guard identity and category. No new model source kind is needed.
Receipt: `formal/rocq/rewrite_extension/evidence/20261112-indexed-scope-generation-r1/proof-before-rust.json`.

That receipt also pins `RewriteScopeActionAssociation.v` at SHA256 `b7fa5881fd38f13b9dce3bd643d0eb832be2104b93ddc86a4a0e1f186367c98a`.
Reuse `successful_assembly_preserves_the_supplied_layout_order` and `one_refused_field_prevents_publication_of_the_constructor`.

The source premise is exact: the added branch emits the existing tape generator's Top value for the original GuardBody slot.
The laws preserve the supplied sample and layout. They do not claim exhaustive predicate enumeration or prove generated Rust compilation.
The planned property and actual fixture compilation must establish those source connections.
No new theorem or proof run is necessary for this fixed-field dispatch instance.
The same source premise applies to the required-category projection because the original fixed-field branch supplies that value.

## Focused behavior coverage

Add one 64-case property beside the existing term_gen helper tests.
Use actual parsed declarations with required guards, repeated guard occurrences, token captures, and nested Optional groups.
Independently expect one Top per required guard, the existing capture sample per capture, and None per Optional physical slot.
Compare the shared expression and both generators with that exact ordered constructor expression.
Check zero-field and ordinary sampled-field controls to exclude accidental broad admission.

Keep all three 14788 integration properties unchanged. Their compiled macro fixture exercises both generated modules.
Keep the existing physical exhaustive/random generation controls and capture-refusal control.
The tracker owns the two separate test-only compiler corrections.
