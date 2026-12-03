# Task 14788 prior-verification package

The prior proof gate passed on attempt 2. Rust implementation and behavior checks remain pending.
Scheduler revision 3366 admitted the claim for `codex-m1-body-finder` with a 24-hour lease.
Task 14787 is complete at `6314fe64ae34581ff6f6998f1ee7d0952c7290e1`.

## Exact source connection

The generated action already converts `ActionArg::GuestBody` through `FltNode::from_structural_parts`.
The helper in `macros/src/gen/runtime/wpda_codegen/binder.rs::flt_node_from_guest_body` copies every field in order.
Its only scalar conversions wrap hole IDs and copy range endpoints.
`FltNode::from_structural_parts` interns the selector before bounds computation and validation.
This order also applies when bounds computation or validation fails. Source refusal does not roll back that interner effect.

The owned engine rejects guard parameters and leading guest descriptors before action execution.
Its binder worker also rejects guest and guard positions.
Connect the existing `position_guest_body`, `position_guard`, `singleton_guest_body`, and `push_guest_body` workers at their corresponding sites.
The original walker continues to call `try_assemble_guest_body` and the original predicate parser.
Remove a guard only when its corresponding dispatch and source action are complete.

The retained provider currently admits only Term, Binder, Text, and Collection source leaves.
Extend that exact classifier and `execute_retained` with GuestBody and Predicate payloads.
Keep the original selected paths, Optional presence, raw input paths, and reduction fields.
The new payload kinds use the same source graph. They do not create a second descendant tree.

## Original validation worker

Runtime `FltHole` uses `FltHoleId`. Shared `GuestBodyHole` uses `u32`.
Their records cannot become aliases without changing existing APIs.
Use one borrowed structural record reader for the unchanged validation body.
Each reader supplies the existing strings and exact ordered hole and piece observations.
The projections wrap only IDs and copy only scalar ranges. They allocate no second payload record.

Move only `FltHoleId`, `FltSourceRange`, `FltTemplateBounds`, and `FltTemplateError` where the shared worker needs their identities.
Reexport those types at their existing runtime paths.
Keep FltNode, FltPolarity, ScopedFltTemplate, and OrdVar in runtime.
The shared worker retains the existing `valid_identifier`, `structural_bounds`, and `validate` order and diagnostics.
FltNode and GuestBodyData call this same worker through their exact borrowed observations.
The owned action calls the original interner once before bounds computation and validation.

Before application, retain a source comparison for each moved operation and both record projections.
The local model parameterizes these original workers. It does not prove their internals or assume that validation always succeeds.

## Source and event contract

Add two cases to `RuntimeSourcePayload`:

- `GuestBody` retains the existing shared capture, the actual selector variable, and the computed bounds.
- `Predicate` retains the existing shared BehavioralPred value.

Use shared ownership for both payloads. Preserve exact field order and every source position.
The selected guest event borrows the capture and bounds. It exposes the selector after the existing lexical-frame close operation.
The selector has no CategoryId or TheorySortId. A category-free observation distinguishes the existing free and bound variable forms.
The predicate event borrows the original predicate. Its close operation remains the existing no-op.
No event reconstructs FltNode or Moniker identities from stored IDs.

Extend the existing `ReductionInputRef` dispatch for these exact source payloads.
Keep Optional absence distinct from an invalid path or a wrong payload kind.
Preserve raw versus selected projection roles. Do not copy complete raw trees or invoke a native callback again.
The existing constructor publication point remains after complete field preparation and the original reduction result.

Extend the existing exact-event equality/hash and mixed source heap/drop workers with the complete payloads.
Use the original BehavioralPred lifecycle operations. Count shared payload storage once per owner traversal.
Do not use pointer identity as payload equality. Do not introduce a semantic key from display text.
Portable artifact encoding and the original semantic-key availability policy remain separate from this source observation.

## Prior proof boundary

`prior-reuse.json` pins 14 current source files and five model sources.
FltSelectorBinding, OwnedActionSourceRetention, and AccountedRuntimeSourceView match their retained receipt hashes.
GuestModeDescriptorProjection has a matching input-hash record. That record does not establish a proof pass.
RholangFltTransport has no bound pass receipt in this bounded inspection.
Attempt 2 now binds the eleven listed original statements. The prior receipt limits remain in the original evidence.

The revised model contains one composition claim in `OwnedGuestPredicateSource.v`. The compiler and kernel checker accepted that claim.
It imports the existing retention and selector-close models.
The claim connects an exact retained capture and original constructor result to the selected selector-close event.
It defines no new capture record, validator, stateful constructor, predicate operation, or admission Boolean.
`law-audit.md` maps all nine first-draft claims to their exact existing replacements.

`source-correspondence.json` pins actual original source order and 17 scalar projections.
The source check includes validation's second bounds computation.
Both proposed borrowed projections still require comparison before the Rust patch can pass review.
The independent constructor property must compare actual results, errors, and interner effects.
A generic original-operation premise alone does not establish those runtime facts.

OwnedActionSourceRetention supplies state/result preservation, exact lookup, Optional absence, order, multiplicity, and complete-publication refusal.
FltSelectorBinding supplies selector-only close and unchanged payload measures for each existing lexical frame operation.
AccountedRuntimeSourceView supplies the unchanged worklist, first-refusal, and fused-view contracts.
Its opaque record observation supports the control proof. The new composition and original predicate value supply exact content.
No new Boolean admission theorem is needed.

The bounded runner pins the complete eight-model project closure and its toolchain.
Five existing models support the local composition. Three bind the two incomplete original receipt statuses.
The runner compiles those unchanged sources in an isolated directory, then checks one new and eleven selected original statements.
Attempt 2 passed under 512 MiB with no swap in 20.539 seconds. The assumptions check accepted twelve closed statements.

## Three properties

1. `generated_owned_guest_source_matches_original_capture` uses actual walker captures and the generated FltNode constructor oracle.
   Check complete fields, repeated holes, exact ranges, source position, selector identity, and nested selector closing.
   Include malformed source records and the original first error. Check interner count and state on success and refusal.
2. `generated_owned_predicate_source_preserves_original_payload` covers every BehavioralPred, PredArg, QuantifiedDomain, and Quantifier case.
   Compare the retained event with the original value. Check the original no-op close, equality, hash, and clone/drop behavior.
   Reuse the existing lifecycle oracle and its depth control. Do not add another recursive evaluator.
3. `generated_owned_payload_dispatch_preserves_refusal_boundaries` uses actual binder, leading-guest, guard, and Optional dispatch.
   Check present/absent Optional states, wrong kinds, missing paths, and no partial source publication.
   Exercise every observed admission cut, exact limits, one-under limits, and fused refusal through the existing accounted view.

Each property has 64 cases. Existing source, carrier, and generated dispatch controls remain required.
The property map separates existing proof reuse, the local unrun model, and source premises.
No property compares two calls to the same new worker as its only oracle.

## Finite implementation roster after review and proof

- `grammar-core/src/guest_body.rs` and one shared validation module: original borrowed validation worker and passive validation types.
- `runtime/src/flt_node.rs` and runtime exports: exact reader, original worker calls, and old-path reexports.
- `prattail/src/wpda_owned/engine.rs` and `engine/binder.rs`: original guest/guard transition dispatch.
- `prattail/src/wpda_owned/actions/provider/retained.rs`: original payload construction, exact paths, and source attachment.
- `grammar-core/src/runtime_source.rs`, `runtime_source/view.rs`, and `dynamic.rs`: complete payload observations and existing lifecycle/equality cases.
- Focused action/view tests and the existing macro fixture: three properties with independent original oracles.

Task 14783 owns record framing and stored-field admission. Task 14785 owns live source publication through Par assembly.
This component adds neither codec work nor evaluator work. The separate live MLam producer requirement remains open.

## Prior gate result

The result contains one new composition theorem and eleven original statements. It does not add twelve new laws.
Attempt 1 compiled all eight dependencies, then failed because the model omitted the existing MonikerLeafOperations import.
The correction changed that import and its hash references only. The theorem body and assumptions did not change.
The evidence retains both attempts, all logs, and the exact first-attempt model and manifests.
The final receipt is `formal/rocq/prattail_wpda_runtime/evidence/20261203-owned-guest-predicate-source-r1/proof-before-rust.json`.
The model SHA256 is `d1f14ab6691f0cdbd2b71a6dd172878f9d944af64971682b3d6612e4819936a0`.
Both borrowed scalar projections still require source comparison with the original worker before the Rust draft can pass review.
