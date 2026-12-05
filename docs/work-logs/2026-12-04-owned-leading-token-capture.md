# Owned leading token capture connection

Task 14802 connects the existing leading token-capture descriptors to the owned engine.
Its public ID is `mettail-m1-owned-leading-token-capture`.
Parent 14785 and the dependent publication work remain open.

The three new cross-category controls failed before their assertions in R6.
`OwnedWpdaEngine::new` rejected both original Ident-capture rows with `borrowed lexical capture metadata`.
The fixture already supplied the complete descriptor, action, lexical, and syntax observations.
The production backend uses the same constructor.
The separate native collection observation failure belongs to task 14803.

The change connects five existing engine sites.
These sites register the original row, admit its descriptor, expose lexical metadata, and invoke the original singleton and bucket workers.
The new owned lexical variant retains the exact body index and token-family name.
Static and owned variants borrow those fields before the same original primary or secondary body runs.
The fixed-only primary-dispatch policy remains unchanged.

The original branch bodies retain every token lookup, weight call, state, action field, survivor update, and callback order.
The owned path retains the original rule order, duplicates, and fork ordinals.
The original named-family predicate still determines capture acceptance.
The existing binder worker consumes the remaining positions and completes capture-only rules at slot one.
No new parser, action provider, token classifier, or routing table is introduced.

Root approved gate 32116 before this Rust draft.
The [prior source review](../../formal/rocq/prattail_wpda_runtime/evidence/20261204-owned-leading-token-capture-r1/review/source-reuse.json) pins four unchanged models and their evidence.
`AtomicPrefixDescriptorProjection` preserves the exact capture fields.
`OriginalPrefixBucketDriverProjection` and `UnifiedPrefixDescriptorProjection` preserve the original producer, bucket order, and row positions.
`TransitionBodyRelocation` applies because both representations enter the same bodies with equal actual observations.

The historical archive supplies checked source and object hashes.
It does not supply recovered standalone kernel logs for every model.
The later binder-dispatch receipt separately compiles and kernel-checks the unchanged transition model.
No proof was rerun, and no new theorem is claimed.

The [source comparison](../../formal/rocq/prattail_wpda_runtime/evidence/20261204-owned-leading-token-capture-r1/source-comparison.json) passes eight literal comparisons.
The original primary and secondary capture bodies are byte-identical in both draft variants.
Both complete lexical files match their originals after removing only the two metadata projections.
The primary-dispatch methods remain byte-identical.
These source checks do not replace the Rust properties.

The [property map](../../formal/rocq/prattail_wpda_runtime/property-maps/OwnedLeadingTokenCapture.json) records two 64-case properties and one admission control.
The focused fixture uses leading Ident and declared-token captures without cross-category unary rules.
The properties compare original generated and owned parser results, lexical branches, actions, weights, and capture payloads.
They retain wrong-kind, missing-action, and exact versus one-under admission controls.
Root applied the integration patch after the gate review.
All three applied output hashes match the reviewed manifest.
R7 passed both 64-case capture properties and the shared host control.
The fixed admission control failed because its direct generated step enabled recovery.

The capture-only patch targets HEAD `43069b5099ae94696c29ae46dc252f6cab838112`.
The integration patch adds the same capture changes to the current engine with task 14800's unary changes.
Both patches passed `git apply --check` against their respective inputs.
Task 14800 retains its cross-category properties, primary-dispatch changes, and completion record.
The shared host extraction can accompany the first completion commit because the focused fixture reuses that unchanged host.

The [implementation manifest](../../formal/rocq/prattail_wpda_runtime/evidence/20261204-owned-leading-token-capture-r1/implementation-source.json) records both input and output hashes.
The evidence preserves the executed source-comparison script and the exact patches needed to reconstruct its inputs.
No MTL source, Git index, task status, or build output changed during this draft.

Root approved the test-only correction in review 32159.
The existing scoped guard sets recovery depth zero around the wrong-family loop.
This setting matches the original nonrecovering parser facade.
Every assertion, fixture row, production body, budget check, and missing-action check remains unchanged.
The [correction record](../../formal/rocq/prattail_wpda_runtime/evidence/20261204-owned-leading-token-capture-r1/recovery-context-r7/correction.json) retains the failed receipt and three reusable passes.
Only the corrected fixed control requires a rerun.
R8 passed the corrected fixed control. All three component tests and the shared host control now have passing scoped receipts.

R7 retains both 64-case property passes and the shared host pass.
R8 supplies only the corrected fixed-control pass.
R7 remains failed overall with nine passes and four failures.
The result records those unrelated outcomes separately.
R7 and R8 used the integration engine.
Capture-only staging reuses the recorded fixture and source correspondence.
No separate capture-only build is claimed.

The scoped result is `formal/rocq/prattail_wpda_runtime/evidence/20261204-owned-leading-token-capture-r1/result.json`.
The prior proof inputs and failed receipts remain unchanged.
