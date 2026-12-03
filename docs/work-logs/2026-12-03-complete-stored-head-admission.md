# Task 14783: complete stored-head admission

Status: the two local guard laws passed. Rust implementation remains pending. The complete payload prerequisite remains under root review.

## Representation and source authority

Use `TheorySemanticImageV1.stored_layouts` without another table or identifier type. Its vector position is the layout identity. Each row retains its exact origin, occurrence, result sort, and ordered physical fields.

Extend the existing `ReflectedStoredField` and `StoredFieldHead` workers with an outer-layout head and an explicit Optional presence head. Preserve existing Scope and Bound bytes. Reuse existing canonical decimal and word helpers for the added branches. The public outer label carries the layout index. The kernel outer head also carries the expected nominal result sort. An absent Optional has zero children. A present Optional has one child. A required field has no Optional wrapper.

`InstalledFltBindings` must compare an image row with its actual selected alternative. Compare origin, occurrence, engine coordinates, field order, field kinds, and nominal annotations. Use the retained 14780 plan and the 14781 source table. Do not compare only a tag or constructor name. Different valid alternatives retain different layout indices and physical orders.

## Physical admission and semantic matching

Physical admission visits every field. Extend the existing pending obligation with a discriminator for nominal terms and layout fields. A layout-field obligation retains layout index, slot, presence/value phase, class, and current frame. Include that complete identity in any visited key. Auxiliary fields retain `nominal_sort: None`. Do not use a sentinel sort.

The outer branch checks exact table lookup, result sort, and physical width. Each field branch checks its recorded slot and kind. Optional presence changes neither the frame nor the field position. Only the existing Scope-body branch adds a frame. Reuse its exact Function, multiplicity, arity, Bound-depth, and Bound-slot checks.

Semantic matching is a separate observation of the same stored graph. An authored row exposes its declared constructor only when all associated semantic arguments are present. Gather arguments by `argument_ordinal`. Check complete domain coverage, exact declared sorts, and exact value agreement for repeated ordinals. This establishes the existing `ConsistentArgumentValues` premise. An absent associated Optional cannot supply that premise. Preserve stored admission without claiming ordinary constructor projection for that value.

Keep the original physical `HornTermRef::Ground` in each projected view. For `C(f) -> D(f)`, constructor matching sees C and its complete semantic arguments. Substitution and materialization forward the original stored f class. They do not rebuild f from projected fields. Generated Lam, MLam, Apply, and MApply retain their distinct outer heads and remain inert here.

For two ground operands involving a stored outer head, compare the complete physical keys before projection can erase auxiliary fields. Use the existing `exact_ground_key`. `ContentKey::eq` compares bytes after its length and fingerprint checks. This is not digest-only equality and does not depend on a preexisting cache entry. A stored outer and an ordinary ground constructor retain distinct exact representations. Clause constructor matching still uses the complete semantic projection. Leave ordinary ground matching unchanged.

## Exact consumer edits

1. Extend `rholang-codegen/src/reflected_codec.rs` at `ReflectedStoredField`, `stored_field`, label encode/decode, marker checking, and existing positional assembly. Keep owner checks and native scalar codecs.
2. Extend `dovetail-runtime/src/semantic_transition_kernel.rs` at `StoredFieldHead` encode/decode/sizing and `HornEvaluator::validate_ground_term`. Use the existing stack and complete-context cache.
3. Extend `HornEvaluator::view_ground` with complete authored argument projection and distinct generated/incomplete stored observation. Add the stored-ground equality branch in `unify_all` before application projection loses physical fields.
4. Preserve the Ground fast paths in `ground_virtual_term` and `materialize_horn_substitution`. Verify these paths still forward the exact class. They need no reconstruction worker.
5. Extend `rholang-runtime/src/installed_flt.rs` at binding validation, `OccurrenceTask`, and `to_kernel_at_sort`. Add layout/field tasks to the existing occurrence stack. Keep the ordinary `whole` gate and insertion body.
6. Continue through `validate_ground_term_accounted` after structural admission. Preserve absolute cumulative work, byte/node limits, cancellation, and atomic refusal.

Do not change collection application, comprehension, beta, or shift workers. Do not add a new Horn term family or a second conversion path.

## Minimal formal gate

`formal/rocq/rewrite_extension/theories/CompleteStoredHeadAdmission.v` contains only two new inversion laws. Successful outer checking selects the exact table row, result sort, and width. Successful field checking selects the exact row and slot, preserves metadata and frame, and accepts only the declared presence and kind.

Existing laws already cover Optional framing, Scope/Bound closure, ordered traversal, late refusal, and complete semantic argument values. Do not reprove those conclusions. The new local model does not prove a serializer or a traversal controller.

Source review must connect the field-obligation discriminator to the complete visited key. The existing `skipped_visit_requires_the_complete_context` cannot justify a key that omits a layout, slot, or phase. The local proof retains those coordinates. No partial field result can become an admitted input before the existing worklist completes.

## Three finite properties

- `generated_complete_stored_heads_preserve_layout_and_presence`: check exact outer and Optional framing, owner, width, markers, legacy Scope/Bound stability, and different layout identities. Include alternatives with equal semantic mappings but different physical orders.
- `generated_complete_stored_adoption_preserves_nominal_fields`: compare full copied fields and exact keys. Include Text captures, present/absent Optional fields, nested Scope/Bound, empty and multiple scopes, and ordered empty/repeated MApply arguments. Check complete C(f)-to-D(f) forwarding and repeated argument agreement.
- `generated_complete_stored_adoption_refuses_late_mismatch`: change a final field kind, nominal sort, layout reference, presence width, marker, or Bound coordinate. Check exact limits, one-under limits, and observed cancellation. Every failure returns no admitted input.

Keep the existing 14734 codec, 14745 kernel, and 14746 copied-adoption controls. Existing `generated_source_argument_coordinates` covers reordered/repeated whole arguments, disagreement refusal, and physical inverse order. It does not establish new Optional or auxiliary admission.

## Explicit remaining producer and payload limits

The inspected path has no lossless GuestBody or predicate codec. `RuntimeSourcePayload` has no GuestBody or predicate variant. The retained owned provider refuses these action kinds. The original typed lowering uses `FieldOpaque`, and guest reflection explicitly refuses a lossless Debug inverse. The guest parse-and-reflect helper reparses source and is not a stored-payload codec.

Do not represent these payloads as Text, Debug strings, or invented nominal sorts. This is an unmet complete-carrier premise, shared with the 14785 plan. The three properties cannot claim complete GuestBody/predicate coverage until that existing-parent requirement has a concrete faithful path. Live MLam production is also a 14785 limitation, while 14783 can admit copied MLam layouts.

## Stop condition

The local proof must pass before Rust. Root must resolve the explicit payload premise before the complete implementation can proceed. Complete 14783 only after its actual codec branches and physical obligations cover every admitted field kind. The copied admission properties must pass without changing ordinary Optional-absence semantics. Live source publication remains 14785. No task or status change is part of this plan.

## Proof and source correspondence

The checked local model introduces no traversal, byte codec, argument projection, or allocation model.

`check_outer` performs the new indexed image lookup and exact result/width guards. `check_field` performs the indexed slot lookup and required/present/absent kind guards. The result keeps the original metadata and current frame. These checks do not assume an already validated result roster.

The two theorem statements expose these exact facts. Their immediate refusal consequences cover missing rows, missing slots, wrong widths, wrong kinds, and invalid presence forms. A late refusal prevents publication through the existing checked traversal and worklist completion laws. No new ordered fold is needed.

The source table validator supplies origin authority, contiguous slots, and field-to-nominal compatibility. This local model does not reprove those source checks. Scope and Bound bodies use the existing `InstalledStoredFieldTransport` checks after the local field check.

Optional framing reuse has a precise limit. `RewriteOptionalScopeCodec` proves distinct presence and exact payload framing for its existing canonical Scope codec. It does not directly prove a new reflected-label byte format. Reuse the existing primitive encoders and check the finite new decoder branches against them. Do not claim that the old tag 14 is the new reflected label or stored-operator tag.

`StoredFieldValidationWorklist` requires complete context identity for skipped visits. The implementation must preserve class, obligation discriminator, layout, slot, phase, and frame wherever they apply. Its existing Scope branch still receives the actual nominal sort. The new local result records the table coordinates needed for this source correspondence.

`ConsistentArgumentValues` is an admission premise, not an inference from equal widths. The source projection must check every associated value, complete semantic coverage, exact sorts, and repeated-value agreement. The existing absence theorem prevents an absent associated field from satisfying this premise.

The physical graph remains the equality and substitution object. Existing Ground fast paths retain that graph. The semantic constructor view does not replace physical storage. No theorem in this draft claims a GuestBody or predicate payload codec.

The isolated check used only this local module and its assumptions file with Stdlib under the existing capped proof recipe. Do not restore the old proof closure merely to recheck two new guards. Keep prior source and receipt hashes in the reuse map.

The reviewed plan is progress 31755. This package preserves the approved model definitions and two theorem statements. It adds no theorem or proof dependency.

## Coordinated payload prerequisite

The bounded proposal is `NODE/target/scratch/14785-live-source-publication/payload-prerequisite.md`. Root has not approved its record relocation or decider extension trait.

The proposal retains the original four guest capture records and four passive predicate types. Old import paths remain reexports. The guest record retains selector identity, source ranges, holes, and ordered pieces. Predicate records retain original variants and ordered arguments.

The proposed storage path uses existing scalar codecs and positional assembly with exact record tags and widths. A local record inverse and source-record correspondence must precede that change. These are payload prerequisites, not additional statements in the two-law guard model.

The 14783 implementation must consume the approved exact payload observation when available. It must not replace GuestBody or Predicate with Text or silently exclude those declared fields.

## Checked local gate

The first proof attempt passed before Rust on December 3, 2026. Both laws compiled, both assumption reports were closed, and the independent kernel check passed. The command took 6.904 seconds under 512 MiB with swap disabled.

Receipt: `formal/rocq/rewrite_extension/evidence/20261203-complete-stored-head-r1/proof-before-rust.json`. Receipt SHA256: `1601608b35e40d6948e0ebe3b72d85ff985a693f355814cda699e39bc1401a40`. Model SHA256: `887993792eb95a4baec80def24467cdb0fd9241b48359600d5255781b9b3f366`.

The receipt and input manifest remain immutable. They retain the exact reviewed map and work-log snapshots from before the check. This result update does not replace those input hashes.

The result covers the table and field guards only. The existing payload prerequisite remains explicit. No Rust, GuestBody codec, predicate codec, or live publication result is claimed.
