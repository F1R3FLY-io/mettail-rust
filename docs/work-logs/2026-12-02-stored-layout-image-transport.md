# Task14782: exact stored-layout image transport

The implementation carries exact source rows through existing images. All12 scoped tests and the affected-caller typecheck passed. The original plan and proof premises remain below.

## Source contract and versions

Consume `TheoryCoreV1.stored_layouts: Vec<StoredLayout<String, String>>` from14781. Project only nominal sort names and authored constructor names. Preserve all other fields, row order, alternative multiplicity, and optional engine coordinates. Preserve parserless generated rows, including MLam. Do not assign fabricated constructor or production IDs.

Use `StoredLayout<TheorySortId, TheoryConstructorId>` in `TheorySemanticImageV1`. The vector position is the layout index. It is separate from constructor IDs. Keep the shared field and origin types from14781. Do not create a second layout record.

Task14781 changes TheoryCore ABI/domain6 to7 and core-value schema8 to9. Task14782 changes Theory image ABI7 to8 and compiler ABI7 to8. Keep LanguageCore ABI/domain6, GrammarCore, primitive substrate1, and projected wrapper ABI1 unchanged. Keep the current image fingerprint domain. Its encoded header already commits the image and compiler versions. No old-version default or fallback is added.

`mettail-elab/src/core_value.rs::{encode_core, decode_language_core_value, decode_language_core_data_fragment}` already uses serde plus validation and exact re-encoding. These functions carry the source table without another translator. Test the new field through both existing source-value routes. Keep the schema change with14781.

## Minimal production edits

1. In `grammar-core/src/theory_image.rs`, add the table field and V8 constants. Add `compile_stored_layout_images` beside `compile_rewrite_registration_images`. Use `ImageSourceContext::new`, its sort lookup, and its existing constructor map. These maps enumerate the authoritative source vectors. Copy physical category IDs and source coordinates unchanged. Use checked conversions and fallible reservation.
2. Add `validate_stored_layouts` beside `validate_rewrite_registrations`. Compare the complete expected projection with every image row after checking equal counts. Call it from `TheorySemanticImageV1::validate`. Reuse14781 source validation for occurrence, production, authored rule, role recipe, selected slots, Function sorts, and associated ordinals. Do not reconstruct source layout selection here.
3. Extend the existing `TheoryImageAdmissionLimits` record with `max_stored_layouts` and `max_total_stored_fields`. Use the existing checked-total and enforce functions. These tables can have several alternatives per constructor and parserless rows, so constructor count is not their storage bound. Use existing default scales of one million rows and ten million fields. Add both fields to the limits fingerprint and move that policy domain from1 to2. No new budget type is needed.
4. In `validate_source`, check row count, total fields, referenced sorts, and checked wire coordinates before projection allocates. In `validate_image_totals` and `validate_resource_limits`, enforce the same row/field totals and existing aggregate sort-reference and encoded-byte limits. Count optional nominal sorts when present. Keep the existing count of constructor arguments separate. The new image rows contain scalar source coordinates and category IDs, not copied source-name strings.
5. In `grammar-core/src/theory_image_codec.rs`, append the stored-layout count and rows after rewrite registrations. Decode that section before the existing trailing-byte check. Reuse `write_count`, `write_u8`, `write_bool`, `write_u32`, optional scalar helpers, and `ImageReader::{read_exact_count, require_width, read_exact}`. The shared `encode_image` then commits the table in encoded length, fingerprint, and accounted fingerprint.
6. Add `theory_image_codec/stored_layout.rs`. Define one canonical scalar encoding for the shared row. Encode the physical category and local variant tag, all origin variants, exact role/home/domain, engine presence, and result sort. Encode every selected slot, field kind/category/Optional, optional field sort, and optional ordinal. Reuse the existing comparison sink by moving its implementation into the codec parent and supplying the error kind. Keep registration behavior unchanged. Do not create a second metadata decoder or serialized comparison buffer.
7. Stored-layout decode first checks the exact source row count. Project the expected source rows through the same helper. Run the row encoder with the comparison sink and return the rows only after all comparisons succeed. Derive `require_width` from this row format's fixed minimum. Do not copy the registration format's24-byte minimum. All scalar/count conversion and source limits remain checked before allocation.
8. In `dovetail-runtime/src/theory_image_compiler.rs::compile_theory_semantic_image`, call the projection helper after source preflight. Include its result in the image and keep final validation. Update existing image literals with an empty table where their source has none.
9. In `compile_projected_theory_semantic_image_with_base`, preserve the table from `execution = base.clone()`. Existing sort and constructor prefixes keep every guest ID valid. Host append adds no guest layout rows and cannot change table positions. In `grammar-core/src/installed.rs::projected_retains_exact_base`, add exact table equality. This is the actual installed consumer check for guest table preservation.
10. Remove the temporary nonempty-table image refusal from14781 only after these paths exist. Enable the prepared producer in `mettail-elab/src/schema.rs::lower_language_base` after `complete_theory_signature` and before final validation. Use14781's existing sort insertion and source producer.

The projected wrapper has no separate wire codec today. This leaf preserves its execution table, commits it through the existing image encoder, and checks the guest table at installation. It does not add a projected artifact format.

## Existing proof reuse

Use all six laws in `RewriteRegistrationImageFrame.v`. Instantiate `Row` with the complete projected stored-layout row and `encoding` with the existing scalar writes. Successful decode returns the exact source row and leaves the exact suffix. A failed comparison returns no row. The existing outer Result path publishes no partial image after a later row fails.

The six laws do not prove source projection, scalar encoding, or allocation limits. Retain these concrete premises:14781 validates the source table; `ImageSourceContext` provides the existing exact name-to-ID maps; the encoder includes every field; counts and limits precede allocation; decode uses that same encoder. Check those premises against the changed branches. No new traversal, codec theorem, roster theorem, or formal run is required.

Reuse14781's pinned `RewriteFieldProvenance`, `InstalledArgumentJoin`, `RewriteConstructorArguments`, `OwnedSemanticVisitor`, and `InstalledStoredFieldTransport` contracts for the supplied table. These contracts remain source premises. The image leaf does not claim new classifier or public-value behavior.

## Three finite property oracles

- `generated_stored_layout_image_preserves_exact_source_rows`: Generate valid source tables with authored alternatives and every generated role. Include selected Scope, Optional presence, captures without ordinals, GuardBody, and parserless MLam. Independently enumerate source sort/constructor names to obtain expected IDs. Check each complete expected row, row order, and multiplicity through source core-value round trips, ordinary compilation, image encode/decode, and fingerprint changes. Do not use the production projector as the expected-value oracle.
- `generated_stored_layout_image_refuses_changed_bytes_and_limits`: Use the same valid source fixture. Check a row encoder followed by an arbitrary suffix against the comparison reader. Change a late field, role, sort, ordinal, source coordinate, or count. Check every row truncation, stale versions, and a count header of u32::MAX against a small source. Check exact and one-under row, field, reference, and encoded-byte limits. All malformed cases return errors and no image. Existing scalar-overflow controls remain applicable.
- `generated_projected_image_preserves_guest_stored_layouts`: Append host sorts and constructors through the existing projected compiler. Check the complete guest table, sort/constructor prefixes, and original layout positions. Keep alternatives whose selected orders differ but whose existing argument mapping agrees. Change a late table row and require the actual installed prefix validator to refuse it. Preserve unrelated host append behavior.

Use focused codec/compiler modules and the existing installed projection tests. Test data must satisfy14781's source validator before each image-specific mutation. Keep the full table in the expected oracle, including fields without semantic ordinals.

## Finite completion

Complete this leaf when the source producer activates with exact ordinary and projected transport, all new count/field limits apply before projection, and the three properties pass. Preserve current image and source rejection behavior apart from the declared version changes. The head codec, live selected-source publisher, Apply/MApply execution, and other14586 children remain separate.

Review inputs and exact proof hashes are in the [reuse receipt](../../formal/rocq/rewrite_extension/evidence/20261202-stored-layout-image-r1/reuse-before-rust.json). Task14781 completed before this implementation. The final scoped results appear below.


## Implementation and scoped validation

Task14781 completed at `9cda4d9a53ef25383e0c9f1d22f8b61852ce7730`. Scheduler3359 admitted task14782. Progress31745 records the fresh reuse check. All13 named proof and receipt hashes match. No proof was rerun.

The implementation uses the landed generic `StoredLayout` records. It projects sort and authored-constructor names through `ImageSourceContext`. The image keeps the complete table in source order. The existing source comparison sink now serves registration and stored-layout rows. Registration diagnostics remain unchanged.

Image and compiler versions change to8. The admission policy domain changes to2 and includes both new table limits. Primitive and projected wrapper versions remain unchanged. The encoded table contributes to image length and both fingerprint paths. The decoder checks the source count and the21-byte minimum row width before it allocates projected rows.

The source producer activates in `lower_language_base` before final validation. Both exact-core value routes retain the supplied table. Existing source properties retain their complete field and role assertions. Their repeated-occurrence branch clears only the derived public table before preparation. The heterogeneous authored Map now refuses at public lowering. Unequal native Map key/value categories remain accepted.

Three64-case compiler properties cover complete source rows, source and image round trips, GuardBody, Scope, Optional fields, repeated fields, captures, and generated roles. The expected IDs come from source vector positions. The projected property checks the real host append path. One private installation control rejects a changed or removed late row.

The refusal property checks each row boundary, byte mutations, count overflow, stale versions, and exact/one-under limits. Whole-image decoding rejects a trailing suffix. The internal row-decoder suffix law comes from the reused proof. Existing registration properties exercise exact chunk/suffix comparison through the shared sink.

All12 distinct tests passed. R1 passed the three image properties, private installation control, three registration controls, and two compatibility controls. R1 also passed the dovetail-runtime/rholang-runtime test-target typecheck.

R1 could not compile the activated source tests because their diagnostic assertion accessed fields on ValueToCoreError. The test now extracts ValueToCoreError::Decode first. The path and message assertions remain unchanged. Other error variants fail. R2 passed all three64-case source properties. No production source changed after R1.

The original draft manifest and failed R1 receipt remain intact. `tested-source-results.json` records the final13 source hashes, all passed receipts, and the failed attempt. Its evidence directory is `formal/rocq/rewrite_extension/evidence/20261202-stored-layout-image-r1`. No proof was rerun.

The model/property mapping is `formal/rocq/rewrite_extension/property-maps/StoredLayoutImageTransport.json`. The manifest is `formal/rocq/rewrite_extension/evidence/20261202-stored-layout-image-r1/implementation-source-manifest.json`. Parent14586 and the later live publication work remain open.

## Addendum of 2026-12-09

The activation in `lower_language_base` had two effects that the properties of this leaf did not cover.
A base error surfaced as a `$.oslf.stored_layouts` diagnostic instead of the `$.oslf` diagnostic.
Public lowering also refused each language whose original semantic roster is unavailable.
Such a language has a Map parameter with different key and value categories, or a keyed PathMap parameter.
Four `mettail-elab` library tests failed for these two reasons.

The repair keeps the producer and changes its use in `lower_language_base`.
A refused producer leaves the base language unchanged, so the final validation reports a base error first.
An unavailable roster now means that the language has no source table.
The direct call `prepare_source_stored_layouts` keeps the refusal and preserves its input.
Source publication refuses each term of such a language, because the selected source layout is absent.
