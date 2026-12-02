# Task14782: exact stored-layout image transport

This is a read-only implementation plan. Task14781 owns source declarations and source validation. This leaf carries those exact rows through existing images. No Rust or proof run is part of this review.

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

Review inputs and exact proof hashes are in the [reuse receipt](../../formal/rocq/rewrite_extension/evidence/20261202-stored-layout-image-r1/reuse-before-rust.json). This review creates no implementation or verification result. Task14781 remains the required dependency.
