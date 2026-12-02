# Task 14586: finite remaining components

Pgmcp tasks 14780 through 14785 implement this decomposition of existing parent 14586 requirements.
Each section below defines one component and its completion conditions.

## Existing children

- 14734, reflected Scope/Bound codec: claimed_done.
- 14745, typed Scope/Bound kernel admission: claimed_done.
- 14746, copied-field adoption: claimed_done in commit `8aea8522`, with 22 scoped tests passed.
- 14735, checked shift: cancelled with `created_in_error`. This proposal does not recreate it.

The following components extend the remaining parent requirements. They do not repeat these children or add beta, shifting, dependency enforcement, witness admission, or final composed readback.

## A. Complete selected-layout annotations

Task 14780: `mettail-m1-complete-selected-layout-annotations`.

Output: one complete ordered selected-layout observation, with exact original slots and optional semantic argument associations.

Files and workers:

- `prattail/src/wpda_owned/semantic_roster.rs`: expose the existing roster worker over `AuthoredSynthesisOutput`. Keep `derive` as a delegate.
- Retain the full original variant census at the existing `complete_category_variants` call. Preserve MLam entries even when no parser rule emits that role.
- `rholang-runtime/src/installed_flt/argument_plan.rs`: extend `build_alternative` and agreement checks with the complete selected fields. Retain the existing `whole` fast path.
- `rholang-runtime/src/installed_flt.rs::InstalledFltBindings::new`: expose the checked complete layout beside current constructor bindings.
- Focused tests in the existing semantic-roster and argument-plan test modules.

Use the current shared selector, field layout, and field-shape gate. Carry the actual original slot with each field. Pair Scope binder/body paths through their existing selected parameter. Preserve auxiliary captures without argument ordinals.

Retain each selected layout with its original alternative occurrence.
Compare semantic annotations through the existing usable argument mapping.
Different physical field orders can remain valid when their semantic mappings agree.
The later source and image tables retain this occurrence association.
The publisher selects the exact row from `RuntimeSourceOrigin`, and copied outer heads carry its stored-layout index.

Proof reuse: `RewriteFieldProvenance.annotations_preserve_the_actual_physical_roster`, `field_selection_preserves_source_and_storage_position`, `attached_field_uses_the_existing_argument_association`, and `captures_cannot_acquire_parameter_ordinals`. Instantiate `InstalledArgumentJoin.parameter_join_derives_exact_association_and_domain`, ordered traversal, alternative agreement, and atomic publication laws. Reuse `OwnedSemanticVisitor.roster_preserves_order_and_callback_state` and the completed 14695 role-policy mapping.

No new proof is required. The premise is the actual selected slot, not a second spelling-based reconstruction.

Planned properties:

- `generated_selected_layout_annotations_preserve_physical_roster`
- `generated_selected_layouts_match_original_variant_policy`
- `generated_selected_layout_alternatives_refuse_late_disagreement`

Completion: actual authored and synthesized rows retain full order, repetition, Optional state, Scope paths, captures, and exact associations. Changed source identity, nominal sort, or late alternatives refuse the complete result. This component publishes no Par and assigns no provisional semantic IDs.

## B. Source stored-layout declarations

Task 14781: `mettail-m1-source-stored-layout-declarations`.

Depends on A.

Output: the complete source declaration table and its validated producer, using the chosen `TheoryCoreV1` storage seam.

Files and workers:

- `grammar-core/src/language_core.rs`: add the owner-local table, source validation, defaults for constructors of the current type, and source fingerprint version.
- A small grammar-core stored-layout record module and its `lib.rs` registration. Reuse or relocate only the existing field-kind data types. Do not move or duplicate their classifier.
- `mettail-elab/src/schema.rs::lower_language_base` and `complete_theory_signature`: prepare rows from the exact occurrence receipt and existing synthesis/roster worker. Reuse `ensure_theory_sort` for generated Function sorts.
- `mettail-elab/src/core_value.rs`: current source schema version and exact round-trip controls.
- Focused source validation and canonical lowering tests.

Each row retains category/local variant identity, authored constructor OR generated role/home/domain, nominal result sort, and every ordered field. Each applicable field has its exact nominal sort and optional argument ordinal. Scope uses a Function descriptor. Auxiliary fields have no invented ordinal.

Keep generated Lam, MLam, Apply, and MApply distinct. Do not fabricate a `TheoryConstructorId`. Do not flatten Optional absence into a required argument value.

Proof reuse: A's annotation laws, `RewriteConstructorArguments.source_arguments_retain_their_declared_semantic_sort`, existing Function descriptor checks, and original variant policy. `ConsistentArgumentValues` remains a separate value premise. Its missing-argument refusal already covers absent associated fields.

No new roster or typing theorem is required. The source validator must check the declared row and exact referenced signature. The later installed check compares it with the actual descriptor.

Planned properties:

- `generated_source_stored_layouts_preserve_nominal_fields`
- `generated_source_stored_layouts_preserve_generated_roles`
- `generated_source_stored_layouts_reject_changed_declarations`

Completion: source rows validate and round-trip with exact original field order and sorts. Bad references, ordinals, role shapes, and stale source versions refuse. Keep the public lowering activation paired with C. An intermediate compiler must explicitly refuse a nonempty unsupported table, never erase it.

## C. Exact Theory image transport

Task 14782: `mettail-m1-exact-stored-layout-image-transport`.

Depends on B. Batch its integration edits with B before enabling public production of nonempty tables.

Output: the source table survives normal and projected semantic images, source validation, and byte encoding.

Files and workers:

- `grammar-core/src/theory_image.rs`: image row types, exact source-to-ID projection, count/limit checks, and source validation.
- `grammar-core/src/theory_image_codec.rs` and a narrow stored-layout codec module: encode the new section with existing scalar helpers and source-counted comparison.
- `dovetail-runtime/src/theory_image_compiler.rs`: include the exact projected rows in ordinary and projected compilation. Preserve guest prefixes.
- Activate the prepared source producer in `mettail-elab/src/schema.rs` only with complete transport.
- Existing image/compiler codec tests and a focused stored-layout module.

Use dense sort and authored-constructor IDs from the existing maps. Layout indices belong to their own table. Imported host suffixes cannot renumber guest rows.

Proof reuse: the generic `RewriteRegistrationImageFrame` row/chunk comparison laws and the existing source-prefix/ID-map contracts. Its `Row` parameter accepts the whole projected layout. Keep scalar codec assumptions unchanged. No new generic codec proof is required.

Planned properties:

- `generated_stored_layout_image_preserves_exact_source_rows`
- `generated_stored_layout_image_refuses_changed_bytes_and_limits`
- `generated_projected_image_preserves_guest_stored_layouts`

Completion: source/image equality includes every field, role, sort, ordinal, and occurrence order. Encode/decode retains exact rows and suffixes. Tampering, stale versions, count overflow, and truncated rows refuse without a partial image.

## D. Complete stored-head admission

Task 14783: `mettail-m1-complete-stored-head-admission`.

Depends on C and completed 14746.

Output: existing reflected and kernel workers accept complete outer layouts, Optional presence, auxiliary captures, and generated function forms.

Files and workers:

- `rholang-codegen/src/reflected_codec.rs`: extend the existing stored-field label observation, encoding, marker checks, and assembly. Preserve current Scope/Bound labels and native codecs.
- `dovetail-runtime/src/semantic_transition_kernel.rs`: extend `StoredFieldHead`, sizing, `view_ground`, and the existing typed validation worklist with exact layout references and physical field obligations.
- `rholang-runtime/src/installed_flt.rs::to_kernel_at_sort`: consume the checked complete plan through the existing occurrence stack and insertion body.
- Focused stored-head, kernel, and installed-adoption test modules.

An outer stored head selects one exact image layout and nominal result sort. Each field keeps its physical position. Optional absence remains an explicit field observation. Only an actual Scope body changes the lexical frame.

Retain the ordinary `whole` route. Do not turn an incomplete argument projection into ordinary constructor matching evidence. Complete stored Lam/MLam/Apply/MApply values remain inert values here. Application stays with 12365.

Indispensable local proof before these new branches: successful lookup of the new head selects the exact image row, physical width, and per-field obligation. A checked present/absent field step preserves that position and the inherited frame, except the existing Scope-body rule. A wrong row, field kind, or late child refuses. Compose the existing 14745 worklist theorem and 14734 codecs. Do not reprove lexical frames or the roster.

Planned properties:

- `generated_complete_stored_heads_preserve_layout_and_presence`
- `generated_complete_stored_adoption_preserves_nominal_fields`
- `generated_complete_stored_adoption_refuses_late_mismatch`

Completion: direct and nested copied values retain all fields, native payloads, outer role, arity, and Bound coordinates. Include empty/multiple scopes and ordered empty/repeated MApply arguments. Check owner, layout, nominal sort, marker, exact limits, cancellation, and atomic refusal. Existing ordinary and Scope/Bound behavior stays covered.

## E. Accounted selected-source traversal

Task 14784: `mettail-m1-accounted-selected-source-traversal`.

Independent of A-D. Depends only on the completed selected view and mixed carrier components.

Output: the same selected-source view can serve a bounded publisher without allocating before admission.

Files and workers:

- `grammar-core/src/runtime_source/view.rs`: add a fallible admission entry around the existing `step` worker. Preserve its order and existing unaccounted iterator contract.
- `grammar-core/src/runtime_source.rs`: only the necessary entry/re-export.
- Extend the existing runtime-source tests with admission and refusal controls.

Charge at actual read, reserve, push, frame, and copied-name sites. Use borrowed names where the worker already borrows. Do not precompute an event roster, add another traversal, or assign persistent frame IDs.

Proof reuse: `OwnedSynthesizedActions.source_schedule_is_the_exact_selected_field_schedule`, Scope/Optional laws, complete schedule order/multiplicity, and framed-cache restrictions. Reuse cumulative debit and no-partial-publication laws from the existing admission owners.

The local missing check is guard erasure at these concrete view sites: successful guarded steps equal the original step, and a refused guard performs no later site. Check that connection before Rust. This is not a new traversal proof.

Planned properties:

- `generated_accounted_source_view_matches_selected_events`
- `generated_accounted_source_view_refuses_at_each_boundary`
- `generated_accounted_source_view_preserves_contextual_occurrences`

Completion: the complete event stream equals the old view under sufficient budget. Exact and one-under work/storage, cancellation, and late malformed input stop correctly. Shared source nodes under different frames retain distinct occurrences.

## F. Actual installed source-to-Par publication

Task 14785: `mettail-m1-live-source-par-publication`.

Depends on D and E.

Output: the live installed construction path consumes retained selected source and returns the complete public value.

Files and workers:

- `rholang-runtime/src/language_install.rs::construct_template_with_budget`: select the retained source from the actual parse result and retain existing rights, ambiguity, hole, and fill checks.
- `rholang-runtime/src/installed_flt.rs`: add the source-event schedule beside the existing adapter. Use `ReflectedPositionalContext::assemble`, existing native codecs, checked layouts, and one caller budget.
- Existing installed-language construction tests, plus a focused complete-publication module.

Build public Par fields directly from the selected event stream. Do not build a second descendant tree or pass through lossy raw reduction fields. Keep portable `dynamic_syntax_to_ground_term` refusal unchanged.

Where a fill requires a nominal check, use the exact layout sort and the existing `to_kernel_at_sort` worker. Never derive a Function sort from a physical category alone. Preserve the existing category contract for ordinary fills.

Indispensable local proof before publication: the actual postorder event/assembly schedule realizes the existing complete selected-field observation. Its successful result retains the exact outer identity and all children. A late view, fill, codec, or budget failure publishes no Par. Instantiate `RewriteInstalledValueAdoption.CompleteFields`, existing assembly inverse laws, and cumulative stage laws. Do not reprove source closure or native codecs.

Planned properties:

- `generated_installed_source_publication_preserves_complete_fields`
- `generated_installed_function_publication_preserves_outer_roles`
- `generated_installed_source_publication_rejects_wrong_context`
- `generated_installed_source_publication_accounts_all_stages`

Completion: use actual installed parsing, construction rights, and returned Par values. Cover selected Scope, Optional present/absent, token/guest captures, native fields, Lam/MLam, Apply/MApply, nonidentity fields, and captured references. Copy the public value and adopt it through the completed exact-sort worker. Include real C(f)->D(f) kernel forwarding of complete f, without claiming beta or final composed readback.

## ABI necessity and cheaper alternatives

The source table changes serialized `TheoryCoreV1`. Its ABI and fingerprint domain must advance from 6 to 7. The exact core-value schema advances from 8 to 9.

The new image section changes byte framing and compiler output. Image/compiler ABI must advance from 7 to 8. Reject stale versions and recompile.

The outer `LanguageCoreV1` envelope remains unchanged. Its fingerprint already includes the TheoryCore fingerprint. Therefore an outer ABI/domain bump is not indispensable. Retain LanguageCore6 under the cheaper policy, with strict nested TheoryCore7 validation. This refines the conservative version suggestion in31603 without changing the selected representation.

GrammarCore and primitive substrate ABIs do not change for these tables. Current Scope/Bound bytes remain stable.

The existing ordinary constructor domain is cheaper for complete WholeArguments values. Keep that path. It cannot represent absent Optional fields, auxiliary captures, or distinct synthetic outer roles.

The existing binary Abstraction/Substitution operators cannot retain full binder arity, Bound slots, or ordered MApply values. Reusing them would lose required data.

A transient descriptor table cannot validate copied values in kernel consumers that receive only the source-bound image. Passing that table through every consumer would create a new authority boundary.

Deriving image layouts directly from GrammarCore could avoid the TheoryCore table only by moving the existing synthesis/layout policy into the image validation dependency layer. That is a larger change than the chosen exact source projection.

SemanticSignature/SemanticMachine already has complete field schemas, but adopting that artifact family would cross the excluded M2 boundary. Reuse its checked layout laws and existing policy, not its separate execution artifacts.

## Sequence and batching

Start A and E independently. Their source files do not overlap.

Then prepare B and C together. Their internal checks remain separate finite outputs, but public source activation waits for exact image transport. Run one shared bounded batch after both edit sets are ready.

Proceed to D after C and 14746 close. Proceed to F after D and E close. The final F properties use the actual producer-to-caller path and discharge the remaining parent integration requirements.

Each proposed leaf needs its narrow property map, work log, source hashes, scoped receipts, and substantive completion commit. Do not create an evidence-only closure. No final campaign audit is part of these leaves.

The exact reuse hashes remain in the [representation decision](2026-12-02-installed-carrier-representation.md).
That decision rejects the earlier duplicate roster theorem.
Progress 31618 records the six tasks. Progress 31623 clarifies the retained alternative association.
This decomposition adds no feature scope.
