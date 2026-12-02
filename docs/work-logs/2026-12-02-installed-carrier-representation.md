# Task 14586: representation decision

This note supersedes the proposed new roster theorem in `next-component.md` and progress 31596. No Rust or proof run accompanies this decision.

## Existing laws already prove the roster join

Instantiate `RewriteFieldProvenance.Physical` with the complete selected field record. This record includes its kind, Optional flag, and selected paths.

`annotations_preserve_the_actual_physical_roster` proves:

```text
map fst (map (annotate leaves) fields) = map fst fields
```

`field_selection_preserves_source_and_storage_position` preserves each exact position. `attached_field_uses_the_existing_argument_association` requires these premises:

```text
nth_error slots position = Some slot
attach leaves slot = Some (argument, leaf)
```

It then proves `ArgumentAssociation leaves slots argument position`. Supply the actual original slot from the shared selector.

`InstalledArgumentJoin.parameter_join_derives_exact_association_and_domain` adds exact source-slot equality, Optional equality, and `nth_error domain ordinal = Some expected`.

`successful_traversal_keeps_every_row`, `agreement_keeps_every_alternative_and_mapping`, and `publication_retains_the_complete_roster` retain ordered rows and duplicate alternatives. Their late-failure laws prevent partial publication.

A Scope uses the existing selected binder/body paths and its original parameter slot. Captures retain their non-parameter slots. No new roster theorem is needed.

## Exact limits of reuse

`every_associated_storage_occurrence_has_the_declared_argument_value` requires `ConsistentArgumentValues`. An absent Optional field does not supply that premise.

The existing `an_uninterpreted_parameter_occurrence_refuses_complete_constructor_arguments` proves that an associated missing value contradicts that premise. Preserve this refusal for semantic matching. Stored-value admission can retain absence without claiming a complete argument telescope.

`GeneratedSemanticAdapter.typed_node_round_trip` assumes successful `encode_typed_node codecs layout typed`. It does not construct a live source arena or connect a new installed head to a layout.

The later uncovered connection is the live selected-source schedule to existing reflected assembly. New stored outer-head lookup must also select the exact declared layout and nominal field sorts. Prove only those concrete checks when their worker exists. Do not reprove roster preservation, field codecs, closure, or frame foundations.

## Chosen storage seam

Use one owner-local stored-layout table in `TheoryCoreV1`. Project it into one corresponding table in `TheorySemanticImageV1`.

This follows the existing rewrite-registration boundary. Keep ordinary constructor domains unchanged. Do not allocate synthetic Theory constructor IDs.

Each source row retains:

- The original category and category-local variant tag.
- The exact original alternative occurrence that selects its physical layout.
- An authored constructor reference, or the exact generated role with its home/domain identity.
- The exact nominal result sort.
- Every ordered selected field, its existing kind and Optional flag.
- Each applicable nominal field sort and its optional semantic argument ordinal.

Use existing `SourceSemanticField` observations. Move only their small data types to grammar-core if source storage needs them. Keep their classifier in its current owner.

Scope fields require exact Function sorts. Auxiliary fields have no invented ordinal. Lam, MLam, Apply, and MApply retain explicit role identities.

The image projection resolves existing sort and authored-constructor names to dense IDs. Stored-layout indices have their own table namespace. They are never `TheoryConstructorId` values.

Source validation checks row identity, sort references, ordinal bounds, complete field order, and role-specific shape. Installed bindings compare these rows with the actual admitted descriptor and argument plan. Both checks are required.

Alternative field orders remain distinct when the existing semantic argument mapping agrees.
The source and image tables must not merge rows by constructor or variant tag alone.
The publisher selects the exact layout through the retained source origin.
The copied outer head carries that row's stored-layout index.

The source table supplies durable authority after copying Par. A transient parser-side table cannot replace it.

## Producer and transport locations

`schema.rs::lower_language_base` already owns local GrammarCore and TheoryCore values before publication. Populate the source table there after complete signature preparation.

That function has no prepared parser descriptor. Reuse `derive_authored_rules` and expose the existing `semantic_roster::derive_roster_in` worker over its synthesis output. Do not construct a backend. The descriptor entry must delegate to the same roster worker.

Use `grammar.wpda_original_occurrences` in its original order. Register required generated Function sorts through existing `ensure_theory_sort` before final source validation.

The first annotation component remains in `semantic_roster.rs`, `installed_flt/argument_plan.rs`, and `InstalledFltBindings::new`. It retains complete fields beside the existing `whole` fast path. It allocates no provisional semantic IDs.

The following source/image component adds the tables, checks, compiler projection, and codec section. Reuse `compile_rewrite_registration_images` and `theory_image_codec/registration.rs` as the existing implementation pattern.

`RewriteRegistrationImageFrame.successful_decode_retains_the_source_row_and_exact_tail` is generic in `Row` and `encoding`. Instantiate it with the projected layout row. Its failure theorem publishes no row. Preserve scalar codec assumptions and cumulative source/coordinate limits.

Projected images retain the exact guest table. Imported suffixes cannot renumber guest layouts, sorts, or constructors.

## Version policy

The source table participates in serde/postcard fingerprints. Do not use skipped fields, defaults, or an implicit legacy decoder.

Advance TheoryCore ABI and fingerprint domain from 6 to 7. Advance core-value schema from 8 to 9.

Retain the LanguageCore ABI and fingerprint domain at 6. Its unchanged envelope includes the nested TheoryCore fingerprint.
This policy incorporates the necessity review recorded in progress 31608.

Advance Theory image/compiler ABI from 7 to 8 when adding the image section. Retain explicit noncurrent-version refusal and recompile. GrammarCore and primitive-substrate ABIs remain unchanged for this table.

Keep current Scope/Bound payloads unchanged. Define additional outer-head framing with its actual consumer. Do not allocate wire tags in the metadata annotation component.

## Complete observations

Preserve the existing non-Optional fixture:

```text
C(TokenText("red"), Scope(Function(D,B,false), 1, body(Bound(0,0))))
physical field 1 -> semantic argument 0
physical field 0 -> auxiliary capture
```

Preserve both positions in its Optional fixture:

```text
present: C(OptionalScope(Some(scope)), OptionalTokenText(Some("red")))
absent:  C(OptionalScope(None),        OptionalTokenText(None))
```

Keep the outer Lam or MLam identity around the Scope. Preserve ordered binders and exact arity. Keep Apply and ordered MApply distinct. Neither form evaluates during publication.

The final producer uses `RuntimeSourceView` and `ReflectedPositionalContext::assemble`. Admission must precede the view's allocation sites. Raw reduction fields cannot replace selected Scope fields.

## Checked reuse

- `RewriteFieldProvenance.v`: `a2f1ef95a7a7fb210aab8b6cd4b168e63545cae281bf6a1771e815eef7db619c`. Receipt: `formal/rocq/rewrite_extension/evidence/20261110-field-provenance-r1/proof-before-rust.json`. This is not a G01 module.
- `InstalledArgumentJoin.v`: `255c65a00d5032ddcb01cd139518f4514a39d701a1932ce394b20c2c8ace0a81`. Receipt: `formal/rocq/rewrite_extension/evidence/20261120-installed-argument-join-r1/proof-before-rust.json`.
- `GeneratedSemanticAdapter.v`: `f583255e7ff7ee1142a74757ea399164e247bd7972b6180a697051bb3a90c26b`. Reuse its exact G01 checked-sources entry and independent closure receipt.
- `RewriteConstructorArguments.v`: `2b07d2f0519e776f67657beae1acb5542bc41d081e583cd6570cd7530b6b78cc`. Reuse its exact G01 checked-sources entry.
- `OwnedSynthesizedActions.v`: `a9bea45202341df06d6f274e826bdbe5d5d054b2a348c8763dc6ad9cd11ce0e4`. Receipt: `formal/rocq/prattail_wpda_runtime/evidence/20261128-owned-synthesized-actions-r1/proof-before-rust.json`.
- `InstalledStoredFieldTransport.v`: `f6fbdbd7281fe692103fce7687e7bd4d4f7731845dc1af69a1894cb43fde5e4c`. Receipt: `formal/rocq/rewrite_extension/evidence/20261123-installed-stored-field-r1/proof-before-rust.json`.

Metadata properties must compare actual selected rows with the original policy. Cover Scope paths, Optional absence, captures, repetition, nominal-sort disagreement, and late conflicts.

Metadata alone cannot close 14586. Actual producer-to-Par publication and copied adoption remain required, with complete function forms and cumulative refusal controls.
