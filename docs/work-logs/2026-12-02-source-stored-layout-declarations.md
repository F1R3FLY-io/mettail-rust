# 14781 source layout declarations

The accepted plan below fixes the boundary from progress 31637, 31639, and 31653. The implementation and scoped results follow the plan.

## Stored rows

Add `TheoryCoreV1.stored_layouts: Vec<StoredLayout<String, String>>` in `grammar-core/src/language_core.rs`.
Define the small generic records in `grammar-core/src/stored_layout.rs` and export them through `lib.rs`.
Use existing category and source handle types. Convert serialized occurrence and field positions with checked integer conversions.

| Record | Retained data |
| --- | --- |
| `StoredLayout<S,C>` | Physical category, local variant tag, exact origin, optional engine coordinate, nominal result `S`, ordered fields |
| Authored origin | Constructor `C`, original occurrence position, production, original rule |
| Generated origin | Explicit Var/Literal/Lam/MLam/Apply/MApply role, home category, domain category where required |
| `StoredLayoutField<S>` | Original selected slot, existing `SourceSemanticField`, optional nominal sort `S`, optional semantic argument ordinal |

Relocate only `SourceSemanticFieldKind` and `SourceSemanticField` from `prattail::wpda_owned::semantic_roster`.
Keep a compatibility re-export. Keep every classifier and the variant census in prattail.
The generated role record includes MLam without requiring a parser row or constructor ID.
Var and Literal keep their original census positions and category carrier policy.

Retain one row for each exact alternative coordinate. Do not merge rows by constructor or local tag.
An engine coordinate exists only when the original synthesis supplies it.
Preserve parser-less census entries with no engine coordinate. Do not invent production or authored handles for them.
The table position becomes the separate layout namespace during14782. It is not a semantic constructor ID.

The field slot is the original selected physical position. A Scope has one slot with its original binder/body association.
Optional remains a field flag. A missing Optional value does not become a supplied semantic argument.
Text and guest captures retain their physical kind without an invented nominal sort or argument ordinal.
An associated GuardBody retains its declared guard sort and original argument ordinal.

## Exact validator premises

Call `stored_layout::validate` from `language_core::validate_signature`.

1. Check each category, original occurrence, production, rule, constructor, and nominal sort reference.
2. Check the occurrence-to-production relation and `Production.authored` against the original rule.
3. Reject duplicate complete row coordinates. Permit different alternatives with the same constructor or local tag.
4. Require ordered, contiguous selected slots and retain every declared field, including auxiliary fields.
5. Check each authored result against the exact constructor codomain.
6. For each associated field, check `domain[ordinal]` against its declared nominal sort.
7. Check the original slot association through `field_layout_in` and `argument_ordinal_in` in the producer.
8. Require no argument ordinal for an auxiliary capture. Do not derive nominal identity from a physical category.
9. Check Scope against the exact Function descriptor, including domain, codomain, and `multiple`.
10. Check each generated role against the fixed nominal and physical recipe below.

Source validation checks declarations and signature references. It does not replace the prattail classifier.
The producer establishes the complete census through the original roster worker.
The later installed comparison must check the table against actual descriptors and14780 selected alternatives.
Exact-core input must satisfy both checks before stored publication. Numeric handle equality alone supplies neither check.

## Generated nominal recipe

Let `H` be the home category sort and `D` the exact declared domain sort.
Let `F(D,H,m)` denote the registered Function descriptor, with multiple flag `m`.
Physical outer category remains `H` in all four cases.

| Role | Nominal result | Physical fields | Nominal fields |
| --- | --- | --- | --- |
| Lam | `F(D,H,false)` | One Scope `(D,H,false)` | `F(D,H,false)` |
| MLam | `F(D,H,true)` | One Scope `(D,H,true)` | `F(D,H,true)` |
| Apply | `H` | Term `H`, Term `D` | `F(D,H,false)`, `D` |
| MApply | `H` | Term `H`, ordered List of `D` | `F(D,H,true)`, `List(D)` |

Use `schema::ensure_theory_sort` for Arrow and Multi/List expressions.
Extract the existing multiple-Function insertion recipe from `complete_theory_signature` and reuse `insert_theory_sort`.
That worker rejects an existing name with a different descriptor.
Keep authored nominal annotations, including refinements, separate from physical category projections.
Generated rows have no authored constructor telescope. Their field ordinals remain absent.

This recipe follows `macros::gen::term_ops::subst::collect_category_variants` and the existing Function descriptor contract.
It does not replace MApply with binary Substitution. Existing Substitution consumes one domain value, even when the Function descriptor is multiple.
Outer-head admission remains14783. Application remains12365.

## Producer and admission

Insert source preparation in `schema::lower_language_base`, after `complete_theory_signature` and before final language validation.
Prepare all required generated sorts before validating rows.
Use `grammar.wpda_original_occurrences`, `derive_authored_rules`, and `semantic_roster::derive_from_synthesis` in their existing order.
Use original field selectors for authored rows. Preserve each alternative's own physical order.

Expose only `PreparationBudget` and its `new`, `occurrences`, and `event` methods through a narrow prattail re-export.
Use explicit `ParserImageAdmissionLimits::default()` for this current lowering entry, which accepts no parser limit argument.
Charge the occurrence roster before synthesis. Feed every synthesis event to that same budget owner.
Preserve the existing refusal and checked-capacity behavior. Do not construct a parser backend or add a second synthesis algorithm.
Registry-specific limits still apply during later installation. This default does not replace those custom limits.

| Input path | Table behavior |
| --- | --- |
| Primary DDL, presentation canonical values, module exports | Existing `lower_language_base` prepares the completed OSLF source table |
| Structural-only language | Retain an explicit empty table and existing structural profile checks |
| Exact-core canonical value | Decode, preserve, and validate the supplied table. Do not regenerate it |
| `language!` runtime metadata | Existing `generate_grammar_core_methods` emits GrammarCore only. No full TheoryCore producer is claimed |

Include the table in structural-data checks and serde/postcard fingerprints.
Advance TheoryCore ABI and fingerprint domain6 to7, and core-value schema8 to9.
Keep LanguageCore ABI/domain6, GrammarCore, primitive substrate, and current Scope/Bound payloads unchanged.
Add explicit empty rows to current TheoryCore construction sites. Do not add serde defaults or an implicit old decoder.

Enable public nonempty source production only with14782 transport.
Until then, the image compiler must explicitly refuse a nonempty unsupported table.

## Proof reuse before Rust

Current source and receipt hashes match the previous accepted evidence. The [reuse receipt](../../formal/rocq/rewrite_extension/evidence/20261202-source-stored-layouts-r1/reuse-before-rust.json) records the exact paths and hashes.

| Checked laws | Required executable premise |
| --- | --- |
| `RewriteFieldProvenance.annotations_preserve_the_actual_physical_roster` and `field_selection_preserves_source_and_storage_position` | Actual complete selected fields and original slots |
| `InstalledArgumentJoin.parameter_join_derives_exact_association_and_domain` | Original source authority, exact slot/Optional equality, and exact domain lookup |
| `successful_traversal_keeps_every_row`, `agreement_keeps_every_alternative_and_mapping`, `publication_retains_the_complete_roster` | Complete ordered traversal and existing usable-mapping agreement |
| `RewriteConstructorArguments.source_arguments_retain_their_declared_semantic_sort` | Actual `SourceArgumentAt` and exact declared ordinal |
| `OwnedSemanticVisitor.roster_preserves_order_and_callback_state` and `explicit_variable_skips_implicit_probe` | Original `complete_category_variants` worker and policy |
| `InstalledStoredFieldTransport.checked_scope_uses_exact_function_descriptor` and `scope_head_cannot_replace_expected_nominal_sort` | Exact expected nominal sort and Function descriptor |

`ConsistentArgumentValues` remains a separate runtime value premise. Metadata does not establish it for absent fields.
No new theorem is needed for this declaration projection and validation boundary.
Source publication, outer-head codec, and actual runtime argument values remain separate parent obligations.

## Finite properties and completion

Add exactly the three planned properties in focused source/lowering tests:

- `generated_source_stored_layouts_preserve_nominal_fields`: original slots, Scope, Optional, captures, reordered and repeated alternatives, and exact nominal annotations.
- `generated_source_stored_layouts_preserve_generated_roles`: complete original census, all four function roles, parser-less MLam, and ordered MApply collection metadata.
- `generated_source_stored_layouts_reject_changed_declarations`: bad source references, duplicate coordinates, ordinal/sort/role mutations, late invalid rows, and stale versions.

Use actual primary DDL lowering and exact-core round trips as the producer oracles.
Keep the existing GrammarCore-only macro control as a separate unchanged contract.
Completion requires complete source rows, exact round trips, explicit refusal, and passing focused checks.
The following section records implementation results. Parent completion remains separate.


## Implementation and scoped results

The source records, validator, producer, and three 64-case properties are implemented. All 12 distinct scoped tests passed.
Progress 31683 records the first proof reuse gate. Progress 31697 and 31699 record the source refinements before Rust.
Progress 31733 records the roster diagnosis, checked proof reuse, and bounded correction. No new proof or proof rerun was needed.
The [property map](../../formal/rocq/rewrite_extension/property-maps/SourceStoredLayoutDeclarations.json) records exact source hashes, receipts, laws, and executable premises.

`StoredLayout` retains each original selected slot, source occurrence, nominal annotation, and generated role.
The producer reuses the original synthesis and field selectors. It stages rows and sorts before publication and restores the original theory on refusal.
Legacy BNF uses the existing normalized source rows without invented argument ordinals. BNF Map and PathMap preserve the original homogeneous Core recipe.
Scope retains one selected field. Optional flags, captures, and declared Ident Text associations remain distinct.

The authored Map selector requires equal key and value category identities. The positive authored fixture follows that existing rule.
An explicit heterogeneous authored Map control checks refusal and unchanged input state.
Generated native Literal uses a separate recipe. Unequal native Map and PathMap remain valid and retain their exact key-category projection.
The controls reject wrong native-key and authored-value annotations.

The source roster preserves every repeated occurrence and its exact local tag.
The optional flat index omits ambiguous constructor keys. The second and third occurrences cannot select or restore an arbitrary flat tag.
Unique flat entries keep their original fields, tags, and transparency. Derivation without source observations keeps its duplicate refusal.
The existing roster property checks one, two, and three copies in every generated case.

Authoritative source Term events use exact engine authority and source rows. That branch does not use the flat index.
Mixed graphs can contain DynamicTerm values without source provenance. Those values retain the original flat lookup and refuse ambiguous keys.
The reused laws preserve original occurrence order and keys under equal observations. They do not directly prove the BTreeSet implementation.
The focused properties check the finite index behavior and complete source roster.

| Check | Passed | Receipt |
| --- | ---: | --- |
| Three source properties | 3 | [R4 source](../../formal/rocq/rewrite_extension/evidence/20261202-source-kernel-batch-r1/rust-r4-check-1.json) |
| Original roster controls and properties | 8 | [R4 roster](../../formal/rocq/rewrite_extension/evidence/20261202-source-kernel-batch-r1/rust-r4-check-2.json) |
| Unchanged exact-core stale-version control | 1 | [R2 stale version](../../formal/rocq/rewrite_extension/evidence/20261202-source-kernel-batch-r1/rust-r2-check-2.json) |

The R1 compile failures and R2 property failures remain in the evidence directory and property map.
R1 required Debug formatting and a named expected String. R2 exposed the authored Map fixture mismatch and ambiguous flat-index refusal.
R4 passed with the corrected source hashes unchanged during both checks. The earlier eight roster passes are historical and are not counted twice.

TheoryCore ABI and fingerprint domain are 7. Exact core-value schema is 9.
LanguageCore ABI/domain 6 and Scope/Bound payloads remain unchanged. Structural source artifacts retain an explicit empty table.
Exact-core decoding preserves and validates supplied rows. The `language!` path still emits GrammarCore only.
The producer does not establish runtime values for absent Optional fields or application behavior.

Public nonempty source production remains paired with 14782 transport. The intermediate compiler explicitly refuses unsupported nonempty tables.
The compiler file hash includes separate 8995 changes. This leaf owns only its nonempty stored-layout refusal.
The later installed comparison in 14783 must check complete actual selected layouts. Parent 14586 remains open.
