# Source associations for stored function fields

A generated field must retain its original declaration when several function types share one physical category.
The category alone cannot identify the function domain, codomain, or semantic argument.
This component preserves that declaration through the existing variant producer and semantic layout.

## Representation

`FieldInfo` describes the physical Rust field.
`FieldSource` describes the source of that field.
`VariantProvenance` retains the original grammar rule, field sources, and separate trailing scope source.
`SemanticFieldLayout` retains both descriptions beside the storage index and physical projection.

| Source | Retained information | Semantic parameter ordinal |
|---|---|---|
| Authored parameter | Original `TermParam`, declaration optionality, complete type through the original parameter | Position in the same flattened declaration roster |
| Token capture | Original token kind and pattern optionality | None |
| Guest-body capture | Original delimiters, region kind, and pattern optionality | None |
| Legacy grammar item | Original item and its item position | None |
| Legacy scope | Original item slice and binder/body positions | None |
| Generated branch | Actual constructor ordinal and field position | None |

For example, two fields can store `Proc` while declaring `[Name -> Proc]` and `[Proc -> Proc]`.
A preceding token capture occupies storage position zero but has no semantic parameter ordinal.
If the syntax reverses the parameters, the producer retains each declaration beside its actual field position.
The type remains accessible through the original parameter reference.

These references exist only during generation.
Pointer equality identifies a parameter within that borrowed source tree.
No pointer becomes a serialized identifier, semantic sort, or runtime authority.
The layout lifetime prevents its references from outliving the language definition.

## Existing producer connection

The producer performs the following operations:

1. Preserve `FieldSlotSource` when `capture_layout` projects a slot into a capture field.
2. Preserve the original parameter and optionality when that projection selects a trailing scope.
3. Attach source identity where each existing classification branch emits its `FieldInfo`.
4. Find the parameter ordinal by exact handle identity in `TermParamLeaves`.
5. Check declaration optionality against the selected leaf.
6. Retain the selected scope separately from ordinary prefix fields.
7. Pass the paired results to `SemanticAdapterLayout`.

The capture-free branch retains its current declaration order.
The capture branch retains its current layout order.
Legacy items retain their current classification and item positions.
The existing complete variant roster preserves the authored prefix and appends generated variants.
Generated variants receive their actual roster positions without fabricated parameter declarations.

The semantic layout checks the number of source entries against its physical field roster.
A whole-constructor collection retains its single source in `VariantProvenance`.
A refused classification clears partial field and scope associations.
The implementation does not change the stored-value codec or physical construction algorithms.

## Complete stored values

The generated readback fixture exercises the existing structural round-trip API.
The API performs typed lowering, unsaturated extraction, and pooled typed reconstruction.
The checks retain `Lam`, `MLam`, `Apply`, and `MApply` inside ordinary and nested function fields.
Optional ordinary function values retain both present and absent states.

Scope checks vary nesting depth and binder-vector length.
Their bodies contain outer bound references, distinct binder slots, and a captured free-variable identity.
Application checks vary ordered vectors, including empty vectors and repeated values.
The existing `BoundTerm<String>::term_eq` checks alpha-equivalence.
It permits fresh binder identifiers while preserving captured free-variable identities, bound coordinates, binder counts, and ordered arguments.
Storage of an empty argument vector does not establish successful function application.

The fixture uses the existing typed-backend test pattern.
A fold selects that backend, and an independent structural rewrite enables its round-trip API.
The stored values use zero-iteration extraction.

The public round-trip API accepts typed syntax trees.
It cannot submit malformed derivations to the private generated inverse.
Task #14196 owns malformed constructor arity, physical category, binder arity, and field-shape checks at the actual installed caller.
Those checks remain required alongside nominal function-sort admission.
This component does not claim those negative checks passed.

## Generated ordered sequences

The sequence census first scans authored rules in their original order.
It then scans the complete variant roster for every semantic transit category.
The existing field classifier selects ordered sequence categories in both passes.
First-seen insertion preserves the authored prefix and adds each missing category once.

Generated multiple-application fields therefore receive the existing ordered-sequence codec without an unrelated authored collection declaration.
Repeated authored observations do not change existing sequence indices.
This change does not replace the sequence codec, scope reconstruction, or equality implementation.

## Proof and property correspondence

The [local model](../theories/RewriteFieldProvenance.v) covers the new source attachment and ordinal lookup.
Its seven laws passed before the source-association Rust changes.
The proof runner reuses 151 unchanged checked source/object pairs after hash validation.
It does not repeat the existing codec, typing, parser, or substitution proofs.

| Local obligation | Implementation property |
|---|---|
| Exact original leaf and ordinal | `field_provenance_retains_exact_handles_types_order_and_optionality` |
| Original source and declaration optionality | `field_provenance_retains_exact_handles_types_order_and_optionality` |
| Existing argument association | `field_provenance_retains_exact_handles_types_order_and_optionality` |
| Capture exclusion from semantic ordinals | `field_provenance_retains_exact_handles_types_order_and_optionality` |
| Unchanged physical field roster | The source property, legacy item property, and scope property |
| Exact source at its storage position | The source property and legacy item property |
| Separate selected scope | `field_provenance_keeps_selected_and_optional_scope_sources_distinct` |

The [sequence census model](../theories/RewriteSequenceCensus.v) checks the later census repair before its Rust change.
Its scan laws establish exact membership, uniqueness, and preservation of the existing prefix.
Its generated-field theorem composes with the existing `RawHolBlock` law for multiple-application fields.
The census property varies category names, declaration order, function demand, and repeated authored sequence declarations.

The [contract](../contracts/RewriteFieldProvenance.json) names every law and its test functions.
[P06](P06.md) supplies the existing argument association and source metadata contracts.
[P09](P09.md) supplies complete field readback and stored application contracts.
The implementation properties exercise those existing operations through generated code.

## Component boundaries

Task #14195 preserves the actual emitted roster.
Task #12342 owns complete shared field-layout repair, including optional authored scopes.
The source metadata retains an optional authored scope as an abstraction, including its original type and optionality.
It does not label that source as an ordinary function parameter or establish successful optional-scope reconstruction.

Task #14196 connects the source association to the installed typed caller.
That connection also requires field layout #12342, installed value admission #12364, and function application #12365.
The caller must select the exact registered function sort and lexical binding sorts.
Physical category equality cannot replace those checks.
The parent task remains open until that composition passes.

## Reproduction

Run the proof check before changing the affected Rust source.
Use the existing checked dependency receipt identified by the proof runner.
Run each stage from the repository root.

```sh
python3 scripts/verify-field-provenance-proof.py
python3 scripts/verify-field-provenance-proof.py --module RewriteSequenceCensus
python3 scripts/verify-field-provenance.py --stage macro
python3 scripts/verify-field-provenance.py --stage readback
python3 scripts/verify-field-provenance.py --stage regressions
```

The test runner uses one Cargo job and a disk-backed `target/tmp` directory.
Campaign runs use a six-GiB memory cap and disable swap.
Retained logs and receipts belong in [the evidence directory](../evidence/20261110-field-provenance-r1/).
Build products remain under `target`.
