# Authored scope field metadata

A scope contains a binder pattern and a body.
A generated operation needs both parts to preserve binding.
An optional scope also needs a presence flag.

`FieldInfo` now identifies an authored scope explicitly.
The descriptor exists only during macro generation.
The generated syntax tree continues to use the existing runtime `Scope` type.

| Metadata | Meaning |
|---|---|
| `FieldInfo.category` | Physical category of the scope body |
| `FieldInfo.scope.domain` | Physical category of the bound names |
| `FieldInfo.scope.multiple` | Whether the pattern contains a vector of binders |
| `FieldInfo.is_optional` | Whether the entire scope can be absent |
| `FieldSource::Authored` | Original parameter, full declared type, parameter ordinal, and declaration optionality |

The original parameter retains the complete function type.
The physical category alone does not preserve that type.
For example, `Name -> Proc` and `Name -> (Proc -> Proc)` can have the same physical body category.

## Physical representation

The enum generator already emits these scope carriers.
The metadata now preserves their distinctions.

| Authored scope | Existing physical carrier |
|---|---|
| Required single binder | `Scope<Binder<String>, Arc<Body>>` |
| Required multiple binders | `Scope<Vec<Binder<String>>, Arc<Body>>` |
| Optional single binder | `Option<Scope<Binder<String>, Arc<Body>>>` |
| Optional multiple binders | `Option<Scope<Vec<Binder<String>>, Arc<Body>>>` |

An ordinary function parameter remains an ordinary typed field.
An arrow in its declared type does not make that field an authored scope.
Nested optional groups flatten to one presence flag through the existing `TermParamLeaves` iterator.

## Producer behavior

The shared `scope_field_info` helper receives the domain and codomain of an existing raw arrow declaration.
The helper uses the existing single or multiple binder domain selector.
The existing `physical_category` operation selects the body carrier through function codomains and refinements.
The helper records the binder mode and optionality without cloning the original declaration.

Optional scope leaves use this helper at the existing metadata emission point.
The selected trailing `Binder` and `MultiBinder` branches use the same helper.
Their constructor roster and separate scope source remain unchanged.
Other field constructors explicitly record `scope: None`.

The outer declaration must satisfy the existing raw-arrow match.
This change does not admit an outer refinement or a non-arrow scope declaration.
Refinements within the codomain retain their existing carrier behavior.
No outer higher-order constructor-pair requirement is added.

## Proof reuse and properties

The checked P06 model already distinguishes `ScopeField` from `OrdinaryField`.
It retains the complete source type, binder mode, and optionality.
The checked source-association model retains each original parameter and its field position.
The existing carrier-selection model covers traversal through function codomains and refinements.

The [invariant mapping](../contracts/ScopeFieldMetadata.json) connects these laws to implementation properties.
No new model or theorem is needed for this metadata component.
The [proof-reuse receipt](../evidence/20261111-scope-field-metadata-r1/proof-before-rust.json) records the check before Rust edits.

The [validation receipt](../evidence/20261111-scope-field-metadata-r1/result.json) records 39 passing scoped tests.
Six tests are new, including four properties with 256 generated cases.

The new properties compare metadata with the actual enum emitter.
They also check original parameter identity, nested optional ancestry, function-valued bodies, and unchanged trailing-scope classification.
Category names and function depths vary across generated cases.
Negative controls check ordinary fields, capture leaves, and unsupported outer declaration shapes.

Run the focused checks from the repository root:

```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 -- \
  python3 scripts/verify-scope-field-metadata.py --stage macro
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 -- \
  python3 scripts/verify-scope-field-metadata.py --stage readback
```

The runner uses one Cargo job and a disk-backed temporary directory.
It retains results under `formal/rocq/rewrite_extension/evidence/20261111-scope-field-metadata-r1`.

## Remaining integration

Task #14204 owns this metadata representation and producer connection.
It does not establish execution support for optional or non-selected scopes.
Parent #12342 retains the complete scope-field repair.

| Owner | Required consumer work |
|---|---|
| #14205 | Comparison and hashing |
| #14206 | Source, depth, groundness, and display observations |
| #14207 | Iterative clone and drop |
| #14208 | Binding and reconstruction |
| #14209 | Normalization |
| #14210 | Optional semantic scope encoding |
| #14211 | Generated semantic projection and reconstruction |
| #14212 | Existing parser action construction |
| #14213 | Complete shared field-layout activation |

These consumers must preserve the descriptor before the producer exposes previously omitted scope fields.
The parent retains the complete required property matrix and primary DDL obligations.
