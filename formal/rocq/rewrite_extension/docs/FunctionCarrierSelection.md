# Function-field carriers

Task #13975 connects ordinary function fields to the existing generated term carriers.
A carrier is the Rust type that stores a term.
The source type and its semantic function layers remain separate from this storage choice.

For `A -> B`, the field stores `Arc<B>`.
The value can contain existing `Lam`, `MLam`, `Apply`, and `MApply` constructors.
An authored abstraction still stores its existing `Scope` value.

## Storage rules

The generator retains the complete original `TypeExpr`.
It follows arrow codomains and refinement bases to select a physical category.
It does not discard a collection wrapper to invent a function carrier.

| Source field | Generated field | Field metadata |
| --- | --- | --- |
| `A -> B` | `Arc<B>` | Plain `B` |
| `A -> (B -> C)` | `Arc<C>` | Plain `C` |
| `(A -> B) -> C` | `Arc<C>` | Plain `C` |
| `Vec(A -> B)` | `Vec<B>` | Vector of `B` |
| `HashBag(A -> B)` | `HashBag<B>` | Bag of `B` |
| `HashSet(A -> B)` | `HashSetLit<B>` | Set of `B` |
| Binary map with both physical carriers `B` | `HashMapLit<B, B>` | Map of `B` |
| Optional function field | `Option<Arc<B>>` | Optional plain `B` |
| Optional function collection | `Option<Container<B>>` | Optional collection of `B` |

The table abbreviates Rust paths and uses mathematical arrow notation.
The source parser retains its existing brackets for function types.
Refinements preserve the complete underlying storage shape.
Optional `Ident` fields retain `Option<String>`, including refined `Ident` fields.

Every ordinary arrow must use a pair present in `compute_hol_domain_pairs`.
That existing roster applies category capabilities to both endpoints.
Validation visits both arrow children and both map children.
A valid outer pair cannot hide an invalid inner function.

Existing field metadata describes one flat collection layer.
Function-bearing nested collections and standalone `MultiBinder` fields therefore fail validation.
Unary legacy `HashMap` and `PathMap` fields also fail this new function-field check.
Their existing emitters do not provide consistent keyed storage.
The change preserves existing nonfunction behavior.
Binary maps require equal physical key and value categories.
Semantic type compatibility remains a separate requirement.

## Generator connections

`type_expr_walk::physical_category` selects the category from borrowed source nodes.
`validate_function_fields` checks ordinary storage shapes and all nested function pairs.
`generate_all` runs validation before any generated module is written.
`generate_ast_enums` also validates its direct entry point.
`rule_to_variant_kind` returns its existing refusal variant when validation fails.

Enum generation and `FieldInfo` use the same physical category selection.
Collection elements retain the existing owned-element convention.
Direct fields retain the existing `Arc` convention.
No new parser, evaluator, category, or untyped carrier is introduced.

Authored abstraction parameters have a different storage contract.
Their outer arrow describes an existing `Scope` field.
Validation checks the original domain and codomain subtrees without requiring a higher-order pair for that outer arrow.
Other category and binder checks still apply.

## Formal model and properties

[RewriteFunctionCarrierSelection.v](../theories/RewriteFunctionCarrierSelection.v) reuses the existing type-reader and field-layout models.
The initial eleven declarations passed before the carrier Rust edits.
One additional shape theorem passed before the physical-shape admission edits.
The checks reused 151 unchanged checked source/object pairs.

The model connects selected categories to original source descendants.
It requires actual generated pairs and preserves the original arrow handles.
It connects field metadata to the selected category.
It also proves complete nested validation and prevents publication after a failed selection.
The shape refinement retains original collection children and their exact shared carrier.

[The invariant mapping](../contracts/RewriteFunctionCarrierSelection.json) names behavior tests for every new declaration.
Five properties run 64 cases each.
The tests inspect actual emitted enum fields and actual rule metadata.
Negative properties call all three validation entry points and check that no generated directory appears.
Examples cover source-type distinction, map children, authored scopes, legacy fields, and deep traversal.

The model describes finite source-reader relations.
It does not extract Rust or prove parser construction and installed semantic admission.

## Validation

Run the scoped check from the repository root:

```sh
systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 python3 scripts/verify-function-carrier.py --stage scoped
```

Run the existing current-output integration check:

```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 python3 scripts/verify-function-carrier.py --stage current-consumers
```

The runner uses one Cargo job and a disk-backed temporary directory under `target`.
It stores each attempt under [the retained evidence directory](../evidence/20261106-function-carrier-r1).
It rejects empty test runs and retains failed attempts.

## Remaining integration

Task #13976 owns ordinary function parameters in parser construction actions.
Task #13977 owns exact semantic sorts during readback.
Task #12350 owns registration of real derivation categories.
Parent #12363 retains complete graph-valued storage and composed fixture checks.
This component does not claim complete execution of Mike's syntax or the primary F1r3lang DDL.
