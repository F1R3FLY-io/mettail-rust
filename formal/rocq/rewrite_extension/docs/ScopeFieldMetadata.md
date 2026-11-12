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

## Indexed consumer contracts

Tasks #14207, #14208, #14210, and #14212 share one edit batch.
Their scoped implementation checks passed in the [batch evidence](../evidence/20261111-scope-field-batch-r1/summary.json).
The [consumer invariant map](../contracts/IndexedScopeConsumers.json) lists every new local law and its behavior tests.

### Binding and lifecycle

Each present scope retains its exact pattern and owns one body result slot during substitution.
Each sibling starts from the parent operation.
A present scope adds one depth step, including a scope with an empty binder vector.
An absent scope creates no body slot or nested operation.

Identity substitution filters binder identities.
Environment substitution filters binder names.
Instantiation and shifting reuse the existing depth operations.
Reconstruction retains the raw scope parts because those bodies already have bound coordinates.

Ordinary clone and checked clone retain shallow body sharing through `Arc`.
Checked opening and closing visit each present body once.
The worker reserves field work, copies patterns, and takes completed body results before it constructs scope wrappers.
Required scope cleanup retains the existing dummy replacement policy.
Optional cleanup takes the scope from its `Option` without constructing a replacement body.
Both cleanup paths use the existing iterative drop stack.

The optional field charges exclude pattern copies, body traversal, result slots, tasks, and the enclosing constructor.
These charges use the existing logical record unit.
They do not state allocator byte usage.

| Optional field | Work | Records | Owned bytes |
|---|---:|---:|---:|
| Absent | 5 | 2 | 0 |
| Present clone | 9 | 4 | 0 |
| Present opening or closing | 10 | 5 | 0 |

### Semantic encoding

`OptionalScope` preserves absence separately from a scope with zero binders.
Its schema contains the domain, body category, minimum arity, and optional maximum arity.
The schema variant follows the existing variants to preserve their serialized indices.

| Value | Term field bytes |
|---|---|
| Absent | Tag 14, presence 0 |
| Present | Tag 14, presence 1, domain, arity, body reference |

Each present payload integer uses the existing four-byte little-endian encoding.
The absent field uses two bytes.
The present field uses fourteen bytes.
Validation checks the schema even when the value is absent.
A present value uses the existing required-scope domain, arity, body category, backward-reference, and frame checks.
Canonicalization changes only the body reference.

Machine projection tag 17 encodes the absence template followed by the arity template.
The templates must use distinct discriminants.
The fixed host coefficient algebra refuses optional scopes until an explicit algebra supports their presence.
This restriction does not limit the general semantic codec.
An absent scope contributes one absence child.
A present scope contributes an arity child followed by the projected body root.
Existing field tags, projection tags, and template encodings retain their meanings.

### Parser action construction

The existing classifier records each parameter name with its action path.
An action path contains ordered argument indices through nested optional groups.
These annotations do not change recognition positions, argument kinds, or action arity.

The constructor selects fields in the supplied `FieldLayout` order.
For each parameter, the constructor checks the name against the exact original declaration.
A scope selects its own binder and body paths.
An ordinary field with the same body category cannot supply that scope body.
Missing values, reused action paths, and ambiguous declarations stop generation.

At execution, an absent optional group produces absent fields.
A present group must contain every required payload with the correct kind.
A single binder must contain exactly one name.
A multiple binder can contain an empty vector.
Malformed present groups produce no constructor result.
Separate optional groups must supply both scope parts or neither part.

Parser construction calls the existing `Scope::new` operation once for each present scope.
This operation closes the parsed body over its selected pattern.
Collection extraction retains the existing reverse drain order and source field order.
The existing action invocation boundary prevents publication after refusal.

### Repeated parameter occurrences

Each ordinary parameter occurrence selects a separate action path in encounter order.
The selector first checks the original declaration identity.
It then advances that parameter's occurrence counter once for each physical field.
Scope binder and body references still require exactly one matching action each.

For example, a surface with the parameter sequence `a, b, a` has three physical value fields.
The two `a` fields can contain different values.

| Physical field | Source parameter | Selected action path |
|---|---|---|
| First | `a` | `[0]` |
| Second | `b` | `[1]` |
| Third | `a` | `[2]` |

Optional groups prepend their argument indices to each contained path.
The selector preserves those indices and the existing presence checks.
A selected path must occur exactly once in the parameter action roster.
An unrelated unused duplicate does not create a new whole-roster admission requirement.

The ordinary-field selection procedure is:

```text
Check that the parameter has one exact original declaration.
Read the next occurrence index for that parameter.
Select that indexed entry from its ordered action entries.
Reject a missing entry or a selected path that occurs more than once.
Retain the selected path for construction in physical field order.
```

The [occurrence refinement](../theories/RewriteActionOccurrenceSelection.v) adds only the missing indexed selection connection.
The existing scope construction and assembly laws remain unchanged.
The [invariant map](../property-maps/ActionOccurrenceSelection.json) connects all five new laws to implementation properties.
Its distinct-path theorem uses a unique roster as a sufficient premise.
The separate selected-path law captures the implementation's narrower uniqueness check.

The [occurrence results](../evidence/20261112-action-occurrence-r1/result.json) record three passing source checks and six passing generated action tests.
All five local laws passed kernel and assumption checks before the Rust change.
These results establish this action component, not complete field-layout activation.

### Shared checks

Run each stage under the existing six-gigabyte resource limit:

```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 -- \
  python3 scripts/verify-scope-field-batch.py --stage build
```

Use `core`, `emit`, `descriptors`, `fixtures`, and `regressions` for the remaining stages.
The runner uses one Cargo job and the shared target directory.
Generated executable fixtures are disposable build artifacts.
Their source generators, behavior tests, models, and evidence remain in ordinary repository directories.

The binding and lifecycle fixture executes the production work stacks with explicit scope descriptors.
The parser fixture executes emitted actions through `SemanticBuilder::invoke_action` with real arguments.
Explicit complete layouts test the consumer before task #14213 activates omitted producer fields.
These checks do not establish the remaining semantic generator or complete primary DDL integration.

### Recorded results

The four local models contain 36 checked laws.
Each law links to implementation behavior tests in the consumer invariant map.
The shared checks passed 171 distinct tests across 172 test executions.
These results include 17 new property tests and the existing affected regression suites.
The compiled fixtures contain 18 behavior tests for binding, lifecycle, and parser actions.

The runner retains unsuccessful attempts and the corrected passing attempts.
The summary selects the latest passing result for each check.
Final campaign audits remain deferred.
