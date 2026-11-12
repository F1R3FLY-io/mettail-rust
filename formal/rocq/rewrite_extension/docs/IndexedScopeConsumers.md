# Indexed scope consumers

An indexed scope field stores a binder pattern and a typed body at an original constructor field position.
Its metadata records the binder domain, body category, single or multiple mode, and optional presence.
The selected trailing scope retains its existing position and behavior.

These consumers support Mike’s functions into rewrite evidence without assuming a particular language or body category.
They use the existing comparison, hashing, observation, normalization, and semantic engines.
The [metadata contract](ScopeFieldMetadata.md) defines their common input.
Task 14213 connects the complete constructor field producer after these consumer checks pass.

## Identity and observations

Exact equality and hashing retain the binder pattern and then inspect the body.
Ordering retains the existing generated scope ordering.
Single patterns use the native binder hash.
Multiple patterns compare length and then binder hashes.
Semantic hashing records binder arity and body contents.
Fresh pattern identities do not affect semantic hashing.
An empty multiple pattern still has a body.
An optional field records absence or presence before its payload.

Depth and groundness inspect only present bodies.
A scope wrapper adds no extra depth beyond its constructor edge.
Debug output retains the existing scope representation and optional wrapper.
Source inspection uses the original field ordinal to select the trusted role function.
It preserves the original body reference and declared body category.

| Source field | Work | Logical records | Operation order |
|---|---:|---:|---|
| Required scope | 6 | 2 | Role, projection, queued body |
| Absent optional scope | 3 | 1 | Role, presence |
| Present optional scope | 7 | 2 | Role, presence, projection, queued body |

These counts exclude constructor dispatch, field validation, stack reversal, and body traversal.
Each reservation precedes its operation.
A failed field reservation cannot publish its body task.
Hash contribution inspection separately counts three required controls, two absent controls, or four present controls.
Those controls exclude the existing native pattern and body charges.

## Normalization and semantic segments

A physical segment is the ordered list of semantic children for one logical field.
A shared segment is the ordered list of typed values supplied to constructor assembly.
A result slot stores one normalized body.
These lengths differ.

| Scope field | Physical children | Shared values | Result slots |
|---|---|---|---:|
| Required or present | Arity marker, body | Body, saved pattern | 1 |
| Absent optional | Indexed absence marker | Indexed absence value | 0 |

Ordinary and tagged normalization save the exact original pattern.
They allocate one body slot only when the scope exists.
Shared normalization schedules that body and then publishes its saved pattern.
Fused normalization moves the completed body result and the saved pattern into the same shared segment.
Raw reconstruction preserves body binding coordinates.
It does not close the body again.

Semantic lowering emits the existing arity marker followed by the declared body category.
Reconstruction checks marker shape, single-binder arity, body category, and the exact consumed suffix.
An absent marker must have the original field index and no children.
A multiple scope with one binder remains a multiple scope.
Semantic reconstruction creates fresh binder identities and preserves the body coordinates.

The selected trailing scope occupies the last normalization result slot.
Its body and pattern occupy the first two shared positions.
Prefix fields follow those two positions in their original order.
Sequence offsets include the actual widths of preceding fields.
The String lowering path uses the same physical order and declared body category.

## Execution procedure

The existing work-stack algorithms perform the following field operations.

```text
normalize field:
    preserve its binder pattern
    allocate and schedule its body slot when present
    run the existing normalization driver
    reconstruct from the saved pattern and completed body

reconstruct semantic fields:
    validate each complete physical segment
    advance by the segment width
    schedule existing body and binder tasks
    run the existing reconstruction driver
    consume exactly the expected shared suffix
```

## Proof and property connection

The local identity model has nine checked declarations.
The observation model has eight checked declarations.
The segment model has twenty-two checked declarations.
Their retained receipts record checks before the affected Rust implementation.
Normalization also reuses the checked indexed scheduling and raw reconstruction laws.

The [invariant map](../property-maps/IndexedScopeConsumerOperations.json) names every local declaration and its implementation properties.
The map also names the reused normalization laws.
The fixtures generate real engines from a language with two distinct categories.
They cover optional fields, required selected scopes, ordinary neighbors, and sequence neighbors.
Required non-selected fields use the actual field emitters and those same generated drivers.
Their explicit descriptors preserve the original required parameter source.
These component checks do not establish complete constructor activation or primary DDL acceptance.

The property generators vary presence, body depth, free variables, bound coordinates, binder arity, and result offsets.
Negative cases include malformed markers, incorrect categories, missing bodies, extra children, and refused reservations.
No generated reference evaluator replaces an existing engine.

## Run the batch

Run each stage under a six GiB memory limit with swap disabled.
The runner uses one Cargo job and a disk-backed temporary directory.

```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  python3 scripts/verify-scope-consumer-batch.py --stage build
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  python3 scripts/verify-scope-consumer-batch.py --stage emit
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  python3 scripts/verify-scope-consumer-batch.py --stage fixtures
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  python3 scripts/verify-scope-consumer-batch.py --stage regressions
```

The runner checks proof source hashes before compilation.
It retains command output, source hashes, exit codes, and test summaries under `evidence/20261111-scope-consumer-batch-r1`.
Generated crates and build artifacts remain under `target`.
The retained batch passes 126 distinct scoped tests.
These include 24 generated behavior tests, with 22 property tests at 128 cases each.
All 49 mapped declarations have passing implementation properties.
The [batch result](../evidence/20261111-scope-consumer-batch-r1/result.json) identifies the exact receipts and source hashes.

Two regression assertions required correction.
Five previously added grammar constructors changed the census from 2324 to 2329.
The reconstruction assertion now checks segment measurement and exact child consumption before assembly.
All constructor, category, absence-index, and binder-elimination checks remain.
The affected groups pass after these assertion corrections.
Production sources did not change after the passing generated behavior run.
