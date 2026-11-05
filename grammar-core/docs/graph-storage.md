# Named graph storage and default selection

Named rewrite graphs retain their identities throughout source validation, image compilation, encoding, and matcher restoration.
The source sort name identifies the graph.
The image sort identifier identifies the same graph after compilation.
An endpoint sort does not identify a graph because distinct graphs can share an endpoint.

This component supports three tasks: source admission #13965, image transport #13966, and default selection #13967.
Canonical authoring, derivation registration, and public named-graph execution retain their separate implementation tasks.

## Source representation

`TheorySortKindV1::RewriteGraph` contains two fields:

| Field | Meaning |
| --- | --- |
| `endpoint: String` | The immediate endpoint sort name. |
| `rewrites: Vec<u32>` | Strictly increasing indices into the source theory's rewrite roster. |

The graph name remains in `TheorySortV1::name`.
A graph over processes names a grammar category as its endpoint.
A higher graph names another declared graph as its endpoint.
All graph chains must reach the same ordinary grammar category.
The [shared resolver](named-rewrite-graphs.md) checks the actual grammar-category namespace, collisions, unknown parents, cycles, and conflicting roots.
Each immediate endpoint must also exist in the theory sort roster.

Membership validation checks each referenced source rewrite and both endpoint nodes in its actual term arena.
Both nodes must have the graph's immediate endpoint sort.
Duplicate indices, descending indices, missing indices, and assignments to multiple graphs are invalid.
Different graph lists can interleave in source order.
Grouping those lists does not change the source rewrite roster.

Graph metadata identifies membership only.
It does not register derivation constructors, validate stored evidence, execute a transition, or grant authority.
Those operations retain their existing separate checks.

## Host type signatures

`ProjectionHostSignatureV1` contains sorts and constructors, but no source rewrite roster.
A graph type in this signature must therefore have an empty member list and an endpoint in the same signature.
Qualification preserves the graph type and qualifies its name and endpoint with the existing `host::` prefix.
The profile validator and both raw signature consumers reject nonempty member lists.
They do not discard supplied indices or reinterpret them as guest source indices.

## Formal basis and behavior checks

[RewriteGraphStorage.v](../../formal/rocq/rewrite_extension/theories/RewriteGraphStorage.v) supplies 24 source-specific laws checked before the affected Rust edits.
The model connects grouped membership to the existing source-assignment contract and distinguishes source indices from program identifiers.
It also connects dense mask lookup, default selection, image fields, decoded wire observations, and empty host membership.
It reuses the existing graph-resolution, source-assignment, and graph-separation laws.

The codec laws use the existing primitive-read contracts.
They establish the added branch's composition and payload retention, rather than a new proof of every byte primitive.
All 24 exported declarations have closed assumptions.
An independent kernel check covers the new module.
All 151 reused source/object pairs match the previously checked G01 closure receipt.

The [invariant ledger](../../formal/rocq/rewrite_extension/contracts/RewriteGraphStorage.json) maps every exported law to implementation properties and its component owner.
The tests vary names, memberships, equation counts, program positions, wire values, and limits.
They include invalid source/image assignments, actual one-step default execution, explicit action execution, and legacy encodings.
All 653 unit tests in the three affected crates passed.
The 13 new tests include six properties with 304 generated cases.
The full unit run includes those 13 tests.
The [evidence directory](../../formal/rocq/rewrite_extension/evidence/20261105-graph-storage-r1/) retains proof checks, test logs, commands, and source hashes.

Run the focused checks from the MeTTaIL workspace:

```sh
cargo test -p mettail-grammar-core -p dovetail-runtime -p mettail-elab --lib graph_carrier -- --test-threads=1
```

These checks cover the three named components.
They do not establish complete authoring integration, derivation execution, or completion of the M1 milestone.

The [image format](graph-image-storage.md) and [default selection](graph-default-selection.md) describe the other two components.
