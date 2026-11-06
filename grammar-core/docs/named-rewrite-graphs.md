# Named rewrite graph resolution

The shared resolver validates the complete graph namespace before a caller can normalize a type.
It preserves each declared graph name as its identity.
It does not infer identity from declaration position, root, or level.

The API is in `mettail_grammar_core::rewrite_family`.
`RewriteGraphDeclaration` borrows a graph name and its immediate endpoint name.
`RewriteGraphRegistry::admit` returns a private, validated registry with ordered `ResolvedRewriteGraph` rows.
Each row retains the declaration, ordinary root, and positive level.
The registry borrows ordinary names and declaration strings, so their storage must outlive the registry.

## Namespace and parent chains

An ordinary name and a graph name occupy the same namespace.
Admission rejects duplicate ordinary names, duplicate graph names, and collisions between those groups.
Every graph must reach the same ordinary root through declared parents.
Missing parents, cycles, and conflicting roots return an error before a registry becomes available.
An empty graph roster preserves the ordinary namespace and has no selected root.

For `n` declarations, each parent search uses at most `n + 1` inspections.
This bound includes the final ordinary root inspection.
The checked model proves that every valid chain fits that bound.
Declaration permutations preserve roots, levels, and alias results.
The returned roster retains the supplied order.

```rust
use mettail_grammar_core::rewrite_family::{RewriteGraphDeclaration, RewriteGraphRegistry};

let ordinary = ["Proc"];
let declarations = [
    RewriteGraphDeclaration { name: "R", endpoint: "Proc" },
    RewriteGraphDeclaration { name: "R2", endpoint: "R" },
];
let registry = RewriteGraphRegistry::admit(&ordinary, &declarations).unwrap();
assert_eq!(registry.root(), Some("Proc"));
assert_eq!(registry.resolve_alias("Proc"), Ok("R"));
assert_eq!(registry.resolve_alias("R"), Ok("R2"));
assert_eq!(registry.graph("R2").unwrap().level, 2);
```

The names in this example have no special implementation behavior.
Callers supply each ordinary namespace entry once.
A category and its sort metadata describe one entry, so callers must not concatenate those two rosters without reconciling their identities.

## Explicit aliases and recursive types

`resolve_alias` selects a graph by its exact immediate endpoint.
Exactly one declaration must match.
Two distinct graphs over one endpoint remain valid named graphs, but their implicit alias is ambiguous.
The resolver does not select the first match or create a missing graph.

`normalize_type` uses the existing `CanonicalValue` representation.
It checks registered names and recursively replaces explicit rewrite aliases with declared graph names.
Nested aliases follow successive declared edges.
An alias operand must normalize to a named type.
A collection or function operand cannot create a graph.

| Canonical form | Normalization |
| --- | --- |
| `"R"` | Retain the registered name. |
| `["rewrite", T]` | Normalize `T`, then resolve its exact named endpoint. |
| `["arrow", A, B]` | Preserve the tag and both ordered children. |
| `["multi", T]` | Preserve the tag and child. |
| `["vec", T]`, `["bag", T]`, `["set", T]` | Preserve the collection kind and child. |
| `["map", K, V]`, `["pathmap", K, V]` | Preserve the kind and ordered key/value children. |

Unknown names, unknown tags, malformed arities, missing aliases, and ambiguous aliases return errors.
The bare ordinary name `"Rewrite"` retains its registered meaning.
Normalization preserves repeated children and is idempotent.
Alias-free legacy types retain their complete values when their names belong to the ordinary namespace.

## Allocation and cleanup

The implementation uses local iterative worklists and fallible vector and string reservations.
It counts canonical nodes, including list tags, before it builds nested output.
The output buffer reserves that upper bound as its cleanup frontier.
An error dismantles partial lists through that frontier without recursive cleanup or another allocation.
The result becomes available only after one complete normalized root remains.

This local guard does not change the public `CanonicalValue` ownership or cleanup behavior.
Callers retain responsibility for the values they supply and receive.
The registry does not perform evaluation, graph serialization, binding-role classification, or frontend installation.
Those components consume this shared resolver through their existing interfaces.

## Formal basis and behavior checks

The implementation reuses `NamedRewriteGraphs.v` and the canonical-type correspondence from `RewriteCanonicalExtensionTransport.v`.
Both source hashes match the integrated G01 kernel receipt checked before implementation.
No new semantic theorem or alternate type representation was needed.

The [invariant ledger](../../formal/rocq/rewrite_extension/contracts/NamedRewriteGraphsImplementation.json) extracts all 75 declarations from the graph model.
It maps each declaration to named behavior tests and records the reused canonical correspondence.
The [tests](../tests/named_rewrite_graphs.rs) include six properties with 96 cases each and three example tests.
They use an independent finite graph oracle, declaration permutations, renamed names, complete expected type trees, and malformed controls.
The cleanup test uses 8,192 nested type constructors on a 256 KiB thread stack.

All nine resolver tests and all 16 existing rewrite-family tests passed.
The [execution receipt](../../formal/rocq/rewrite_extension/evidence/20261105-named-graphs-r1/results.json) records commands, input hashes, and exact logs.
The tests establish this resolver boundary, including refusal behavior.
They do not establish complete frontend integration or transformer execution.

```sh
cargo test -p mettail-grammar-core --test named_rewrite_graphs --test rewrite_family -- --test-threads=1
```

## Core and image storage

The [graph storage contract](graph-storage.md) describes source admission, exact image membership, and default rewrite isolation.
Graph resolution supplies declarations to these existing compilation and runtime components.

The [canonical declaration path](canonical-rewrite-graphs.md) retains graph records through composition, category exports, and validated core publication.

See [Macro rewrite graph declarations](macro-rewrite-graphs.md) for macro source transport and default rule selection.
