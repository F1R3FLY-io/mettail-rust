# Canonical rewrite graph declarations

Canonical `language/3` values can declare named rewrite graphs with an optional `rewrite_graphs` list.
The `language/4` projection path accepts the same declarations.
Each record has exactly two required identifier strings: `name` and `endpoint`.

```json
{
  "mettail": "language/3",
  "name": "Example",
  "types": ["Expr"],
  "rewrite_graphs": [
    {"name": "Step", "endpoint": "Expr"},
    {"name": "Higher", "endpoint": "Step"}
  ]
}
```

`Step` identifies a graph over `Expr`.
`Higher` identifies a graph over valid `Step` evidence.
A graph declaration initially creates a theory sort with an empty rule membership list.
It does not create a grammar category, production, evidence constructor, or execution permission.
An existing unnamed rewrite remains unnamed when graph declarations are present.

## Admission and composition

The existing canonical decoder checks record shapes and identifiers.
The [shared graph registry](named-rewrite-graphs.md) resolves the complete composed declaration list.
Forward references are valid, including references across an `extends` boundary.
All graph chains must reach the same declared ordinary category.
Missing endpoints, cycles, conflicting roots, duplicate names, and category collisions are errors.

| Operation | Declaration behavior |
| --- | --- |
| Direct value | Retain declaration order and immediate endpoint names. |
| `extends` | Append local declarations after inherited declarations. Reject duplicate graph names, including identical records. |
| `includes` | Retain the existing grammar projection. Exclude semantic graph declarations. |
| `mixins` | Retain the existing grammar fragment projection. Exclude semantic graph declarations. |
| `exports` | Rename an authored category and its graph endpoint references. Reject a target that names a category or graph. |

Exports retain their existing category-only scope.
The decoder checks the complete graph registry before it applies exports.
This check prevents a rename from making an unknown endpoint valid.
Graph names and references to higher graphs retain their identities.

An absent list and an empty list produce the same empty graph roster and the same core encoding.
Composition omits an empty declaration list.
`language/2` rejects the `rewrite_graphs` field, including an empty list.
Values without this field retain their existing version and encoding behavior.

## Core publication

The schema lowerer adds each declared graph through the existing theory sort insertion function.
It preserves source declaration order after the ordinary syntax sorts.
Each sort uses the [graph storage representation](graph-storage.md), with its immediate endpoint and empty membership list.
The [ordinary alias resolver](canonical-graph-aliases.md) resolves recursive term and equation types against the complete registry.
The lowerer then constructs recursive sorts and compiles existing rules.
The [membership compiler](canonical-graph-membership.md) assigns named rules at their actual source rewrite positions.
Final `LanguageCore` validation remains mandatory.
A shape, registry, compilation, or final validation error returns no language artifact.

The existing structural core envelope and `Data` encoder preserve these sorts exactly.
The declaration path introduces no parser, serializer, graph evaluator, or replacement type representation.
Evidence registration, rule membership, and stored function values have separate contracts.

## Formal basis and tests

The implementation reuses the checked [P16 canonical transport model](../../formal/rocq/rewrite_extension/docs/P16.md) and shared graph registry laws.
The registry laws establish rooted resolution, namespace rejection, order independence, and injective renaming.
The P16 laws establish closed records, exact source positions, version restrictions, and publication failure behavior.
The [invariant map](../../formal/rocq/rewrite_extension/contracts/CanonicalGraphDeclarations.json) connects the applicable laws to implementation properties.
No new theorem was needed for this component.

Before the source edits, all 151 source/object pairs matched the existing checked G01 closure.
The [evidence directory](../../formal/rocq/rewrite_extension/evidence/20261105-canonical-graph-declarations-r1/) records that comparison, source hashes, commands, and test results.
All 224 `mettail-elab` unit tests passed.
The eight new tests include five properties with 240 generated cases.
Generated cases vary names, graph parents, declaration order, composition boundaries, malformed records, exports, versions, and final validation failures.

Run the component tests from the MeTTaIL workspace:

```sh
cargo test -p mettail-elab --lib canonical_graph_declarations -- --test-threads=1
```

The full affected-crate check uses:

```sh
cargo test -p mettail-elab --lib -- --test-threads=1
```
