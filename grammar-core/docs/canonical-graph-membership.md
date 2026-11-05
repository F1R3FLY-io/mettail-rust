# Canonical rewrite graph membership

A canonical rewrite record can select a declared graph with an optional `graph` identifier.
The existing flat `rewrites` list retains source order.
The following complete `language/3` value assigns `Advance` to `Step`.

```json
{
  "mettail": "language/3",
  "name": "Example",
  "types": ["Expr"],
  "rewrite_graphs": [{"name": "Step", "endpoint": "Expr"}],
  "terms": [
    {"label": "Zero", "category": "Expr", "syntax": [["lit", "zero"]]},
    {"label": "One", "category": "Expr", "syntax": [["lit", "one"]]}
  ],
  "rewrites": [
    {"name": "Advance", "graph": "Step", "left": ["Zero"], "right": ["One"]}
  ]
}
```

The graph selection identifies the declared graph, not its endpoint category.
Two graphs can have the same endpoint and different members.
An absent `graph` field leaves the rule unnamed.
An empty string, wrong value kind, unknown name, or ordinary category name is invalid.
Equations reject the field.
`language/2` rejects it even when no graph declarations are present.

## Compilation and source identity

The existing rule compiler produces one source rewrite per canonical record.
Family normalization can change its context, endpoints, and premises without producing additional source rewrites.
The compiler reads graph selection from the original record.
It attaches membership where it appends the actual compiled rewrite.

| Value | Meaning |
| --- | --- |
| Canonical record position | Position after the existing language composition rules. |
| Source rewrite index | Actual append position in `TheoryCoreV1.rewrites`. |
| Image program identifier | Position after image compilation, including equation programs. |

The graph member list stores source rewrite indices.
It retains actual append offsets when the compiler receives a nonempty rewrite roster.
Rule names and image program identifiers do not determine membership.
The existing composition and replacement paths preserve each retained record's graph field.

Both compiled endpoint nodes must have the graph's immediate endpoint sort.
The compiler checks this condition before it appends the member and rewrite.
It converts the source index to `u32` with an overflow check and reserves member capacity with a fallible allocation.
Final `LanguageCore` validation checks the complete artifact again.
A failed rule or final validation returns no published language.

The [image carrier](graph-image-storage.md) retains these source indices exactly.
The [default selection rule](graph-default-selection.md) excludes named members from unnamed rewriting.
Explicit rule selection keeps its existing behavior.
Membership metadata does not create derivation constructors or execution receipts.

## Formal basis and behavior checks

The implementation reuses checked P16 graph-selection and source-position laws and the graph storage laws.
The [invariant map](../../formal/rocq/rewrite_extension/contracts/CanonicalGraphMembership.json) states each reused obligation and its implementation tests.
Source-position reuse covers the membership projection of P16.
It does not claim completion of P16's derivation registration or typed-context requirements.

The source tests cover interleaved owners, composition order, existing rewrite offsets, family normalization, wrong selections, endpoint mismatches, and late failure.
The runtime property starts with canonical records and checks image membership and actual default execution.
Equation counts vary so that image program identifiers differ from source rewrite indices.
The seven new tests include five properties with 240 generated cases.
All 230 elaborator tests and all 190 runtime tests passed.

Run the retained verification script from the workspace:

```sh
python3 scripts/verify-canonical-graph-membership.py
```

The script runs both affected crates and writes results under the [formal evidence directory](../../formal/rocq/rewrite_extension/evidence/20261105-canonical-graph-membership-r1/).
The directory also retains the preimplementation proof check and a manifest of permanent model source paths.
Models, tests, documentation, and verification scripts remain outside `target/`.
Compiled objects and temporary compiler files can use `target/` because they are reproducible build output.
