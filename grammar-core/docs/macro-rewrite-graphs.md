# Macro rewrite graph declarations

The `language!` source layer retains named rewrite graphs and their rule membership.
It uses the shared graph registry described in [Named rewrite graphs](named-rewrite-graphs.md).
The primary DDL and canonical transport use the same graph identity.
See [Rewrite families](rewrite-families.md) for the complete syntax design.

## Source syntax

A named block declares one graph and assigns its rules to that graph.
An unnamed block declares rules for the default rewrite relation.
The parser accepts repeated blocks at the existing rewrite-block position.

```rust
rewrites Steps(Expr) {
    Named . |- (B) ~> (C);
}
rewrites {
    Default . |- (A) ~> (B);
}
rewrites Higher(Steps) {}
```

`Expr` is an ordinary declared category.
`Steps` names its rewrite graph.
`Higher` explicitly declares a graph whose endpoints belong to `Steps`.
An empty block still declares its graph.
A graph declaration does not add an ordinary category or a constructor.

The parser stores declarations in `LanguageDef.rewrite_graphs`.
It stores every rule in `LanguageDef.rewrites`, in source order.
Each rule retains its optional graph name.
Graph membership does not change a rule's original source index.

## Composition and admission

Full inheritance retains graph declarations and rule membership.
Grammar-only imports omit graphs with equations, rewrites, and logic.
The shared registry checks the complete composed declaration roster before family normalization.
Forward references can therefore resolve across a composition boundary.

Admission rejects duplicate graph names, category collisions, missing endpoints, cycles, and conflicting roots.
Two distinct graph names can share an endpoint.
Each named rule must refer to a declared graph.
A completed rewrite roster must also have unique rule names.
This check runs after automatic injection at both macro and reconstruction entry points.
It also applies to legacy unnamed rules.
Earlier batch reconstruction accepted duplicate names, although channel and source lookups used those names as keys.
Admission now rejects that ambiguous input.
Incremental append preserves its duplicate-name refusal, and the batch path rejects the same source.

## Default execution

The full source roster remains available to validation, reflection, and named graph compilation.
Existing unqualified execution consumers select only rules whose graph is absent.
This selection applies to Dovetail rules, typed native rules, Rho programs, matching entries, and default guard obligations.
Named withholding rules do not alter default congruence.
Named congruence rules do not suppress default automatic injection.

Rho consumers enumerate the full source roster before selection.
Their `PatternId` values therefore retain original source positions.
Native matching IDs still start after the complete source rewrite count.
Source lookup maps retain all rows.

The disposition census retains named rules and records their exclusion from the default request.
It does not claim execution through another lane.
Default simulation, confluence, termination, and coverage use the same unnamed rule selection.

## Identity and reflection

`RewriteDef.graph` preserves each rule's graph name.
`LanguageMetadata::rewrite_graphs` preserves all declarations, including empty graphs.
The automata metadata view and composed metadata retain these declarations.
The `compose_languages!` wrapper concatenates metadata in constituent order.
Each constituent retains its own registry and literal graph names.
This aggregate metadata does not form one admitted namespace.

Language identity includes graph declarations and rule membership when present.
Legacy definitions without graph declarations or memberships retain the existing identity encoding.
Macro expansion and source reconstruction use the same admission and identity functions.

## Incremental append

An appended fragment contains unnamed rules.
The source edit appends after the complete authored rewrite roster.
It inserts inside a final unnamed block or adds an unnamed block after a final named block.

The edit uses the existing macro token lexer and exact brace spans from freshly parsed source text.
It preserves comments, Unicode text, nested groups, raw strings, and optional commas.
It does not parse the language definition again or change existing source indices.

## Verification boundary

The [invariant mapping](../../formal/rocq/rewrite_extension/contracts/MacroGraphPublication.json)
connects the source and execution checks to existing checked models.
The [pre-edit receipt](../../formal/rocq/rewrite_extension/evidence/20261105-macro-graph-publication-r1/proof-reuse-before-edits.json)
records reused proof sources and compiled objects.
Run `python3 scripts/verify-macro-graph-publication.py` from the repository root.
The runner checks the component and affected Rho unit tests.
Use `--stage broad-macros` to run the complete macro unit suite.
The retained evidence records its four baseline failures under tasks 8395 and 13973.
It also records passing runtime and simulation suites, plus a separate constructor-oracle failure in the broader testkit suite.

This component provides source declarations, exact membership, and default selection.
Recursive graph alias fields and graph-specific execution have separate implementation boundaries.
The complete M1 integration requires those boundaries and the primary F1r3lang DDL path.
