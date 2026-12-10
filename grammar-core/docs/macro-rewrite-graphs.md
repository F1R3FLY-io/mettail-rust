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
Recursive graph aliases have the source transport described below.
Graph-specific execution has a separate implementation boundary.
The complete M1 integration requires those boundaries and the primary F1r3lang DDL path.

## Recursive type aliases

A term context can use `Rewrite(T)` as an alias for the unique declared graph with endpoint `T`.
The endpoint must resolve to a named type.
Nested aliases resolve from the innermost endpoint outward.
For example, these declarations make `Rewrite(Expr)` equal to `Steps` and `Rewrite(Rewrite(Expr))` equal to `Higher`:

```rust
rewrites Steps(Expr) {}
rewrites Higher(Steps) {}
```

The existing type reader accepts aliases in both arrow positions and under collection or multi-binder wrappers.
It also accepts aliases in both `HashMap` positions.
These term contexts use the existing type syntax:

```rust
MakeXForm . xform:[Rewrite(Expr) -> Rewrite(Expr)] |- "K" "<" xform ">" : RewriteTransformer;
Pack . entries:Vec(Rewrite(Rewrite(Expr))) |- "[" entries.*sep(",") "]" : Expr;
```

These examples describe source types.
A graph that a term field names gets a generated carrier category after alias normalization.
Thus `MakeXForm` stores `Arc<Steps>`, and the pass also declares `Higher`, because `Pack` names it.
[Stored transformer fields](rewrite-families.md#stored-transformer-fields) describes this carrier.
An alias does not create a graph or an ordinary category, and the carrier comes from the graph, not from the alias.
Stored function execution still needs its typed producer.

| Source type | Normalized type |
|---|---|
| `Rewrite(Expr)` | `Steps` |
| `Rewrite(Rewrite(Expr))` | `Higher` |
| `[Rewrite(Expr) -> Rewrite(Expr)]` | `[Steps -> Steps]` |
| `HashMap(Name, Rewrite(Expr))` | `HashMap(Name, Steps)` |

Resolution uses the complete composed registry at both macro expansion and source reconstruction.
It precedes rewrite-family normalization and generated field queries.
An absent or ambiguous alias produces an error.
A structural operand, such as `Rewrite(Vec(Expr))`, also produces an error.
Raw identifiers, including graph names such as `r#type`, retain their identifier form.

The type normalizer copies the input with the existing stack-safe clone operation.
A mutable worklist then resolves alias chains through the shared registry.
Ordinary wrappers keep their exact child order and metadata.
The normalizer returns the completed type or an error.
An error leaves the input type unchanged.
Ordinary type validation remains the responsibility of the existing admission checks.

Term normalization preserves parameter order, names, and the authored syntax pattern.
It refreshes derived grammar items and bindings through the existing context converter.
Equivalent named and alias forms therefore have the same normalized language identity.
Unresolved aliases produce errors at category and field queries.
They cannot silently select the endpoint category or invent a field carrier.

Bare `Rewrite` remains an ordinary category name.
The existing unary `PathMap(T)` syntax retains its collection kind.
Programmatic `Refined` types retain their variable and predicate payloads.
Legacy rewrite-family contexts retain their existing interpretation.
For example, `[Name -> Rewrite(Expr)]` remains a family in a rule context.
The same expression is an ordinary recursive type in a term context.
A collection, postfix multi-binder, or nested alias in a rule context follows ordinary type parsing.
The later binding-role checker consumes the retained context positions.

The [alias invariant mapping](../../formal/rocq/rewrite_extension/contracts/MacroGraphAliases.json)
records the applicable existing laws and implementation properties.
The [pre-edit receipt](../../formal/rocq/rewrite_extension/evidence/20261105-macro-graph-aliases-r1/proof-reuse-before-edits.json)
records the proof sources and compiled objects checked before implementation.
No new theorem is required for this type transport component.
Run `python3 scripts/verify-macro-graph-aliases.py` for its tests and affected-library checks.
The runner uses disk-backed temporary storage.
The recorded run uses a separate systemd scope with a 4 GiB memory limit and no swap.
