# Canonical graph value types

Canonical `language/3` and `language/4` values support graph aliases in ordinary term parameters, binder parameters, and equation contexts.
The alias `["rewrite", T]` selects the unique declared graph whose immediate endpoint is the resolved name of `T`.
The alias requires an existing graph declaration.
A named graph remains available through its identifier string.

For these declarations, `["rewrite", "Expr"]` resolves to `"Step"`.
The nested alias `["rewrite", ["rewrite", "Expr"]]` resolves to `"Higher"`.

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

## Recursive types

The existing type reader accepts aliases at every child position in an ordinary value type.
Resolution preserves structure, child order, repeated occurrences, and collection kind.
An alias operand must resolve to a named type.
A collection or function operand is an error.

| Type | Canonical form |
| --- | --- |
| Named type | `"Step"` |
| Graph alias | `["rewrite", "Expr"]` |
| Function | `["arrow", ["rewrite", "Expr"], ["rewrite", "Expr"]]` |
| Multiple values | `["multi", ["rewrite", "Expr"]]` |
| Vector, bag, or set | `["vec", ["rewrite", "Expr"]]`, with `bag` or `set` as alternatives |
| Map | `["map", ["rewrite", "Expr"], ["rewrite", ["rewrite", "Expr"]]]` |
| Path map | `["pathmap", ["rewrite", "Expr"], "Expr"]` |

Term parameters retain their existing `param`, `binder`, `binders`, and `optional` forms.
A binder still requires an arrow type.
Aliases change its endpoint names without changing the binder name, body name, or multiplicity.

## Composition and resolution

Fragment decoding retains each explicit alias in the existing private type representation.
The decoder rejects new ordinary alias forms in `language/2` before composition.
A newer importing language cannot bypass that source version check.

The complete composed graph registry supplies alias resolution.
This permits forward declarations across `extends` boundaries.
The decoder resolves ordinary types before exports, so an export cannot make an unknown endpoint valid.
Exports then rename the normalized ordinary category references through the existing traversal.

The resolver follows this sequence:

1. Admit the complete ordinary category and graph declaration lists.
2. Visit each type with the existing explicit work stack.
3. Preserve each declared type name and structural constructor.
4. Resolve an alias after its operand has resolved to a name.
5. Reject missing, ambiguous, unknown, or structural alias operands.

The implementation uses the shared registry's `resolve_alias` operation.
It adds no parser, type serializer, graph declaration, or category mapping.
An invalid registry returns an error before a normalized schema becomes available.

## Equation compilation and source retention

Equation contexts contain ordinary values.
Each context entry keeps its existing `["typed", name, type]` form.
For example, `["typed", "f", ["arrow", ["rewrite", "Expr"], "Expr"]]` declares an ordinary function value.

The schema retains the raw equation records and their original context types.
A separate type roster stores decoded context types at the same equation and context positions.
Normalization and export renaming update this type roster.
The compiler preparation checks both roster lengths before it replaces any local context type.
Omitted contexts remain omitted.

Signature construction registers recursive context sorts through `ensure_theory_sort` after the existing term signature rows.
Each local compiler entry receives the exact sort name returned by that function.
A sort can therefore appear only in an equation context.
No unrelated term declaration is required to create that sort.

The behavior properties compile equations that exchange two applications of the same function.
The function's argument sort can contain graph aliases, functions, or collections.
Those sorts appear only in the equation context.
The properties compare the complete resulting language with the equivalent language that uses explicit graph names.

## Binding roles and grammar fields

The legacy rewrite-family decoder retains its existing strict ordinary-type check.
Its family path still recognizes endpoint-family declarations.
An unsuccessful family check cannot select the new ordinary alias path.
Rewrite-context classification must select the binding role before ordinary value normalization.

Authored capture observes normalized term types.
It rejects an unresolved alias through the existing decode error.
It does not record an unsupported type or invent a physical grammar category.
A resolved graph name alone does not supply evidence constructors or physical function fields.
Those components retain their existing producer contracts.

This component changes the canonical DDL schema reader and its semantic compiler input.
It does not complete the separate surface `language!` or F1r3lang parser integration.
The shared normalization laws apply to those integrations through their existing owners.

## Formal basis and validation

The implementation reuses the checked [named graph model](../../formal/rocq/rewrite_extension/theories/NamedRewriteGraphs.v) and [P16 transport model](../../formal/rocq/rewrite_extension/docs/P16.md).
The laws cover exact recursive expansion, complete registry admission, structural preservation, idempotence, renaming, and legacy types.
P16 supplies the ordinary equation context and original position contracts.
The [invariant map](../../formal/rocq/rewrite_extension/contracts/CanonicalGraphAliases.json) links applicable laws to implementation behavior properties.
This mapping does not claim that normalization completes evidence registration or rewrite-context classification.

Before implementation, all 151 source and compiled proof pairs matched the existing checked closure.
No new theorem or proof run was required.
All 239 `mettail-elab` unit tests passed under a 4 GiB memory limit.
The nine new tests include five properties with 240 generated cases.
The tests also check malformed forms, complete composition, exports, roster mismatches, legacy families, and cleanup on a small stack.

The [evidence directory](../../formal/rocq/rewrite_extension/evidence/20261105-canonical-graph-aliases-r1/) contains proof reuse, source hashes, commands, and results.
The [verification script](../../scripts/verify-canonical-graph-aliases.py) stores retained evidence there.
Models, tests, scripts, and documentation remain outside `target/`.

Run the checks from the MeTTaIL repository root:

```sh
mkdir -p target/compiler-tmp
systemd-run --user --scope --quiet -p MemoryMax=4G -p MemorySwapMax=0 \
  --setenv=TMPDIR="$PWD/target/compiler-tmp" \
  python3 scripts/verify-canonical-graph-aliases.py
```
