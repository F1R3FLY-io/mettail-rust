# Rewrite binding classification

The shared classifier distinguishes an ordinary rewrite value from an endpoint family before family validation.
An ordinary value can be stored, projected more than once, or applied as a function.
An endpoint family introduces a child transition through its source and target occurrences.

The implementation is [`classify_rewrite_bindings`](../src/rewrite_family/binding_roles.rs).
It uses the existing `RewriteFamilyReader` with explicit source binding information.
It does not parse source text or run a family validator.

## Input and result

Each `BindingDeclaration` retains its original context index, name, complete type handle, and resolved type role.
The caller supplies these declarations in source order after graph resolution.
`NamedGraph` identifies a terminal graph, including the terminal graph of a function result.
A graph inside a collection or function domain alone does not make the whole type a family candidate.
Such a declaration has the `Ordinary` type role.

`LegacyFamily` identifies an explicit legacy family descriptor.
The classifier does not reinterpret that descriptor after a failed check.
The full original type remains available in every successful result.
The classifier does not replace the type with its endpoint category.

Each `ClassifiedBinding` retains the original declaration and every use that refers to that declaration.
The role is `OrdinaryValue` or `EndpointFamily`.
A named family retains its exact graph identity.
A legacy family has no named graph identity.
An ordinary value retains graph information through its unchanged declaration.

## Role decision

| Declared type role | Source evidence | Result |
|---|---|---|
| Ordinary | Any use list | Ordinary value |
| Named graph | An actual matched occurrence on the left | Ordinary value |
| Named graph | One or more endpoint uses and no other use | Family with the same graph |
| Named graph | Value or application use without a matched origin | `FamilyAsValue` |
| Legacy family | One or more endpoint uses and no other use | Legacy family |
| Legacy family | A matched, value, or application use | `FamilyAsValue` |
| Either family candidate | No uses | `MissingFamily` |

A matched field establishes a value origin.
For example, a field extracted from `MakeXForm` stays a value when later expressions apply it or project its result.
Repeated `s` and `t` uses do not change that role.
The property tests exercise stored values with repeated projections, function calls, and external uses.

An endpoint-only context has no matched value origin.
The classifier records its endpoint uses and selects the family path.
The existing family validator then checks pairing, arity, argument variables, lexical dependencies, and context structure.
Classification alone does not establish those conditions.
In particular, repeated endpoint occurrences can pass classification and fail family validation.

The classifier recognizes the existing unary `s` and `t` application shape.
It records the immediate declared call head as an endpoint use.
It scans every argument as a use without imposing the family validator's variable-only restriction.
This distinction permits stored function values with arbitrary typed arguments.

## Source binding information

`RewriteBindingReader` supplies three observations in addition to the existing pattern reader.

| Observation | Meaning |
|---|---|
| `child_binds` | The existing matcher treats this child as a binding position. |
| `child_binder_count` and `child_binder_at` | These names bind within this child only. |
| `payload_role` | The variable payload is a match, a reference, or a binder declaration. |

The reader must derive these observations from the existing source representation and matcher.
A function call head never establishes a matched value origin.
An argument in a computed position also supplies a use, unless the existing matcher explicitly binds that child.
The classifier preserves that distinction through the supplied child observation.

A collection remainder can establish a matched value origin.
A substitution variable or indexed payload supplies a reference.
A map parameter supplies a binder declaration and binds only the map body.
It does not bind the collection input.
The scanner restores the previous scope after each child.
An inner binder with the same name prevents an occurrence from referring to the outer context declaration.

## Coordinates and failure

Pattern coordinates contain the side, preorder node ordinal, and optional variable-payload index.
Each side starts at ordinal zero.
All nodes advance the ordinal, including unrelated nodes and projection arguments.
Uses retain traversal order and duplicate occurrences.
External free uses follow the pattern uses and retain their input indices.
The caller must retain the original immutable source snapshot with these coordinates.

Duplicate context indices or duplicate declaration names cause `DuplicateDeclaration`.
Reader errors, missing reader entries, allocation failures, and counter overflow return errors.
The function returns a complete result only after all declarations pass classification.
It publishes no partial result.
Traversal uses explicit frames, and the depth test uses 20,000 nested nodes on a 256 KiB stack.

For each source node, the scanner checks the relevant lexical scope and declaration roster.
Its storage grows with traversal depth, active binders, declarations, and retained uses.
It does not retain a copy of the complete path for every node.

## Formal and behavior checks

The [role model](../../formal/rocq/rewrite_extension/theories/RewriteBindingRoles.v) proves the decision table and census properties.
The census model takes exact reader observations, including the lexical scope and source coordinate.
It proves occurrence preservation, ordering, duplicates, and shadow exclusion for those observations.
The role theorem proves agreement with the independent admission relation.
Additional laws cover stored values, exact graph identity, escape refusal, legacy separation, missing uses, and absence of fallback.

The model does not prove a frontend's source observations without that frontend's correspondence evidence.
The [behavior tests](../tests/rewrite_binding_roles.rs) exercise the shared scanner with distinct child and payload roles.
The [invariant map](../../formal/rocq/rewrite_extension/contracts/RewriteBindingRoles.json) assigns every model law to its relevant checks.
Existing graph, context-transport, and family proofs remain dependencies.
The proof check reuses their checked source and object hashes.

Run the focused checks from the repository root.

```sh
systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 python3 scripts/verify-rewrite-binding-roles.py --stage proof
systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 python3 scripts/verify-rewrite-binding-roles.py --stage assumptions
systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 python3 scripts/verify-rewrite-binding-roles.py --stage test
```

The runner uses one Cargo job and a disk-backed `target/tmp` directory.
Retained logs and receipts reside in `formal/rocq/rewrite_extension/evidence/20261106-binding-roles-r1`.
Only disposable compiler output resides in `target`.

## Adapter integration

The shared API is complete as a classification component.
Both frontend adapters still need to derive its source observations and consume its result with graph-preserving family plans.
Their current legacy congruence output cannot retain a named graph identity.
Named families must not use that output through endpoint-type erasure.
The parent integration task remains open until both adapters preserve this identity.
The [family design](rewrite-families.md) retains the full syntax and execution requirements.
