# Rholang cost stacks with a shared prefix

The cost surface form `{% P %}[s]` signs process `P` with one cost signature
`s`. Separately, `s :: S` offers a stack of authority. A stack can continue
linearly or fork after that prefix,
`s :: (A | B)`. The fork is **not** two copies of `s`: every prefix cell is
transferred and consumed once. Both children become eligible only after the
prefix was completely consumed in an earlier event; afterwards they advance
independently. Nested forks apply the same rule at every ancestor.

For example, `a :: (b :: () | c :: ())` has three transfer cells in
preorder (`a`, `b`, `c`), but only one physical `a` cell. A draw for `b`
or `c` before the `a` event, or in that same event, is invalid. After
`a`, either sibling may be drawn first; drawing one does not advance the
other.

The MeTTaIL `language!` grammar represents a fork as `CostStackPar`; the
Rholang lowering worklist constructs one `CostStack` with ordered `cells` and
`parallel_tail` children. No second parser, string reparse, or implicit
duplicated stack is involved. The preorder flattening of its cells exists only
to keep transfer-event identities compatible with the linear protocol. The
tree remains the sole source of branch gates.

For root identity $`r`$ and authored path $`i_1,\ldots,i_n`$,
the branch identity is a domain-separated hash fold
$`\operatorname{child}(p,i)=H(\texttt{f1r3node:cost-accounted-rho:stack-branch:v1}\parallel p\parallel\operatorname{LE64}(i))`$.
The empty path is exactly $`r`$.
A branch carries its parent's ID and the length of that parent's remaining
prefix. A draw in event $`e`$ is ready only if every ancestor has already
reached that length **before** $`e`$; a prefix pop in the same event cannot
release a child. Sorting draw IDs cannot change that rule.

The physical inventory stores the historical linear root prefix in `stacks`
and, only for branched roots, one authenticated `stack_trees` sidecar.
Branch IDs, gates, transfer offsets, and current cells are derived by the
iterative `stack_branches` walker. `validate_stack_birth` compares a
claimed flat transfer-event list to the tree preorder without cloning either.
The walker and validator take no host-work budget. Their worklist and result
grow only with the branches and cells of the stack tree, and each growth uses
fallible allocation. A mismatched flat list, unknown branch, premature child draw,
or attempt to spend one cell twice is refused.

Settlement requires a checked chronological witness for branched stacks.
The native entrypoint compares requested draws with that witness before it selects receipt occurrences.
Draw, cell, and receipt-byte limits remain explicit.
The current entrypoint does not use a branch-search host-work budget.
The four branch-charge laws in `RholangCostSurface.v` describe the historical meter removed by decision DR131.
These laws do not describe current runtime charging.

The protobuf `CostStack.parallel_tail` field is additive, tag 2.
Legacy event and cold-store bincode omit that field, including its empty length.
Old linear bytes and hashes remain exact.
CostV1 retains the cells-only layout.
Authenticated CostV1 entrypoints reject parallel tails, including tails in quoted signatures.
CostV2 encodes and decodes the complete tree.
The caller supplies the authenticated codec epoch.
Raw positional bytes do not select the epoch.
Linear authority witness IDs retain the v9 domain and serialization.
Witnesses with any tree use a separate tree-bound domain.
This stack rule alone does not make an arbitrary Cost(G) grade fundable:
a selected, installed host projection must first reconstruct this exact
constructor profile and pass the separate live-supply admission check.

The one-prefix cursor and independent-sibling laws are proved in
[`RholangCostSurface.v`](../../formal/rocq/rho_bridge/theories/RholangCostSurface.v).
Executable obligations cover syntax and lowering
([`rholang_cost_syntax.rs`](../../languages/tests/rholang_cost_syntax.rs),
[`rholang_cost_lowering.rs`](../../rholang-runtime/tests/rholang_cost_lowering.rs)),
and the integration workspace covers legacy and CostV1 linear fixtures, CostV2 branch fixtures,
deep protobuf and trait teardown, and physical settlement.
The [task9958 evidence record](../design/audits/task-9958-shared-prefix-evidence.json)
records the reused proof and 18 passing scoped tests.
The two generated properties each ran 16 cases.
The record retains two earlier build failures and the exact artifact repair.
No source change or proof rerun was required.

## Cost syntax and lowering proofs

The cost refinement uses the existing parser admission rules, scope models, and worklist storage model.
The models and their property obligations are listed in the
[cost proof/property map](../design/audits/cost-surface-proof-property-map.json).
The map distinguishes formal results, behavioral checks, reused evidence, and historical charge laws.

| Model | Proven behavior | Implementation boundary |
|---|---|---|
| [Cost precedence](../../formal/rocq/rho_bridge/theories/RholangCostPrecedence.v) | Independent admitted readings have one erased cost shape. | The proof fixes admitted Name/Proc atoms and grouping boundaries. |
| [Cost child scope](../../formal/rocq/rho_bridge/theories/RholangCostChildScope.v) | Immediate cost children retain the parent environment and exact lexical lookup. | Delegated process, name, and receive jobs retain their existing binder rules. |
| [Cost worklist](../../formal/rocq/rho_bridge/theories/RholangCostWorklist.v) | Logical storage has a linear bound, and completed execution retains one result. | The bound counts scheduled occurrences and excludes payload bytes and environment storage. |

For example, `a (*) b -o c (*) d` has a transfer root with two compound children.
Transfer associates to the right, while compound associates to the left.
Parentheses preserve the enclosed cost shape.
The prefix-power law covers `#` when its power exceeds both binary powers.
Its process body remains an admitted process atom in this model.
The proof does not establish complete parser recognition or uniqueness across different atomizations.

The worklist bound uses $`N`$ for the number of projected scheduling occurrences.
Uniform signing can schedule one signature at several continuation boundaries, so each visit contributes separately.
Let $`W`$ and $`V`$ denote retained work slots and value slots.
Every reachable modeled state satisfies $`W + V \leq 2N`$.
The proof also bounds the temporary signature roster by its authored chain extent.
These logical counts are not allocator or resident-memory limits.

The chain projection preserves signature identities, repeated occurrences, source order, and one optional grouped tail.
Coalescing consecutive cells reduces the projected scheduling tree without copying a shared prefix.
Alias projection covers grouping and direct child forwarding.
Canonical wire sorting remains separate from authored signature order.

Property groups C1 through C4 connect these models to implementation behavior.
C1 checks every parser reading against independent expected shapes.
C2 checks complete canonical wire values and authority-preserving refusals.
C3 checks exact bound indices under generated enclosing scopes.
C4 measures actual worklist counters, inspects actual cost scheduling, and exercises deep lowering on a small thread stack.
The numeric storage checks and the deep execution check establish different obligations.
The property map records their execution status separately.

## Focused verification

Run these commands from the MeTTaIL repository root.
Use the repository toolchain and one build job.

```sh
CARGO_BUILD_JOBS=1 cargo test --locked -p languages --no-default-features --features rholang,rho-codegen,dovetail-codegen --test rholang_cost_syntax -- --test-threads=1
CARGO_BUILD_JOBS=1 cargo test --locked -p runtime --lib worklist::tests -- --test-threads=1
CARGO_BUILD_JOBS=1 cargo test --locked -p rholang-runtime --no-default-features --features rholang-runtime --test rholang_cost_lowering -- --test-threads=1
CARGO_BUILD_JOBS=1 cargo test --locked -p rholang-runtime --no-default-features --features rholang-runtime --lib generated_cost_schedule -- --test-threads=1
```

The syntax properties compare every returned reading with an independently specified constructor shape.
The wire properties compare complete encoded values after the existing signature canonicalizer.
The scope properties use the public preparation entrypoint and its source receipt.
They vary binder widths, selected variables, receive depth, and signing mode.

For an outer binder at position $`j`$ in a scope of width $`n`$, its index is $`b = n - 1 - j`$.
A nested scope of width $`m`$ shifts that outer index to $`b + m`$.
A local binder at position $`k`$ has index $`m - 1 - k`$.
Signed-bind sources and signatures use the environment before their receive introduces new bindings.
The continuation uses the extended environment.

The storage property reads the real worklist vectors and counters after each complete generated transition.
The scheduling property calls the real cost entry methods and checks exact child references, including repeated references.
The deep test supplies a direct abstract syntax tree, with 4,096 grouping nodes and 4,097 stack cells.
It lowers and destroys that tree on a 256 KiB thread stack.
It does not use parser depth as evidence for lowering depth.

The Rocq project registers all three refinements in `_CoqProject`.
Build their dependency closures with these targets.

```sh
make -C formal/rocq/rho_bridge theories/RholangCostPrecedence.vo theories/RholangCostChildScope.vo theories/RholangCostWorklist.vo
```

The proof/property map records the exact source hashes and verification receipts.
The formal receipt includes declaration assumption checks and an independent kernel check.
Existing signed-preparation and native cursor evidence retain their separate source-identity records.
