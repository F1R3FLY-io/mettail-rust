# Sole Map field dispatch

Task 14733 blocks task 14701. Task 14701 is now a parent.

The generated Map fixture failed before its property ran. All 12 errors came from the sole-collection path.
The AST used `HashMapLit<Expr, Expr>`. The generated operations used bag counts or rebuilt a `HashBag`.

The repair keeps the Map fixture. It routes required sole Map fields through the existing regular field workers.
Those workers retain two ordered slots per entry. The first slot holds the key. The second slot holds the value.
The independent flatten helper now accepts only same-category bags.

The source change has three production files:

- `macros/src/gen/term_ops/subst.rs` selects the existing regular Map workers.
- `macros/src/gen/term_ops/normalize.rs` restricts the bag flatten helper.
- `macros/src/gen/generatability.rs` names the unavailable Map sampler.

The existing regular collection matcher still refuses matching. Random and exhaustive Map sampling remain unavailable.
List, Bag, and Set keep their existing routes. The repair adds no parser, collection algorithm, or evaluator.

The local model has ten laws. Compilation, closed-assumption checks, and the kernel check passed before the Rust draft.
The check used 512 MiB with no swap. It completed in 12.211 seconds.
The receipt is `formal/rocq/rewrite_extension/evidence/20261201-sole-map-dispatch-r1/proof-before-rust.json`.

The model proves exact metadata transport and the local dispatch change. It also proves the bag helper condition.
The existing field-layout and exact collection-key proofs remain in use. Their algorithms are unchanged.
The old sole-collection shape theorem describes the original route. It does not prove the new Map dispatch.
The property map records each reused premise and this limit.

The new generated property checks actual emitted constructor code. It varies field order, extra fields, and optional fields.
It checks pair reconstruction and rejects bag-count emission. It also retains List, Bag, and Set controls.
The existing generated AST property tests actual Map semantic keys and malformed pair refusal.

The local dispatch property passed all 64 generated cases in R8.
The actual generated AST key property passed all 64 cases in R9.
The property compares homogeneous Map pairs and checks malformed pair refusal.
The [R9 receipt](../../formal/rocq/prattail_wpda_runtime/evidence/20261128-owned-synthesized-actions-r1/rust-r9-check-3.json) records the actual AST result.

The property map retains the earlier compilation and setup failures.
The final fixture uses the existing category syntax, borrowed assertions, and independently published grammar metadata.
The original proof source and receipt hashes remain unchanged.
The root owns the completion commit.
Final M1 acceptance remains outside this task.
