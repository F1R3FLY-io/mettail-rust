# Task 14788: runtime dependency correction

The runtime-only check cannot resolve `mettail_grammar_core` from `runtime/src/flt_node.rs`.
The new validator imports are unconditional. Runtime has no features section and no direct grammar-core dependency.
PraTTaIL already depends on grammar-core, but that transitive dependency does not establish runtime's import.

Add `mettail-grammar-core = { path = "../grammar-core" }` to runtime's normal dependencies.
Add the existing package name to runtime's Cargo.lock dependency list.
No new package, version, checksum, feature, or public type changes.
Grammar-core depends on rigail and semantic-key. Neither crate depends on runtime, so the correction adds no cycle.

The correction only changes dependency metadata. All original worker bodies and the 24 checked source comparisons remain unchanged.
Reuse the successful OwnedGuestPredicateSource composition receipt and its original-law premises.
The source archive continues to identify the exact validator, scalar projections, call order, and hash order.
No new theorem or proof run is required.

Root applies the correction only after the current batch ends.
The existing runtime-only FltNode controls remain required. Do not replace them with a feature-enabled aggregate check.
Rust validation remains pending.
