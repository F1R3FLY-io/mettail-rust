# Task 8996: Kernel closure differential property

Task `mettail-m1-lookahead-kernel-diff` adds generated closure coverage to the existing finite theory tests.
The production matcher, normalizer, and proof sources remain unchanged.
Progress 31738 records the proof reuse before the test edit.

The existing generated property checks one step.
The existing closure helper previously used a fixed matrix.
The new 64-case property varies rule order, duplicate targets, term depth, literal leaves, and an intrinsic premise.
The property compares all occurrence paths with the independent whole-normalizer entry point.
It checks exact terminal keys, complete first-hop receipts, and additional trace multiplicity.

The helper checks intrinsic receipts at each visited state.
It identifies the rule through `TheoryRuleOriginV1::Rewrite { source: 0 }`.
It checks the opcode, premise index, ordered input keys, Boolean result key, and positive work.
Other rules retain empty premise lists.
Terminal inputs retain empty occurrence lists.

The existing fixed twelve-layer control remains.
The existing exact-limit, one-under-limit, cancellation, literal-root, and intrinsic controls remain.
The test file contains six tests after this change.

The [property map](../../formal/rocq/runtime_grammar/property-maps/SemanticNormalizationKernelDiff.json) lists the exact reused laws and property connections.
`SemanticNormalization.v` has SHA256 `65b9b6882d3452967f15cf941c824c4555e8a3c33427a251d04cf107c7a88e51`.
Task 8992 progress 16449 records its checked commit `cc564f75c2564b328504952c02c98f90e3f41ade`.
The existing laws require complete enumeration and valid witnesses.
They do not prove general equivalence between the two Rust algorithms.
The generated property checks that correspondence within its finite domain.

The [previous receipt](../../formal/rocq/rewrite_extension/evidence/20261202-source-kernel-batch-r1/rust-r2-check-6.json) reports five passing tests.
That receipt does not validate the new property or helper assertions.
The tested source SHA256 is `6f8aaeb41d5b4556e4813103e0b2e9e9491f771d44aa213b6b6b9bc4bbba6598`.
The [new receipt](../../formal/rocq/runtime_grammar/evidence/20261203-kernel-diff-r1/rust-r1-check-1.json) reports six passing tests and no failures.
The new property passed 64 generated cases.
The five existing controls also passed.
The command took 13.13 seconds, including 1.35 seconds of test execution.
The source manifest remained unchanged during the run.

The shared batch used:

```text
cargo test --locked -p dovetail-runtime --test lookahead_kernel_diff -- --test-threads=1
```

The receipt, log, summary, and exact source manifest are retained with the evidence.
The finite task output is complete.
Final campaign acceptance remains deferred.
