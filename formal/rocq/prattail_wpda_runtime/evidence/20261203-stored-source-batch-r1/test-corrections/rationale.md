# Tasks 14783 and 14788: test compilation corrections

The combined patch changes three test statements. It preserves every fixture, oracle, and assertion.

Task 14788 qualifies the existing grammar-core alias with `self::core`.
The ordinary control retains its ActionArg owner and borrows the Term value.
This change avoids a move from a type with Drop. It preserves the same downcast and generated-key comparison.

Task 14783 imports `Binder`, `Scope`, and `Var` from `mettail_runtime`.
The test calls `Scope::unsafe_body()`, which belongs to the existing runtime wrapper.
The wrapper forwards closing to the original `BoundTerm::close_term` operation in `runtime/src/binding.rs:262`.
The same module reexports the original Moniker Binder and Var types.
The correction adds no dependency and changes no closing operation.

R1 and R2 retain 41 distinct passing tests: 21 source and FltNode controls, 16 codec tests, and four kernel tests.
Three macro properties and thirteen runtime tests did not execute because compilation failed.
The separate Guarded generator repair remains required. This patch does not change the Guarded fixture or disable generation.

The source receipts remain in `formal/rocq/prattail_wpda_runtime/evidence/20261203-stored-source-batch-r1/`.
R2 checks 3 and 4 record the codec and kernel passes.
R2 checks 5 through 7 retain the runtime import failure.
No test, proof, or build ran to prepare this patch.
