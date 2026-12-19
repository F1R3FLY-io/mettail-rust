# The rholang-codegen unit tests on the cost-accounted line

Branch `f1r3lang-ca/codegen-tests`, cut from `f1r3lang-ca/trunk` at `de324c1`.

## 1. The tests did not compile: fixed

`guard_closure`'s test `a_new_rhoapi_constructor_cannot_silently_become_closed`
matches every `ExprInstance` and `ConnectiveInstance` case without a wildcard,
so that a new case in the node's schema stops the build until a decision is
recorded. The node crates at the `f1r3lang-ca` pin have three expression cases
(lambda, application, Pi type) and eleven connective cases the test did not
list. T-3b made the decision in the code (each is refused; `T-3b.md`, G1 to
G3) and did not record it in the test.

The test now lists those cases, and asserts that each is refused: a term made
of one of them is not binder-closed, and for the three expressions its
operands are not ground. No decision is changed.

Run: the 17 `guard_closure` tests pass.

## 2. Thirteen small-stack tests abort: not fixed

With the build repaired, 422 of the 435 unit tests pass. Thirteen abort with a
stack overflow. Each builds a term 2,000 or 20,000 levels deep on a thread
with a 256 KiB stack:

- `dynamic_admission`: `canonical_hash_descends_to_a_deepest_leaf_on_a_small_stack`,
  `literal_category_admission_uses_a_worklist_on_a_small_stack`,
  `recursive_category_admission_is_stack_safe_at_extreme_depth`
- `reflected_codec`: `reflected_codec_assembly_error_drops_deep_owned_children_on_small_stack`,
  `reflected_codec_walk_and_error_cleanup_are_small_stack_safe`
- `rho_net_drive`: `transcription_and_rebuild_handle_depth_2k_on_a_256k_stack`,
  `scion_pdas_handle_deep_inputs_on_a_256k_stack`,
  `shift_and_template_rebuild_are_stack_safe_at_twenty_thousand_levels`
- `rho_net_flt`: `host_oshift_handles_twenty_thousand_lambdas_on_a_small_native_stack`
- `rho_net_lower`: `deep_ac_template_lifecycle_and_instantiation_fit_on_a_small_native_stack`,
  `deep_nested_match_policies_fit_on_a_small_native_stack`,
  `reflection_pda_handles_deep_and_wide_inputs_on_a_256k_stack`
- `validate`: `closed_ground_validation_handles_depth_twenty_thousand_on_a_small_stack`

For two of them (the first `dynamic_admission` test and the `validate` test)
a debugger shows the overflow in the compiler's drop code for
`models::rhoapi::Par`: dropping a deep `Par` recurses once per level. The
other eleven were not traced; the same cause is assumed, not shown.

`RUST_MIN_STACK` does not help, because each test sets its own stack size, and
the workspace's stack policy (`.cargo/config.toml`) is that these must pass on
a small stack.

Why this is not fixed here:

- A fix belongs in the node's `models` crate (a `Drop` for `Par` that does not
  recurse), which every tranche uses. That is not a test repair.
- The other course is to raise the stack or lower the depth in the tests,
  which weakens them.

Not checked: whether these tests passed against the node crates this
repository pinned before the `f1r3lang-ca` line.

The other thirteen tests with `stack` in their names pass.
