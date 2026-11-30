Task 14695 adds the owned source constructor roster. The roster retains semantic metadata for each selected engine rule. It uses the original category policy for semantic tags. Engine rule coordinates identify the selected row. They do not define its semantic tag.

The implementation calls the existing `complete_category_variants` worker. It retains authored order, permitted variables, native literals, and the original domain declaration order. Each domain retains the `Lam`, `MLam`, `Apply`, and `MApply` tag positions. The `MLam` position does not add a parser rule.

Each source row retains its tag, transparency, and ordered field kinds. The existing field layout and declared field shape workers supply the physical field observations. A scope remains one field with its domain, body category, multiplicity, and Optional flag. Token and guest captures remain separate field kinds. The roster does not copy the action schedule.

Synthetic rows require the selected `SyntheticRole` and its matching source context. Category and domain observations come from the admitted source records. Labels alone do not authorize a role. Unknown source categories and incompatible role contexts refuse the profile.

The existing flat constructor profile keeps its identity-plan and field checks. Source rows retain metadata for fields that the flat profile cannot represent. This component does not publish those values or extend parser action support. The complete carrier, closed view, equality, hash, and lifecycle work remain in parent task 14682.

The [invariant map](../../formal/rocq/prattail_wpda_runtime/property-maps/OwnedSourceConstructorRoster.json) records the source hashes and reviewed proof evidence. It separates inherited synthesis premises from the branches exercised by this component. Checkpoints 31297 and 31324 record the reuse review. This component adds no model or proof run.

All seven [roster tests](../../prattail/src/wpda_owned/semantic_roster/tests.rs) passed in the [second run](../../formal/rocq/prattail_wpda_runtime/evidence/20261128-owned-synthesized-actions-r1/rust-r2-check-2.json). Three properties each use 64 generated cases. Their expected values use the original category policy, explicit tag offsets, and independently specified field vectors. The receipt pins the tested source manifest and log.

The [first run](../../formal/rocq/prattail_wpda_runtime/evidence/20261128-owned-synthesized-actions-r1/rust-r1-check-2.json) remains in the evidence history. Five tests passed, and two synthesis fixtures failed Core admission because their constructor IDs were sparse. The fixture repair uses the dense permutation `[2, 1, 3, 0]` and updates each referenced reduction. Only the two synthesis properties use this helper. The original sparse direct-roster controls remain unchanged. The repair changes no production validation or expected tag formula.

The focused command is:

```sh
cargo test --locked -p prattail --lib wpda_owned::semantic_roster::tests:: -- --test-threads=1
```
