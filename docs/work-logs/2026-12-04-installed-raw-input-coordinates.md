# Installed raw input coordinates

Task 14783 requires complete copied stored fields. R4 exposed two source connection errors before the five new behavior properties started.

Canonical `tok(name, None)` retained a TokenKind in the authored store but emitted a noncapturing Core token. The original action worker retains `__tok_<name>`.

The argument plan also used one index for action groups and raw reduction inputs. Optional groups have one action head and several raw inputs.

The repair must preserve the original implicit capture. It must keep raw indices, full action paths, selected component coordinates, and semantic ordinals separate.

The local model checks the connection from each ordered raw path to its existing selected component. It preserves payloads and whole-value eligibility. A missing component or changed path refuses the complete result.

The original iterators and selector remain authoritative. Existing laws cover component authority, Optional paths, capture identity, raw constants, and original reduction behavior. The new model does not repeat those laws.

The model, source correspondence, and proof runner are ready for review. The proof has not run. Rust changes and test amendments remain pending.

The five R4 failures remain in `formal/rocq/prattail_wpda_runtime/evidence/20261203-stored-source-batch-r1/rust-r4-check-2.log`. The older copied-scope mapping property passed in check 3. No fixture assertion was removed.
