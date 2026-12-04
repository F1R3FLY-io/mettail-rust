# Task 14785: prior-proof result

The local source-publication proof passed on attempt 3. This result supports implementation. It does not complete task 14785.

The check compiled the model and its assumptions, then ran independent `coqchk`. All three claims are closed. The check took 13.566 seconds.

The runner verified `memory.max=536870912` and `memory.swap.max=0`. Both scratch paths used disk storage.

The passed claims cover the exact End prefix and fields, one complete original root, and refusal after a reached failure.

The existing property map and plan remain frozen inputs. The [result map](../../formal/rocq/rewrite_extension/property-maps/InstalledSourcePublicationResult.json) records the current proof status.

The [passing receipt](../../formal/rocq/rewrite_extension/evidence/20261203-installed-source-publication-r1/proof-before-rust.json) binds the checked model and input manifest. Their hashes remain unchanged.

Attempts 1 and 2 failed only in proof-script inference. The evidence retains both exact models, manifests, reuse ledgers, receipts, and logs.

The corrected scratch compilation is also retained. It is separate from the passing durable assumptions and kernel check.

The source premises remain explicit. Local assembly does not by itself establish nominal admission, lexical admission, or kernel `RootPublicationAt`.

Rust implementation and the four mapped publication properties remain pending. The actual live MLam producer connection remains required.

A proof-support commit must retain the model, frozen map and plan, complete evidence directory, and these two result documents.

This result makes no task-completion, Rust-test, or M1-completion claim. Root recorded the final gate in progress 31851.
