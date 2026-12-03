# Shared passive payload records

Task 14787 moves existing passive records into grammar-core. The applied change preserves their fields and independent operation bodies.
All 14 scoped tests passed. The three sealed receipts confirm unchanged sources.

## Record and operation correspondence

| Original path | Proposed path | Preserved content |
| --- | --- | --- |
| `prattail/src/wpda_runtime.rs` | `grammar-core/src/guest_body.rs` | GuestBodyData, GuestBodyHole, GuestBodyPiece, and GuestBodySourceRange |
| `prattail/src/behavioral_pred.rs` | `grammar-core/src/behavioral_pred.rs` | BehavioralPred, PredArg, QuantifiedDomain, Quantifier, independent methods, and BoundTerm |
| `prattail/src/behavioral_pred/lifecycle.rs` | `grammar-core/src/behavioral_pred/lifecycle.rs` | RebuildTask through collect_arg, including admission and cleanup |
| `prattail/src/behavioral_pred/lifecycle.rs` | Same path | LowerTask and the original behavioral-formula conversion |

The first four moved sections match the original bytes. Existing comments remain, and the patch adds no Rust comments.
Only two private helper paths change in the lowering worker.
The three private conversion helpers use equivalent explicit arguments because their types now belong to grammar-core.
The record reexports preserve nominal type identity at the old PraTTaIL and runtime paths.

The two decider methods now belong to `mettail_prattail::behavioral_pred::BehavioralPredDecider`.
External callers must import this trait to use `to_behavioral_formula` or `behavioral_tier` with method syntax.
The runtime module and root also reexport the trait. This change does not preserve all external source compatibility.
The relocation updates the two known external consumers. The independent recursive oracle remains unchanged.

## Prior verification and limits

Progress 31770 records the prior source gate before Rust drafting. The gate pins ten source hashes and five original sections.
`BehavioralFlatCopy.v` supplies applicable flat argument and domain recipes, plus conditional cleanup-credit arithmetic.
The bounded search found no matching historical proof receipt. It also found no receipt for the full recursive predicate worker.
This component does not claim either receipt exists. It does not treat the flat model as a proof of recursive reconstruction.
The relocation uses exact source correspondence and the existing independent operation tests. It introduces no new algorithm or formal model.

The source comparison preserves constructor order, callback order, admission amounts, refusal, and destructor bodies.
The unchanged BoundTerm implementation treats predicates as leaves. Its variable visitors and close/open methods remain no-ops.
The type-identity control does not independently test BoundTerm behavior. The source comparison establishes only that these bodies did not change.

## Validation results

The batch passed 14 tests: five lifecycle controls, six lowering controls, and three existing predicate unit controls.
The lifecycle file retains the recursive oracle, every-callback refusal checks, and the 20,000-depth control on a 256 KiB stack.
One added compile-time control connects all eight record types through their old public paths.
The lowering controls retain the original relational evaluation and tier expectations.
No Cargo command or proof checker ran during draft preparation.

Checks 1–3 of `20261203-payload-request-batch-r1` passed with counts 5, 6, and 3.
Their elapsed times were 41.992, 0.754, and 56.821 seconds.
`tested-results.json` binds their receipt hashes, log hashes, shared input manifest, and all 11 applied source hashes.
This result excludes the other task's checks in the shared batch.

The operation map is `formal/rocq/prattail_wpda_runtime/property-maps/SharedPassivePayloadRecords.json`.
The prior gate, source comparison, and file manifest reside under `formal/rocq/prattail_wpda_runtime/evidence/20261203-shared-passive-payload-r1`.
The manifest pins original and proposed hashes. The comparison receipt does not establish Rust compilation.
The evidence also retains the exact executed comparison script, `package.py`, and its source hash.
The existing `prepare_prior.py` script and `preparation-inputs.json` identify the input paths, section hashes, and original base commit.
The archived comparison requires that recorded input layout. It does not run against an already relocated source tree without those original inputs.
The executed commands use Cargo package `prattail` with `--locked`. The library name remains `mettail_prattail`.

## Component boundary

FltNode, selector validation, evaluator behavior, parser dispatch, source capture, and stored transport remain outside this relocation.
Task 14788 owns source capture. Task 14783 owns complete stored payload transport.
Guest selectors retain their existing source contract. This component does not reconstruct FreeVar identity or assign a nominal selector sort.
The new shared record modules require no new Cargo dependency.
