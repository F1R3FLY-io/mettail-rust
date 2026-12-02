# Task 14784: accounted selected source traversal

Task: `mettail-m1-accounted-selected-source-traversal`.

Status: the local formal gate and all 16 scoped Rust tests passed. Final acceptance and commit linkage remain with the root.

The root approved this local proof boundary on December 2, 2026. The gate passed before any Rust change.

The implementation adds `try_view`, `try_dynamic`, and `try_next` to the existing view. All entries share the existing step and helper bodies.

The old entries remain no-op admission delegates. The caller supplies one admission closure for traversal and later assembly.

Admission covers initial storage, reads, lookup comparisons, reverse task pushes, frame and name copies, variable closure, and event return.

Use fixed logical record tariffs and copied-name lengths. Do not use allocator capacity or `size_of` as portable byte policy.

The property map is [AccountedRuntimeSourceView.json](../../formal/rocq/prattail_wpda_runtime/property-maps/AccountedRuntimeSourceView.json).

`perform` defines the local effects used by the existing task and helper branches. Reads check the actual index or handle.

Raw field reads retain the original field and path coordinates. Argument reads and path comparisons remain separate guarded calls.

`call_site` reads only scalar lengths from borrowed operands. It does not scan a path, search a roster, copy a name, or allocate.

`PlainStep` records one finite execution of these local calls. `GuardedStep` inserts admission immediately before each call.

Neither relation accepts a completed view or field roster as a premise. Neither relation changes the task dispatch policy.

The implementation correspondence requires the existing controller to issue the same calls in the same order. This is a source obligation.

The model does not select the next task branch or prove the existing schedule again. The checked source schedule laws supply those conclusions.

The main erasure claim removes successful guards from the same concrete call execution. The refusal claim ends that execution at its first failed admission or effect.

The three direct corollaries cover initial reservation refusal, a terminal refused view, and composition across completed stream steps.

The stream theorem preserves each event and state. It does not retract a prefix that a caller has already received.

The future publisher must keep its output private until end-of-stream. This task does not implement that publisher.

The admission callback can report cancellation or a limit refusal. Existing budget laws supply balance preservation and checked tariff arithmetic.

The model does not roll back arbitrary effects inside a user callback. Failed-charge balance preservation applies to the existing budget callback.

The allocator observation is local to a requested reservation. Allocation refusal follows the same terminal path as a typed view error.

## Source correspondence

| Existing source operation | Local calls | Existing conclusion reused |
| --- | --- | --- |
| Initial view and task loop | `Reserve`, `Push`, `Pop` | Existing occurrence order |
| Source and dynamic dispatch | `SourceRead`, `DynamicRead` | Selected and raw projection distinction |
| Original selected fields | `SelectedRead`, `ArgumentRead`, `ExactPath`, `PrefixPath` | Exact lookup precedes absent-prefix lookup |
| Raw field and Optional wrapper lookup | `RawRead`, path reads, `ArgumentRead`, path comparisons | Original reduction coordinates and projection |
| Ordered collection entries | `CollectionRead` | Existing selected order and multiplicity |
| Dynamic child scheduling | `DynamicChildRead`, `Reserve`, `Push` | Existing reverse push order |
| Scope frame creation | `Reserve`, `NameRead`, `Copy`, `AppendFrame` | Exact original binder roster and parent |
| Variable closure | `FrameRead`, `NameRead`, `Close` | Existing Moniker first-identity closure |
| Value and end return | `ReturnEvent` | Existing event sequence |

Source review 31648 checked every production branch and the argument helpers against this table. Application 31652 installed the reviewed sources.

The model does not use a runtime event roster.

## Object closure

Attempt 1 restored Moniker, but the cached Prattail object had an inconsistent import digest. The runner refused before checking the local model.

The corrected runner restored three pinned sources in dependency order: Moniker, OwnedSynthesizedActions, and OwnedReductionSourceProjection.

These sources remain unchanged. The restoration added no theorem and included no unrelated module.

The local kernel check accepted the resulting import closure. The receipt records all restored object hashes.

The runner counts closed claims only in the new assumptions command output. Moniker's 14 printed lines do not count as local claims.

## Review command

The approved gate used this command from NODE:

```sh
systemd-run --user --scope -p MemoryMax=536870912 -p MemorySwapMax=0 -p TasksMax=32 -- python3 target/scratch/14784-source-budget/check.py --restore-dependency-closure
```

The runner checks frozen hashes before compilation. It writes a new log and receipt without replacing an earlier attempt.

## Checked gate

Attempt 4 passed compilation, the five local assumptions checks, and the independent kernel check.

The process used a 512 MiB memory cap and no swap. Total elapsed time was 15.56 seconds.

The checked model hash is `582bc68083f1c52dd3d75ec3375077823f30dfa2de32605021f1f77ee120b23c`.

The [passing receipt](../../formal/rocq/prattail_wpda_runtime/evidence/20261202-accounted-source-view-r1/proof-before-rust.json) records exact commands and dependency hashes.

| Attempt | Result |
| --- | --- |
| 1 | The cached dependency import failed. No local declaration was checked. |
| 2 | The refusal proof needed explicit tactic steps. |
| 3 | The initial-reservation proof needed a named constructor argument. |
| 4 | All five local claims and the kernel check passed. |

The two corrections changed proof scripts only. All statements and effect definitions stayed unchanged.

Every attempt and command log remains in the evidence directory. The runner and manifests retain the exact inputs used for each attempt.

## Reviewed implementation

The production change affects only `runtime_source.rs` and `runtime_source/view.rs`. Lifecycle, exact equality, and heap accounting remain unchanged.

The admission error distinguishes a view error, a caller refusal, and a failed vector reservation.

`try_next` clears pending tasks and stops after any error. Later calls return `Ok(None)` without another callback.

The old iterator uses the same worker with no-op admission. The old API retains its view error type.

Argument lookup keeps two separate passes. The first pass finds an exact path, and the second pass finds an absent Optional prefix.

Native Scope validation retains both ordered lookups before tuple matching. Ordinary Scope dispatch retains the missing-binder short circuit.

Raw fields retain their original indices and input paths. Nested Optional lookup visits prefixes in ascending depth order.

Collection validation checks the selected order before task scheduling. Reverse task pushes retain forward event order and repeated entries.

Frame creation reserves storage before copies. Each binder copy follows a callback that includes the source name length.

Variable closure uses the existing Moniker worker. The callback receives the complete binder count and source name length before that worker runs.

The callback supplies logical charges. The implementation does not select byte tariffs or maintain a separate budget.

Vector reservation errors use the terminal refusal path. The contract does not promise recovery from every allocator failure inside an existing name copy.

The branch correspondence and exact source hashes are in the property map. The checked model does not prove controller selection or loop order again.

## Passed scoped checks

The shared grammar-core command passed all 16 tests on December 2, 2026. The result includes 13 existing controls and three new properties.

Each new property used 64 generated cases. The [Rust receipt](../../formal/rocq/rewrite_extension/evidence/20261202-selected-layout-source-batch-r1/rust-r1-check-1.json) confirms unchanged source hashes.

```sh
cargo test --locked -p mettail-grammar-core --lib runtime_source:: -- --test-threads=1
```

| Property | Cases | Result |
| --- | --- | --- |
| `generated_accounted_source_view_matches_selected_events` | 64 | Passed |
| `generated_accounted_source_view_refuses_at_each_boundary` | 64 | Passed |
| `generated_accounted_source_view_preserves_contextual_occurrences` | 64 | Passed |

The event controls compare explicit selected events, the existing reduction plan, and original Moniker closure. No-op view parity supplies an additional control.

The direct Text control checks ten callback sites, 12 work units, and 128 logical bytes under the test tariff. Borrowed text length changes no charge.

Each refusal cut uses the exact callback prefix from the same immutable input. The refused view cannot resume admission.

The test source hash is `9d005f513353e23796ec49c15e7dd51668dbe1b498574c2e8b84743cff959142`.

The [source manifest](../../formal/rocq/rewrite_extension/evidence/20261202-selected-layout-source-batch-r1/rust-r1-source-hashes.sha256) records both production files and the test file. The property map retains their exact hashes.

The command used one build job, one test thread, a 14 GiB memory cap, and no swap. Incremental compilation and debug information were disabled.

This result covers the accounted view only. Par publication, source-layout storage, and final M1 acceptance remain outside this task.
