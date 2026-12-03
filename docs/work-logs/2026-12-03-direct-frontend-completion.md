# Checked direct frontend completion

Task 8406 connects checked preparation to the existing node frontend interface.
The implementation already exists. This record retains its finite completion evidence.

`RholangProgramFrontend::prepare_with_report` calls the generated `Proc::parse_via_wpda` once.
It admits the actual caller environment through `CheckedCallerImports`.
It enters `session::lower_public_checked` with Public admission and the existing whole-body driver.
The session retains the normalized `Par`, fold descriptors, and guard report until validation.
The adapter refuses unenrolled folds and guard disagreements before publication.
It returns the existing `PreparedProgram` and the owned diagnostic report.

The prepared program binds the exact source, generated language identity, and encoded output bytes.
The node frontend checks that binding and its application binary interface (ABI).
The runtime forwards the caller environment through the existing public frontend entry.
The returned program supports borrowing for display and ownership transfer for execution.

The source keeps parser election and complete-input checks in the existing generated parser.
This contract does not establish exhaustive ambiguity enumeration or source uniqueness.
Source and import size limits remain active. Public preparation polls cancellation without host-work or storage-unit ceilings.
Provider activation and final campaign verification remain separate tasks.

The existing [admission contract](../architecture/rholang-frontend-admission-contract.md#direct-driver-storage-reservations) maps all nine cancellation declarations to properties P1, P2, and P3.
The implementation reuses `RholangPreparationReservation` and the existing `RholangOwnedSession` boundary.
No new proof or production change belongs to this completion record.

Historical note 24611 records independent compilation, 29 closed declarations, and independent kernel checking before implementation.
Its reservation-model hash matches the current source.
The 29 declarations include 12 existing paid laws, nine cancellation declarations, and eight separate authority laws.
The authority laws do not enlarge this adapter's completion scope.
The retained tracker records preserve the original proof result and source binding.
The original receipt and log files are absent at their recorded paths.

These models do not prove every Rust execution, allocator recovery, or cancellation between polling points.
They do not establish parser completeness or a bound on the whole application.
The existing behavioral properties check exact output, owned diagnostics, refusal, and subsequent request recovery.

The historical adapter suite passed 22 tests according to notes 24613 and 24627.
R4 passed all 22 existing tests against the frozen current sources, with no failures or ignored tests.
The command took 740.221 seconds including compilation. The tests took 35.85 seconds.
P1, P2, and P3 passed in that same run. No new proof or test was added.

The [completion record](../design/audits/task-8406-direct-frontend-evidence.json) binds the source hashes, command, property map, and terminal receipt.
The [historical provenance](../design/audits/task-8406-direct-frontend/historical-provenance.json) retains the exact prior tracker notes.
The [R4 receipt](../../formal/rocq/rewrite_extension/evidence/20261202-source-kernel-batch-r1/rust-r4-check-3.json) records source stability and the result.
The required unique completion commit remains a tracker action after this evidence is retained.
