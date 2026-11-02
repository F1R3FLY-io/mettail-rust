# Rewrite extension proof components

This package preserves bounded proof components for the M1 syntax extension.
The components share one checked dependency closure and separate behavior-property contracts.
They do not establish the complete extension or authorize extension Rust changes.

Each file in `contracts` registers one component, its source, and every behavior-property obligation.
Each component has a separate document in `docs`.
The checker verifies every registered component.

The task tracker owns the complete integrated proof gate, G01.
G01 also requires the remaining value carriers, semantic composition, and all four frontend correspondences.
The primary application frontend is the F1r3lang data definition language, or DDL.

## Source closure and refinements

[`sources.json`](sources.json) records the common proof dependencies.
Each component contract adds its own logical proof module.
Each entry records its source hash and staging path.
Unchanged dependencies refer to their existing repository files.
New formal foundations reside in `theories`.

Two prior scoped refinements reside in `refinements/RuntimeGrammar`.
`StructuralProjectionImage` adds lossless byte-string projection through `ProjectBytes`.
`SemanticTransitionKernel` retains every Product factor instead of accepting only a pair.
These are explicit model extensions, not unchanged source meanings.
The manifest records their original hashes and exact diffs.
The losslessness and binary-Product laws retain their stated legacy boundaries.

The component contracts record inspected implementation paths and source hashes.
They also record every lemma, theorem, corollary, and example with its behavior-property owner.
The property status remains `planned` until the owning implementation task runs those properties.
Existing foundation files remain proof dependencies, not additional task-completion claims.

## Run the shared check

Use the repository's Rocq compiler and independent kernel checker.
Put `coqc` and `coqchk` on `PATH`.
Select a new output directory for each run.

```sh
systemd-run --user --scope -p MemoryMax=1G -p MemorySwapMax=0 \
  python3 formal/rocq/rewrite_extension/verify.py \
  --output target/formal/rewrite-extension-run
```

The checker stages only manifest sources and compiles the closure once.
It checks every exported assumption in every registered component.
It then runs one independent kernel check over all registered targets.
Source hashes must remain unchanged throughout the run.

Each task receives a separate result file and invariant map.
The shared result records compiler identity, source hashes, logs, and peak child memory.
A passing run establishes these scoped formal results only.
It does not run implementation properties or final task-completion audits.

The 2026-11-01 shared run checked 85 modules and 111 component declarations.
Compilation, closed-assumption checks, and the independent kernel check passed.
Peak child memory was 893680 KiB under a 1 GiB limit with swap disabled.
The `evidence/20261101` directory preserves the receipts and original checker inputs.

Component registration subsequently moved into each component contract to permit separate stable commits.
An input check confirmed the same logical modules and source hashes.
This packaging change did not change a proof source.
The `--check-inputs-only` option checks registration and source identity without claiming a new proof run.

The second 2026-11-01 shared run checked 91 modules and 160 component declarations.
P02G added 32 declarations, and P03 added 17 declarations.
Compilation, closed-assumption checks, and the independent kernel check passed.
Peak child memory was 924356 KiB under the same 1 GiB limit with swap disabled.
The `evidence/20261101-r2` directory preserves separate receipts and the shared checker inputs.

The third shared run checked 94 modules and 236 component declarations.
P02A added 43 declarations, and P02K added 33 declarations.
Compilation, closed-assumption checks, and the independent kernel check passed.
Peak child memory was 944404 KiB under the same 1 GiB limit with swap disabled.
The `evidence/20261101-r3` directory preserves both component receipts and all shared checker inputs.
It also records the earlier proof-evaluation memory issue and its correction.

The 2026-11-02 shared run checked 95 modules and 283 component declarations.
The P02R codec checkpoint added 47 declarations.
Compilation, closed-assumption checks, and the independent kernel check passed.
Peak child memory was 967732 KiB under the same 1 GiB limit with swap disabled.
The `evidence/20261102-r4` directory preserves the checkpoint receipt and shared checker inputs.
Plan 26154 assigns the unchanged 47-declaration codec result to child P02R1.
P02R2 owns source-bound resource and failure observations.
The P02R aggregate remains open until both child components complete.

The next shared run checked 97 modules and 318 component declarations.
The P02R2 source-call checkpoint added 35 declarations.
Compilation, closed-assumption checks, and the independent kernel check passed.
Peak child memory was 987992 KiB under the same 1 GiB limit with swap disabled.
The `evidence/20261102-r5` directory preserves the checkpoint receipt and shared checker inputs.
P02R2 remains in progress for finite source-call and route-order controls.

The complete P02R2 run checked 97 modules and 358 component declarations.
P02R2 now contains 75 declarations, including complete source-call controls.
Compilation, closed-assumption checks, and the independent kernel check passed.
Peak child memory was 983192 KiB under the same 1 GiB limit with swap disabled.
The `evidence/20261102-r6` directory preserves the complete component receipt and shared checker inputs.
P02S is the next source-join component. G01 still precedes extension Rust.

## Behavior-property ownership

| Owner | Required implementation observations |
|---|---|
| U03 | Exact source roots, constructor fields, native controls, and installed value adoption. |
| U04 | Existing scope application and substitution behavior. |
| I02L | Original parameter identity, ordering, optionality, complete metadata, and all five variant cases. |
| U02 | Typed scope storage, extraction, and executable round trips. |
| I05G | Generated DDL AST fields, malformed productions, token behavior, and legacy controls. |

The machine-readable contracts contain the complete declaration-to-property mapping.
They preserve negative controls and state the intended source locations.
They make no claim that unimplemented properties have passed.
