# Rewrite extension proof components

This package preserves bounded proof components for the M1 syntax extension.
The components share one checked dependency closure and separate behavior-property contracts.
The [G01 composition](docs/G01.md) joins these components for the required extension model.
Implementation and behavior properties remain separate tasks.

Each file in `contracts` registers one component, its source, and every behavior-property obligation.
Each component has a separate document in `docs`.
The checker verifies every registered component.

The task tracker owns the complete integrated proof gate, G01.
G01 composes the required value carriers, semantic controls, and all four frontend correspondences.
Its source-observation limits remain explicit.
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
Use a disk-backed workspace for the output directory and `TMPDIR`.

```sh
mkdir -p target/formal/tmp
systemd-run --user --scope -p MemoryMax=3G -p MemorySwapMax=0 \
  --setenv=OCAMLRUNPARAM=o=50,v=0x400 \
  --setenv=TMPDIR="$PWD/target/formal/tmp" \
  python3 formal/rocq/rewrite_extension/verify.py \
  --output target/formal/rewrite-extension-run
```

The OCaml runtime setting requests earlier garbage collection and records exit statistics.
It does not change proof checking or admit dependencies.

The checker stages only the registered sources.
The installed `coqdep` command orders that exact source roster by dependency.
The checker rejects missing, extra, or duplicate paths before compiling each source once.
It checks every exported assumption in every registered component.
A component can also identify changed dependency laws for the same assumption check.
The result counts those laws separately and retains the dependency as one existing source.
It then checks each registered target in a fresh independent kernel process.
Each process checks the target and its complete transitive dependency closure.
The checker uses no dependency-admission or dependency-skipping option.
Source hashes must remain unchanged throughout the run.

Each task receives a separate result file and invariant map.
The shared result records compiler identity, source hashes, logs, and peak child memory.
A passing run establishes these scoped formal results only.
It does not run implementation properties or final task-completion audits.

## Checked component evidence

The registered package contains 110 source modules and nineteen components.
The prior [r9 result](evidence/20261103-r9/result.json) records twelve components, 630 declarations, and four changed dependency laws.
The [P05 result](evidence/20261103-p05-r1/result.json) adds 72 checked declarations.
The [P07 result](evidence/20261103-p07-r1/result.json) adds 42 checked declarations.
The [P08B1 result](evidence/20261103-p08b1-r1/result.json) adds 50 checked declarations.
The [P08B3 result](evidence/20261103-p08b3-r1/result.json) adds 64 checked declarations.
The combined component count is 893 declarations.
P09 also adds two argument-sort laws in the existing constructor module.

P05 reused 102 unchanged compiled dependencies after checking their source and object hashes against the r9 receipt.
P05 compilation, every exported-assumption check, and the independent full dependency kernel check passed.
The user authorized a 1.5 GiB process cap with no swap.
The P05 receipt records the exact scoped commands and results.

Run r9 compiled every source and checked every exported assumption.
Ten independent kernel targets passed before the P04 kernel process reached the 1 GiB limit.
A [targeted recovery](evidence/20261103-r9/recovery.json) checked P04 and P06 under the same limit with earlier garbage collection.
The recovery preserved all source, compiled-object, manifest, contract, and reused-log hashes.
The result combines those preserved successes with the two completed kernel checks.
The [original failure](evidence/20261103-r9/failure.json) remains recorded.

The earlier combined kernel process in run r7 exceeded its 1 GiB memory limit.
Separate kernel processes then checked every component with its complete dependency closure under the same limit.
The [recovery receipt](evidence/20261102-r7/recovery.json) records the preserved compilation and assumption evidence.
It also retains exact input checks and the original failed-run record.
No proof statement, dependency coverage, or acceptance requirement changed for this recovery.

| Component | Subject | Component receipt |
|---|---|---|
| P01 | Recursive constructor and unary-scope source typing | [P01](evidence/20261103-r9/P01-result.json) |
| P02G | Generated native schema and writer dispatch | [P02G](evidence/20261103-r9/P02G-result.json) |
| P02A | Canonical atom payloads | [P02A](evidence/20261103-r9/P02A-result.json) |
| P02K | Kernel literal payloads | [P02K](evidence/20261103-r9/P02K-result.json) |
| P02R1 | Exact native labels and reservations | [P02R1](evidence/20261103-r9/P02R1-result.json) |
| P02R2 | Bounded native codec calls | [P02R2](evidence/20261103-r9/P02R2-result.json) |
| P02S | Installed native source joins | [P02S](evidence/20261103-r9/P02S-result.json) |
| P03 | Product field correspondence | [P03](evidence/20261103-r9/P03-result.json) |
| P04 | Sequence and unkeyed collection fields | [P04](evidence/20261103-r9/P04-result.json) |
| P05 | Map and PathMap field correspondence | [P05](evidence/20261103-p05-r1/P05-result.json) |
| P07 | Ordered binder substitution | [P07](evidence/20261103-p07-r1/P07-result.json) |
| P08A | Source roots and physical machine heads | [P08A](evidence/20261103-r9/P08A-result.json) |
| P08B1 | Structural and lexical adoption through exact publication | [P08B1](evidence/20261103-p08b1-r1/P08B1-result.json) |
| P08B3 | Aggregate adoption through exact publication | [P08B3](evidence/20261103-p08b3-r1/P08B3-result.json) |
| P06 | Shared field-layout producer | [P06](evidence/20261103-r9/P06-result.json) |
| F04G | Generated DDL grammar transport | [F04G](evidence/20261103-r9/F04G-result.json) |

[P08A](docs/P08A.md) explains source coordinates, full heads, loader controls, and implementation-property ownership.
[P04](docs/P04.md) explains complete unkeyed fields, actual child observations, and the conditional collection-head theorem.
[P02S](docs/P02S.md) explains the complete installed native source joins and their formal limits.
Its [route matrix](docs/P02-native-routes.md) records the actual native interfaces and their limits.
The earlier evidence directories preserve the original completion and checkpoint receipts.
The `--check-inputs-only` option checks registration and source identity without claiming a proof run.
G01 still precedes extension Rust.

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

[P05](docs/P05.md) explains keyed child roles, explicit modes, complete normalization, and physical handoff premises.

[P07](docs/P07.md) explains ordered binder substitution, exact frame coordinates, capture premises, and finite refusal.
P07 reused 103 unchanged dependencies with source and object hash checks.
Compilation, all exported assumptions, and the independent recursive kernel check passed.

[P08B1](docs/P08B1.md) connects complete typed carriers, lexical fields, physical heads, and exact graph publication.
It retains the full prepared child vector and checks source closure and reverse target coverage.
Its scoped check reused 104 unchanged dependencies and compiled the unchanged traversal dependency before the new component.
All exported assumptions and the independent recursive kernel check passed.
G01 reuses the existing constructor and literal interfaces.
It does not require a universal native converter.
The authored `scalar_literal` path already preserves all nine canonical literal payloads.
A new interface connection requires evidence that an M1 feature uses it.

[P08B3](docs/P08B3.md) connects actual aggregate child conversions, selected operators, source-index retention, and exact publication.
It preserves all PathMap modes and the physical mode marker.
Its scoped check reused 106 dependencies after checking source and compiled-object hashes.
All 64 exported assumptions and the independent full dependency kernel check passed.
G01 must instantiate concrete child producers and source-index observations before extension Rust.

[P09](docs/P09.md) connects stored function fields to exact semantic sorts and existing scope application.
Its [receipt](evidence/20261103-p09-r1/result.json) covers the changed source connections and retained application controls.

## Rule dependency boundaries

[P10](docs/P10.md) connects source declarations, image rows, exact assignment readback, and fresh-binder reconstruction.
The component reuses existing dependency, allocation, evidence, and substitution laws.

## Evidence endpoint typing

[P11E1](docs/P11E1.md) joins exact registered witnesses, canonical readback, and general endpoint typing.
It retains the existing carrier rules and certified equation APIs.
Complete occurrence support and declared evidence equality remain separate required components.

## Evidence occurrence support

[P11E2](docs/P11E2.md) connects every retained value and guard to its exact source occurrence.
It reuses existing source typing, adoption, witness readback, and dependency collection.
Finite no-guard and one-guard controls derive complete support from one admitted object observation.
Actual Rust source extraction remains an explicit implementation obligation.
Declared evidence equations remain component P11E3.

## Declared evidence equation use

[P11E3](docs/P11E3.md) connects an actual declared equation call to both selected evidence operands.
It reuses completed source execution and exact endpoint admission.
Both endpoint comparisons retain the actual theory, sort, values, and accepted result.
Each operand retains its existing complete support admission.
Runtime call extraction and implementation properties remain assigned to task 12353.

## Finite graph-level evidence closure

[P13](docs/P13.md) connects each higher evidence operand to its exact valid lower endpoints.
It reuses the existing registry, source execution, codec, and operand admission.
Finite controls cover three levels and parallel or nonparallel lower endpoints.
The declared equation control uses distinct source sides.
Implementation properties remain assigned to tasks 12351, 12352, 12353, 12367, and 12368.

## Scoped family evidence preservation

[P12](docs/P12.md) connects a named context family to its exact selected child evidence.
It reuses existing normalization, focus, lexical checks, and complete-support admission.
Finite application and binder controls preserve actual endpoint types and sibling terms.
The caller retains the original source readback and complete child-support proofs.
Implementation properties remain assigned to tasks 12349, 12354, 12355, 12356, 12357, and 12359.

## Stored transformer safety

[P14](docs/P14.md) connects actual stored function fields to existing scope application and returned-evidence validation.
It preserves complete arguments, captured scope, exact modes, and existing refusal behavior.
Identity, Fst, Scope, and guard controls retain the same source observations and complete evidence.
Implementation properties remain assigned to tasks 12363, 12365, and 12366.

## Canonical extension transport

[P16](docs/P16.md) connects canonical graph data, complete types, contexts, and derived evidence metadata to the common model.
It preserves exact source occurrences, original context positions, compiled slots, legacy encoding, and atomic publication.
Implementation properties remain assigned to their canonical and shared component owners.

## Structural DDL lowering

[DDL lowering](docs/DdlLowering.md) connects complete fields, named graphs, and typed equations to the existing structural plan and decoder.
The component reuses existing carrier, slot, reservation, depth, and canonical admission proofs.
Task #12347 retains the implementation properties and source correspondence checks.

## Macro elaboration correspondence

[Macro elaboration](docs/MacroElaboration.md) connects complete source types, original parameter rosters, function demand, and existing generated storage.
The component reuses the canonical candidate contract and retains explicit source extraction requirements.
Its contract assigns the implementation properties to the existing component tasks.

## Module composition correspondence

[Module composition](docs/ModuleComposition.md) connects exact import owners, selected entries, complete payloads, and both canonical encoding paths.
The component reuses common admission and assigns implementation properties to the existing module task.

## Integrated composition

[G01](docs/G01.md) composes the required syntax and semantics through one shared candidate and evidence assignment.
Its [receipt](evidence/20261104-g01-r1/result.json) covers 172 exported laws and six reused negative controls.
The exact closure contains 151 source modules.
The check reuses 150 unchanged objects after checking their source and object hashes.
The new model compiles before the independent full-closure kernel check.

The verifier accepts exact qualified declaration names for components with nested modules.
Older contracts retain their original name convention.
Both paths require exact declaration coverage and unique assumption queries.
The source-observation contracts do not prove that current Rust accepts the new extension.
The implementation tasks must supply the mapped behavior properties.

## Source registration storage and image framing

Tasks 14513 and 14514 add two bounded proof components.
`RewriteRegistrationCallDomain` preserves original declaration order, exact value-call positions, and mandatory legacy premises.
`RewriteRegistrationImageFrame` proves exact source-record comparison, suffix preservation, and refusal without record publication.
Each component has six closed laws.
The existing source-registration and scalar-encoding laws remain explicit dependencies of the implementation argument.

The [source receipt](evidence/20261116-registration-storage-r1/proof-result.json) and [image receipt](evidence/20261116-registration-storage-r1/image-proof-result.json) record the checks before implementation.
The [property map](property-maps/RegistrationStorage.json) connects all twelve laws to implementation behavior.
These checks do not establish complete runtime derivation admission or transformer execution.

Run these commands from the repository root.
Keep generated proof objects in the disk-backed build directory.

```sh
mkdir -p target/formal/registration-storage
cp formal/rocq/rewrite_extension/theories/RewriteRegistrationCallDomain.v target/formal/registration-storage/
cp formal/rocq/rewrite_extension/theories/RewriteRegistrationImageFrame.v target/formal/registration-storage/
cp formal/rocq/rewrite_extension/evidence/20261116-registration-storage-r1/Assumptions.v target/formal/registration-storage/
cp formal/rocq/rewrite_extension/evidence/20261116-registration-storage-r1/ImageAssumptions.v target/formal/registration-storage/
cd target/formal/registration-storage
systemd-run --user --scope -p MemoryMax=3G -p MemorySwapMax=0 sh -c '
  coqc -Q . Registration RewriteRegistrationCallDomain.v &&
  coqc -Q . Registration Assumptions.v &&
  coqchk -silent -Q . Registration Registration.RewriteRegistrationCallDomain &&
  coqc -Q . Registration RewriteRegistrationImageFrame.v &&
  coqc -Q . Registration ImageAssumptions.v &&
  coqchk -silent -Q . Registration Registration.RewriteRegistrationImageFrame
' > proof.log 2>&1
```
