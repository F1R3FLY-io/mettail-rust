# Macro elaboration correspondence

Task #12336 connects the macro source observations to the existing rewrite extension model.
The component adds no Rust parser, generator, compiler, or storage path.
The implementation tasks remain behind the integrated formal gate.

## Source boundaries

`ast/src/types.rs` already reads recursive types with an explicit task stack.
`TypeHead` records one shallow observation of that existing tree.
Its children are original source handles.
`TypeAt` relates the nine extension forms to the existing `TypeAst`.
The relation preserves constructor identity, child order, and complete recursive types.

Refinements and unary PathMap types retain their existing source branches.
A refinement retains its variable, base handle, and predicate handle.
These types use their existing compiler result.
They do not acquire a new canonical meaning through this proof.
An excluded type must contain an actual legacy occurrence, including an occurrence beneath another constructor.

The complete semantic type roster retains every typed parameter.
Its canonical projection includes only complete nine-form readings.
A projected position counts the filtered semantic roster.
It is neither a local argument position nor a generated storage position.
The source-origin theorem recovers the actual term and local argument positions.

[P06](P06.md) retains generated storage order, repeated fields, captures, optionality, and selected scopes.
The new storage connection uses the same original parameter store and the existing complete argument association.
The existing producer proofs retain category tags, constructor ordinals, discriminants, and operator identifiers separately.

## Function demand

The shared `has_hol_demand` gate checks binders and function fields.
The `compute_hol_domain_pairs` function and synthetic syntax adapter both use this gate.
An ordinary field supplies demand when its complete source type contains an arrow.
The demand observation covers every term parameter group in the same language.
Collection, map, refinement, and legacy PathMap children cannot hide that function.

The existing category capability filters still determine the admitted pairs.
Binder demand preserves the complete historical pair roster.
A language without either demand retains an empty roster.
The same pair observation feeds the existing four higher-order language constructors.
The proof does not introduce a second constructor generator or a narrower pair selection.

The finite controls include a single ordinary transformer field and no authored abstraction.
They reuse the original parameter reader and the existing four-branch producer fixture.
Other controls cover a map value, legacy wrappers, and a function-free category.

## Complete candidate connection

`LanguageRostersAt` binds the observations to the complete term, graph, rewrite, and equation rosters.
Context snapshots retain the original equation or rewrite object and its actual compiler call.
[P16](P16.md) supplies ordinary context transport, family classification, lexical dependencies, and graph registration.
The new theorem derives P16's candidate contract from these local observations.
It does not assume a completed candidate correspondence.

The ordinary type parser must not override the shared family-role decision.
`RuleContextType` currently tries ordinary parsing first.
The implementation must preserve explicit family declarations when ordinary Rewrite types become available.
Equation contexts retain their existing restriction to ordinary value declarations.

## Implementation properties

The [contract](../contracts/RewriteMacroExtensionTransport.json) assigns every exported invariant and reused law to behavior properties.
Task #12343 owns macro authoring and source extraction.
Task #12362 owns function demand and its existing consumers.
Task #12363 owns typed function storage and readback.
Tasks #12342 and #12349 retain producer repair and shared role classification.
The function-demand properties run under task #12362.
Other implementation properties remain with their named owners.
The [function-demand contract](../contracts/RewriteFunctionDemandScan.json) records the exact proof and test mapping.

## Proof limits

The getters must observe one actual language snapshot and its original source objects.
Arbitrary getters do not establish Rust source correspondence.
The proof does not extract or execute Rust.
It does not prove parser completeness, allocator recovery, or termination for cyclic abstract handle stores.
The finite reading and descendant relations describe successful observations.
The complete implementation must preserve these connections through its existing code paths.

## Checked evidence

The [result](../evidence/frontend-macro-20261104/result.json) records compilation, closed assumptions, and independent kernel checks.
The evidence directory retains the exact dependency hashes and check logs.
These checks support this formal component. They do not claim completed Rust implementation properties.

## Function-demand implementation

Task #12362 repairs declaration demand in the existing macro generator.
The shared scan visits each typed leaf from `TermParamLeaves`, including leaves inside optional groups.
A missing parameter context contributes no function demand.
Legacy positional binders still use the unchanged binder predicate.

The type scan uses a borrowed worklist.
An arrow supplies demand immediately.
Collections, multi-binder types, rewrite aliases, and refinements retain their child.
Maps retain both children in source order.
A base type supplies no function demand.
Repeated occurrences do not change the answer.
The scan observes type structure. It does not validate or resolve a graph alias.
Normal admission and alias resolution still precede generation.

For example, this macro declaration supplies demand without an authored binder:

```text
terms {
  MakeXForm . xform:[Rewrite(Proc) -> Rewrite(Proc)] |-
    "K" "<" xform ">" : RewriteTransformer;
}
rewrites Steps(Proc) {}
```

The containing language declares `Proc` and `RewriteTransformer`.
The brackets are the existing macro function-type notation.
The graph name and constructor label do not affect demand.
Ordinary fields such as `f:[Proc -> Proc]` use the same rule.

Demand enables the existing category pair roster.
Each result category must be a semantic object category.
Each domain must admit variables.
Data categories occur on neither axis.
A `noadmit` category can remain a result, but cannot be a binding domain.
Demand therefore need not produce a nonempty roster when no domain admits variables.

The enum and term-operation consumers retain all four constructors for each eligible pair:
`Lam`, `MLam`, `Apply`, and `MApply`.
The existing surface driver retains its own recipes: pair-specific `Apply` and `MApply`, plus its separate home-category `Lam` pass.
This change does not add a new surface recipe.

### Proof and behavior checks

`RewriteFunctionDemandScan.v` connects the finite worklist execution to the existing `FunctionAt` and `SourceFunctionAt` relations.
The proof covers both positive and negative answers over the complete parameter roster.
The existing parameter-reader proof supplies optional-group flattening and leaf identity.
The existing macro transport proofs supply the demand policy and constructor handoff.
No new substitution, evaluator, or generator proof is needed.

The new proof passed compilation and an independent kernel check before Rust edits.
All three exported theorems have closed assumptions.
The check reused 151 unchanged source/object pairs from the integrated proof gate.
It did not re-prove those dependencies.

The implementation tests compare the scan with an independent recursive oracle.
Generated inputs cover nested types, optional groups, repeated fields, and existing binder demand.
Consumer properties compare presence, absence, and source order of generated variants and surface rules.
The sole-transformer case checks demand before and after graph alias normalization.
A deep-input check visits 20,000 wrappers on a 256 KiB stack.

Run the retained checks from the repository root:

```sh
systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 python3 scripts/verify-rewrite-function-demand.py --stage proof
systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 python3 scripts/verify-rewrite-function-demand.py --stage assumptions
systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 python3 scripts/verify-rewrite-function-demand.py --stage test
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 python3 scripts/verify-rewrite-function-demand.py --stage current-consumers
```

The proof command requires the compiled integrated dependency closure and checks its retained hashes.
The runner uses one Cargo build job and a disk-backed temporary directory.
Proof sources, contracts, and check output remain under `formal/rocq/rewrite_extension`.
Compiled objects remain disposable build output.

This component establishes demand and consumer agreement.
Task #12363 retains physical function-field storage and readback.
The other M1 tasks retain complete graph execution and integration through the primary F1r3lang DDL.
The model describes finite source observations. It does not prove termination for cyclic abstract handle stores or allocator recovery.

The language check enables `calculator,lambda` without the two execution-backend features.
This configuration compiles existing binder-free and binder-enabled frontends, generated enums, normalization, and substitution.
The current-build assertion requires both files under `target/generated/parser-only/languages`.
It compares the complete ordered category roster and capability-filtered constructor lists, including empty lists.
It fails if either file is absent. It does not search other output directories.
The test configuration requires both selected features and excludes both execution-backend features.
The focused macro tests generate their transformer and ordinary-function fixtures directly.

The older corpus assertions separately inspect `target/generated/<language>`.
The full integration target fails two corpus assertions on both the committed test and this change.
Eight binder fixtures lack artifacts. The binder-free artifact count is 15, below the existing floor of 30.
The Rholang assertion also uses an obsolete category-square expectation that ignores category capabilities.
Its artifact contains 2016 constructors. Its source-based count expects 16384.
Task #12079 owns the capability-aware enum oracle. Task #11003 records the baseline failure manifest.
The full-target and committed-test logs retain these failures. No corpus assertion or threshold was weakened.
Run `--stage integration` to reproduce the full target, or `--stage regressions` to run synthetic checks first.
The current-consumer check does not establish that the complete generated corpus passes.

Default-feature compilation exceeded both 4 GiB and 6 GiB before test execution.
Combined compilation of all frontends also exceeded 6 GiB.
The retained logs and system journal identify these failures as memory-limit terminations.
These attempts provide no backend test verdict.
The scoped frontend check does not establish complete backend validation or typed field execution.

## Function-field storage

[Function-field carriers](FunctionCarrierSelection.md) describes typed storage, physical-shape admission, and the shared enum and field-metadata selection.
It also identifies the separate parser-construction and semantic-readback tasks.

[Function-parameter construction](FunctionParameterProduction.md) describes category actions, retained source types, and Refined capture.
