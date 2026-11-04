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

The current `compute_hol_domain_pairs` gate checks only for binders.
The planned change also accepts an ordinary field whose complete source type contains a function.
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
These implementation properties remain planned until their owners run them.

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
