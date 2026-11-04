# Structural DDL lowering

Task #12339 connects the extended DDL grammar to the existing structural lowering and wire decoder.
The component specifies changes for task #12347. It does not implement those Rust changes.
The integrated extension gate remains required before implementation.

The source is [RewriteDdlLoweringTransport.v](../theories/RewriteDdlLoweringTransport.v).
The [contract](../contracts/RewriteDdlLoweringTransport.json) maps every exported declaration and applicable reused invariant to implementation behavior.

## Required source changes

The generated grammar already has a checked extension model in [F04G](../theories/RewriteDdlGrammarExtension.v).
The current lowering supports complete types in typed rewrite contexts.
Ordinary fields, binder fields, named graph headers, and typed equation contexts need the matching source branches.

| Source case | Structural node | Matching decoder |
| --- | --- | --- |
| Ordinary field | `binding[name, selected_type]` | `decode_binding` retains the complete type |
| Existing category-arrow binder | `binder[binder, body, domain, codomain]` | Existing four-field branch remains exact |
| Extended binder | `binder-typed[binder, body, selected_type]` | New branch retains the complete type |
| Unnamed graph | `rewrites[sequence(rules)]` | Existing builder branch remains exact |
| Named graph | `rewrites-named[name, endpoint, sequence(rules)]` | Matching builder branch retains the header and rules |
| Untyped equation | `equation[sequence(freshness), left, right]` | Existing three-field branch remains exact |
| Typed equation | `equation-typed[name, sequence(context), sequence(freshness), left, right]` | Matching branch retains the name, context, and endpoints |

These are internal wire nodes. They are not new authoring syntax.
Each node is a closed list with its exact string tag first.
Each `sequence` retains its source order and repeated occurrences.
The existing `build[base, builder]` wrapper retains the original base.

The `mettail-ddl-ast/2` envelope, module and theory wrappers, and existing rewrite branches remain unchanged.
Existing numeric literal transport also remains unchanged.
An absent equation context differs from a named empty context.
A binder type reaches the existing semantic check without grammar transport inventing admission.

## Type transport

`TypeValueAt` observes existing canonical values and existing wire values.
The finite relation requires exact tag bytes, arity, child order, and proper list termination.
One fixed name observer supplies identifier meanings.
The relation is not a parser, converter, or executable decoder.

The complete type forms are category, arrow, multi, bag, set, list, rewrite, map, and path map.
The existing wire selection preserves shallow legacy tags at the outer boundary.
Nested children use the existing canonical encoding.
The existing wire laws reject nested legacy tags as canonical types.

The type readback has one result for the same raw value and name observer.
The common-admission theorem consumes that actual readback.
It then uses [P16](P16.md) for graph registry validation and common type expansion.
DDL lowering does not create registrations, resolve aliases, select `Proc`, or assign binding roles.

## Source and operation correspondence

`PlanObservation` records getters from one actual lowering execution.
Its operation list represents node operations, process operations, and other existing operations.
It retains the original AST occurrence, operation position, process roster, stack observations, decoder call, and final call result.
This record is a proof observation. It does not prescribe a new runtime representation.

The branch theorems connect the selected original AST to its actual finishing position.
The matching decoder observations retain the same fields and complete child rosters.
Existing child lowering remains conditional on results for the exact original child handles.
An equal child value does not merge two process slots or rule occurrences.

The existing suffix and single-use slot laws establish finishing behavior.
The native carrier instance reuses `NativeValueImage` and `erase_native_value`.
Both text paths use the existing text constructor.
Both list paths use the existing list constructor with closed metadata and ordered children.
The proof compares successful erased values. It does not equate resource traces, annotations, or receipt storage.

## Refusal and depth

The terminal-call observation joins the last operation to its actual after-stack, remaining slots, and successful call result.
Publication requires complete process-slot consumption and exactly one root value.
The returned value is the same node that the terminal operation produced.
A later refusal publishes no completed prefix.
The existing reservation laws retain accepted charges after callback failure or later refusal.
The model does not claim private stack rollback, refunded charges, allocator recovery, or foreign callback termination.

Depth admission belongs to the wire decoder.
The type readback records the decoder call for the same finished raw value.
Its work observations use the existing separate DDL and canonical-data depth budgets.
Framing consumes resources without reducing either semantic depth limit.
This component adds no depth restriction to `DdlLowerPlan::try_build`.

## Finite controls

The controls include all nine type forms, swapped binary children, legacy and recursive binders, and a named graph with repeated rules.
Equation controls include named empty contexts, recursive context entries, freshness clauses, and both endpoints.
Carrier controls check an independent expected list value with closed metadata.
Slot controls include missing, repeated, unused, and equal-valued occurrences.
Resource controls include a successful first child followed by a charged refusal.
Depth controls retain acceptance at 256 and refusal at 257.
An inhabited plan connects original binding and type occurrences to their operation positions and final publication.

## Implementation ownership and proof limits

Task #12347 owns the lowering branches and matching `mettail-elab/src/wire.rs` branches.
It also owns source correspondence, generated behavior properties, both-carrier comparisons, and refusal tests.
Existing `context_tests.rs`, `admission_tests.rs`, `carrier_tests.rs`, and `receipt_tests.rs` supply the test mechanisms.

Task #12344 owns common canonical admission. Task #12356 owns family rule lowering.
Task #12346 implements the generated productions specified by F04G.
The component does not replace those owners or establish their completion.

Rocq checks the stated source-observation contracts and their composition.
It does not extract or execute the Rust implementation.
The source getters must observe the actual complete input and execution.
The decoder work observations must come from the actual decoder traversal.
The tests must establish those source connections before implementation completion can be claimed.

The finite graph and equation examples isolate structural transport.
They do not claim that arbitrary child handles form an admitted whole language.
F04G supplies valid source readings, including refusal of an explicitly empty freshness clause.
Existing semantic admission remains required after structural transport.

The contract records source hashes and planned property locations.
All implementation properties remain marked `planned` until their owner executes them.
Scoped checks compile the affected closure, inspect exported assumptions, and run independent kernel checking.
Final task audits and promotion to `verified` remain deferred as directed.
