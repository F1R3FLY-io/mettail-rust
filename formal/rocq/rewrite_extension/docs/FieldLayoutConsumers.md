# Field layout consumers

Tasks 14417 through 14420 repair term generation, matching, variable inference, and variable collection.
The generated enum stores fields in the order specified by `FieldLayout`.
Consumers must use that order, including repeated parameter occurrences and capture fields.

## Physical fields

A physical field is one stored member of a generated constructor.
A parameter can occur more than once in the syntax pattern.
Each occurrence has its own physical field.
A capture stores opaque token or guest data.
An optional parameter stores an `Option` value at its physical position.

For example, this declaration stores the `Name` field before the `Term` field:

```text
Pair . a:Term, b:Name |- "pair" "(" b "," a ")" : Case;
```

Inference must visit the `Name` field with the `Name` operation.
It must not use the parameter declaration order to select that operation.
A token capture before either field changes its physical index but does not remove the field from traversal.

## Variable inference

Both inference APIs use the complete field layout.
For each parameter field, they retain the original parameter, physical index, and optional flag.
They pass that information to the existing inference field collector.
Opaque capture fields produce no inference task.

The existing collector selects the category and operation for ordinary fields, collections, and scope bodies.
The generator pushes fields in reverse order.
The worklist therefore visits fields in forward physical order.
This order also determines which category wins when the same variable name occurs in different categories.

```text
layout := field_layout(rule)
for each physical field in layout:
    if field has an original parameter:
        collect existing inference operation at field.index
        retain field.optional
emit a constructor pattern with layout.length positions
push collected operations in reverse order
```

The generated properties check both `infer_var_category` and `infer_var_type`.
They cover reordered categories, repeated occurrences, capture siblings, multiple scopes, and optional presence.

## Variable collection

Collection uses the same physical layout and optional flags.
It retains the existing category-local policy.
A category collector visits ordinary children and scope bodies only when their category matches the root category.
This repair does not add traversal into foreign categories.

The existing `Visit`, `Binder`, and `MultiBinder` tasks retain their behavior.
A binder task records binder names before it visits the body.
The collector retains first-seen order and removes repeated names through its existing set.
Each scope retains its original domain metadata.

```text
layout := field_layout(rule)
for each physical parameter field in layout:
    emit existing collection operation at field.index
    use field.optional as the inherited presence flag
reverse the emitted field operations
```

The generated property checks variables after captures, repeated slots, optional scopes, empty multiple scopes, binder types, and first-seen order.
It also checks that a category collector continues to skip foreign-category children.

## Scope matching

Scope matching uses the existing raw-body matching policy.
Single scopes do not compare binder identities.
Multiple scopes require equal binder counts.
The matcher does not open, rename, or freshen scopes as part of this repair.

| Scope pair | Action |
|---|---|
| Both absent | Continue without a body task. |
| One absent | Refuse the match. |
| Both present, single scope | Match the exact stored bodies. |
| Both present, multiple scope | Check equal binder counts, then match the exact stored bodies. |

Regular constructor arms push body tasks at each field's existing reverse-order position.
Binder constructor arms retain their existing inline calls and forward merge order.
This distinction preserves the complete sequence of variable bindings.
Repeated variable names remain separate occurrences.
The existing lookup returns the first occurrence.

```text
if both scopes are absent:
    continue
if exactly one scope is absent:
    refuse
if scopes are multiple and binder counts differ:
    refuse
retain the exact stored ground and pattern bodies
use the existing body task or inline call at this field position
```

The generated properties compare complete binding vectors in both sibling orders.
They also check optional presence, unequal bodies, unequal binder counts, empty multiple scopes, and different body categories.

## Formal evidence and checks

The traversal repair reuses four checked proof sources and their compiled objects.
The [reuse receipt](../evidence/20261112-field-layout-consumers-r1/traversal-proof-before-rust.json) records their hashes before the Rust edits.
The existing laws establish exact slots, original parameter identity, optional presence, body dispatch, and worklist order.
They do not establish new inference semantics.

The [matching model](../theories/RewriteIndexedScopeMatching.v) specifies only the missing scope-pair dispatch connection.
Its eight laws passed proof compilation, kernel checking, and assumption checks before the matcher edit.
The model reuses the existing worklist-order theorem.
The [proof receipt](../evidence/20261112-indexed-scope-matching-r1/proof-before-rust.json) records the checked source and object.

The [property map](../property-maps/FieldLayoutConsumers.json) maps every applicable law to generated implementation behavior properties.
The [fixture](../../../../macros/tests/fixtures/scope_layout_activation.rs) uses the normal full macro expansion.
The consumer properties passed through the normal full macro expansion.
All independent consumer repairs shared the same build and behavior fixture.

Retained sources, documentation, maps, and evidence are outside `target/`.
The test runner places generated build files and compiler output under `target/`.

## Term generation

Both term generators assemble constructor arguments from the complete field layout.
Each required parameter occurrence uses the existing sampler for its own category.
Each optional field receives `None` at its physical position.
Optional fields do not call a sampler.
Required captures use the checked sample for their exact token kind.
A required sampling error produces a compile diagnostic.

Each required scope uses its original body category and binder mode.
Each scope extends a separate copy of the incoming variable environment.
The generators retain the existing depth schedules and random call order for previously supported shapes.
Exhaustive multiple scopes retain the existing one-binder and two-binder samples.
Random multiple scopes retain the existing range of one through three binders.

The constructor expression inserts capture values and optional fields between sampled arguments.
This preserves repeated syntax occurrences, including repeated identifiers at depth zero.
The capability check now admits mixed captures only when the complete layout has existing samplers.
The existing collection, required Guard, and closed-data exclusions remain in effect.

The local dispatch model has two new laws.
These laws retain the exact sampling request and prohibit sampling an absent optional field.
The model reuses existing assembly order and refusal laws.
The unchanged capture sampler model supplies token admission and provenance laws.
All proof checks completed before the corresponding production edits.

The generated properties test both public generators.
They check category order, independent repeated positions, capture acceptance, optional placement, scope arity, and deterministic seeds.
A source property checks unchanged accepted samples, aliases, unknown kinds, empty samples, required refusal, and optional absence.
The property map records the applicable laws and their behavior checks.
Both generation properties passed all 128 cases. The source dispatch property also passed.

## Restored observation and lifecycle consumers

Tasks 14206 and 14207 reopened after full fixture compilation exposed two incomplete consumer branches.
The parse alternative filter used ordinary child access for an optional scope.
The binder drop paths used ordinary child destruction for opaque prefix fields.

The parse filter now queues the exact stored scope body when its category matches the home category.
An absent optional scope adds no task.
A foreign-category scope body adds no task.
The existing native-literal flag, auto-injection flag, and groundness check retain their behavior.

Both binder drop paths now use the opaque-field test already present in the regular drop path.
String and guest payloads retain native field destruction.
These fields require no dummy value and produce no category drop task.
The existing scope extraction and cleanup schedule remain unchanged.

The restored-consumer receipt checks existing proof source and object hashes before the repairs.
The observation properties cover scope presence, body category, binder patterns, and free variables.
The lifecycle property checks body and guest allocation release through weak references.
The lifecycle proof does not establish arbitrary native destructor behavior.
Both restored-consumer properties passed all 128 cases.

## Batch result

The complete generated fixture passes all 20 behavior properties.
Every behavior test named in this property map appears in a passing retained result.
The shared batch has 100 distinct passing checks.
The batch receipt records source hashes, commands, results, and log hashes.

The separate bundled-language census retains its preexisting baseline failure under task 11003.
The term-generator totals and intersections match the retained November 5 baseline.
No expected count was changed.
Final campaign audits remain deferred.
