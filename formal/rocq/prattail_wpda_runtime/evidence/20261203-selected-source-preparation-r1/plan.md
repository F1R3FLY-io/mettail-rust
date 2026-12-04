# Task 14791: selected-source preparation

This package is a prior-review draft. No proof command or Rust change has run.
The local model contains three statements. Existing selector, native comparison, binding, and view foundations remain unchanged.

## Selected metadata

Extract the successful field-layout and selection block from `provider/retained.rs::prepare`.
Use the original `field_layout_in`, `select_fields_in`, and declared-shape checks.
For normalized legacy rows, use the selected normalized reader. Keep the original production and rule in the source origin.
For flat atomic, collection, and infix rows, use the retained successful occurrence coordinates.
Do not reconstruct names or infer source coordinates from raw reduction fields.

Cache the selected fields before `observation.into_shape()` discards the source observations.
Preserve the existing flat action executor, ranked checks, extraction order, collection drain order, and native call.
The returned raw observations still use `RuntimeSourceReduction` and recursive raw child projections.
The selected observations use the original selected fields. Their width can differ from the raw output width.

## Cached-field capacity

Let S be the selected rule's outer syntax width. Use C = 2 + 2*S for each retained row.
This is the existing `retained_action_row_slots` bound. Duplicate rows contribute separately.
The following source cases establish the bound for the new flat cache:

| Original branch | Maximum flat action inputs | Source anchor |
| --- | --- | --- |
| Binder leading position | One | `binder/rule.rs`, initial leading argument cases |
| Binder ordinary syntax position | Two | `binder/rule.rs`, Param/Sep/MapZip cases |
| Atomic projection or prefix | One | `atomic.rs`, successful retaining branches |
| Keyword or nullary row | Zero | `authored_action.rs::into_shape` |
| Collection row | One | `collection.rs::classify_collection_retaining` |
| Infix candidates | At most two outer-syntax passes plus two fixed inputs | Existing retained-action tariff |

A newly cached Binder row contains only Term and CollectionDrain action arguments.
Optional, binder, guest, predicate, and token arguments already use retained preparation. They do not enter this flat bound.
The original selector rejects duplicate or missing paths. Each successful flat selected field therefore uses one distinct action input.
Each path contains one coordinate. The selected field count cannot exceed C.
The observer publishes a selected candidate only after that candidate succeeds. The existing C allowance already includes discarded classifier candidates.

For R rows and T = sum(C), the added cache requires at most R + 2*T logical slots.
The slots represent row vectors, selected field records, and singleton path entries.
For the logical 64-bit path representation, its byte allowance is 8*R + 17*T.
Each field contributes one tag byte, one eight-byte path length, and one eight-byte coordinate.
This is a logical payload tariff. It is not allocator size, resident memory, CPU work, or a serialized output format.
Checked arithmetic must precede provider construction. The existing thirteen-byte ActionOccurrence tariff pays a different record and remains unchanged.

The original preparation domain still pays the existing classifier and descriptor work once.
Any additional temporary selector storage must use its existing ReserveSlots callbacks or a separately prepaid original domain allowance.
The cache tariff does not authorize uncharged temporary vectors or copies.
Implementation review must preserve these separate charges. No new capacity theorem is needed for the unchanged reservation operation.

The prior fourteen-test receipt includes retained-action candidate coverage and overflow controls.
Its source hash predates later scope callbacks. It supports the unchanged tariff function and those controls, not every current backend line.
The source manifest records this limit and pins the current functions separately.

## Three local claims

The model uses the original leaf equality operation as a parameter.
Its concrete predicate branches preserve Relation name/args/negation order, Quantified quantifier/name/domain order, and AcMatch bag/elements/rest order.
Binary predicates reserve both pair entries, push right then left, and compare left before right.
Not and Quantified retain their original single-body step. The model introduces no predicate evaluator or replacement equality.

1. A successful guarded predicate/event comparison returns the original result and preserves its ordered calls.
2. A refusal ends after an exact paid prefix. No later leaf call or comparison result is published.
3. Successful paired streams agree exactly when their original pre-fill event observations agree.

`paid_view_pair` denotes two successful calls to the existing accounted source view, in left-then-right order.
The same caller context enters both calls and the event comparator. View failure cannot construct a successful pairing.
AccountedRuntimeSourceView supplies the erasure and first-refusal premises. The local model does not implement another source walk.
The event mapping follows `dynamic.rs::exact_event`. It includes spans, holes, exact identities, field widths, payloads, and End.
It omits source provenance. Hashes and source pointer identity never substitute for exact equality.
Malformed events refuse publication. General DynamicValue equality retains its existing error-event policy.

## Source and cost premises

The original PartialEq worker must remain the behavior oracle. Its guarded entry must use the same branches and native leaf operations.
The model's programs describe control flow. Rust must not allocate program trees, event rosters, predicate copies, or leaf traces.
The source comparison must verify each new guard before its original read, native call, reserve, or push.
The behavior properties must compare the guarded worker with the existing independent operation.

| Operation | Existing cost or source contract | Required local connection |
| --- | --- | --- |
| Scalar equality | Existing native primitive groups | Guard the original scalar operation |
| String or byte equality | Six groups plus both complete ranges when lengths match | Use actual operand lengths |
| Predicate flat records | Original derived argument/domain equality and paid vector metadata inspection | Admit each reached metadata pair before reading it |
| Predicate worklist | Existing reserve/first-refusal contract | Reserve each pair before push, with one slot and sixteen logical bytes |
| Guest records | `checked_cmp_flt.rs` actual strings, holes, pieces, selector, bounds, and position | Share its borrowed metadata inspector without constructing FltNode |
| Scope and variables | Original Moniker identity equality and identity cost profile | Preserve original identity and pretty-name policies |

`original_profile` must be the inspected source profile. It is not an arbitrary upper-bound assumption.
Record fixed groups and byte ranges come from the existing source operations. The model does not prove new native instruction bounds.
Metadata inspection and native execution remain separate paid stages. Earlier successful charges are not refunded.
The first metadata inspector call must follow its existing admission guard. Source extraction does not make that inspection free.
Allocator failure remains an explicit Rust error before push or publication. The local paid-prefix law does not claim allocator success.
Cancellation uses the existing caller admission callback. No parser cancellation API is introduced.

The three Admitted comparison models retain their existing source contracts.
Their previously missing receipt links do not require new foundation proofs. This package does not compile or claim new passes for those models.
The small borrowed Guest inspector extraction is necessary because grammar-core cannot depend on runtime.
Its exact placement and error conversion require source review before Rust. The original runtime cost policy must remain the sole implementation.

The checker verifies the actual cgroup limits before compilation: 512 MiB for memory and zero swap.
The checker rejects tmpfs and ramfs scratch directories. It verifies the reviewed plan, property map, reuse records, sources, and tool binaries.
Changed inputs stop the checker. The package retains the reviewed source snapshot and does not silently replace its hashes.

## Property mapping and completion boundary

Extend `generated_owned_reduction_source_projection` with actual flat selected rosters and nonidentity raw plans.
Preserve raw reduce parity, native invocation counts, ranked refusal, collection order, and original source handles.
Extend the existing preparation tariff control with duplicate rows, the flat bound, exact/one-under capacity, and overflow.

Add `generated_selected_prefill_equality_matches_original_observations` with an independent original equality oracle.
Include all predicate forms, actual Guest payloads, different provenance, changed spans, exact identities, and unequal holes with equal fills.
Add `generated_selected_prefill_equality_accounts_payload_work` for each reached refusal, exact/one-under work, pair capacity, and retained debit.
Include malformed second streams, unequal lengths, long payloads, and a late difference.
The final publisher task consumes these operations. This component does not claim Par publication or repair MLam and Free transport.
