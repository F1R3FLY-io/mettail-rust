# Task 14783: complete stored-head admission

Status: the guard, payload, and dispatch proof gates passed. The implementation is applied. All selected checks passed.

Root applied the reviewed patches. The retained receipts identify each tested source snapshot. This result does not claim a full workspace test run.

## Representation

`TheorySemanticImageV1.stored_layouts` remains the only layout table. Its vector index identifies the exact source occurrence and physical order.

The outer label carries that index. The kernel head also carries the nominal result sort. Optional fields use explicit absent and present heads with zero and one child.

Existing Scope and Bound encodings remain unchanged. Collection, Product, and PathMap mode transport uses existing Theory image operator bytes.

The payload schema retains all original guest and predicate fields. Guest fields have no nominal sort. Predicate fields retain their declared `mettail:guard-value/1` Opaque sort.

## Concrete source changes

- `StoredPayloadTag` checks 27 record tags, exact widths, and child roles. Rows retain order and multiplicity. Optional values retain absence separately from empty contents.
- `ReflectedStoredField` checks canonical labels and owner identity. Marker validation also checks the complete child-marker width.
- `check_stored_layout_bindings` compares the retained source alternative, original rule, occurrence, engine row, physical slots, field kinds, and available nominal associations.
- `validate_ground_term` extends the existing obligation discriminator. Its visited key retains the class, complete obligation, and current frame.
- `to_kernel_at_sort` and `reflect_roots` use the existing occurrence stack and positional assembly. They retain every physical field and native payload.

Only a Scope body adds a lexical frame. Optional, outer, collection, and payload records preserve the current frame. Bound selectors use the existing frame walker without an invented nominal sort.

An authored outer exposes its declared constructor only when all semantic arguments are present. Repeated ordinals must have equal full physical keys.

The projected view retains the original `HornTermRef::Ground`. Thus, `C(f) -> D(f)` forwards the original stored f class and its auxiliary fields.

Ground equality involving an outer or predicate payload compares exact physical `ContentKey` bytes. Ordinary constructor matching still uses the complete semantic projection.

Generated Lam, MLam, Apply, and MApply retain distinct outer layout identities. This component adds no beta or application evaluator.

The ordinary `whole=None` gate remains unchanged. Structural admission and typed validation still share cumulative work accounting. No failed traversal publishes a partial input or result.

## Prior proof gates

`CompleteStoredHeadAdmission.v` passed two local guard laws before Rust. Its receipt is `formal/rocq/rewrite_extension/evidence/20261203-complete-stored-head-r1/proof-before-rust.json`.

The source SHA256 is `887993792eb95a4baec80def24467cdb0fd9241b48359600d5255781b9b3f366`. The receipt SHA256 is `1601608b35e40d6948e0ebe3b72d85ff985a693f355814cda699e39bc1401a40`.

`CompleteStoredPayloadRecords.v` passed four local inverse and source-observation laws before Rust. Attempt 4 completed in 14.62 seconds with four closed assumption reports.

Its source SHA256 is `0e2172240c06dfec027aeb429cc6be2b3efdb269b433fb60bca68c40befb49f6`. Its receipt is `formal/rocq/rewrite_extension/evidence/20261203-stored-payload-records-r1/proof-before-rust.json`.

Both checks used 512 MiB with swap disabled. All failed payload proof inputs and receipts remain retained. The implementation index does not replace those proof inputs.

The maps retain exact prior receipts for argument association, Optional framing, Scope/Bound transport, native scalars, and complete-context traversal.

Collection reuse preserves existing operator bytes and child order. The existing kernel checks retain List order, Bag ordering, strict Set/Map keys, Product signatures, and PathMap mode.

No new collection sorting theorem is claimed. The local payload inverse does not prove a traversal controller or validate arbitrary guest source text.

## Source review

Progress 31808 records the field corrections. Progress 31814 records output validation. Progress 31816 records the final uniform task-width correction.

The quantified domain role is `Optional(Domain)`. This matches the checked `SourceQuantified` observation and preserves `None` versus `Some(empty)`.

Variable-width heads require one marker per child. Reflection checks Scope and Collection field kinds before nominal traversal. Argument projection charges work before its completed-vector reservation.

Guest storage retains exact free identity and pretty name, or bound depth, slot, and pretty name. It does not reconstruct an `OrdVar` or `FltNode`.

The unchanged original guest constructor supplies the validated source observation. The copied codec preserves that record. It does not parse the guest body or evaluate predicates.

## Logical task widths

Task accounting uses fixed logical fields, not Rust allocation sizes. A reference uses eight bytes. A borrowed span uses sixteen bytes.

Each enum discriminator uses one byte. A sort, layout, slot, or payload index uses four bytes. A Boolean uses one byte.

| Task | Logical bytes |
| --- | ---: |
| Visit | 13 |
| Physical | 19 |
| StoredMarker | 23 |
| AssembleStored | 22 |
| PhysicalChildren with Fields or PathMap | 27 |
| PhysicalChildren with Payload | 25 |
| PhysicalChildren with Nominal | 22 |
| PhysicalChildren with Sorts | 34 |

The final row includes both task and child-role discriminators. Its two borrowed spans require 32 further bytes.

`TASK_SLOT_BYTES` charges 34 for every task-buffer slot. The maximum logical width replaces the previous 33-byte bound.

`OccurrenceBuffer` reserves capacity in batches. A uniform element bound covers every task that can later reuse a reserved slot.

Per-variant reservation prices cannot establish that bound. Progress 31816 supersedes the earlier per-variant tariff choice in progress 31814.

## Output validation bounds

`reflect_roots` validates the original complete output root once before the first new structural branch. It calls the existing `validate_ground_term_accounted` worker.

The trigger covers outer, payload, collection, Product, and PathMap mode heads. The complete root preserves enclosing Scope frames during validation.

The validator receives the remaining work limit, the remaining payload-byte limit, and the current graph class count. These are validation ceilings.

`run_accounted_stage` absorbs reported work on every result. It preserves the converter byte allowance. Existing assembly reservations still charge that allowance before storage.

The unchanged kernel collection checks reject unsorted or duplicate Set/Map keys and invalid Bag order. No new validator or ordering algorithm is added.

The existing refusal property includes copied-input and direct-output checks for sorted, unsorted, and duplicate Set entries. The refusal property passed in R8. The result file retains the mixed-stage failure separately.

## Mapped properties

Six new 64-case properties use two test modules. The source index retains their current and initial draft hashes.

1. `generated_complete_stored_heads_preserve_layout_and_presence`
2. `generated_complete_stored_adoption_preserves_nominal_fields`
3. `generated_complete_stored_adoption_refuses_late_mismatch`
4. `generated_guest_payload_records_preserve_original_observation`
5. `generated_predicate_payload_records_preserve_original_variants`
6. `generated_payload_records_refuse_malformed_or_unpaid_output`

The properties use the original canonical source producer for exact layouts. Existing fixed Scope/Bound and copied-adoption controls remain in the shared batch.

The checks cover copied physical values, complete constructor forwarding, exact record fields, Optional distinctions, late errors, cumulative limits, and observed cancellation.

## Component boundary

Task 14787 completed the unchanged shared-record relocation. Task 14788 owns source capture retention. Task 14785 owns live publication.

This task admits copied complete values through existing codecs and kernel workers. It does not claim those live producer components or M1 completion.

The source index is `formal/rocq/rewrite_extension/evidence/20261203-complete-stored-head-r1/implementation-source-index.json`. Its original hashes identify the initial draft. Its current-validation section identifies final sources and exact receipts.

## R7 fixture source repair

R7 check 3 passed three controls and failed five before adapter construction. Each failure reported a stale stored-layout rule handle.

The fixture replaced an authored rule after the canonical source producer created its layout table. The exact source validator correctly rejected the mismatch.

The correction exposes `canonical::prepare_source_stored_layouts`. The original lowerer and producer controls call the same body. The producer retains its nonempty-table refusal and original validation.

Tests regenerate complete derived rows after legitimate source edits. General installation does not regenerate metadata. Negative mutations occur after fixture completion.

All valid Function, nested Function, Optional, capture, and Scope cases remain required successes. Ordered and repeated source coordinates remain unchanged.

Two existing negative mutations now use their exact earlier refusal. An Opaque codomain violates the physical Expr field. A Scope flag change violates its Function descriptor.

The Simple Function domain and multiple mutations retain their original later nominal-type errors. The stale-row control now checks the exact original-production refusal directly.

The copied argument-mapping fixture uses the same producer instead of a manual table update. Its original nominal distinctions and ordered values remain unchanged.

Progress 31934 records proof reuse before draft edits. The new reuse record retains the original source and receipt hashes. No new proof or proof run is required.

The legacy Pair positive remains unchanged. The legacy connection below resolves its typed-plan requirement without creating a typed legacy plan.

R8 passed all eight argument-plan tests and the copied argument-mapping property. R8 and R9 together passed the three source-layout properties. R7 receipts remain unchanged.


## Legacy selected rows

The legacy connection preserves the existing `None` argument plan. A legacy source does not gain a typed argument ordinal.

Each legacy table row must identify an existing User engine row. The check compares the production, roster, original rule, and engine coordinates. The selected normalized rule remains a separate handle.

The existing observer visits every engine row once. Each matching legacy callback checks the complete field roster before it returns `None`. The final table pass repeats the exact origin check. This establishes coverage without a second roster or coverage vector.

Typed and legacy checks use the same field-shape comparison. Normalized legacy rows use the existing fallible layout and declaration workers. Scope fields also use the existing nominal type checker. Unchanged rules keep the original singleton Var/literal and ordered terminal/category/collection policy.

The existing observation tariff pays for the observer. All added scans and temporary copies use the current work and byte budget. The pre-draft source and proof hashes are in `r7-legacy-reuse-before-rust.json`. Progress 31950 records this reuse before the draft.

The existing generated source-authority property retains its successful legacy Pair case. The property adds missing-field, extra-field, missing-engine, and out-of-range-engine controls. Each malformed Core passes its existing local validation before the binding check refuses it. The index budget property still checks the independent base formula, exact planner debit, one-under limits, and cancellation. These checks passed in R8. The complete R8 runtime stage still had one separate forwarding failure.

## Exposed producer contract

`prepare_source_stored_layouts` requires an empty stored-layout table. It refuses a supplied table instead of replacing that table. Structural profiles keep their existing empty-table no-op behavior.

The unchanged producer prepares a local cloned theory. It replaces `language.theory` only after it constructs all rows. If final validation fails, the worker restores the original theory. Earlier errors do not modify the supplied theory. Callers must require `Ok(())` before they install the prepared construction. This exposure adds no clone, rollback, or admission policy.

## R8 stored dispatch correction

R8 has 14 passing runtime checks and one failed complete-forwarding property. The failed input contains an admitted stored outer constructor.

The positional automaton compares physical operators. Its constructor pattern cannot match the stored outer operator. The Horn loop then skips that compiled rule. This prevents the existing complete argument projection from reaching matching.

The repair records one private flag during the existing typed walk. A stored root or descendant selects the existing complete Horn rule roster. Ordinary inputs keep their current positional route. Ground judgment selection uses the same admitted observation.

The local model adds two claims. The first claim identifies the sticky flag with the actual checked observations. The second claim preserves complete dispatch, ordinary dispatch and refusal. The existing worklist theorem supplies complete context coverage. Its proof trace does not become runtime storage.

The original field, argument, Horn and atomic-publication laws remain in use. The repair does not change graph values, operator bytes or physical equality. It does not add a matcher or another graph scan.

The dispatch gate passed on attempt 1 before its Rust repair. Its receipt is `formal/rocq/rewrite_extension/evidence/20261204-stored-dispatch-r1/proof-before-rust.json`. That directory retains the original checked model.

The complete-forwarding property keeps its success assertion. Kernel controls cover ordinary, root-stored, and nested-stored inputs, plus constructor-headed ground judgments. The refusal property checks late limits and observed cancellation. R10 passed all five kernel and judgment controls.

## Scoped validation results

The six mapped properties passed. The selected evidence contains 39 distinct passing tests across six receipts.

| Receipt | Passing checks used | Result boundary |
| --- | ---: | --- |
| `rust-r2-check-3.json` | 16 | Passed |
| `rust-r8-check-2.json` | 2 | Only passing tests from a failed stage |
| `rust-r8-check-4.json` | 14 | Only passing tests from a failed stage |
| `rust-r9-check-1.json` | 1 | Passed |
| `rust-r10-check-1.json` | 5 | Passed |
| `rust-r10-check-2.json` | 1 | Passed |

All receipts use `formal/rocq/prattail_wpda_runtime/evidence/20261203-stored-source-batch-r1`. The result file records their exact hashes, logs, source manifests, and test names.

R2 codec sources and tests remain unchanged. R8 adapter, argument-plan, type, budget, and copied-control files also remain unchanged.

The runtime test changes only its forwarding failure diagnostic after R8. The producer test changes only its original-synthesis role oracle. R9 checks that corrected oracle.

The later kernel change uses the same validation walk and existing Horn dispatch. R10 checks that change. Earlier receipts do not establish an unchanged whole dependency closure.

The public validation result remains `Result<()>`. The private flag appears only after successful complete validation. The public positional judgment accelerator remains unchanged.

R7 and R8 failures remain retained. R9 retains the test-only diagnostic compilation failure. The corrected diagnostics change no production source or success oracle.

The result file preserves the R8 forwarding regression seed. Original proof receipts, manifests, failed proof inputs, and initial draft hashes remain unchanged.

This result covers copied complete values. It does not close live source publication, beta evaluation, or the M1 campaign. Final acceptance remains separate.
