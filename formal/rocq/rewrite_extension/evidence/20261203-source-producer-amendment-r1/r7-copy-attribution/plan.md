# Task 14789: delimiter event attribution

R7 check 6 passed 15 tests and failed one collection metadata control.
The failed `admit:copy:]` event comes from the appended MLam recipe.
The collection recipe still moves its owned close, separator, and label without another copy.

`synthetic.rs` consumes the collection record before construction.
It places `sep`, `close`, and `label_str` directly in the original recipe.
The later `MultipleLambdas` pass calls the existing paid `copy` helper for its independent closing bracket.
The test searched the complete synthesis trace and confused these equal strings.

The approved correction changes only the existing test:

1. Select the interval from `call:collection:B` through `call:emit:B:BagLit`.
2. Require exactly one original trim event in that interval.
3. Keep the no-copy assertions for the moved separator, close, and label in that interval.
4. Require exactly one paid closing-bracket copy before each actual MLam emit, within its original phase interval.
5. Match the number of checked MLam emits to the retained MLam recipes.

Keep the exact-prefix denial and callback controls unchanged.
The test count stays 16 under `wpda_rule_analysis::synthetic::`.
No production function, event order, tariff, or fixture recipe changes.

Prior verification applies before this draft:

- `SyntheticRuleAdmission.collection_sites` distinguishes original copies from moved collection metadata.
- `SyntheticRuleAdmission.every_outcome_visits_only_a_source_prefix` applies to each supplied schedule.
- `SyntheticRuleAdmission.successful_run_has_complete_trace_and_exact_debit` preserves paid events.
- `InstalledSourceProducerAmendment.appended_mlam_recipe_materializes_exactly` preserves the added recipe after the old prefix.

The admission model matches its archived source and object manifest.
The current MLam model matches its passed compile, assumption, and kernel receipt.
The generic admission laws do not certify an added Rust schedule without source correspondence.
The unchanged paid copy and emit calls supply that premise here.
The old whole-schedule projection theorem is not claimed for the extended MLam schedule.
No new proof or production behavior is needed for this test attribution correction.

Root approved this plan before the test draft. The R7 failure log remains evidence.
No MTL writes, builds, or proof runs are authorized for this draft.
