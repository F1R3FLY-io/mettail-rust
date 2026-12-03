# Local law audit

The revised model has one composition claim. It removes all nine standalone claims from the first draft.
The new claim connects an existing retained capture to the original selector-close result.

| First draft claim | Exact replacement |
| --- | --- |
| retention_preserves_original_result_trace_and_state | OwnedActionSourceRetention.retention_preserves_original_fault_trace_and_state |
| successful_retention_keeps_actual_capture_and_path | retained_fields_keep_exact_paths_payloads_and_construction and capture_retention_keeps_the_actual_source_payload |
| successful_guest_has_complete_payload | Original generated scalar projection, checked shared-worker extraction, and retention_uses_the_original_constructor_result |
| construction_runs_one_intern_before_validation | Actual source correspondence and the original-constructor property. No theorem about a manually authored trace remains. |
| original_refusal_publishes_no_retained_capture | original_reduction_failure_publishes_no_source_carrier and one_refused_source_field_prevents_complete_publication |
| guest_event_changes_only_original_selector | FltSelectorBinding.successful_close_is_reference_close and successful_node_has_exact_selector_and_unchanged_payload, composed with exact retained capture |
| predicate_event_preserves_original_payload | Original no-op BoundTerm implementation and retention_uses_the_original_constructor_result instantiated with the original shared predicate |
| admission_refusal_emits_no_payload | AccountedRuntimeSourceView.view_refusal_stops_before_later_effects |
| admitted_observation_erases_the_guard | AccountedRuntimeSourceView.guarded_view_step_erases_admission |

The stateful retention theorem accepts the actual original operation observation, including its trace and returned state.
It does not prove that Rust called an operation in the required order.
The source comparison and independent original-constructor property supply that premise.
The trace type may retain the actual execution trace. This component defines no substitute trace to prove the call order.

The local composition uses `CaptureField(path)` and the retained original constructor result.
Its conclusion retains exact path lookup, original payload, original construction, reference selector close, and unchanged payload fields.
It uses the existing statements directly. It defines no new record type, validator, interner, or binding operation.

The predicate instance uses BehavioralPred itself as both source payload and constructed value.
The original BoundTerm operation is a no-op. Task 14787 retained its type and operation bodies.
The property still checks every original predicate variant against that original worker.

The accounted-view reuse concerns control and effects, not the content of the new record events.
Its opaque scalar event observation represents the complete borrowed record event for that control proof.
The retained capture and selector composition supply guest content. Predicate content remains the original shared value.
The existing step worker must still admit every added read, copy, reserve, and event effect before that effect.

## Source evidence

`source-correspondence.json` retains the exact original constructor, validator, bounds, identifier, and generated projection sections.
The checker confirms one interner call before the outer bounds call and before validation.
Validation repeats bounds computation after it checks holes and pieces.
The checker binds 17 original scalar projections, including both piece variants and their range endpoints.
This checks current source only. Both proposed borrowed projections still require comparison before their Rust patch can pass review.

## Proof inputs

The new model imports five existing project models through its complete dependency closure.
The runner also binds GuestModeDescriptorProjection and RholangFltTransport, whose earlier receipt status remains incomplete.
RholangFrontendAdmission is the latter model's sole project dependency.
The input manifest pins all eight project sources, the local model, the assumption file, and the checker.
It also pins the compiler and kernel-checker binaries and records their version.
The runner compiles unchanged dependencies into its isolated work directory because the full old object closure is unavailable.
These dependency rebuilds add no theorem statements or proof algorithms.
The runner checks the one new theorem and eleven selected original statements for closed assumptions.
It then kernel-checks the three corresponding modules.
No proof command has run for this revised package.
