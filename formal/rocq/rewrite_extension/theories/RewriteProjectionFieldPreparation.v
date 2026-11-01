From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionPreparation.
Import ListNotations.
Module N := RewriteProjectionPreparation.RewriteProjectionPreparation.
Module V := RewriteProjectionPreparation.V.
Module U := RewriteProjectionPreparation.U.
Module B := RewriteProjectionPreparation.B.
Module C := RewriteProjectionPreparation.C.
Module M := RewriteProjectionPreparation.M.
Module P := RewriteProjectionPreparation.P.
Module R := RewriteProjectionPreparation.R.
Module A := RewriteProjectionPublication.A.
Module E := RewriteProjectionPublication.E.
Module Q := RewriteProjectionPublication.Q.

Module RewriteProjectionFieldPreparation.

Theorem an_existing_field_origin_retains_its_original_reference_mapping :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    source roots base offset field_index local_offset node observation,
  A.SelectedOutputOrigin context source roots base offset (Some (field_index, local_offset)) node observation ->
  exists original mapped schema field_observation template tokens segments before_nodes before_children compiled,
    nth_error (C.node_fields (snd source)) field_index = Some original /\
    R.FieldReferencesMapped (R.SourceRoots roots) original mapped /\
    E.FieldOrigin schema field_observation original local_offset template tokens segments /\
    E.NodeMaterializes template tokens segments node observation /\
    P.compile_field (base + length before_nodes) (Q.observed_projection field_observation) mapped = Some compiled /\
    nth_error (P.compiled_field_nodes compiled) local_offset = Some node /\
    offset = length before_nodes + local_offset /\
    exists declaration projection mapped_fields,
      Q.SelectedProjectionRow context (fst source) declaration projection /\
      nth_error (Q.signature_fields declaration) field_index = Some schema /\
      nth_error (Q.machine_fields projection) field_index = Some field_observation /\
      Forall2 (R.FieldReferencesMapped (R.SourceRoots roots)) (C.node_fields (snd source)) mapped_fields /\
      nth_error mapped_fields field_index = Some mapped /\
      P.compile_fields base (firstn field_index (map Q.observed_projection (Q.machine_fields projection)))
        (firstn field_index mapped_fields) = Some (before_nodes, before_children).
Proof.
  intros Grammar Bindings context source roots base offset field_index local_offset node observation
    (declaration & projection & Hrow & Hheader & original & schema & field_observation & template & tokens & segments &
      mapped_fields & mapped & before_nodes & before_children & compiled &
      Horiginal & Hschema & Hfield_observation & Horigin & Hmaterial & Hmapped & Hmapped_field & Hprefix & Hcompile & Hnode & Hoffset).
  destruct (R.field_transport_retains_every_source_position _ _ _ Hmapped _ _ Horiginal)
    as (actual & Hactual & Htransport).
  assert (actual = mapped) by congruence. subst actual.
  exists original, mapped, schema, field_observation, template, tokens, segments, before_nodes, before_children, compiled.
  split; [exact Horiginal|]. split; [exact Htransport|]. split; [exact Horigin|].
  split; [exact Hmaterial|]. split; [exact Hcompile|]. split; [exact Hnode|]. split; [exact Hoffset|].
  exists declaration, projection, mapped_fields.
  split; [exact Hrow|]. split; [exact Hschema|]. split; [exact Hfield_observation|].
  split; [exact Hmapped|]. split; [exact Hmapped_field|exact Hprefix].
Qed.

Theorem a_mapped_direct_field_prepares_its_original_reference_once : forall roots source target,
  R.FieldReferencesMapped (R.SourceRoots roots) (C.ChildRef source) (C.ChildRef target) ->
  N.prepare_direct_reference roots source = N.local_observation [] (N.PreparationReady target).
Proof. intros roots source target H. inversion H; subst. apply N.direct_reference_preparation_retains_the_exact_existing_mapping. assumption. Qed.

Theorem a_mapped_scope_prepares_its_original_body_once : forall roots domain arity source mapped,
  R.FieldReferencesMapped (R.SourceRoots roots) (C.ScopeRef domain arity source) mapped ->
  exists target, mapped = C.ScopeRef domain arity target /\
    N.prepare_direct_reference roots source = N.local_observation [] (N.PreparationReady target).
Proof.
  intros roots domain arity source mapped H. inversion H; subst. eexists. split; [reflexivity|].
  apply N.direct_reference_preparation_retains_the_exact_existing_mapping. assumption.
Qed.

Theorem field_entry_retains_original_inputs_even_without_auxiliary_nodes :
  forall roots base schemas observations original_fields mapped_fields blocks field_index block original,
  Forall2 (R.FieldReferencesMapped (R.SourceRoots roots)) original_fields mapped_fields ->
  nth_error original_fields field_index = Some original ->
  M.BlockAt base schemas observations mapped_fields blocks field_index block ->
  exists schema observation mapped,
    nth_error schemas field_index = Some schema /\
    nth_error observations field_index = Some observation /\
    nth_error mapped_fields field_index = Some mapped /\
    R.FieldReferencesMapped (R.SourceRoots roots) original mapped /\
    P.compile_fields base (firstn field_index (map Q.observed_projection observations)) (firstn field_index mapped_fields) =
      Some (M.block_nodes (firstn field_index blocks), M.block_children (firstn field_index blocks)) /\
    P.compile_field (base + length (M.block_nodes (firstn field_index blocks))) (Q.observed_projection observation) mapped =
      Some (fst block) /\
    E.FieldMaterialization schema observation original (fst block) (snd block).
Proof.
  intros roots base schemas observations original_fields mapped_fields blocks field_index block original Hmapping Horiginal
    (schema & observation & mapped & Hschema & Hobservation & Hmapped & Hprefix & Hcompile & Hmaterial).
  destruct (R.field_transport_retains_every_source_position _ _ _ Hmapping _ _ Horiginal)
    as (actual & Hactual & Htransport).
  assert (actual = mapped) by congruence. subst actual.
  exists schema, observation, mapped. split; [exact Hschema|]. split; [exact Hobservation|].
  split; [exact Hmapped|]. split; [exact Htransport|]. split; [exact Hprefix|]. split; [exact Hcompile|].
  apply (proj2 (M.arena_reference_transport_preserves_the_complete_observation_roster
    _ _ _ _ _ _ _ Htransport)). exact Hmaterial.
Qed.

Theorem a_scope_origin_retains_its_original_body_and_exact_arity_payload :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    source roots base offset field_index local_offset node observation domain arity body,
  A.SelectedOutputOrigin context source roots base offset (Some (field_index, local_offset)) node observation ->
  nth_error (C.node_fields (snd source)) field_index = Some (C.ScopeRef domain arity body) ->
  exists schema field_observation template target,
    R.SourceRoots roots body = Some target /\ local_offset = 0 /\ B.U32Fits arity /\
    E.FieldOrigin schema field_observation (C.ScopeRef domain arity body) 0 template [arity] [B.scope_bytes arity] /\
    E.NodeMaterializes template [arity] [B.scope_bytes arity] node observation /\
    P.machine_node_children node = [].
Proof.
  intros Grammar Bindings context source roots base offset field_index local_offset node observation domain arity body Horigin Hsource.
  destruct (an_existing_field_origin_retains_its_original_reference_mapping
    Grammar Bindings context source roots base offset field_index local_offset node observation Horigin)
    as (original & mapped & schema & field_observation & template & tokens & segments & before_nodes & before_children & compiled &
      Horiginal & Hmapping & Hfield_origin & Hmaterial & Hcompile & Hnode & Hoffset & Hrest).
  assert (original = C.ScopeRef domain arity body) by congruence. subst original.
  inversion Hmapping; subst.
  pose proof Hfield_origin as [Hfits [slot [Hrole Htemplate]]].
  inversion Hrole; subst.
  exists schema, field_observation, template, target.
  split; [assumption|]. split; [reflexivity|]. split; [exact Hfits|].
  split; [exact Hfield_origin|]. split; [exact Hmaterial|].
  rewrite <- H0 in Hcompile.
  cbn [P.compile_field] in Hcompile. rewrite Nat.eqb_refl in Hcompile.
  injection Hcompile as <-. cbn in Hnode. injection Hnode as <-. reflexivity.
Qed.

Inductive FieldExit :=
| FieldCompleted (state : U.BuilderState)
| FieldPreparationRefused (error : N.PreparationFailure) (state : U.BuilderState)
| FieldPushRefused (error : U.ProjectionFailure) (state : U.BuilderState).

Definition exit_state result :=
  match result with
  | FieldCompleted state | FieldPreparationRefused _ state | FieldPushRefused _ state => state
  end.

Inductive ContinueAfterPreparation {X : Type} (observation : N.LocalObservation X) (before : U.BuilderState)
    (continuation : X -> list N.PreparationCall -> FieldExit -> Prop)
    : list N.PreparationCall -> FieldExit -> Prop :=
| stop_after_preparation : forall error,
    N.preparation_result observation = N.PreparationRefused error ->
    ContinueAfterPreparation observation before continuation (N.attempted_calls observation) (FieldPreparationRefused error before)
| continue_after_preparation : forall value later_calls result,
    N.preparation_result observation = N.PreparationReady value ->
    continuation value later_calls result ->
    ContinueAfterPreparation observation before continuation (N.attempted_calls observation ++ later_calls) result.

Theorem preparation_refusal_preserves_its_exact_private_state_and_call_prefix :
  forall X (observation : N.LocalObservation X) before continuation calls result error,
  N.preparation_result observation = N.PreparationRefused error ->
  ContinueAfterPreparation observation before continuation calls result ->
  calls = N.attempted_calls observation /\ result = FieldPreparationRefused error before.
Proof. intros. inversion H0; subst; try congruence. split; congruence. Qed.

Theorem ready_preparation_passes_its_exact_value_and_preserves_call_order :
  forall X (observation : N.LocalObservation X) before continuation calls result value,
  N.preparation_result observation = N.PreparationReady value ->
  ContinueAfterPreparation observation before continuation calls result ->
  exists later_calls, calls = N.attempted_calls observation ++ later_calls /\ continuation value later_calls result.
Proof.
  intros X observation before continuation calls result value Hready Hcontinue.
  inversion Hcontinue as [error Herror|actual later_calls final Hactual Hnext]; subst; try congruence.
  assert (actual = value) by congruence. subst actual. eauto.
Qed.

Theorem preparation_failure_needs_no_later_success_hypothesis :
  forall X (observation : N.LocalObservation X) before continuation error,
  N.preparation_result observation = N.PreparationRefused error ->
  ContinueAfterPreparation observation before continuation (N.attempted_calls observation) (FieldPreparationRefused error before).
Proof. intros. constructor. assumption. Qed.

Section ExistingArena.
Context {Grammar Bindings : Type}.
Variable context : Q.ProjectionContext Grammar Bindings.
Variable labels : list V.BorrowedRowLabels.
Variable sources : list Q.SourceNode.
Variable emitted : list P.MachineNode.
Variable roots : list nat.
Variable chunks : list A.SourceChunk.
Variable concrete : list E.NodeObservation.
Variable limits : U.ProjectionLimits.
Variable allocations : nat -> U.AllocationResults.

Definition ExistingPushAt position segments children before outcome :=
  exists node observation input,
    nth_error emitted position = Some node /\
    nth_error concrete position = Some observation /\
    V.AnnotationAt context labels sources roots chunks position node observation input /\
    V.push_segments input = segments /\
    P.machine_node_children node = children /\
    U.checked_push limits (allocations position) (V.push_label_length input) (V.push_template input) segments
      children (P.machine_node_canonicalize node) before = outcome.

Theorem actual_source_labels_annotate_the_specific_existing_field_role :
  forall source_index source chunk offset root position field_index local_offset node observation,
  V.SourceLabelsCover context labels ->
  nth_error sources source_index = Some source -> nth_error chunks source_index = Some chunk ->
  nth_error roots source_index = Some root ->
  position = length (A.chunk_nodes (firstn source_index chunks)) + offset ->
  nth_error (fst chunk) offset = Some node -> nth_error (snd chunk) offset = Some observation ->
  A.SelectedOutputOrigin context source (firstn source_index roots)
    (length (A.chunk_nodes (firstn source_index chunks))) offset (Some (field_index, local_offset)) node observation ->
  position <> root ->
  exists input tokens,
    V.AnnotationAt context labels sources roots chunks position node observation input /\
    V.SelectedPayloadChoice context source (Some (field_index, local_offset))
      (V.push_template input) tokens (V.push_segments input).
Proof.
  intros source_index source chunk offset root position field_index local_offset node observation
    Hlabels Hsource Hchunk Hroot Hposition Hnode Hobservation Horigin Hnotroot.
  destruct (V.an_existing_source_origin_supplies_the_same_push_inputs
    Grammar Bindings context source (firstn source_index roots) (length (A.chunk_nodes (firstn source_index chunks)))
    offset (Some (field_index, local_offset)) node observation Horigin)
    as (template & tokens & segments & Hchoice & Hmaterial).
  destruct (V.exact_source_label_coverage_supplies_the_selected_label
    Grammar Bindings context labels source (Some (field_index, local_offset)) template tokens segments Hlabels Hchoice)
    as (label & Hlabel & Hfits).
  exists (V.push_input template segments (length label)), tokens. split; [|exact Hchoice].
  exists source_index, source, chunk, offset, root, (Some (field_index, local_offset)), tokens, label.
  split; [exact Hsource|]. split; [exact Hchunk|]. split; [exact Hroot|]. split; [exact Hposition|].
  split; [exact Hnode|]. split; [exact Hobservation|]. split; [exact Horigin|]. split; [exact Hchoice|].
  split; [exact Hlabel|]. split; [exact Hmaterial|]. split; [reflexivity|]. split; [exact Hfits|].
  split; intros H; [discriminate|contradiction].
Qed.

Theorem a_selected_scope_field_uses_its_exact_arity_payload :
  forall source field_index local_offset template tokens segments domain arity body,
  V.SelectedPayloadChoice context source (Some (field_index, local_offset)) template tokens segments ->
  nth_error (C.node_fields (snd source)) field_index = Some (C.ScopeRef domain arity body) ->
  local_offset = 0 /\ tokens = [arity] /\ segments = [B.scope_bytes arity].
Proof.
  intros source field_index local_offset template tokens segments domain arity body
    (declaration & projection & Hrow & Hheader & actual & schema & observation & Hactual & Hschema & Hobservation & Horigin) Hfield.
  assert (actual = C.ScopeRef domain arity body) by congruence. subst actual.
  destruct Horigin as [Hfits [slot [Hrole Htemplate]]]. inversion Hrole; subst. auto.
Qed.

Theorem an_existing_push_uses_the_prepared_segments_and_resolved_children :
  forall position segments children before outcome,
  ExistingPushAt position segments children before outcome ->
  exists node observation input,
    nth_error emitted position = Some node /\ nth_error concrete position = Some observation /\
    V.AnnotationAt context labels sources roots chunks position node observation input /\
    V.push_segments input = segments /\ P.machine_node_children node = children.
Proof.
  intros position segments children before outcome (node & observation & input & Hnode & Hobservation & Hannotation & Hsegments & Hchildren & Hpush).
  exists node, observation, input. auto.
Qed.

Theorem successful_prepared_push_extends_the_existing_global_prefix :
  forall position segments children before index after,
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  ExistingPushAt position segments children before (U.NodePushed index after) ->
  index = position /\
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (S position) after.
Proof.
  intros position segments children before index after Hprefix
    (node & observation & input & Hnode & Hobservation & Hannotation & Hsegments & Hchildren & Hpush).
  rewrite <- Hsegments, <- Hchildren in Hpush.
  pose proof (V.successful_resource_annotations_preserve_exact_prefixes_and_counters
    _ _ _ _ _ _ _ _ _ _ _ _ _ Hprefix) as [Hbefore Hrest].
  split.
  - exact (proj1 (V.a_source_annotation_advances_the_exact_existing_output_prefix
      Grammar Bindings context labels sources roots chunks concrete position node observation input
      limits (allocations position) before index after Hannotation Hobservation Hbefore Hpush)).
  - eapply V.extend_push_prefix; eauto.
Qed.

Theorem failed_prepared_push_retains_the_exact_returned_state_and_emitted_prefix :
  forall position segments children before error after,
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  ExistingPushAt position segments children before (U.PushRefused error after) ->
  U.emitted_nodes after = firstn position concrete /\
  exit_state (FieldPushRefused error after) = after.
Proof.
  intros position segments children before error after Hprefix
    (node & observation & input & Hnode & Hobservation & Hannotation & Hsegments & Hchildren & Hpush).
  pose proof (V.successful_resource_annotations_preserve_exact_prefixes_and_counters
    _ _ _ _ _ _ _ _ _ _ _ _ _ Hprefix) as [Hbefore Hrest].
  split; [|reflexivity].
  rewrite <- Hbefore. eapply U.a_refused_push_does_not_append_its_pending_node; eauto.
Qed.

Theorem finite_bounds_and_actual_allocations_supply_the_existing_prepared_push :
  forall position node observation input before,
  nth_error emitted position = Some node -> nth_error concrete position = Some observation ->
  V.AnnotationAt context labels sources roots chunks position node observation input ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete -> V.PushAllocationsReady (allocations position) input ->
  exists after,
    ExistingPushAt position (V.push_segments input) (P.machine_node_children node) before (U.NodePushed position after).
Proof.
  intros position node observation input before Hnode Hobservation Hannotation Hprefix Hbounds Hallocate.
  pose proof (V.successful_resource_annotations_preserve_exact_prefixes_and_counters
    _ _ _ _ _ _ _ _ _ _ _ _ _ Hprefix) as [Hbefore [Hlength Hcounters]].
  destruct (V.a_bounded_source_annotation_has_a_successful_push
    Grammar Bindings context labels sources roots chunks concrete position node observation input limits (allocations position) before
    Hannotation Hobservation Hbefore Hcounters Hbounds Hallocate) as [after Hpush].
  exists after, node, observation, input.
  split; [exact Hnode|]. split; [exact Hobservation|]. split; [exact Hannotation|].
  split; [reflexivity|]. split; [reflexivity|exact Hpush].
Qed.

Inductive ContinueAfterExistingPush position segments children before
    (continuation : nat -> U.BuilderState -> list N.PreparationCall -> FieldExit -> Prop)
    : list N.PreparationCall -> FieldExit -> Prop :=
| stop_after_existing_push : forall error after,
    ExistingPushAt position segments children before (U.PushRefused error after) ->
    ContinueAfterExistingPush position segments children before continuation [] (FieldPushRefused error after)
| continue_after_existing_push : forall index after calls result,
    ExistingPushAt position segments children before (U.NodePushed index after) ->
    continuation index after calls result ->
    ContinueAfterExistingPush position segments children before continuation calls result.

Theorem a_successful_push_continuation_starts_from_the_same_existing_prefix :
  forall position segments children before continuation calls result,
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  ContinueAfterExistingPush position segments children before continuation calls result ->
  (exists error after, calls = [] /\ result = FieldPushRefused error after /\
      U.emitted_nodes after = firstn position concrete) \/
  (exists after, V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (S position) after /\
      continuation position after calls result).
Proof.
  intros position segments children before continuation calls result Hprefix Hcontinue.
  inversion Hcontinue; subst.
  - left. exists error, after. split; [reflexivity|]. split; [reflexivity|].
    eapply (proj1 (failed_prepared_push_retains_the_exact_returned_state_and_emitted_prefix _ _ _ _ _ _ Hprefix H)).
  - right. destruct (successful_prepared_push_extends_the_existing_global_prefix _ _ _ _ _ _ Hprefix H) as [Hindex Hafter].
    subst index. exists after. auto.
Qed.

Definition ScopeFieldObserved allocate source field prior_roots arity body position before added_children calls result :=
  ContinueAfterPreparation
    (N.prepare_single_segment allocate (N.DynamicSegments source (Some field))
      (N.prepare_scope_bytes allocate (N.DynamicBytes source (Some field)) arity)) before
    (fun segments => ContinueAfterExistingPush position segments [] before
      (fun index after => ContinueAfterPreparation (N.prepare_direct_reference prior_roots body) after
        (fun resolved later_calls final =>
          later_calls = [] /\ added_children = [index; resolved] /\ final = FieldCompleted after))) calls result.

Definition SourceScopeAt source_index field_index position node observation arity body :=
  exists source chunk offset root domain,
    nth_error sources source_index = Some source /\ nth_error chunks source_index = Some chunk /\
    nth_error roots source_index = Some root /\
    position = length (A.chunk_nodes (firstn source_index chunks)) + offset /\
    nth_error (fst chunk) offset = Some node /\ nth_error (snd chunk) offset = Some observation /\
    position <> root /\
    nth_error (C.node_fields (snd source)) field_index = Some (C.ScopeRef domain arity body) /\
    A.SelectedOutputOrigin context source (firstn source_index roots)
      (length (A.chunk_nodes (firstn source_index chunks))) offset (Some (field_index, 0)) node observation.

Theorem a_scope_field_succeeds_from_its_original_mapping_and_actual_allocations :
  forall allocate source field prior_roots arity body target position node observation input before,
  R.SourceRoots prior_roots body = Some target ->
  allocate (N.DynamicBytes source (Some field)) 4 = true ->
  allocate (N.DynamicSegments source (Some field)) 1 = true ->
  nth_error emitted position = Some node -> nth_error concrete position = Some observation ->
  V.AnnotationAt context labels sources roots chunks position node observation input ->
  V.push_segments input = [B.scope_bytes arity] -> P.machine_node_children node = [] ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete -> V.PushAllocationsReady (allocations position) input ->
  exists after,
    ScopeFieldObserved allocate source field prior_roots arity body position before [position; target]
      [(N.DynamicBytes source (Some field), 4); (N.DynamicSegments source (Some field), 1)] (FieldCompleted after) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (S position) after.
Proof.
  intros allocate source field prior_roots arity body target position node observation input before
    Hbody Hbytes Hsegments Hnode Hobservation Hannotation Hpayload Hchildren Hprefix Hbounds Hallocate.
  destruct (finite_bounds_and_actual_allocations_supply_the_existing_prepared_push
    position node observation input before Hnode Hobservation Hannotation Hprefix Hbounds Hallocate) as [after Hpush].
  rewrite Hpayload, Hchildren in Hpush.
  exists after. split.
  - unfold ScopeFieldObserved.
    rewrite N.scope_payload_preparation_succeeds_with_its_two_actual_allocations by assumption.
    replace [(N.DynamicBytes source (Some field), 4); (N.DynamicSegments source (Some field), 1)]
      with ([(N.DynamicBytes source (Some field), 4); (N.DynamicSegments source (Some field), 1)] ++ []) by reflexivity.
    apply continue_after_preparation with (value := [B.scope_bytes arity]); [reflexivity|].
    apply continue_after_existing_push with (index := position) (after := after); [exact Hpush|].
    rewrite (N.direct_reference_preparation_retains_the_exact_existing_mapping prior_roots body target Hbody).
    change (ContinueAfterPreparation (N.local_observation [] (N.PreparationReady target)) after
      (fun resolved later_calls final => later_calls = [] /\ [position; target] = [position; resolved] /\ final = FieldCompleted after)
      ([] ++ []) (FieldCompleted after)).
    apply continue_after_preparation with (value := target); [reflexivity|]. auto.
  - exact (proj2 (successful_prepared_push_extends_the_existing_global_prefix _ _ _ _ _ _ Hprefix Hpush)).
Qed.

Theorem a_scope_byte_failure_stops_before_its_push_and_body_lookup :
  forall allocate source field prior_roots arity body position before added_children,
  allocate (N.DynamicBytes source (Some field)) 4 = false ->
  ScopeFieldObserved allocate source field prior_roots arity body position before added_children
    [(N.DynamicBytes source (Some field), 4)]
    (FieldPreparationRefused (N.PreparationAllocationFailure (N.DynamicBytes source (Some field))) before).
Proof.
  intros. unfold ScopeFieldObserved, N.prepare_scope_bytes, N.observe_reservation.
  rewrite H. cbn [N.prepare_single_segment N.preparation_result N.attempted_calls].
  apply stop_after_preparation. reflexivity.
Qed.

Theorem a_scope_segment_failure_stops_after_its_byte_preparation :
  forall allocate source field prior_roots arity body position before added_children,
  allocate (N.DynamicBytes source (Some field)) 4 = true ->
  allocate (N.DynamicSegments source (Some field)) 1 = false ->
  ScopeFieldObserved allocate source field prior_roots arity body position before added_children
    [(N.DynamicBytes source (Some field), 4); (N.DynamicSegments source (Some field), 1)]
    (FieldPreparationRefused (N.PreparationAllocationFailure (N.DynamicSegments source (Some field))) before).
Proof.
  intros. unfold ScopeFieldObserved.
  rewrite (proj1 (N.scope_preparation_uses_the_existing_four_byte_encoding _ _ _ H)).
  rewrite N.failed_segment_storage_preserves_the_prior_call_roster with (bytes := B.scope_bytes arity)
    by (reflexivity || exact H0).
  apply stop_after_preparation. reflexivity.
Qed.

Theorem a_scope_push_failure_preserves_the_push_state_and_prevents_body_lookup :
  forall allocate source field prior_roots arity body position before error after added_children,
  allocate (N.DynamicBytes source (Some field)) 4 = true ->
  allocate (N.DynamicSegments source (Some field)) 1 = true ->
  ExistingPushAt position [B.scope_bytes arity] [] before (U.PushRefused error after) ->
  ScopeFieldObserved allocate source field prior_roots arity body position before added_children
    [(N.DynamicBytes source (Some field), 4); (N.DynamicSegments source (Some field), 1)]
    (FieldPushRefused error after).
Proof.
  intros. unfold ScopeFieldObserved.
  rewrite N.scope_payload_preparation_succeeds_with_its_two_actual_allocations by assumption.
  replace [(N.DynamicBytes source (Some field), 4); (N.DynamicSegments source (Some field), 1)]
    with ([(N.DynamicBytes source (Some field), 4); (N.DynamicSegments source (Some field), 1)] ++ []) by reflexivity.
  apply continue_after_preparation with (value := [B.scope_bytes arity]); [reflexivity|].
  apply stop_after_existing_push. assumption.
Qed.

Theorem a_scope_body_failure_preserves_its_already_pushed_arity_node :
  forall allocate source field prior_roots arity body position before index after added_children,
  allocate (N.DynamicBytes source (Some field)) 4 = true ->
  allocate (N.DynamicSegments source (Some field)) 1 = true ->
  R.SourceRoots prior_roots body = None ->
  ExistingPushAt position [B.scope_bytes arity] [] before (U.NodePushed index after) ->
  ScopeFieldObserved allocate source field prior_roots arity body position before added_children
    [(N.DynamicBytes source (Some field), 4); (N.DynamicSegments source (Some field), 1)]
    (FieldPreparationRefused (N.PreparationReferenceFailure body) after).
Proof.
  intros allocate source field prior_roots arity body position before index after added_children Hbytes Hsegments Hbody Hpush.
  unfold ScopeFieldObserved.
  rewrite N.scope_payload_preparation_succeeds_with_its_two_actual_allocations by assumption.
  replace [(N.DynamicBytes source (Some field), 4); (N.DynamicSegments source (Some field), 1)]
    with ([(N.DynamicBytes source (Some field), 4); (N.DynamicSegments source (Some field), 1)] ++ []) by reflexivity.
  apply continue_after_preparation with (value := [B.scope_bytes arity]); [reflexivity|].
  apply continue_after_existing_push with (index := index) (after := after); [exact Hpush|].
  rewrite N.direct_reference_failure_retains_the_requested_source_index by exact Hbody.
  apply stop_after_preparation. reflexivity.
Qed.

Theorem a_source_bound_scope_succeeds_with_the_existing_arity_and_body :
  forall allocate source_index field_index position node observation arity body before,
  SourceScopeAt source_index field_index position node observation arity body ->
  A.ArenaMaterialization context sources emitted roots chunks concrete -> V.SourceLabelsCover context labels ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete ->
  allocate (N.DynamicBytes source_index (Some field_index)) 4 = true ->
  allocate (N.DynamicSegments source_index (Some field_index)) 1 = true ->
  (forall input, V.AnnotationAt context labels sources roots chunks position node observation input ->
    V.PushAllocationsReady (allocations position) input) ->
  exists target after,
    R.SourceRoots (firstn source_index roots) body = Some target /\ B.U32Fits arity /\
    ScopeFieldObserved allocate source_index field_index (firstn source_index roots) arity body position before [position; target]
      [(N.DynamicBytes source_index (Some field_index), 4); (N.DynamicSegments source_index (Some field_index), 1)]
      (FieldCompleted after) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (S position) after.
Proof.
  intros allocate source_index field_index position node observation arity body before
    (source & chunk & offset & root & domain & Hsource & Hchunk & Hroot & Hposition & Hnode & Hobservation & Hnotroot & Hfield & Horigin)
    Harena Hlabels Hprefix Hbounds Hbytes Hsegments Hallocate.
  destruct (A.source_and_local_offsets_select_the_same_arena_node_and_observation
    Grammar Bindings context sources emitted roots chunks concrete source_index chunk offset node observation
    Harena Hchunk Hnode Hobservation) as [Hglobal_node Hglobal_observation].
  rewrite <- Hposition in Hglobal_node, Hglobal_observation.
  destruct (actual_source_labels_annotate_the_specific_existing_field_role
    source_index source chunk offset root position field_index 0 node observation
    Hlabels Hsource Hchunk Hroot Hposition Hnode Hobservation Horigin Hnotroot) as (input & tokens & Hannotation & Hchoice).
  pose proof (a_selected_scope_field_uses_its_exact_arity_payload
    source field_index 0 (V.push_template input) tokens (V.push_segments input) domain arity body Hchoice Hfield)
    as [_ [_ Hpayload]].
  destruct (a_scope_origin_retains_its_original_body_and_exact_arity_payload
    Grammar Bindings context source (firstn source_index roots) (length (A.chunk_nodes (firstn source_index chunks)))
    offset field_index 0 node observation domain arity body Horigin Hfield)
    as (schema & field_observation & template & target & Hbody & Hlocal & Hfits & Hfield_origin & Hmaterial & Hchildren).
  destruct (a_scope_field_succeeds_from_its_original_mapping_and_actual_allocations
    allocate source_index field_index (firstn source_index roots) arity body target position node observation input before
    Hbody Hbytes Hsegments Hglobal_node Hglobal_observation Hannotation Hpayload Hchildren Hprefix Hbounds (Hallocate input Hannotation))
    as [after [Hscope Hafter]].
  exists target, after. auto.
Qed.

End ExistingArena.

Definition example_scope_node := P.leaf (P.instantiate (Q.abstract_template Q.example_scope_template) [2]).
Definition example_scope_observation := U.push_observation Q.example_scope_template [B.scope_bytes 2] [] false.

Example the_existing_scope_example_has_its_source_bound_arity_site :
  SourceScopeAt Q.example_context [(0, R.example_variable_source); (1, R.example_scope_source)] [1;3]
    V.variable_scope_chunks 1 0 2 example_scope_node example_scope_observation 2 0.
Proof.
  destruct (A.every_selected_node_output_has_its_original_source_origin
    unit unit Q.example_context (1, R.example_scope_source) [1] 2 M.selected_scope_machine 3 V.scope_observations 0
    example_scope_node example_scope_observation V.the_existing_scope_source_has_the_explicit_observation_roster
    eq_refl eq_refl) as [role [Horigin Hmain]].
  destruct role as [[field_index local_offset]|].
  - assert (Hfield_index : field_index = 0).
    { destruct Horigin as (declaration & projection & Hrow & Hheader & field & Hrest).
      destruct Hrest as (schema & field_observation & template & tokens & segments & mapped_fields & mapped_field & before_nodes & before_children & compiled & Hfield & Hrest).
      destruct field_index as [|field_index]; [reflexivity|]. destruct field_index; discriminate. }
    subst field_index.
    destruct (a_scope_origin_retains_its_original_body_and_exact_arity_payload
      unit unit Q.example_context (1, R.example_scope_source) [1] 2 0 0 local_offset
      example_scope_node example_scope_observation 0 2 0 Horigin eq_refl)
      as (schema & field_observation & template & target & Hbody & Hlocal & Hrest).
    subst local_offset.
    exists (1, R.example_scope_source), (M.selected_scope_machine, V.scope_observations), 0, 3, 0.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [reflexivity|exact Horigin].
  - exfalso. specialize (proj1 Hmain eq_refl). lia.
Qed.

Example the_existing_scope_preparation_emits_arity_before_resolving_body_zero :
  ScopeFieldObserved Q.example_context V.variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
    V.variable_scope_observations V.variable_scope_limits V.successful_push_allocations
    (fun _ _ => true) 1 0 [1] 2 0 2 (V.variable_scope_prefix_state 2) [2;1]
    [(N.DynamicBytes 1 (Some 0), 4); (N.DynamicSegments 1 (Some 0), 1)]
    (FieldCompleted (V.variable_scope_prefix_state 3)).
Proof.
  destruct (@a_source_bound_scope_succeeds_with_the_existing_arity_and_body
    unit unit Q.example_context V.variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
    V.variable_scope_observations V.variable_scope_limits V.successful_push_allocations
    (fun _ _ => true) 1 0 2 example_scope_node example_scope_observation 2 0 (V.variable_scope_prefix_state 2)
    the_existing_scope_example_has_its_source_bound_arity_site
    V.the_existing_variable_and_scope_arena_has_the_explicit_concrete_roster
    V.the_example_labels_retain_both_main_and_auxiliary_templates
    (V.every_prefix_of_the_existing_example_has_its_exact_resource_state 2 ltac:(lia))
    V.the_combined_variable_and_scope_output_fits_its_exact_resource_limits eq_refl eq_refl
    ltac:(intros; repeat split; reflexivity))
    as (target & after & Htarget & Hfits & Hscope & Hprefix).
  change (Some 1 = Some target) in Htarget. injection Htarget as <-.
  pose proof (V.successful_resource_annotations_preserve_exact_prefixes_and_counters
    _ _ _ _ _ _ _ _ _ _ _ _ _ Hprefix) as [Hnodes [_ [Hchildren Hpayload]]].
  rewrite Hnodes in Hchildren, Hpayload. destruct after as [nodes children payload].
  cbn [U.emitted_nodes U.used_children U.used_payload_bytes] in Hnodes, Hchildren, Hpayload.
  subst nodes children payload. exact Hscope.
Qed.

Example original_scope_body_zero_resolves_to_machine_one_once :
  R.FieldReferencesMapped (R.SourceRoots [1]) (C.ScopeRef 0 2 0) (C.ScopeRef 0 2 1) /\
  N.prepare_direct_reference [1] 0 = N.local_observation [] (N.PreparationReady 1) /\
  N.prepare_direct_reference [1] 1 = N.local_observation [] (N.PreparationRefused (N.PreparationReferenceFailure 1)).
Proof. split; [constructor; reflexivity|]. split; reflexivity. Qed.

End RewriteProjectionFieldPreparation.
