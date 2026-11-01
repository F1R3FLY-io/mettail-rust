From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionSourceCaller.
Import ListNotations.
Module S := RewriteProjectionSourceCaller.RewriteProjectionSourceCaller.
Module W := RewriteProjectionSourceCaller.W.
Module I := RewriteProjectionSourceCaller.I.
Module D := RewriteProjectionSourceCaller.D.
Module F := RewriteProjectionSourceCaller.F.
Module N := RewriteProjectionSourceCaller.N.
Module V := RewriteProjectionSourceCaller.V.
Module U := RewriteProjectionSourceCaller.U.
Module C := RewriteProjectionSourceCaller.C.
Module M := RewriteProjectionSourceCaller.M.
Module P := RewriteProjectionSourceCaller.P.
Module R := RewriteProjectionSourceCaller.R.
Module A := RewriteProjectionSourceCaller.A.
Module E := RewriteProjectionSourceCaller.E.
Module Q := RewriteProjectionSourceCaller.Q.
Module L := RewriteProjectionFieldCases.RewriteProjectionFieldCases.

Module RewriteProjectionSourceTraversal.

Definition forest_observation (finalization : option V.PublicationResult) :=
  match finalization with Some result => V.published_forest result | None => None end.

Inductive FinalizationAfterTraversal requested allocate_final
    : option (list nat) -> F.FieldExit -> option V.PublicationResult -> Prop :=
| no_finalization_after_source_refusal : forall output result,
    (forall state, result <> F.FieldCompleted state) ->
    FinalizationAfterTraversal requested allocate_final output result None
| finalize_completed_sources : forall actual_roots state result,
    V.FinalizationObserved actual_roots requested state allocate_final result ->
    FinalizationAfterTraversal requested allocate_final (Some actual_roots) (F.FieldCompleted state) (Some result).

Theorem traversal_refusal_preserves_its_error_and_prevents_finalization :
  forall requested allocate_final output result finalization,
  FinalizationAfterTraversal requested allocate_final output result finalization ->
  (forall state, result <> F.FieldCompleted state) ->
  finalization = None /\ forest_observation finalization = None.
Proof.
  intros requested allocate_final output result finalization Hfinal Hrefused.
  inversion Hfinal; subst; [split; reflexivity|exfalso; eapply Hrefused; reflexivity].
Qed.

Theorem completed_traversal_finalizes_the_actual_returned_roots :
  forall requested allocate_final actual_roots state finalization,
  FinalizationAfterTraversal requested allocate_final (Some actual_roots) (F.FieldCompleted state) finalization ->
  exists result, finalization = Some result /\ V.FinalizationObserved actual_roots requested state allocate_final result.
Proof.
  intros requested allocate_final actual_roots state finalization Hfinal.
  inversion Hfinal; subst; [exfalso; eapply H; reflexivity|eauto].
Qed.

Theorem final_root_allocation_refusal_exposes_no_completed_forest :
  forall requested allocate_final actual_roots state finalization,
  allocate_final (length requested) = false ->
  FinalizationAfterTraversal requested allocate_final (Some actual_roots) (F.FieldCompleted state) finalization ->
  finalization = Some (V.ForestRefused V.FinalRootAllocationFailure state) /\ forest_observation finalization = None.
Proof.
  intros requested allocate_final actual_roots state finalization Hallocate Hfinal.
  destruct (completed_traversal_finalizes_the_actual_returned_roots _ _ _ _ _ Hfinal) as [result [-> Hresult]].
  pose proof (V.failed_final_allocation_precedes_all_root_lookups _ _ _ _ _ Hallocate Hresult) as ->.
  split; reflexivity.
Qed.

Section ExistingArena.
Context {Grammar Bindings : Type} (context : Q.ProjectionContext Grammar Bindings).
Variables labels : list V.BorrowedRowLabels.
Variables sources : list Q.SourceNode.
Variables emitted : list P.MachineNode.
Variables roots : list nat.
Variables chunks : list A.SourceChunk.
Variables concrete : list E.NodeObservation.
Variable limits : U.ProjectionLimits.
Variable allocations : nat -> U.AllocationResults.

Definition SourceAtObserved allocate index before prior_roots output calls result :=
  prior_roots = firstn index roots /\
  exists source declaration projection mapped_fields nodes children blocks,
    nth_error sources index = Some source /\
    Q.SelectedProjectionRow context (fst source) declaration projection /\
    Forall2 (R.FieldReferencesMapped (R.SourceRoots (firstn index roots)))
      (C.node_fields (snd source)) mapped_fields /\
    M.FieldsMaterialization 0 (length (Q.signature_fields declaration))
      (length (A.chunk_nodes (firstn index chunks)))
      (Q.signature_fields declaration) (Q.machine_fields projection) mapped_fields nodes children blocks /\
    S.SourceObserved context labels sources emitted roots chunks concrete limits allocations
      allocate index source (Q.machine_fields projection) blocks
      (length (A.chunk_nodes (firstn index chunks)))
      (length (A.chunk_nodes (firstn index chunks)) + length nodes) before output calls result.

Inductive SourcesObserved allocate : nat -> U.BuilderState -> list nat -> option (list nat) ->
    list N.PreparationCall -> F.FieldExit -> Prop :=
| sources_finished : forall before prior_roots,
    SourcesObserved allocate (length sources) before prior_roots (Some prior_roots) [] (F.FieldCompleted before)
| sources_next : forall index before prior_roots source_calls after next_roots output later_calls result,
    SourceAtObserved allocate index before prior_roots (Some next_roots) source_calls (F.FieldCompleted after) ->
    SourcesObserved allocate (S index) after next_roots output later_calls result ->
    SourcesObserved allocate index before prior_roots output (source_calls ++ later_calls) result
| sources_refused : forall index before prior_roots calls result,
    SourceAtObserved allocate index before prior_roots None calls result ->
    (forall state, result <> F.FieldCompleted state) ->
    SourcesObserved allocate index before prior_roots None calls result.

Theorem every_source_step_uses_the_existing_source_position_and_root_prefix :
  forall allocate index before prior_roots output calls result,
  SourceAtObserved allocate index before prior_roots output calls result ->
  index < length sources /\ prior_roots = firstn index roots.
Proof.
  intros allocate index before prior_roots output calls result [Hprior [source [declaration [projection [mapped [nodes [children [blocks [Hsource Hrest]]]]]]]]].
  split; [apply nth_error_Some; rewrite Hsource; discriminate|exact Hprior].
Qed.

Theorem a_refused_source_loop_exposes_no_completed_root_roster :
  forall allocate index before prior_roots output calls result,
  SourcesObserved allocate index before prior_roots output calls result ->
  (forall state, result <> F.FieldCompleted state) -> output = None.
Proof.
  intros allocate index before prior_roots output calls result Hloop.
  induction Hloop; intros Hrefused; [exfalso; eapply Hrefused; reflexivity|eauto|reflexivity].
Qed.

Theorem completed_source_steps_compose_the_existing_source_roster :
  forall allocate,
  length roots = length sources ->
  (forall index source before,
    nth_error sources index = Some source ->
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
      (length (A.chunk_nodes (firstn index chunks))) before ->
    exists calls after,
      SourceAtObserved allocate index before (firstn index roots) (Some (firstn (S index) roots)) calls (F.FieldCompleted after) /\
      V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
        (length (A.chunk_nodes (firstn (S index) chunks))) after) ->
  forall remaining index before, length sources = index + remaining ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
    (length (A.chunk_nodes (firstn index chunks))) before ->
  exists calls after,
    SourcesObserved allocate index before (firstn index roots) (Some roots) calls (F.FieldCompleted after) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
      (length (A.chunk_nodes (firstn (length sources) chunks))) after.
Proof.
  intros allocate Hlength Hstep remaining.
  induction remaining as [|remaining IH]; intros index before Hremaining Hprefix.
  - assert (index = length sources) by lia. subst index.
    exists [], before. split; [|exact Hprefix].
    assert (Hroots : firstn (length sources) roots = roots) by now rewrite <- Hlength, firstn_all.
    rewrite Hroots. apply sources_finished.
  - assert (Hinside : index < length sources) by lia.
    destruct (E.bounded_positions_select_existing_nodes _ _ _ Hinside) as [source Hsource].
    destruct (Hstep index source before Hsource Hprefix) as (source_calls & after_source & Hsource_step & Hsource_after).
    destruct (IH (S index) after_source ltac:(lia) Hsource_after) as (later_calls & after & Hlater & Hafter).
    exists (source_calls ++ later_calls), after. split; [eapply sources_next; eassumption|exact Hafter].
Qed.

Definition SourceReadiness allocate :=
  forall index source declaration projection mapped_fields nodes children blocks,
    nth_error sources index = Some source ->
    Q.SelectedProjectionRow context (fst source) declaration projection ->
    Forall2 (R.FieldReferencesMapped (R.SourceRoots (firstn index roots)))
      (C.node_fields (snd source)) mapped_fields ->
    M.FieldsMaterialization 0 (length (Q.signature_fields declaration))
      (length (A.chunk_nodes (firstn index chunks)))
      (Q.signature_fields declaration) (Q.machine_fields projection) mapped_fields nodes children blocks ->
    length (C.node_fields (snd source)) * 2 <= U.word_ceiling limits /\
    allocate (N.InitialParent index) (length (C.node_fields (snd source)) * 2) = true /\
    (forall field_index original observation block,
      nth_error (C.node_fields (snd source)) field_index = Some original ->
      nth_error (Q.machine_fields projection) field_index = Some observation -> nth_error blocks field_index = Some block ->
      field_index <= U.index_ceiling limits /\
      I.FieldHelpersReady allocate index field_index original (Q.observed_projection observation) /\
      I.FieldPushesReady context labels sources roots chunks allocations
        (length (A.chunk_nodes (firstn index chunks)) + length (M.block_nodes (firstn field_index blocks))) (fst block)) /\
    S.MainPayloadReady allocate index (C.core_payload (C.node_op (snd source))) /\
    (forall main observation input,
      nth_error emitted (length (A.chunk_nodes (firstn index chunks)) + length nodes) = Some main ->
      nth_error concrete (length (A.chunk_nodes (firstn index chunks)) + length nodes) = Some observation ->
      V.AnnotationAt context labels sources roots chunks
        (length (A.chunk_nodes (firstn index chunks)) + length nodes) main observation input ->
      V.PushAllocationsReady (allocations (length (A.chunk_nodes (firstn index chunks)) + length nodes)) input).

Theorem actual_source_readiness_completes_the_whole_existing_roster :
  forall allocate,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  V.SourceLabelsCover context labels -> V.ArenaBounds limits concrete ->
  N.preparation_result (N.prepare_source_roots allocate (length sources)) = N.PreparationReady tt ->
  SourceReadiness allocate ->
  exists calls after,
    SourcesObserved allocate 0 U.empty_builder [] (Some roots) calls (F.FieldCompleted after) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (length concrete) after /\
    U.emitted_nodes after = concrete /\ U.used_children after = U.arena_child_count concrete /\
    U.used_payload_bytes after = U.arena_payload_bytes concrete.
Proof.
  intros allocate Harena Hlabels Hbounds Hstorage Hready.
  pose proof (Q.selected_prefix_retains_one_root_per_actual_source_node _ _ _ _ _ _ (proj1 Harena)) as Hroot_count.
  assert (Hsteps : forall index source before,
    nth_error sources index = Some source ->
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
      (length (A.chunk_nodes (firstn index chunks))) before ->
    exists calls after,
      SourceAtObserved allocate index before (firstn index roots) (Some (firstn (S index) roots)) calls (F.FieldCompleted after) /\
      V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
        (length (A.chunk_nodes (firstn (S index) chunks))) after).
  { intros index source before Hsource Hprefix.
    destruct (S.actual_source_callers_complete_fields_payload_main_and_root_append
      context labels sources emitted roots chunks concrete limits allocations index source Harena Hlabels Hsource)
      as (declaration & projection & mapped_fields & nodes & children & blocks & Hrow & Hmapping & Hfields & Hcomplete).
    destruct (Hready index source declaration projection mapped_fields nodes children blocks Hsource Hrow Hmapping Hfields)
      as [Hinitial_bound [Hinitial_allocate [Hfields_ready [Hpayload_ready Hmain_ready]]]].
    destruct (Hcomplete allocate before Hprefix Hbounds Hinitial_bound Hinitial_allocate Hstorage Hfields_ready Hpayload_ready Hmain_ready)
      as (calls & after & Hsource_observed & Hafter & Hroot_bound & Happend_storage).
    exists calls, after. split; [|exact Hafter]. split; [reflexivity|].
    exists source, declaration, projection, mapped_fields, nodes, children, blocks.
    split; [exact Hsource|]. split; [exact Hrow|]. split; [exact Hmapping|]. split; assumption. }
  destruct (completed_source_steps_compose_the_existing_source_roster allocate Hroot_count Hsteps
    (length sources) 0 U.empty_builder eq_refl ltac:(constructor))
    as (calls & after & Hloop & Hafter).
  pose proof Harena as [_ [Hchunk_count [Hemitted _]]].
  rewrite <- Hchunk_count, firstn_all, <- Hemitted in Hafter.
  rewrite <- (A.the_concrete_arena_has_exactly_one_observation_per_emitted_node _ _ _ _ _ _ _ _ Harena) in Hafter.
  exists calls, after. split; [exact Hloop|]. split; [exact Hafter|].
  exact (V.complete_resource_annotations_retain_the_same_whole_output _ _ _ _ _ _ _ _ _ _ _ _ Hafter).
Qed.

Definition TraversalObserved allocate output calls result :=
  exists loop_output,
    F.ContinueAfterPreparation (N.prepare_source_roots allocate (length sources)) U.empty_builder
      (fun _ => SourcesObserved allocate 0 U.empty_builder [] loop_output) calls result /\
    output = match result with F.FieldCompleted _ => loop_output | _ => None end.

Theorem source_root_storage_refusal_prevents_every_source_call :
  forall allocate error,
  N.preparation_result (N.prepare_source_roots allocate (length sources)) = N.PreparationRefused error ->
  TraversalObserved allocate None (N.attempted_calls (N.prepare_source_roots allocate (length sources)))
    (F.FieldPreparationRefused error U.empty_builder).
Proof.
  intros. exists None. split; [apply F.preparation_failure_needs_no_later_success_hypothesis; assumption|reflexivity].
Qed.

Theorem successful_source_root_storage_precedes_the_source_loop :
  forall allocate output calls result,
  allocate N.SourceRoots (length sources) = true -> TraversalObserved allocate output calls result ->
  exists loop_output later_calls,
    calls = [(N.SourceRoots, length sources)] ++ later_calls /\
    SourcesObserved allocate 0 U.empty_builder [] loop_output later_calls result /\
    output = match result with F.FieldCompleted _ => loop_output | _ => None end.
Proof.
  intros allocate output calls result Hallocate [loop_output [Htraversal Houtput]].
  pose proof (N.source_root_storage_uses_the_actual_source_count _ _ Hallocate) as Hready.
  rewrite Hready in Htraversal.
  destruct (F.ready_preparation_passes_its_exact_value_and_preserves_call_order unit
    (N.local_observation [(N.SourceRoots, length sources)] (N.PreparationReady tt))
    U.empty_builder _ calls result tt eq_refl Htraversal)
    as (later_calls & Hcalls & Hloop).
  exists loop_output, later_calls. split; [exact Hcalls|]. split; assumption.
Qed.

Theorem traversal_refusal_exposes_no_completed_source_roots :
  forall allocate output calls result,
  TraversalObserved allocate output calls result ->
  (forall state, result <> F.FieldCompleted state) -> output = None.
Proof.
  intros allocate output calls result [loop_output [Htraversal Houtput]] Hrefused.
  destruct result; [exfalso; eapply Hrefused; reflexivity|exact Houtput|exact Houtput].
Qed.

Definition ProjectionObserved allocate requested allocate_final output calls result finalization :=
  TraversalObserved allocate output calls result /\
  FinalizationAfterTraversal requested allocate_final output result finalization.

Theorem every_observed_projection_failure_exposes_no_completed_forest :
  forall allocate requested allocate_final output calls result finalization,
  ProjectionObserved allocate requested allocate_final output calls result finalization ->
  ((forall state, result <> F.FieldCompleted state) \/
    exists error state, finalization = Some (V.ForestRefused error state)) ->
  forest_observation finalization = None.
Proof.
  intros allocate requested allocate_final output calls result finalization [Htraversal Hfinal] [Hrefused|[error [state Hrefused]]].
  - exact (proj2 (traversal_refusal_preserves_its_error_and_prevents_finalization _ _ _ _ _ Hfinal Hrefused)).
  - rewrite Hrefused. reflexivity.
Qed.

Definition AllSourceAppendStorage allocate :=
  forall index source declaration projection mapped_fields nodes children blocks,
    nth_error sources index = Some source ->
    Q.SelectedProjectionRow context (fst source) declaration projection ->
    Forall2 (R.FieldReferencesMapped (R.SourceRoots (firstn index roots)))
      (C.node_fields (snd source)) mapped_fields ->
    M.FieldsMaterialization 0 (length (Q.signature_fields declaration))
      (length (A.chunk_nodes (firstn index chunks)))
      (Q.signature_fields declaration) (Q.machine_fields projection) mapped_fields nodes children blocks ->
    S.SourceAppendStorage context labels sources emitted roots chunks concrete limits allocations
      allocate index source (Q.machine_fields projection) blocks
      (length (A.chunk_nodes (firstn index chunks))) (length (C.node_fields (snd source)) * 2).

Theorem actual_source_readiness_retains_every_source_append_bound :
  forall allocate, SourceReadiness allocate -> AllSourceAppendStorage allocate.
Proof.
  intros allocate Hready index source declaration projection mapped_fields nodes children blocks Hsource Hrow Hmapping Hfields.
  destruct (Hready index source declaration projection mapped_fields nodes children blocks Hsource Hrow Hmapping Hfields)
    as [Hbound [Hallocate Hrest]].
  eapply S.actual_source_fields_retain_their_existing_append_storage; [exact Hmapping|exact Hfields|].
  rewrite N.initial_parent_storage_uses_the_existing_checked_double_capacity by assumption. reflexivity.
Qed.

Theorem source_root_refusal_prevents_finalization_without_later_readiness :
  forall allocate requested allocate_final error,
  N.preparation_result (N.prepare_source_roots allocate (length sources)) = N.PreparationRefused error ->
  ProjectionObserved allocate requested allocate_final None
    (N.attempted_calls (N.prepare_source_roots allocate (length sources)))
    (F.FieldPreparationRefused error U.empty_builder) None.
Proof.
  intros. split; [apply source_root_storage_refusal_prevents_every_source_call; assumption|].
  constructor. intros. discriminate.
Qed.

Theorem source_loop_refusal_prevents_finalization_without_later_readiness :
  forall allocate requested allocate_final calls result,
  allocate N.SourceRoots (length sources) = true ->
  SourcesObserved allocate 0 U.empty_builder [] None calls result ->
  (forall state, result <> F.FieldCompleted state) ->
  ProjectionObserved allocate requested allocate_final None ([(N.SourceRoots, length sources)] ++ calls) result None.
Proof.
  intros allocate requested allocate_final calls result Hallocate Hloop Hrefused. split.
  - exists None. split.
    + assert (Hcalls : [(N.SourceRoots, length sources)] = N.attempted_calls (N.prepare_source_roots allocate (length sources))).
      { rewrite N.source_root_storage_uses_the_actual_source_count by assumption. reflexivity. }
      rewrite Hcalls.
      eapply F.continue_after_preparation; [rewrite N.source_root_storage_uses_the_actual_source_count by assumption; reflexivity|exact Hloop].
    + destruct result; reflexivity.
  - constructor. exact Hrefused.
Qed.

Theorem actual_source_readiness_publishes_the_complete_existing_forest :
  forall allocate requested allocate_final,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  V.SourceLabelsCover context labels -> V.ArenaBounds limits concrete ->
  SourceReadiness allocate -> allocate N.SourceRoots (length sources) = true ->
  Forall (fun source => source < length sources) requested -> allocate_final (length requested) = true ->
  exists calls after resolved,
    ProjectionObserved allocate requested allocate_final (Some roots) calls (F.FieldCompleted after)
      (Some (V.ForestPublished concrete resolved)) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (length concrete) after /\
    U.emitted_nodes after = concrete /\ U.used_children after = U.arena_child_count concrete /\
    U.used_payload_bytes after = U.arena_payload_bytes concrete /\
    RewriteProjectionRoots.K.ChildrenRemapped (R.SourceRoots roots) requested resolved /\
    length requested = length resolved /\ AllSourceAppendStorage allocate.
Proof.
  intros allocate requested allocate_final Harena Hlabels Hbounds Hready Hsource_storage Hrequested Hfinal_allocate.
  pose proof (N.source_root_storage_uses_the_actual_source_count _ _ Hsource_storage) as Hstorage.
  assert (Hstorage_ready : N.preparation_result (N.prepare_source_roots allocate (length sources)) = N.PreparationReady tt).
  { rewrite Hstorage. reflexivity. }
  destruct (actual_source_readiness_completes_the_whole_existing_roster
    allocate Harena Hlabels Hbounds Hstorage_ready Hready) as (source_calls & after & Hloop & Hafter & Hnodes & Hchildren & Hpayload).
  destruct (V.admitted_final_roots_have_an_existing_ordered_resolution _ _ _ _ _ _ _ _ _ Harena Hrequested)
    as [resolved [Hresolved Hlength]].
  exists (N.attempted_calls (N.prepare_source_roots allocate (length sources)) ++ source_calls), after, resolved.
  split.
  - split.
    + exists (Some roots). split; [|reflexivity].
      eapply F.continue_after_preparation; [exact Hstorage_ready|exact Hloop].
    + apply finalize_completed_sources. rewrite <- Hnodes. apply V.complete_forest_published; assumption.
  - split; [exact Hafter|]. split; [exact Hnodes|]. split; [exact Hchildren|]. split; [exact Hpayload|].
    split; [exact Hresolved|]. split; [exact Hlength|].
    apply actual_source_readiness_retains_every_source_append_bound. exact Hready.
Qed.

Theorem published_roots_retain_each_requested_occurrence_in_order :
  forall allocate requested allocate_final actual_roots calls state nodes resolved,
  ProjectionObserved allocate requested allocate_final (Some actual_roots) calls (F.FieldCompleted state)
    (Some (V.ForestPublished nodes resolved)) ->
  nodes = U.emitted_nodes state /\ length requested = length resolved /\
  forall position source, nth_error requested position = Some source ->
    exists target, nth_error resolved position = Some target /\ R.SourceRoots actual_roots source = Some target.
Proof.
  intros allocate requested allocate_final actual_roots calls state nodes resolved [Htraversal Hfinal].
  destruct (completed_traversal_finalizes_the_actual_returned_roots _ _ _ _ _ Hfinal) as [result [Hresult Hobserved]].
  injection Hresult as <-. eapply V.successful_finalization_preserves_the_whole_arena_and_each_requested_root. exact Hobserved.
Qed.

End ExistingArena.

Lemma successful_observation_oracles_supply_each_existing_field_helper :
  forall source_index field_index original projection,
  I.FieldHelpersReady (fun _ _ => true) source_index field_index original projection.
Proof.
  intros source_index field_index original projection. split.
  - intros Hleaf slot tokens segments Hrole. inversion Hrole; subst; cbn [L.PayloadAllocationsReady]; auto.
  - split; [intros; reflexivity|].
    destruct projection; destruct original; cbn; auto.
Qed.

Example the_existing_variable_scope_sources_have_actual_success_readiness :
  SourceReadiness Q.example_context V.variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
    V.variable_scope_observations V.variable_scope_limits V.successful_push_allocations (fun _ _ => true).
Proof.
  intros index source declaration projection mapped_fields nodes children blocks Hsource Hrow Hmapping Hfields.
  assert (Hshape : length (C.node_fields (snd source)) = 1 /\ C.core_payload (C.node_op (snd source)) = None).
  { destruct index as [|[|index]]; cbn in Hsource; try (destruct index; discriminate);
      injection Hsource as <-; split; reflexivity. }
  destruct Hshape as [Hcount Hpayload]. split; [rewrite Hcount; cbn; lia|]. split; [reflexivity|]. split.
  - intros field_index original observation block Horiginal Hobservation Hblock.
    assert (Hindex : field_index = 0).
    { assert (field_index < length (C.node_fields (snd source))) by (apply nth_error_Some; rewrite Horiginal; discriminate). lia. }
    subst field_index. split; [cbn; lia|]. split.
    + apply successful_observation_oracles_supply_each_existing_field_helper.
    + intros. repeat split; reflexivity.
  - split; [rewrite Hpayload; exact I|]. intros. repeat split; reflexivity.
Qed.

Example the_existing_two_source_traversal_publishes_duplicate_requested_roots :
  exists calls,
    ProjectionObserved Q.example_context V.variable_scope_labels
      [(0, R.example_variable_source); (1, R.example_scope_source)]
      (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
      V.variable_scope_observations V.variable_scope_limits V.successful_push_allocations
      (fun _ _ => true) [1;1] (fun _ => true) (Some [1;3]) calls
      (F.FieldCompleted (V.variable_scope_prefix_state 4))
      (Some (V.ForestPublished V.variable_scope_observations [3;3])).
Proof.
  destruct (actual_source_readiness_publishes_the_complete_existing_forest
    Q.example_context V.variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
    V.variable_scope_observations V.variable_scope_limits V.successful_push_allocations
    (fun _ _ => true) [1;1] (fun _ => true)
    V.the_existing_variable_and_scope_arena_has_the_explicit_concrete_roster
    V.the_example_labels_retain_both_main_and_auxiliary_templates
    V.the_combined_variable_and_scope_output_fits_its_exact_resource_limits
    the_existing_variable_scope_sources_have_actual_success_readiness eq_refl
    ltac:(repeat constructor; cbn; lia) eq_refl)
    as (calls & after & resolved & Hobserved & Hprefix & Hnodes & Hchildren & Hpayload & Hresolved & Hlength & Hstorage).
  assert (Hexpected : RewriteProjectionRoots.K.ChildrenRemapped (R.SourceRoots [1;3]) [1;1] [3;3]) by repeat constructor.
  assert (resolved = [3;3]) by (eapply R.remapped_children_are_determined; eauto). subst resolved.
  destruct after as [nodes children payload]. cbn [U.emitted_nodes U.used_children U.used_payload_bytes] in Hnodes, Hchildren, Hpayload.
  subst nodes children payload. exists calls. exact Hobserved.
Qed.

Example the_first_existing_source_completes_before_the_later_label_refusal :
  exists calls,
    SourceAtObserved Q.example_context V.variable_scope_labels
      [(0, R.example_variable_source); (1, R.example_scope_source)]
      (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
      V.variable_scope_observations V.variable_scope_limits V.fail_last_label
      (fun _ _ => true) 0 U.empty_builder [] (Some [1]) calls (F.FieldCompleted (V.variable_scope_prefix_state 2)).
Proof.
  destruct (S.actual_source_callers_complete_fields_payload_main_and_root_append
    Q.example_context V.variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
    V.variable_scope_observations V.variable_scope_limits V.fail_last_label 0 (0, R.example_variable_source)
    V.the_existing_variable_and_scope_arena_has_the_explicit_concrete_roster
    V.the_example_labels_retain_both_main_and_auxiliary_templates eq_refl)
    as (declaration & projection & mapped_fields & nodes & children & blocks & Hrow & Hmapping & Hfields & Hcomplete).
  pose proof (proj1 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection)) as Hselected.
  destruct (Q.selected_rows_are_determined_by_their_context_and_index _ _ _ _ _ _ _ _ Hrow Hselected) as [Hd Hp].
  subst declaration projection.
  assert (Hmapped : mapped_fields = [C.VariableField (C.BoundVariable 0 1)]).
  { eapply R.ordered_relation_is_functional; [|exact Hmapping|].
    - intros. eapply R.field_reference_transport_is_determined; eauto.
    - constructor; constructor. }
  subst mapped_fields.
  pose proof Hfields as [_ [_ [Hcompile [Hblock_count [Hblock_nodes Hrest]]]]].
  cbn in Hcompile. injection Hcompile as <- <-.
  destruct blocks as [|block rest]; [discriminate|].
  assert (rest = []) by (destruct rest; cbn in Hblock_count; [reflexivity|discriminate]). subst rest.
  assert (Hblock_size : length (P.compiled_field_nodes (fst block)) = 1).
  { cbn [M.block_nodes map concat] in Hblock_nodes. rewrite app_nil_r in Hblock_nodes.
    rewrite <- Hblock_nodes. reflexivity. }
  destruct (Hcomplete (fun _ _ => true) U.empty_builder) as (calls & after & Hsource & Hafter & Hroot_bound & Hstorage).
  - constructor.
  - exact V.the_combined_variable_and_scope_output_fits_its_exact_resource_limits.
  - cbn. lia.
  - reflexivity.
  - reflexivity.
  - intros index original observation selected Horiginal Hobservation Hblock.
    assert (index = 0).
    { destruct index as [|index]; [reflexivity|]. destruct index; discriminate. }
    subst index. cbn in Hblock. injection Hblock as <-.
    split; [cbn; lia|]. split; [apply successful_observation_oracles_supply_each_existing_field_helper|].
    intros offset node observed input Hoffset Hannotation.
    rewrite Hblock_size in Hoffset. assert (offset = 0) by lia. subst offset. repeat split; reflexivity.
  - exact I.
  - intros. repeat split; reflexivity.
  - assert (after = V.variable_scope_prefix_state 2) as Hstate.
    { pose proof (V.successful_resource_annotations_preserve_exact_prefixes_and_counters
        _ _ _ _ _ _ _ _ _ _ _ _ _ Hafter) as [Hnodes [_ [Hchildren Hpayload]]].
      rewrite Hnodes in Hchildren, Hpayload. destruct after as [nodes children payload].
      cbn [U.emitted_nodes U.used_children U.used_payload_bytes] in Hnodes, Hchildren, Hpayload.
      subst nodes children payload. reflexivity. }
    subst after. exists calls. split; [reflexivity|].
    exists (0, R.example_variable_source), Q.example_variable_declaration, Q.example_variable_projection,
      [C.VariableField (C.BoundVariable 0 1)],
      [P.leaf (P.instantiate (Q.abstract_template Q.example_variable_template) (P.encode_variable (C.BoundVariable 0 1)))],
      [0], [block].
    split; [reflexivity|]. split; [exact Hrow|]. split; [exact Hmapping|]. split; assumption.
Qed.

Example a_completed_first_source_cannot_finalize_after_the_second_source_refuses :
  exists calls,
    ProjectionObserved Q.example_context V.variable_scope_labels
      [(0, R.example_variable_source); (1, R.example_scope_source)]
      (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
      V.variable_scope_observations V.variable_scope_limits V.fail_last_label
      (fun _ _ => true) [1;1] (fun _ => true) None calls
      (F.FieldPushRefused (U.AllocationFailure U.LabelBytes) V.last_label_failure_state) None.
Proof.
  destruct the_first_existing_source_completes_before_the_later_label_refusal as [first_calls Hfirst].
  pose proof (proj2 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection)) as Hrow.
  pose proof Hrow as (_ & _ & _ & _ & _ & _ & _ & _ & Hchecked).
  assert (Hfits : E.FieldPayloadFits (Q.SchemaScope (RewriteProjectionRows.O.scope_schema 0 0 0 None)) (C.ScopeRef 0 2 1)).
  { unfold E.FieldPayloadFits, RewriteProjectionSourceCaller.B.U32Fits, RewriteProjectionSourceCaller.B.WordFits.
    vm_compute. reflexivity. }
  assert (Hfields : M.FieldsMaterialization 0 1 2
    (Q.signature_fields Q.example_scope_declaration) [S.scope_field_observation] [C.ScopeRef 0 2 1]
    [F.example_scope_node] [2;1] S.scope_field_blocks).
  { apply V.one_checked_field_retains_its_explicit_materialization_block with
      (compiled := P.compiled_field [F.example_scope_node] [2;1]); try exact Hchecked; try exact Hfits; try reflexivity.
    constructor; [|constructor]. exists Q.example_scope_template, [2], [RewriteProjectionSourceCaller.B.scope_bytes 2].
    split.
    - split; [exact Hfits|]. exists 0. split; [constructor|reflexivity].
    - split; reflexivity. }
  assert (Hsecond : SourceAtObserved Q.example_context V.variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
    V.variable_scope_observations V.variable_scope_limits V.fail_last_label
    (fun _ _ => true) 1 (V.variable_scope_prefix_state 2) [1] None
    [(N.InitialParent 1, 2); (N.DynamicBytes 1 (Some 0), 4); (N.DynamicSegments 1 (Some 0), 1)]
    (F.FieldPushRefused (U.AllocationFailure U.LabelBytes) V.last_label_failure_state)).
  { split; [reflexivity|]. exists (1, R.example_scope_source), Q.example_scope_declaration, Q.example_scope_projection,
      [C.ScopeRef 0 2 1], [F.example_scope_node], [2;1], S.scope_field_blocks.
    split; [reflexivity|]. split; [exact Hrow|]. split; [constructor; [constructor; reflexivity|constructor]|].
    split; [exact Hfields|exact S.the_existing_scope_field_completes_before_its_main_label_refusal]. }
  exists ([(N.SourceRoots, 2)] ++ (first_calls ++
    [(N.InitialParent 1, 2); (N.DynamicBytes 1 (Some 0), 4); (N.DynamicSegments 1 (Some 0), 1)])).
  apply source_loop_refusal_prevents_finalization_without_later_readiness; [reflexivity| |intros; discriminate].
  eapply sources_next; [exact Hfirst|]. eapply sources_refused; [exact Hsecond|intros; discriminate].
Qed.

Example the_empty_source_and_root_rosters_succeed_with_zero_reservations :
  ProjectionObserved Q.example_context V.variable_scope_labels [] [] [] [] []
    V.variable_scope_limits V.successful_push_allocations (fun _ _ => true) [] (fun _ => true)
    (Some []) [(N.SourceRoots, 0)] (F.FieldCompleted U.empty_builder) (Some (V.ForestPublished [] [])).
Proof.
  split.
  - exists (Some []). split; [|reflexivity].
    change (F.ContinueAfterPreparation (N.prepare_source_roots (fun _ _ => true) 0) U.empty_builder
      (fun _ => SourcesObserved Q.example_context V.variable_scope_labels [] [] [] [] []
        V.variable_scope_limits V.successful_push_allocations (fun _ _ => true) 0 U.empty_builder [] (Some []))
      (N.attempted_calls (N.prepare_source_roots (fun _ _ => true) 0) ++ []) (F.FieldCompleted U.empty_builder)).
    eapply F.continue_after_preparation; [reflexivity|apply sources_finished].
  - apply finalize_completed_sources. apply V.complete_forest_published; [reflexivity|constructor].
Qed.

End RewriteProjectionSourceTraversal.
