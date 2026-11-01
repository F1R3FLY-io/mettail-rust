From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionFieldLoop.
Import ListNotations.
Module W := RewriteProjectionFieldLoop.RewriteProjectionFieldLoop.
Module I := RewriteProjectionFieldLoop.I.
Module D := RewriteProjectionFieldLoop.D.
Module T := RewriteProjectionFieldLoop.T.
Module F := RewriteProjectionFieldLoop.F.
Module N := RewriteProjectionFieldLoop.N.
Module V := RewriteProjectionFieldLoop.V.
Module U := RewriteProjectionFieldLoop.U.
Module C := RewriteProjectionFieldLoop.C.
Module M := RewriteProjectionFieldLoop.M.
Module P := RewriteProjectionFieldLoop.P.
Module R := RewriteProjectionFieldLoop.R.
Module A := RewriteProjectionFieldLoop.A.
Module E := RewriteProjectionFieldLoop.E.
Module Q := RewriteProjectionFieldLoop.Q.
Module B := RewriteProjectionFieldCases.B.

Module RewriteProjectionSourceCaller.

Definition main_payload_preparation allocate source_index (payload : option C.Scalar) :=
  match payload with
  | None => N.observe_no_payload
  | Some value => N.prepare_single_segment allocate (N.DynamicSegments source_index None)
      (N.prepare_copy_bytes allocate (N.DynamicBytes source_index None) (B.octet_bytes (C.scalar_bytes value)))
  end.

Definition MainPayloadReady allocate source_index (payload : option C.Scalar) :=
  match payload with
  | None => True
  | Some value =>
      allocate (N.DynamicBytes source_index None) (length (B.octet_bytes (C.scalar_bytes value))) = true /\
      allocate (N.DynamicSegments source_index None) 1 = true
  end.

Theorem actual_main_payload_preparation_retains_its_exact_segments :
  forall schema payload tokens segments allocate source_index,
  E.MainPayloadOrigin schema payload tokens segments ->
  MainPayloadReady allocate source_index payload ->
  N.preparation_result (main_payload_preparation allocate source_index payload) = N.PreparationReady segments.
Proof.
  intros schema payload tokens segments allocate source_index Horigin Hready.
  destruct Horigin; [reflexivity|].
  cbn [main_payload_preparation C.scalar_bytes MainPayloadReady] in *.
  rewrite N.copied_payload_preparation_succeeds_with_its_two_actual_allocations by tauto.
  reflexivity.
Qed.

Definition completed_source_output (result : F.FieldExit) (completed_roots : list nat) :=
  match result with F.FieldCompleted _ => Some completed_roots | _ => None end.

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

Theorem the_actual_source_main_aligns_with_the_existing_field_loop :
  forall source_index source declaration projection mapped_fields nodes children blocks,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  nth_error sources source_index = Some source ->
  Q.SelectedProjectionRow context (fst source) declaration projection ->
  Forall2 (R.FieldReferencesMapped (R.SourceRoots (firstn source_index roots)))
    (C.node_fields (snd source)) mapped_fields ->
  M.FieldsMaterialization 0 (length (Q.signature_fields declaration))
    (length (A.chunk_nodes (firstn source_index chunks)))
    (Q.signature_fields declaration) (Q.machine_fields projection) mapped_fields nodes children blocks ->
  exists chunk main observation tokens segments,
    nth_error chunks source_index = Some chunk /\
    nth_error roots source_index = Some (length (A.chunk_nodes (firstn source_index chunks)) + length nodes) /\
    Q.HeaderMatches declaration (C.node_op (snd source)) /\
    E.MainPayloadOrigin (Q.signature_payload_schema declaration) (C.core_payload (C.node_op (snd source))) tokens segments /\
    E.NodeMaterializes (Q.machine_main projection) tokens segments main observation /\
    fst chunk = nodes ++ [main] /\ snd chunk = M.block_observations blocks ++ [observation] /\
    nth_error emitted (length (A.chunk_nodes (firstn source_index chunks)) + length nodes) = Some main /\
    nth_error concrete (length (A.chunk_nodes (firstn source_index chunks)) + length nodes) = Some observation /\
    P.machine_node_children main = children /\
    P.machine_node_canonicalize main = Q.main_canonicalize (Q.machine_fields projection).
Proof.
  intros source_index source declaration projection mapped_fields nodes children blocks
    Harena Hsource Hrow Hmapping Hfields.
  pose proof Harena as [_ [Hchunk_count [_ [_ Hchunks]]]].
  assert (Hsource_bound : source_index < length chunks).
  { rewrite Hchunk_count. apply nth_error_Some. rewrite Hsource. discriminate. }
  destruct (E.bounded_positions_select_existing_nodes _ _ _ Hsource_bound) as [chunk Hchunk].
  destruct (Hchunks _ _ Hchunk) as (actual_source & root & Hactual_source & Hroot & Hselected).
  assert (actual_source = source) by congruence. subst actual_source.
  destruct Hselected as [declaration' projection' mapped_fields' nodes' children' blocks' tokens segments main observation
    Hrow' Hheader Hmapping' Hfields' Hpayload Hcompile Hmaterial Hsuffix Hconcrete Hroot_position].
  destruct (Q.selected_rows_are_determined_by_their_context_and_index _ _ _ _ _ _ _ _ Hrow Hrow') as [Hd Hp].
  subst declaration' projection'.
  assert (mapped_fields = mapped_fields') as Hmapped.
  { eapply R.ordered_relation_is_functional; [|exact Hmapping|exact Hmapping'].
    intros. eapply R.field_reference_transport_is_determined; eauto. }
  subst mapped_fields'.
  pose proof Hfields as [_ [_ [Hcompile_fields _]]].
  pose proof Hfields' as [_ [_ [Hcompile_fields' _]]].
  assert (nodes = nodes' /\ children = children') as [Hnodes Hchildren] by (split; congruence).
  subst nodes' children'.
  assert (blocks = blocks') as Hblocks by (eapply M.field_list_materialization_has_one_ordered_block_roster; eauto).
  subst blocks'.
  rewrite Hsuffix, Hroot_position in Hcompile.
  destruct (T.existing_node_compilation_retains_the_exact_parent_children_and_order
    _ _ _ _ _ _ _ Hcompile_fields Hcompile) as [Hchildren Horder].
  assert (Hlocal_main : nth_error (fst chunk) (length nodes) = Some main).
  { rewrite Hsuffix, nth_error_app2, Nat.sub_diag; [reflexivity|lia]. }
  pose proof (M.composed_field_observations_retain_every_emitted_node _ _ _ _ _ _ _ _ _ Hfields) as Hcounts.
  assert (Hlocal_observation : nth_error (snd chunk) (length nodes) = Some observation).
  { rewrite Hconcrete, nth_error_app2 by lia.
    replace (length nodes - length (M.block_observations blocks)) with 0 by lia. reflexivity. }
  destruct (A.source_and_local_offsets_select_the_same_arena_node_and_observation
    _ _ _ _ _ _ _ _ _ _ _ _ _ Harena Hchunk Hlocal_main Hlocal_observation) as [Hmain Hobservation].
  exists chunk, main, observation, tokens, segments.
  split; [exact Hchunk|]. split; [now rewrite <- Hroot_position|].
  split; [exact Hheader|]. split; [exact Hpayload|]. split; [exact Hmaterial|].
  split; [exact Hsuffix|]. split; [exact Hconcrete|]. split; [exact Hmain|].
  split; [exact Hobservation|]. split; assumption.
Qed.

Theorem actual_main_payload_and_labels_supply_the_existing_annotation :
  forall source_index source declaration projection chunk nodes blocks main observation tokens segments,
  V.SourceLabelsCover context labels ->
  nth_error sources source_index = Some source -> nth_error chunks source_index = Some chunk ->
  nth_error roots source_index = Some (length (A.chunk_nodes (firstn source_index chunks)) + length nodes) ->
  Q.SelectedProjectionRow context (fst source) declaration projection ->
  Q.HeaderMatches declaration (C.node_op (snd source)) ->
  E.MainPayloadOrigin (Q.signature_payload_schema declaration) (C.core_payload (C.node_op (snd source))) tokens segments ->
  E.NodeMaterializes (Q.machine_main projection) tokens segments main observation ->
  fst chunk = nodes ++ [main] -> snd chunk = M.block_observations blocks ++ [observation] ->
  length (M.block_observations blocks) = length nodes ->
  exists input,
    V.AnnotationAt context labels sources roots chunks
      (length (A.chunk_nodes (firstn source_index chunks)) + length nodes) main observation input /\
    V.push_segments input = segments.
Proof.
  intros source_index source declaration projection chunk nodes blocks main observation tokens segments
    Hlabels Hsource Hchunk Hroot Hrow Hheader Hpayload Hmaterial Hnodes Hobservations Hlength.
  assert (Hchoice : V.SelectedPayloadChoice context source None (Q.machine_main projection) tokens segments).
  { exists declaration, projection. split; [exact Hrow|]. split; [exact Hheader|].
    split; [reflexivity|exact Hpayload]. }
  destruct (V.exact_source_label_coverage_supplies_the_selected_label
    _ _ _ _ _ _ _ _ _ Hlabels Hchoice) as (label & Hlabel & Hfits).
  exists (V.push_input (Q.machine_main projection) segments (length label)). split; [|reflexivity].
  exists source_index, source, chunk, (length nodes),
    (length (A.chunk_nodes (firstn source_index chunks)) + length nodes), (@None (nat * nat)), tokens, label.
  split; [exact Hsource|]. split; [exact Hchunk|]. split; [exact Hroot|]. split; [reflexivity|].
  split; [rewrite Hnodes, nth_error_app2, Nat.sub_diag; [reflexivity|lia]|].
  split; [rewrite Hobservations, nth_error_app2 by lia; rewrite Hlength, Nat.sub_diag; reflexivity|].
  split.
  - exists declaration, projection. split; [exact Hrow|]. split; [exact Hheader|].
    exists tokens, segments. split; assumption.
  - split; [exact Hchoice|]. split; [exact Hlabel|]. split; [exact Hmaterial|].
    split; [reflexivity|]. split; [exact Hfits|]. split; intros; reflexivity.
Qed.

Definition MainObserved allocate source_index (source : Q.SourceNode) position before children order completed_roots calls result :=
  (exists main, nth_error emitted position = Some main /\
    P.machine_node_children main = children /\ P.machine_node_canonicalize main = order) /\
  F.ContinueAfterPreparation
    (main_payload_preparation allocate source_index (C.core_payload (C.node_op (snd source)))) before
    (fun segments => F.ContinueAfterExistingPush context labels sources emitted roots chunks concrete limits allocations
      position segments children before
      (fun index after later_calls final => completed_roots = firstn source_index roots ++ [index] /\
        later_calls = [] /\ final = F.FieldCompleted after)) calls result.

Inductive AfterFieldsObserved allocate source_index source observations blocks base position before completed_roots
    : list N.PreparationCall -> F.FieldExit -> Prop :=
| source_fields_completed : forall children order field_calls after main_calls result,
    W.FieldsObserved context labels sources emitted roots chunks concrete limits allocations
      allocate source_index (C.node_fields (snd source)) observations blocks base 0 before [] false
      (Some (children, order)) field_calls (F.FieldCompleted after) ->
    MainObserved allocate source_index source position after children order completed_roots main_calls result ->
    AfterFieldsObserved allocate source_index source observations blocks base position before completed_roots
      (field_calls ++ main_calls) result
| source_fields_refused : forall calls result,
    W.FieldsObserved context labels sources emitted roots chunks concrete limits allocations
      allocate source_index (C.node_fields (snd source)) observations blocks base 0 before [] false None calls result ->
    (forall after, result <> F.FieldCompleted after) ->
    AfterFieldsObserved allocate source_index source observations blocks base position before completed_roots calls result.

Definition SourceObserved allocate source_index source observations blocks base position before output calls result :=
  exists completed_roots,
    F.ContinueAfterPreparation
      (N.prepare_initial_parent (U.word_ceiling limits) allocate source_index (length (C.node_fields (snd source)))) before
      (fun _ => AfterFieldsObserved allocate source_index source observations blocks base position before completed_roots) calls result /\
    output = completed_source_output result completed_roots.

Theorem a_refused_source_exposes_no_completed_root_prefix :
  forall allocate source_index source observations blocks base position before output calls result,
  SourceObserved allocate source_index source observations blocks base position before output calls result ->
  (forall after, result <> F.FieldCompleted after) -> output = None.
Proof.
  intros allocate source_index source observations blocks base position before output calls result
    [completed_roots [Hsource Houtput]] Hrefused.
  destruct result; cbn [completed_source_output] in Houtput; [exfalso; eapply Hrefused; reflexivity|assumption|assumption].
Qed.

Theorem initial_parent_refusal_stops_before_fields_and_main_payload :
  forall allocate source_index source observations blocks base position before error,
  N.preparation_result
    (N.prepare_initial_parent (U.word_ceiling limits) allocate source_index (length (C.node_fields (snd source)))) =
      N.PreparationRefused error ->
  SourceObserved allocate source_index source observations blocks base position before None
    (N.attempted_calls (N.prepare_initial_parent (U.word_ceiling limits) allocate source_index (length (C.node_fields (snd source)))))
    (F.FieldPreparationRefused error before).
Proof.
  intros. exists []. split; [apply F.preparation_failure_needs_no_later_success_hypothesis; assumption|reflexivity].
Qed.

Theorem successful_initial_storage_composes_completed_fields_with_the_main :
  forall allocate source_index source observations blocks base position before initial
    children order field_calls field_after completed_roots main_calls result,
  N.preparation_result
    (N.prepare_initial_parent (U.word_ceiling limits) allocate source_index (length (C.node_fields (snd source)))) =
      N.PreparationReady initial ->
  W.FieldsObserved context labels sources emitted roots chunks concrete limits allocations
    allocate source_index (C.node_fields (snd source)) observations blocks base 0 before [] false
    (Some (children, order)) field_calls (F.FieldCompleted field_after) ->
  MainObserved allocate source_index source position field_after children order completed_roots main_calls result ->
  SourceObserved allocate source_index source observations blocks base position before
    (completed_source_output result completed_roots)
    (N.attempted_calls (N.prepare_initial_parent (U.word_ceiling limits) allocate source_index
      (length (C.node_fields (snd source)))) ++ (field_calls ++ main_calls)) result.
Proof.
  intros. eexists. split; [|reflexivity].
  eapply F.continue_after_preparation; [eassumption|].
  eapply source_fields_completed; eassumption.
Qed.

Theorem completed_fields_do_not_publish_a_root_when_main_preparation_fails :
  forall allocate source_index source observations blocks base position before initial
    children order field_calls field_after main error,
  N.preparation_result
    (N.prepare_initial_parent (U.word_ceiling limits) allocate source_index (length (C.node_fields (snd source)))) =
      N.PreparationReady initial ->
  W.FieldsObserved context labels sources emitted roots chunks concrete limits allocations
    allocate source_index (C.node_fields (snd source)) observations blocks base 0 before [] false
    (Some (children, order)) field_calls (F.FieldCompleted field_after) ->
  nth_error emitted position = Some main ->
  P.machine_node_children main = children -> P.machine_node_canonicalize main = order ->
  N.preparation_result (main_payload_preparation allocate source_index (C.core_payload (C.node_op (snd source)))) =
    N.PreparationRefused error ->
  SourceObserved allocate source_index source observations blocks base position before None
    (N.attempted_calls (N.prepare_initial_parent (U.word_ceiling limits) allocate source_index
      (length (C.node_fields (snd source)))) ++
      (field_calls ++ N.attempted_calls (main_payload_preparation allocate source_index (C.core_payload (C.node_op (snd source))))))
    (F.FieldPreparationRefused error field_after).
Proof.
  intros allocate source_index source observations blocks base position before initial
    children order field_calls field_after main error Hinitial Hfields Hmain Hchildren Horder Hfailed.
  change None with (completed_source_output (F.FieldPreparationRefused error field_after) []).
  eapply successful_initial_storage_composes_completed_fields_with_the_main; [exact Hinitial|exact Hfields|].
  split.
  - exists main. split; [exact Hmain|]. split; assumption.
  - apply F.preparation_failure_needs_no_later_success_hypothesis. exact Hfailed.
Qed.

Theorem main_push_refusal_retains_its_returned_state_without_a_source_root :
  forall allocate source_index source observations blocks base position before initial
    children order field_calls field_after main segments error failed_after,
  N.preparation_result
    (N.prepare_initial_parent (U.word_ceiling limits) allocate source_index (length (C.node_fields (snd source)))) =
      N.PreparationReady initial ->
  W.FieldsObserved context labels sources emitted roots chunks concrete limits allocations
    allocate source_index (C.node_fields (snd source)) observations blocks base 0 before [] false
    (Some (children, order)) field_calls (F.FieldCompleted field_after) ->
  nth_error emitted position = Some main ->
  P.machine_node_children main = children -> P.machine_node_canonicalize main = order ->
  N.preparation_result (main_payload_preparation allocate source_index (C.core_payload (C.node_op (snd source)))) =
    N.PreparationReady segments ->
  F.ExistingPushAt context labels sources emitted roots chunks concrete limits allocations
    position segments children field_after (U.PushRefused error failed_after) ->
  SourceObserved allocate source_index source observations blocks base position before None
    (N.attempted_calls (N.prepare_initial_parent (U.word_ceiling limits) allocate source_index
      (length (C.node_fields (snd source)))) ++
      (field_calls ++ (N.attempted_calls (main_payload_preparation allocate source_index
        (C.core_payload (C.node_op (snd source)))) ++ [])))
    (F.FieldPushRefused error failed_after).
Proof.
  intros allocate source_index source observations blocks base position before initial
    children order field_calls field_after main segments error failed_after Hinitial Hfields Hmain Hchildren Horder Hready Hfailed.
  change None with (completed_source_output (F.FieldPushRefused error failed_after) []).
  eapply successful_initial_storage_composes_completed_fields_with_the_main; [exact Hinitial|exact Hfields|].
  split.
  - exists main. split; [exact Hmain|]. split; assumption.
  - eapply F.continue_after_preparation; [exact Hready|].
    apply F.stop_after_existing_push. exact Hfailed.
Qed.

Theorem field_refusal_prevents_every_main_payload_and_root_operation :
  forall allocate source_index source observations blocks base position before initial calls result,
  N.preparation_result
    (N.prepare_initial_parent (U.word_ceiling limits) allocate source_index (length (C.node_fields (snd source)))) =
      N.PreparationReady initial ->
  W.FieldsObserved context labels sources emitted roots chunks concrete limits allocations
    allocate source_index (C.node_fields (snd source)) observations blocks base 0 before [] false None calls result ->
  (forall after, result <> F.FieldCompleted after) ->
  SourceObserved allocate source_index source observations blocks base position before None
    (N.attempted_calls (N.prepare_initial_parent (U.word_ceiling limits) allocate source_index
      (length (C.node_fields (snd source)))) ++ calls) result.
Proof.
  intros allocate source_index source observations blocks base position before initial calls result Hinitial Hfields Hrefused.
  exists []. split.
  - eapply F.continue_after_preparation; [exact Hinitial|].
    eapply source_fields_refused; eassumption.
  - destruct result; [exfalso; eapply Hrefused; reflexivity|reflexivity|reflexivity].
Qed.

Theorem zero_field_sources_reach_the_main_without_field_calls :
  forall allocate source_index source base before completed_roots calls result,
  C.node_fields (snd source) = [] -> allocate (N.InitialParent source_index) 0 = true ->
  MainObserved allocate source_index source base before [] false completed_roots calls result ->
  SourceObserved allocate source_index source [] [] base base before
    (completed_source_output result completed_roots) ([(N.InitialParent source_index, 0)] ++ calls) result.
Proof.
  intros allocate source_index source base before completed_roots calls result Hfields Hallocate Hmain.
  assert (Hinitial : N.prepare_initial_parent (U.word_ceiling limits) allocate source_index
    (length (C.node_fields (snd source))) = N.local_observation [(N.InitialParent source_index, 0)] (N.PreparationReady 0)).
  { rewrite Hfields. exact (N.initial_parent_storage_uses_the_existing_checked_double_capacity
      (U.word_ceiling limits) allocate source_index 0 (Nat.le_0_l _) Hallocate). }
  assert (Hloop : W.FieldsObserved context labels sources emitted roots chunks concrete limits allocations
    allocate source_index (C.node_fields (snd source)) [] [] base 0 before [] false
      (Some ([], false)) [] (F.FieldCompleted before)).
  { rewrite Hfields. apply W.fields_finished; reflexivity. }
  pose proof (successful_initial_storage_composes_completed_fields_with_the_main
    allocate source_index source [] [] base base before 0 [] false [] before completed_roots calls result) as Hcompose.
  rewrite Hinitial in Hcompose. cbn [N.preparation_result N.attempted_calls app] in Hcompose.
  exact (Hcompose eq_refl Hloop Hmain).
Qed.

Theorem main_completion_appends_only_its_actual_new_root :
  forall allocate source_index source schema tokens segments position main observation input before children order,
  E.MainPayloadOrigin schema (C.core_payload (C.node_op (snd source))) tokens segments ->
  MainPayloadReady allocate source_index (C.core_payload (C.node_op (snd source))) ->
  nth_error emitted position = Some main -> nth_error concrete position = Some observation ->
  V.AnnotationAt context labels sources roots chunks position main observation input ->
  V.push_segments input = segments ->
  P.machine_node_children main = children -> P.machine_node_canonicalize main = order ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete -> V.PushAllocationsReady (allocations position) input ->
  exists calls after,
    MainObserved allocate source_index source position before children order
      (firstn source_index roots ++ [position]) calls (F.FieldCompleted after) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (S position) after.
Proof.
  intros allocate source_index source schema tokens segments position main observation input before children order
    Hpayload Hready Hmain Hobservation Hannotation Hsegments Hchildren Horder Hprefix Hbounds Hallocate.
  pose proof (actual_main_payload_preparation_retains_its_exact_segments
    _ _ _ _ _ _ Hpayload Hready) as Hpreparation.
  destruct (F.finite_bounds_and_actual_allocations_supply_the_existing_prepared_push
    context labels sources emitted roots chunks concrete limits allocations
    position main observation input before Hmain Hobservation Hannotation Hprefix Hbounds Hallocate) as [after Hpush].
  pose proof (proj2 (F.successful_prepared_push_extends_the_existing_global_prefix
    context labels sources emitted roots chunks concrete limits allocations _ _ _ _ _ _ Hprefix Hpush)) as Hafter.
  rewrite Hsegments, Hchildren in Hpush.
  exists (N.attempted_calls (main_payload_preparation allocate source_index (C.core_payload (C.node_op (snd source)))) ++ []), after.
  split; [|exact Hafter]. split.
  - exists main. split; [exact Hmain|]. split; assumption.
  - eapply F.continue_after_preparation; [exact Hpreparation|].
    eapply F.continue_after_existing_push; [exact Hpush|]. repeat split; reflexivity.
Qed.

Theorem the_single_source_root_reservation_covers_every_completed_append :
  forall allocate source_index root,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  nth_error roots source_index = Some root ->
  N.preparation_result (N.prepare_source_roots allocate (length sources)) = N.PreparationReady tt ->
  firstn source_index roots ++ [root] = firstn (S source_index) roots /\
  length (firstn source_index roots ++ [root]) <= length sources /\
  allocate N.SourceRoots (length sources) = true.
Proof.
  intros allocate source_index root Harena Hroot Hstorage.
  pose proof (Q.selected_prefix_retains_one_root_per_actual_source_node _ _ _ _ _ _ (proj1 Harena)) as Hcount.
  pose proof (A.a_successful_lookup_extends_its_exact_prefix _ _ _ _ Hroot) as Hextend.
  split; [symmetry; exact Hextend|]. split.
  - rewrite <- Hextend, length_firstn, <- Hcount. apply Nat.le_min_r.
  - apply N.a_successful_reservation_retains_the_exact_existing_value in Hstorage. tauto.
Qed.

Theorem completed_source_chunks_start_the_next_source_at_the_same_builder_position :
  forall source_index chunk nodes main,
  nth_error chunks source_index = Some chunk -> fst chunk = nodes ++ [main] ->
  length (A.chunk_nodes (firstn (S source_index) chunks)) =
    S (length (A.chunk_nodes (firstn source_index chunks)) + length nodes).
Proof.
  intros source_index chunk nodes main Hchunk Hnodes.
  rewrite (A.a_successful_lookup_extends_its_exact_prefix _ _ _ _ Hchunk), A.chunk_nodes_append.
  cbn [A.chunk_nodes map concat fst]. rewrite app_nil_r, Hnodes.
  repeat rewrite length_app. cbn [length]. lia.
Qed.

Definition SourceAppendStorage allocate source_index (source : Q.SourceNode) observations blocks base initial :=
  forall index original observation block before order next_order calls after,
    nth_error (C.node_fields (snd source)) index = Some original ->
    nth_error observations index = Some observation -> nth_error blocks index = Some block ->
    D.FieldPreparationObserved context labels sources emitted roots chunks concrete limits allocations
      allocate source_index index original observation (base + length (M.block_nodes (firstn index blocks)))
      before (length (M.block_children (firstn index blocks))) order
      (Some (P.compiled_parent_children (fst block), next_order)) calls (F.FieldCompleted after) ->
    exists granted,
      (granted = initial \/
        N.preparation_result (N.prepare_inline_parent limits allocate source_index index (U.used_children before)
          (length (M.block_children (firstn index blocks))) (length (P.compiled_parent_children (fst block)))) =
            N.PreparationReady granted) /\
      forall count,
        length (M.block_children (firstn index blocks) ++ firstn count (P.compiled_parent_children (fst block))) <= granted.

Theorem actual_source_fields_retain_their_existing_append_storage :
  forall allocate source_index source schemas observations mapped_fields nodes children blocks base initial,
  Forall2 (R.FieldReferencesMapped (R.SourceRoots (firstn source_index roots)))
    (C.node_fields (snd source)) mapped_fields ->
  M.FieldsMaterialization 0 (length schemas) base schemas observations mapped_fields nodes children blocks ->
  N.preparation_result
    (N.prepare_initial_parent (U.word_ceiling limits) allocate source_index (length (C.node_fields (snd source)))) =
      N.PreparationReady initial ->
  SourceAppendStorage allocate source_index source observations blocks base initial.
Proof.
  intros allocate source_index source schemas observations mapped_fields nodes children blocks base initial Hmapping Hfields Hinitial
    index original observation block before order next_order calls after Horiginal Hobservation Hblock Hcomplete.
  pose proof Hfields as [_ [_ [_ [_ [_ [_ Hat]]]]]].
  destruct (F.field_entry_retains_original_inputs_even_without_auxiliary_nodes
    _ _ _ _ _ _ _ _ _ _ Hmapping Horiginal (Hat _ _ Hblock))
    as (schema & selected & mapped & Hschema & Hselected & Hmapped & Htransport & Hprefix & Hcompile & Hmaterial).
  assert (selected = observation) by congruence. subst selected.
  pose proof (E.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hmapping) as Hlength.
  rewrite Hlength in Hinitial.
  eapply W.completed_actual_fields_supply_their_own_append_storage;
    [exact Hfields|exact Hblock|exact Hobservation|exact Htransport|exact Hcompile|exact Hinitial|exact Hcomplete].
Qed.

Theorem actual_source_callers_complete_fields_payload_main_and_root_append :
  forall source_index source,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  V.SourceLabelsCover context labels -> nth_error sources source_index = Some source ->
  exists declaration projection mapped_fields nodes children blocks,
    Q.SelectedProjectionRow context (fst source) declaration projection /\
    Forall2 (R.FieldReferencesMapped (R.SourceRoots (firstn source_index roots)))
      (C.node_fields (snd source)) mapped_fields /\
    M.FieldsMaterialization 0 (length (Q.signature_fields declaration))
      (length (A.chunk_nodes (firstn source_index chunks)))
      (Q.signature_fields declaration) (Q.machine_fields projection) mapped_fields nodes children blocks /\
    forall allocate before,
      V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
        (length (A.chunk_nodes (firstn source_index chunks))) before ->
      V.ArenaBounds limits concrete ->
      length (C.node_fields (snd source)) * 2 <= U.word_ceiling limits ->
      allocate (N.InitialParent source_index) (length (C.node_fields (snd source)) * 2) = true ->
      N.preparation_result (N.prepare_source_roots allocate (length sources)) = N.PreparationReady tt ->
      (forall index original observation block,
        nth_error (C.node_fields (snd source)) index = Some original ->
        nth_error (Q.machine_fields projection) index = Some observation -> nth_error blocks index = Some block ->
        index <= U.index_ceiling limits /\
        I.FieldHelpersReady allocate source_index index original (Q.observed_projection observation) /\
        I.FieldPushesReady context labels sources roots chunks allocations
          (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn index blocks))) (fst block)) ->
      MainPayloadReady allocate source_index (C.core_payload (C.node_op (snd source))) ->
      (forall main observation input,
        nth_error emitted (length (A.chunk_nodes (firstn source_index chunks)) + length nodes) = Some main ->
        nth_error concrete (length (A.chunk_nodes (firstn source_index chunks)) + length nodes) = Some observation ->
        V.AnnotationAt context labels sources roots chunks
          (length (A.chunk_nodes (firstn source_index chunks)) + length nodes) main observation input ->
        V.PushAllocationsReady (allocations (length (A.chunk_nodes (firstn source_index chunks)) + length nodes)) input) ->
      exists calls after,
        SourceObserved allocate source_index source (Q.machine_fields projection) blocks
          (length (A.chunk_nodes (firstn source_index chunks)))
          (length (A.chunk_nodes (firstn source_index chunks)) + length nodes) before
          (Some (firstn (S source_index) roots)) calls (F.FieldCompleted after) /\
        V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
          (length (A.chunk_nodes (firstn (S source_index) chunks))) after /\
        length (firstn (S source_index) roots) <= length sources /\
        SourceAppendStorage allocate source_index source (Q.machine_fields projection) blocks
          (length (A.chunk_nodes (firstn source_index chunks))) (length (C.node_fields (snd source)) * 2).
Proof.
  intros source_index source Harena Hlabels Hsource.
  destruct (W.actual_source_callers_complete_the_original_field_loop
    context labels sources emitted roots chunks concrete limits allocations source_index source Harena Hlabels Hsource)
    as (declaration & projection & mapped_fields & nodes & children & blocks & Hrow & Hmapping & Hfields & Hloop).
  exists declaration, projection, mapped_fields, nodes, children, blocks.
  split; [exact Hrow|]. split; [exact Hmapping|]. split; [exact Hfields|].
  intros allocate before Hprefix Hbounds Hinitial_bound Hinitial_allocate Hroot_storage Hfield_ready Hpayload_ready Hmain_ready.
  destruct (the_actual_source_main_aligns_with_the_existing_field_loop
    _ _ _ _ _ _ _ _ Harena Hsource Hrow Hmapping Hfields)
    as (chunk & main & observation & tokens & segments & Hchunk & Hroot & Hheader & Hpayload & Hmaterial &
      Hnodes & Hobservations & Hmain & Hobservation & Hchildren & Horder).
  pose proof (M.composed_field_observations_retain_every_emitted_node _ _ _ _ _ _ _ _ _ Hfields) as Hcount.
  destruct (actual_main_payload_and_labels_supply_the_existing_annotation
    _ _ _ _ _ _ _ _ _ _ _ Hlabels Hsource Hchunk Hroot Hrow Hheader Hpayload Hmaterial Hnodes Hobservations Hcount)
    as [input [Hannotation Hsegments]].
  destruct (Hloop allocate before Hprefix Hbounds Hfield_ready) as (field_calls & field_after & Hfields_observed & Hfield_after).
  destruct (main_completion_appends_only_its_actual_new_root
    allocate source_index source (Q.signature_payload_schema declaration) tokens segments
    (length (A.chunk_nodes (firstn source_index chunks)) + length nodes)
    main observation input field_after children (Q.main_canonicalize (Q.machine_fields projection))
    Hpayload Hpayload_ready Hmain Hobservation Hannotation Hsegments Hchildren Horder Hfield_after Hbounds
    (Hmain_ready main observation input Hmain Hobservation Hannotation))
    as (main_calls & after & Hmain_observed & Hafter).
  destruct (the_single_source_root_reservation_covers_every_completed_append
    _ _ _ Harena Hroot Hroot_storage) as [Hroot_prefix [Hroot_bound Hroot_allocate]].
  rewrite Hroot_prefix in Hmain_observed, Hroot_bound.
  pose proof (N.initial_parent_storage_uses_the_existing_checked_double_capacity
    _ _ _ _ Hinitial_bound Hinitial_allocate) as Hinitial.
  exists (N.attempted_calls (N.prepare_initial_parent (U.word_ceiling limits) allocate source_index
    (length (C.node_fields (snd source)))) ++ (field_calls ++ main_calls)), after.
  split.
  - exists (firstn (S source_index) roots). split; [|reflexivity].
    eapply F.continue_after_preparation; [rewrite Hinitial; reflexivity|].
    eapply source_fields_completed; [exact Hfields_observed|exact Hmain_observed].
  - split.
    + rewrite (completed_source_chunks_start_the_next_source_at_the_same_builder_position _ _ _ _ Hchunk Hnodes).
      exact Hafter.
    + split; [exact Hroot_bound|].
      eapply actual_source_fields_retain_their_existing_append_storage; [exact Hmapping|exact Hfields|].
      rewrite Hinitial. reflexivity.
Qed.

End ExistingArena.

Definition zero_field_source := C.node (C.core_op 0 0 37 None) [].
Definition zero_field_main := P.machine_node (Q.abstract_template (Q.machine_main Q.different_discriminant_projection)) [] false.
Definition zero_field_observation := U.push_observation (Q.machine_main Q.different_discriminant_projection) [] [] false.
Definition zero_field_labels := [V.borrowed_row_labels
  (Q.machine_main Q.different_discriminant_projection, Q.machine_label Q.different_discriminant_projection) []].
Definition zero_field_chunks : list A.SourceChunk := [([zero_field_main], [zero_field_observation])].
Definition zero_field_limits := U.projection_limits 8 0 1 0 0 0 0.

Example the_existing_zero_field_row_completes_its_actual_source :
  exists calls after,
    SourceObserved Q.different_discriminant_context zero_field_labels [(0, zero_field_source)]
      [zero_field_main] [0] zero_field_chunks [zero_field_observation] zero_field_limits V.successful_push_allocations
      (fun _ _ => true) 0 (0, zero_field_source) [] [] 0 0 U.empty_builder (Some [0]) calls (F.FieldCompleted after) /\
    V.SuccessfulPushPrefix Q.different_discriminant_context zero_field_labels [(0, zero_field_source)]
      [zero_field_main] [0] zero_field_chunks [zero_field_observation] zero_field_limits V.successful_push_allocations 1 after.
Proof.
  assert (Hrow : Q.SelectedProjectionRow Q.different_discriminant_context 0
    Q.different_discriminant_declaration Q.different_discriminant_projection).
  { repeat constructor; vm_compute; reflexivity. }
  assert (Hselected : M.SelectedNodeMaterialization Q.different_discriminant_context (0, zero_field_source) [] 0
    [zero_field_main] 0 [zero_field_observation]).
  { eapply M.selected_node_materialization with
      (declaration := Q.different_discriminant_declaration) (projection := Q.different_discriminant_projection)
      (mapped_fields := []) (auxiliaries := []) (children := []) (blocks := [])
      (tokens := []) (segments := []) (main := zero_field_main) (observation := zero_field_observation).
    - exact Hrow.
    - repeat split; reflexivity.
    - constructor.
    - repeat split; try constructor; try reflexivity. intros index block Hblock. destruct index; discriminate.
    - constructor.
    - reflexivity.
    - split; reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  assert (Harena : A.ArenaMaterialization Q.different_discriminant_context [(0, zero_field_source)]
    [zero_field_main] [0] zero_field_chunks [zero_field_observation]).
  { change (A.ArenaMaterialization Q.different_discriminant_context ([] ++ [(0, zero_field_source)])
      ([] ++ [zero_field_main]) ([] ++ [0]) ([] ++ [([zero_field_main], [zero_field_observation])])
      ([] ++ [zero_field_observation])).
    eapply A.one_materialized_source_appends_one_arena_chunk; [apply A.the_empty_existing_arena_has_empty_materialization|exact Hselected]. }
  assert (Hlabels : V.SourceLabelsCover Q.different_discriminant_context zero_field_labels).
  { repeat constructor; vm_compute; lia. }
  assert (Hbounds : V.ArenaBounds zero_field_limits [zero_field_observation]).
  { constructor; try (vm_compute; lia). repeat constructor; vm_compute; lia. }
  destruct (actual_source_callers_complete_fields_payload_main_and_root_append
    Q.different_discriminant_context zero_field_labels [(0, zero_field_source)] [zero_field_main] [0]
    zero_field_chunks [zero_field_observation] zero_field_limits V.successful_push_allocations
    0 (0, zero_field_source) Harena Hlabels eq_refl)
    as (declaration & projection & mapped & nodes & children & blocks & Hselected_row & Hmapping & Hfields & Hcomplete).
  destruct (Q.selected_rows_are_determined_by_their_context_and_index _ _ _ _ _ _ _ _ Hselected_row Hrow) as [Hd Hp].
  subst declaration projection. inversion Hmapping; subst.
  pose proof Hfields as [_ [_ [Hcompile [Hblock_count _]]]].
  cbn in Hcompile. injection Hcompile as <- <-.
  assert (blocks = []) by (destruct blocks; cbn in Hblock_count; [reflexivity|discriminate]). subst blocks.
  destruct (Hcomplete (fun _ _ => true) U.empty_builder) as (calls & after & Hsource & Hafter & Hroot_bound & Hstorage).
  - constructor.
  - exact Hbounds.
  - cbn. lia.
  - reflexivity.
  - reflexivity.
  - intros index original observation block Horiginal. destruct index; discriminate.
  - exact I.
  - intros. repeat split; reflexivity.
  - exists calls, after. split; assumption.
Qed.

Definition scope_field_observation := Q.field_observation
  (P.ProjectScope 0 (Q.abstract_template Q.example_scope_template)) [Q.example_scope_template] false.
Definition scope_field_blocks : list M.FieldBlock :=
  [(P.compiled_field [F.example_scope_node] [2;1], [F.example_scope_observation])].

Example the_existing_scope_field_completes_before_its_main_label_refusal :
  SourceObserved Q.example_context V.variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
    V.variable_scope_observations V.variable_scope_limits V.fail_last_label
    (fun _ _ => true) 1 (1, R.example_scope_source) [scope_field_observation] scope_field_blocks
    2 3 (V.variable_scope_prefix_state 2) None
    [(N.InitialParent 1, 2); (N.DynamicBytes 1 (Some 0), 4); (N.DynamicSegments 1 (Some 0), 1)]
    (F.FieldPushRefused (U.AllocationFailure U.LabelBytes) V.last_label_failure_state).
Proof.
  pose proof (proj2 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection)) as Hrow.
  assert (Hprefix : V.SuccessfulPushPrefix Q.example_context V.variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
    V.variable_scope_observations V.variable_scope_limits V.fail_last_label 2 (V.variable_scope_prefix_state 2)).
  { eapply V.an_existing_resource_prefix_ignores_later_allocation_outcomes with (allocations := V.successful_push_allocations).
    - apply V.every_prefix_of_the_existing_example_has_its_exact_resource_state. lia.
    - intros earlier Hearlier. unfold V.fail_last_label, V.successful_push_allocations.
      assert (Nat.eqb earlier 3 = false) as Hneq by (apply Nat.eqb_neq; lia). now rewrite Hneq. }
  destruct (F.a_source_bound_scope_succeeds_with_the_existing_arity_and_body
    Q.example_context V.variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
    V.variable_scope_observations V.variable_scope_limits V.fail_last_label
    (fun _ _ => true) 1 0 2 F.example_scope_node F.example_scope_observation 2 0 (V.variable_scope_prefix_state 2)
    F.the_existing_scope_example_has_its_source_bound_arity_site
    V.the_existing_variable_and_scope_arena_has_the_explicit_concrete_roster
    V.the_example_labels_retain_both_main_and_auxiliary_templates Hprefix
    V.the_combined_variable_and_scope_output_fits_its_exact_resource_limits eq_refl eq_refl
    ltac:(intros; repeat split; reflexivity)) as (target & after & Htarget & Hfits & Hscope & Hafter).
  change (Some 1 = Some target) in Htarget. injection Htarget as <-.
  assert (after = V.variable_scope_prefix_state 3) as Hstate.
  { pose proof (V.successful_resource_annotations_preserve_exact_prefixes_and_counters
      _ _ _ _ _ _ _ _ _ _ _ _ _ Hafter) as [Hnodes [_ [Hchildren Hpayload]]].
    rewrite Hnodes in Hchildren, Hpayload. destruct after as [nodes children payload].
    cbn [U.emitted_nodes U.used_children U.used_payload_bytes] in Hnodes, Hchildren, Hpayload.
    subst nodes children payload. reflexivity. }
  subst after.
  assert (Hfield : D.FieldPreparationObserved Q.example_context V.variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
    V.variable_scope_observations V.variable_scope_limits V.fail_last_label
    (fun _ _ => true) 1 0 (C.ScopeRef 0 2 0) scope_field_observation 2 (V.variable_scope_prefix_state 2) 0 false
    (Some ([2;1], false)) [(N.DynamicBytes 1 (Some 0), 4); (N.DynamicSegments 1 (Some 0), 1)]
    (F.FieldCompleted (V.variable_scope_prefix_state 3))).
  { change (Some ([2;1], false)) with (D.completed_field_output (F.FieldCompleted (V.variable_scope_prefix_state 3))
      [2;1] (D.completed_parent_order scope_field_observation false)).
    apply D.a_checked_field_index_passes_the_original_field_to_its_existing_dispatch.
    - cbn. lia.
    - exists (1, R.example_scope_source), Q.example_scope_declaration, Q.example_scope_projection,
        (Q.SchemaScope (RewriteProjectionRows.O.scope_schema 0 0 0 None)).
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrow|]. split; reflexivity.
    - apply D.dispatch_scope. exact Hscope. }
  assert (Hloop : W.FieldsObserved Q.example_context V.variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] V.variable_scope_chunks
    V.variable_scope_observations V.variable_scope_limits V.fail_last_label
    (fun _ _ => true) 1 [C.ScopeRef 0 2 0] [scope_field_observation] scope_field_blocks 2
    0 (V.variable_scope_prefix_state 2) [] false (Some ([2;1], false))
    [(N.DynamicBytes 1 (Some 0), 4); (N.DynamicSegments 1 (Some 0), 1)]
    (F.FieldCompleted (V.variable_scope_prefix_state 3))).
  { change [(N.DynamicBytes 1 (Some 0), 4); (N.DynamicSegments 1 (Some 0), 1)] with
      ([(N.DynamicBytes 1 (Some 0), 4); (N.DynamicSegments 1 (Some 0), 1)] ++ []).
    eapply W.fields_next with (original := C.ScopeRef 0 2 0) (observation := scope_field_observation)
      (block := (P.compiled_field [F.example_scope_node] [2;1], [F.example_scope_observation]))
      (after := V.variable_scope_prefix_state 3) (contribution := [2;1]) (next_order := false).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact Hfield.
    - apply W.fields_finished; reflexivity. }
  set (main := P.machine_node (Q.abstract_template (Q.machine_main Q.example_scope_projection)) [2;1] false).
  set (observation := U.push_observation (Q.machine_main Q.example_scope_projection) [] [2;1] false).
  set (input := V.push_input (Q.machine_main Q.example_scope_projection) [] 1).
  assert (Hannotation : V.AnnotationAt Q.example_context V.variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)] [1;3] V.variable_scope_chunks 3 main observation input).
  { exists 1, (1, R.example_scope_source), (M.selected_scope_machine, V.scope_observations), 1, 3,
      (@None (nat * nat)), (@nil nat), (Q.machine_label Q.example_scope_projection).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split.
    - exists Q.example_scope_declaration, Q.example_scope_projection. split; [exact Hrow|].
      split; [repeat split; reflexivity|]. exists [], []. split; [constructor|split; reflexivity].
    - split.
      + exists Q.example_scope_declaration, Q.example_scope_projection. split; [exact Hrow|].
        split; [repeat split; reflexivity|]. split; [reflexivity|constructor].
      + split.
        * exists Q.example_scope_declaration, Q.example_scope_projection,
            (V.borrowed_row_labels (Q.machine_main Q.example_scope_projection, Q.machine_label Q.example_scope_projection)
              [[(Q.example_scope_template, [Strings.Ascii.ascii_of_nat 115])]]).
          split; [exact Hrow|]. split; reflexivity.
        * split; [split; reflexivity|]. split; [reflexivity|].
          split; [split; vm_compute; lia|]. split; intros; reflexivity. }
  change [(N.InitialParent 1, 2); (N.DynamicBytes 1 (Some 0), 4); (N.DynamicSegments 1 (Some 0), 1)] with
    (N.attempted_calls (N.prepare_initial_parent (U.word_ceiling V.variable_scope_limits) (fun _ _ => true) 1 1) ++
      ([(N.DynamicBytes 1 (Some 0), 4); (N.DynamicSegments 1 (Some 0), 1)] ++
        (N.attempted_calls (main_payload_preparation (fun _ _ => true) 1 None) ++ []))).
  eapply main_push_refusal_retains_its_returned_state_without_a_source_root with
    (initial := 2) (main := main) (segments := []) (children := [2;1]) (order := false)
    (field_after := V.variable_scope_prefix_state 3).
  - reflexivity.
  - exact Hloop.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exists main, observation, input. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hannotation|]. split; [reflexivity|]. split; reflexivity.
Qed.

Example absent_and_present_empty_main_payloads_have_distinct_preparation :
  main_payload_preparation (fun _ _ => true) 3 None = N.observe_no_payload /\
  main_payload_preparation (fun _ _ => true) 3 (Some (C.scalar 4 [])) =
    N.local_observation [(N.DynamicBytes 3 None, 0); (N.DynamicSegments 3 None, 1)] (N.PreparationReady [[]]).
Proof. split; reflexivity. Qed.

End RewriteProjectionSourceCaller.
