From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionPathMapFields.
Import ListNotations.
Module H := RewriteProjectionPathMapFields.RewriteProjectionPathMapFields.
Module J := RewriteProjectionPathMapFields.J.
Module N := RewriteProjectionPathMapFields.N.
Module V := RewriteProjectionPathMapFields.V.
Module U := RewriteProjectionPathMapFields.U.
Module B := RewriteProjectionPathMapFields.B.
Module C := RewriteProjectionPathMapFields.C.
Module M := RewriteProjectionPathMapFields.M.
Module P := RewriteProjectionPathMapFields.P.
Module R := RewriteProjectionPathMapFields.R.
Module A := RewriteProjectionPathMapFields.A.
Module E := RewriteProjectionPathMapFields.E.
Module Q := RewriteProjectionPathMapFields.Q.

Module RewriteProjectionParentComposition.

Lemma child_totals_are_monotone_over_exact_arena_prefixes : forall concrete start finish,
  start <= finish ->
  U.arena_child_count (firstn start concrete) <= U.arena_child_count (firstn finish concrete).
Proof.
  intros concrete start finish Horder.
  pose proof (proj1 (V.every_initial_arena_slice_has_bounded_child_and_payload_totals
    start (firstn finish concrete))) as Hbound.
  rewrite firstn_firstn, Nat.min_l in Hbound by exact Horder. exact Hbound.
Qed.

Theorem a_future_main_node_bounds_pending_children_without_charging_them :
  forall concrete start main_position observation,
  start <= main_position -> nth_error concrete main_position = Some observation ->
  U.arena_child_count (firstn start concrete) + U.observation_child_count observation <=
    U.arena_child_count concrete.
Proof.
  intros concrete start main_position observation Horder Hmain.
  pose proof (child_totals_are_monotone_over_exact_arena_prefixes concrete start main_position Horder).
  pose proof (proj1 (V.a_selected_next_observation_has_exact_cumulative_totals _ _ _ Hmain)).
  pose proof (proj1 (V.every_initial_arena_slice_has_bounded_child_and_payload_totals (S main_position) concrete)).
  lia.
Qed.

Lemma field_block_node_concatenation_preserves_order : forall before later,
  M.block_nodes (before ++ later) = M.block_nodes before ++ M.block_nodes later.
Proof. intros. unfold M.block_nodes. now rewrite map_app, concat_app. Qed.

Lemma field_block_child_concatenation_preserves_order : forall before later,
  M.block_children (before ++ later) = M.block_children before ++ M.block_children later.
Proof. intros. unfold M.block_children. now rewrite map_app, concat_app. Qed.

Theorem a_completed_field_extends_both_exact_caller_prefixes : forall blocks index block,
  nth_error blocks index = Some block ->
  M.block_nodes (firstn (S index) blocks) =
    M.block_nodes (firstn index blocks) ++ P.compiled_field_nodes (fst block) /\
  M.block_children (firstn (S index) blocks) =
    M.block_children (firstn index blocks) ++ P.compiled_parent_children (fst block).
Proof.
  intros blocks index block Hblock.
  rewrite (A.a_successful_lookup_extends_its_exact_prefix _ _ _ _ Hblock).
  rewrite field_block_node_concatenation_preserves_order, field_block_child_concatenation_preserves_order.
  cbn [M.block_nodes M.block_children map concat]. repeat rewrite app_nil_r. auto.
Qed.

Theorem every_caller_auxiliary_prefix_precedes_the_same_main_node :
  forall position width base schemas observations fields nodes children blocks index,
  M.FieldsMaterialization position width base schemas observations fields nodes children blocks ->
  base + length (M.block_nodes (firstn index blocks)) <= base + length nodes.
Proof.
  intros position width base schemas observations fields nodes children blocks index Hfields.
  destruct (M.field_blocks_retain_exact_ordered_outputs _ _ _ _ _ _ _ _ _ Hfields) as [Hnodes _].
  pose proof (field_block_node_concatenation_preserves_order (firstn index blocks) (skipn index blocks)) as Hsplit.
  rewrite firstn_skipn, <- Hnodes in Hsplit. rewrite Hsplit, length_app. lia.
Qed.

Theorem every_pending_parent_append_is_part_of_the_same_main_children :
  forall position width base schemas observations fields nodes children blocks index block,
  M.FieldsMaterialization position width base schemas observations fields nodes children blocks ->
  nth_error blocks index = Some block ->
  length (M.block_children (firstn index blocks)) + length (P.compiled_parent_children (fst block)) <= length children.
Proof.
  intros position width base schemas observations fields nodes children blocks index block Hfields Hblock.
  destruct (M.every_block_is_part_of_the_same_whole_field_compilation
    _ _ _ _ _ _ _ _ _ _ _ Hfields Hblock) as [later_nodes [later_children [_ Hchildren]]].
  rewrite Hchildren. repeat rewrite length_app. lia.
Qed.

Theorem zero_auxiliary_fields_still_advance_the_parent_prefix : forall blocks index block,
  nth_error blocks index = Some block -> P.compiled_field_nodes (fst block) = [] ->
  M.block_nodes (firstn (S index) blocks) = M.block_nodes (firstn index blocks) /\
  M.block_children (firstn (S index) blocks) =
    M.block_children (firstn index blocks) ++ P.compiled_parent_children (fst block).
Proof.
  intros blocks index block Hblock Hempty.
  destruct (a_completed_field_extends_both_exact_caller_prefixes _ _ _ Hblock) as [Hnodes Hchildren].
  rewrite Hempty, app_nil_r in Hnodes. auto.
Qed.

Theorem ordinary_parent_appends_fit_the_checked_initial_capacity :
  forall ceiling capacity base schemas observations fields nodes children blocks index block,
  M.FieldsMaterialization 0 (length schemas) base schemas observations fields nodes children blocks ->
  nth_error blocks index = Some block ->
  U.initial_parent_capacity ceiling (length fields) = Some capacity ->
  Forall (fun observation => U.inline_projection (Q.observed_projection observation) = false) observations ->
  length (M.block_children (firstn index blocks)) + length (P.compiled_parent_children (fst block)) <= capacity /\
  capacity <= ceiling.
Proof.
  intros ceiling capacity base schemas observations fields nodes children blocks index block Hfields Hblock Hcapacity Hordinary.
  pose proof (every_pending_parent_append_is_part_of_the_same_main_children _ _ _ _ _ _ _ _ _ _ _ Hfields Hblock) as Hprefix.
  destruct Hfields as [_ [_ [Hcompile _]]].
  assert (Hprojections : Forall (fun projection => U.inline_projection projection = false)
    (map Q.observed_projection observations)) by (apply Forall_map; exact Hordinary).
  destruct (U.ordinary_parent_output_fits_the_actual_successful_initial_reservation
    _ _ _ _ _ _ _ Hcapacity Hprojections Hcompile). split; lia.
Qed.

Theorem checked_inline_callers_start_with_no_pending_parent_children :
  forall base schemas observations fields nodes children blocks index block schema observation field,
  M.FieldsMaterialization 0 (length schemas) base schemas observations fields nodes children blocks ->
  nth_error blocks index = Some block ->
  nth_error schemas index = Some schema -> nth_error observations index = Some observation ->
  nth_error fields index = Some field -> U.inline_projection (Q.observed_projection observation) = true ->
  index = 0 /\ blocks = [block] /\ M.block_children (firstn index blocks) = [] /\
  children = P.compiled_parent_children (fst block) /\
  U.inline_additional_children (Q.observed_projection observation) field = Some (length children).
Proof.
  intros base schemas observations fields nodes children blocks index block schema observation field
    Hfields Hblock Hschema Hobservation Hfield Hinline.
  pose proof (M.field_blocks_retain_all_four_source_roster_lengths _ _ _ _ _ _ _ _ _ Hfields) as Hlengths.
  destruct Hfields as [Hchecked [_ [_ [_ [_ [Hchildren Hat]]]]]].
  destruct (Q.every_checked_field_position_retains_its_exact_schema _ _ _ _ _ _ Hchecked Hschema)
    as [selected [Hselected [_ [_ [Hcompatible _]]]]].
  rewrite Hobservation in Hselected. injection Hselected as <-. cbn [Nat.add] in Hcompatible.
  destruct (U.an_admitted_inline_projection_is_the_only_field _ _ _ _ _ Hcompatible Hinline) as [Hindex Hwidth].
  subst index. destruct blocks as [|first rest]; [discriminate|].
  cbn in Hblock. injection Hblock as Hfirst. subst first.
  assert (Hrest : rest = []).
  { destruct rest; [reflexivity|]. cbn [length] in Hlengths. lia. }
  subst rest. cbn [M.block_children map concat fst] in Hchildren. rewrite app_nil_r in Hchildren.
  destruct (Hat 0 block eq_refl) as [actual_schema [actual_observation [actual_field
    [Hactual_schema [Hactual_observation [Hactual_field [_ [Hcompile _]]]]]]]].
  rewrite Hobservation in Hactual_observation. injection Hactual_observation as <-.
  rewrite Hfield in Hactual_field. injection Hactual_field as <-.
  repeat split; try reflexivity; [exact Hchildren|]. rewrite Hchildren.
  eapply U.an_inline_field_reserves_its_exact_parent_child_roster; eauto.
Qed.

Theorem existing_node_compilation_retains_the_exact_parent_children_and_order :
  forall base projection op fields auxiliaries children main,
  P.compile_fields base (map Q.observed_projection (Q.machine_fields projection)) fields = Some (auxiliaries, children) ->
  P.compile_node base (Q.abstract_row projection) (C.node op fields) = Some (auxiliaries ++ [main], base + length auxiliaries) ->
  P.machine_node_children main = children /\
  P.machine_node_canonicalize main = Q.main_canonicalize (Q.machine_fields projection).
Proof.
  intros base projection op fields auxiliaries children main Hfields Hnode.
  destruct (R.compiled_node_appends_its_main_root_after_every_auxiliary _ _ _ _ _ Hnode)
    as [actual_auxiliaries [actual_children [Hactual [Hsuffix Hroot]]]].
  cbn [Q.abstract_row P.projection_fields C.node_fields] in Hactual.
  rewrite Hfields in Hactual. injection Hactual as Hauxiliaries Hchildren.
  subst actual_auxiliaries actual_children. apply app_inv_head in Hsuffix.
  injection Hsuffix as Hmain. subst main. split; reflexivity.
Qed.

Section ActualCaller.
Context {Grammar Bindings : Type} (context : Q.ProjectionContext Grammar Bindings).
Variables labels : list V.BorrowedRowLabels.
Variables sources : list Q.SourceNode.
Variables emitted : list P.MachineNode.
Variables roots : list nat.
Variables chunks : list A.SourceChunk.
Variables concrete : list E.NodeObservation.

Theorem every_source_caller_retains_its_actual_fields_and_future_main :
  forall source_index source,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  nth_error sources source_index = Some source ->
  exists declaration projection mapped_fields auxiliaries children blocks main observation,
    Q.SelectedProjectionRow context (fst source) declaration projection /\
    Forall2 (R.FieldReferencesMapped (R.SourceRoots (firstn source_index roots)))
      (C.node_fields (snd source)) mapped_fields /\
    M.FieldsMaterialization 0 (length (Q.signature_fields declaration))
      (length (A.chunk_nodes (firstn source_index chunks)))
      (Q.signature_fields declaration) (Q.machine_fields projection) mapped_fields auxiliaries children blocks /\
    nth_error roots source_index = Some (length (A.chunk_nodes (firstn source_index chunks)) + length auxiliaries) /\
    nth_error emitted (length (A.chunk_nodes (firstn source_index chunks)) + length auxiliaries) = Some main /\
    nth_error concrete (length (A.chunk_nodes (firstn source_index chunks)) + length auxiliaries) = Some observation /\
    P.machine_node_children main = children /\ U.observation_children observation = children /\
    snd observation = Q.main_canonicalize (Q.machine_fields projection).
Proof.
  intros source_index source Harena Hsource.
  pose proof Harena as [_ [Hchunk_count [_ [_ Hchunks]]]].
  assert (Hsource_bound : source_index < length chunks).
  { rewrite Hchunk_count. apply nth_error_Some. rewrite Hsource. discriminate. }
  destruct (E.bounded_positions_select_existing_nodes _ _ _ Hsource_bound) as [chunk Hchunk].
  destruct (Hchunks _ _ Hchunk) as [actual_source [root [Hactual_source [Hroot Hselected]]]].
  assert (actual_source = source) by congruence. subst actual_source.
  destruct Hselected as [declaration projection mapped_fields auxiliaries children blocks tokens segments main observation
    Hrow Hheader Hmapping Hfields Hpayload Hcompile Hmaterial Hsuffix Hconcrete Hroot_position].
  pose proof Hfields as [_ [_ [Hcompile_fields _]]].
  rewrite Hsuffix, Hroot_position in Hcompile.
  destruct (existing_node_compilation_retains_the_exact_parent_children_and_order
    _ _ _ _ _ _ _ Hcompile_fields Hcompile) as [Hchildren Horder].
  destruct (E.materialization_preserves_the_existing_node_shape _ _ _ _ _ Hmaterial) as [Hobserved_children Hobserved_order].
  assert (Hlocal_main : nth_error (fst chunk) (length auxiliaries) = Some main).
  { rewrite Hsuffix, nth_error_app2, Nat.sub_diag; [reflexivity|lia]. }
  pose proof (M.composed_field_observations_retain_every_emitted_node _ _ _ _ _ _ _ _ _ Hfields) as Hcounts.
  assert (Hlocal_observation : nth_error (snd chunk) (length auxiliaries) = Some observation).
  { rewrite Hconcrete, nth_error_app2 by lia.
    replace (length auxiliaries - length (M.block_observations blocks)) with 0 by lia. reflexivity. }
  destruct (A.source_and_local_offsets_select_the_same_arena_node_and_observation
    _ _ _ _ _ _ _ _ _ _ _ _ _ Harena Hchunk Hlocal_main Hlocal_observation) as [Hmain Hobservation].
  exists declaration, projection, mapped_fields, auxiliaries, children, blocks, main, observation.
  split; [exact Hrow|]. split; [exact Hmapping|]. split; [exact Hfields|].
  split; [now rewrite <- Hroot_position|]. split; [exact Hmain|]. split; [exact Hobservation|].
  split; [exact Hchildren|]. split; [unfold U.observation_children; congruence|congruence].
Qed.

Theorem successful_callers_derive_numeric_parent_bounds_from_the_future_main :
  forall limits allocations position before main_position observation (pending : list nat) additional,
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete ->
  position <= main_position -> nth_error concrete main_position = Some observation ->
  length pending + additional <= U.observation_child_count observation ->
  length pending + additional <= U.word_ceiling limits /\
  U.used_children before + (length pending + additional) <= U.word_ceiling limits /\
  U.used_children before + (length pending + additional) <= U.projected_child_limit limits.
Proof.
  intros limits allocations position before main_position observation pending additional Hprefix Hbounds Horder Hmain Hpending.
  destruct (V.successful_resource_annotations_preserve_exact_prefixes_and_counters
    _ _ _ _ _ _ _ _ _ _ _ _ _ Hprefix) as [Hnodes [_ [Hused _]]].
  rewrite Hnodes in Hused.
  pose proof (a_future_main_node_bounds_pending_children_without_charging_them _ _ _ _ Horder Hmain) as Htotal.
  pose proof (V.bounded_child_word _ _ Hbounds).
  pose proof (V.bounded_child_limit _ _ Hbounds). repeat split; lia.
Qed.

Theorem source_field_blocks_supply_the_actual_parent_reservation_bounds :
  forall limits allocations base schemas observations fields nodes children blocks index block before observation,
  M.FieldsMaterialization 0 (length schemas) base schemas observations fields nodes children blocks ->
  nth_error blocks index = Some block ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
    (base + length (M.block_nodes (firstn index blocks))) before ->
  V.ArenaBounds limits concrete ->
  nth_error concrete (base + length nodes) = Some observation ->
  U.observation_children observation = children ->
  length (M.block_children (firstn index blocks)) + length (P.compiled_parent_children (fst block)) <= U.word_ceiling limits /\
  U.used_children before + (length (M.block_children (firstn index blocks)) + length (P.compiled_parent_children (fst block))) <= U.word_ceiling limits /\
  U.used_children before + (length (M.block_children (firstn index blocks)) + length (P.compiled_parent_children (fst block))) <= U.projected_child_limit limits.
Proof.
  intros limits allocations base schemas observations fields nodes children blocks index block before observation
    Hfields Hblock Hprefix Hbounds Hmain Hchildren.
  eapply successful_callers_derive_numeric_parent_bounds_from_the_future_main
    with (main_position := base + length nodes) (observation := observation); eauto.
  - eapply every_caller_auxiliary_prefix_precedes_the_same_main_node; eauto.
  - unfold U.observation_child_count. rewrite Hchildren.
    eapply every_pending_parent_append_is_part_of_the_same_main_children; eauto.
Qed.

Theorem actual_source_callers_have_parent_bounds_without_an_assumed_future_main :
  forall source_index source,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  nth_error sources source_index = Some source ->
  exists declaration projection mapped_fields nodes children blocks,
    Q.SelectedProjectionRow context (fst source) declaration projection /\
    Forall2 (R.FieldReferencesMapped (R.SourceRoots (firstn source_index roots)))
      (C.node_fields (snd source)) mapped_fields /\
    M.FieldsMaterialization 0 (length (Q.signature_fields declaration))
      (length (A.chunk_nodes (firstn source_index chunks)))
      (Q.signature_fields declaration) (Q.machine_fields projection) mapped_fields nodes children blocks /\
    forall limits allocations index block before,
      nth_error blocks index = Some block ->
      V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
        (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn index blocks))) before ->
      V.ArenaBounds limits concrete ->
      length (M.block_children (firstn index blocks)) + length (P.compiled_parent_children (fst block)) <= U.word_ceiling limits /\
      U.used_children before + (length (M.block_children (firstn index blocks)) + length (P.compiled_parent_children (fst block))) <= U.word_ceiling limits /\
      U.used_children before + (length (M.block_children (firstn index blocks)) + length (P.compiled_parent_children (fst block))) <= U.projected_child_limit limits.
Proof.
  intros source_index source Harena Hsource.
  destruct (every_source_caller_retains_its_actual_fields_and_future_main _ _ Harena Hsource)
    as [declaration [projection [mapped_fields [nodes [children [blocks [main [observation
      [Hrow [Hmapping [Hfields [Hroot [Hmain [Hobservation [Hchildren [Hobserved_children Horder]]]]]]]]]]]]]]]].
  exists declaration, projection, mapped_fields, nodes, children, blocks.
  split; [exact Hrow|]. split; [exact Hmapping|]. split; [exact Hfields|].
  intros limits allocations index block before Hblock Hprefix Hbounds.
  eapply source_field_blocks_supply_the_actual_parent_reservation_bounds; eauto.
Qed.

Theorem the_actual_inline_parent_reservation_needs_only_its_reached_allocation :
  forall limits allocations allocate source_index base schemas observations fields nodes children blocks index block before
    schema observation field main_observation,
  M.FieldsMaterialization 0 (length schemas) base schemas observations fields nodes children blocks ->
  nth_error blocks index = Some block ->
  nth_error schemas index = Some schema -> nth_error observations index = Some observation ->
  nth_error fields index = Some field -> U.inline_projection (Q.observed_projection observation) = true ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
    (base + length (M.block_nodes (firstn index blocks))) before ->
  V.ArenaBounds limits concrete ->
  nth_error concrete (base + length nodes) = Some main_observation ->
  U.observation_children main_observation = children ->
  allocate (N.InlineParent source_index index) (length children) = true ->
  U.inline_additional_children (Q.observed_projection observation) field = Some (length children) /\
  N.prepare_inline_parent limits allocate source_index index (U.used_children before)
    (length (M.block_children (firstn index blocks))) (length (P.compiled_parent_children (fst block))) =
    N.local_observation [(N.InlineParent source_index index, length children)] (N.PreparationReady (length children)).
Proof.
  intros limits allocations allocate source_index base schemas observations fields nodes children blocks index block before
    schema observation field main_observation Hfields Hblock Hschema Hobservation Hfield Hinline Hprefix Hbounds Hmain Hchildren Hallocate.
  destruct (checked_inline_callers_start_with_no_pending_parent_children
    _ _ _ _ _ _ _ _ _ _ _ _ Hfields Hblock Hschema Hobservation Hfield Hinline)
    as [Hindex [Hblocks [Hpending [Hcontribution Hadditional]]]].
  pose proof (source_field_blocks_supply_the_actual_parent_reservation_bounds
    _ _ _ _ _ _ _ _ _ _ _ _ _ Hfields Hblock Hprefix Hbounds Hmain Hchildren) as Hnumeric.
  split; [exact Hadditional|].
  rewrite Hpending, <- Hcontribution in Hnumeric |- *. cbn [length Nat.add] in Hnumeric |- *.
  apply N.inline_parent_preparation_requires_only_its_actual_additional_allocation; tauto.
Qed.

End ActualCaller.

Lemma noninline_observations_leave_the_parent_ordered : forall observations,
  Forall (fun observation => U.inline_projection (Q.observed_projection observation) = false) observations ->
  Q.main_canonicalize observations = false.
Proof.
  intros [|observation [|next rest]] Hordinary; try reflexivity.
  inversion Hordinary as [|first later Hfirst Hlater]; subst.
  unfold Q.main_canonicalize. destruct (Q.observed_projection observation);
    cbn [U.inline_projection] in Hfirst; try discriminate; reflexivity.
Qed.

Lemma firstn_preserves_all_observation_constraints : forall (X : Type) (constraint : X -> Prop) values,
  Forall constraint values -> forall index, Forall constraint (firstn index values).
Proof.
  intros X constraint values H. induction H; intros [|index]; cbn; try constructor; auto.
Qed.

Theorem checked_nonsingleton_rows_keep_every_parent_prefix_ordered : forall schemas observations index,
  Q.FieldsCompatible 0 (length schemas) schemas observations -> length schemas <> 1 ->
  Q.main_canonicalize (firstn index observations) = false.
Proof.
  intros schemas observations index Hchecked Hwidth.
  apply noninline_observations_leave_the_parent_ordered, firstn_preserves_all_observation_constraints.
  eapply U.checked_fields_outside_a_singleton_row_are_noninline; eauto.
Qed.

Theorem a_checked_field_updates_only_its_admitted_parent_order : forall schemas observations index schema observation,
  Q.FieldsCompatible 0 (length schemas) schemas observations ->
  nth_error schemas index = Some schema -> nth_error observations index = Some observation ->
  Q.main_canonicalize (firstn (S index) observations) =
    if U.inline_projection (Q.observed_projection observation)
    then Q.observed_canonicalize observation else Q.main_canonicalize (firstn index observations).
Proof.
  intros schemas observations index schema observation Hchecked Hschema Hobservation.
  destruct (Q.every_checked_field_position_retains_its_exact_schema _ _ _ _ _ _ Hchecked Hschema)
    as [actual [Hactual [_ [_ [Hcompatible _]]]]].
  rewrite Hobservation in Hactual. injection Hactual as <-. cbn [Nat.add] in Hcompatible.
  pose proof (Q.checked_field_rosters_have_equal_lengths _ _ _ _ Hchecked) as Hlength.
  destruct (Nat.eq_dec (length schemas) 1) as [Hone|Hmany].
  - assert (Hindex : index = 0).
    { assert (index < length schemas) by (apply nth_error_Some; congruence). lia. }
    subst index. destruct observations as [|first rest]; [discriminate|].
    cbn in Hobservation. injection Hobservation as Hfirst. subst first.
    assert (Hrest : rest = []) by (destruct rest; cbn [length] in Hlength; [reflexivity|lia]).
    subst rest. cbn [firstn Q.main_canonicalize].
    destruct (Q.observed_projection observation) eqn:Hprojection; try reflexivity.
    cbn [U.inline_projection]. destruct schema; cbn [Q.SchemaCompatible] in Hcompatible; try contradiction.
    all: repeat match goal with key : option nat |- _ => destruct key end;
      cbn in Hcompatible; intuition congruence.
  - rewrite (checked_nonsingleton_rows_keep_every_parent_prefix_ordered _ _ (S index) Hchecked Hmany).
    rewrite (checked_nonsingleton_rows_keep_every_parent_prefix_ordered _ _ index Hchecked Hmany).
    destruct (U.inline_projection (Q.observed_projection observation)) eqn:Hinline; [|reflexivity].
    destruct (U.an_admitted_inline_projection_is_the_only_field _ _ _ _ _ Hcompatible Hinline). contradiction.
Qed.

Example a_zero_auxiliary_field_retains_repeated_parent_references :
  M.block_nodes (firstn 1 [(P.compiled_field [] [7;7], [])]) = [] /\
  M.block_children (firstn 1 [(P.compiled_field [] [7;7], [])]) = [7;7].
Proof. split; reflexivity. Qed.

Example canonical_collection_spines_do_not_change_ordinary_parent_order : forall kind template,
  Q.main_canonicalize [Q.field_observation (P.ProjectValueCollection kind template true) [] true] = false /\
  Q.main_canonicalize [Q.field_observation (P.ProjectInlineValueCollection kind) [] true] = true.
Proof. intros. split; reflexivity. Qed.

Example pathmap_parent_order_remains_ordered : forall empty set map pair,
  Q.main_canonicalize [Q.field_observation (P.ProjectInlinePathMap empty set map pair) [] false] = false.
Proof. reflexivity. Qed.

Example pending_children_succeed_at_the_exact_limit_and_fail_one_below :
  U.checked_parent_reservation (U.projection_limits 8 8 8 5 8 8 8) 2 0 3 true = U.ParentReserved 3 /\
  U.checked_parent_reservation (U.projection_limits 8 8 8 4 8 8 8) 2 0 3 true = U.ParentRefused U.ProjectedChildLimit.
Proof. split; reflexivity. Qed.

End RewriteProjectionParentComposition.
