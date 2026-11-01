From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionFieldCompletion.
Import ListNotations.
Module I := RewriteProjectionFieldCompletion.RewriteProjectionFieldCompletion.
Module H := RewriteProjectionFieldCompletion.H.
Module J := RewriteProjectionFieldCompletion.J.
Module L := RewriteProjectionFieldCompletion.L.
Module D := RewriteProjectionFieldCompletion.D.
Module T := RewriteProjectionFieldCompletion.T.
Module F := RewriteProjectionFieldCompletion.F.
Module N := RewriteProjectionFieldCompletion.N.
Module V := RewriteProjectionFieldCompletion.V.
Module U := RewriteProjectionFieldCompletion.U.
Module C := RewriteProjectionFieldCompletion.C.
Module M := RewriteProjectionFieldCompletion.M.
Module P := RewriteProjectionFieldCompletion.P.
Module R := RewriteProjectionFieldCompletion.R.
Module A := RewriteProjectionFieldCompletion.A.
Module E := RewriteProjectionFieldCompletion.E.
Module Q := RewriteProjectionFieldCompletion.Q.

Module RewriteProjectionFieldLoop.

Theorem successful_initial_parent_storage_retains_its_requested_lower_bound :
  forall ceiling allocate source fields granted,
  N.preparation_result (N.prepare_initial_parent ceiling allocate source fields) = N.PreparationReady granted ->
  U.initial_parent_capacity ceiling fields = Some granted /\
  granted = 2 * fields /\ granted <= ceiling /\ allocate (N.InitialParent source) granted = true.
Proof.
  intros ceiling allocate source fields granted Hready.
  unfold N.prepare_initial_parent in Hready.
  destruct (U.initial_parent_capacity ceiling fields) as [capacity|] eqn:Hcapacity; [|discriminate].
  apply N.a_successful_reservation_retains_the_exact_existing_value in Hready.
  destruct Hready as [Hallocate ->].
  pose proof (U.initial_parent_capacity_is_the_exact_checked_field_multiple _ _ _ Hcapacity) as [Hcount Hbound].
  split; [reflexivity|]. auto.
Qed.

Theorem successful_inline_parent_storage_retains_its_requested_lower_bound :
  forall limits allocate source field used current additional granted,
  N.preparation_result (N.prepare_inline_parent limits allocate source field used current additional) = N.PreparationReady granted ->
  granted = current + additional /\ allocate (N.InlineParent source field) additional = true.
Proof.
  intros limits allocate source field used current additional granted Hready.
  unfold N.prepare_inline_parent in Hready.
  destruct (U.checked_parent_reservation limits used current additional (allocate (N.InlineParent source field) additional))
    as [pending|error] eqn:Hreservation.
  - injection Hready as Hgranted. subst granted.
    pose proof (U.successful_parent_reservation_checks_pending_children_without_charging_them
      _ _ _ _ _ _ Hreservation). tauto.
  - destruct error; try discriminate.
    match goal with site : U.PushAllocation |- _ => destruct site end; discriminate.
Qed.

Theorem every_partial_parent_append_fits_the_completed_contribution_bound :
  forall (pending contribution : list nat) granted,
  length pending + length contribution <= granted ->
  forall count, length (pending ++ firstn count contribution) <= granted.
Proof.
  intros pending contribution granted Hbound count.
  rewrite length_app, length_firstn. pose proof (Nat.le_min_r count (length contribution)). lia.
Qed.

Theorem admitted_field_appends_fit_existing_initial_or_inline_storage :
  forall limits allocate source used initial base schemas observations fields nodes children blocks index block,
  M.FieldsMaterialization 0 (length schemas) base schemas observations fields nodes children blocks ->
  nth_error blocks index = Some block ->
  N.preparation_result (N.prepare_initial_parent (U.word_ceiling limits) allocate source (length fields)) =
    N.PreparationReady initial ->
  (forall schema observation field,
    nth_error schemas index = Some schema -> nth_error observations index = Some observation ->
    nth_error fields index = Some field -> U.inline_projection (Q.observed_projection observation) = true ->
    exists granted,
      N.preparation_result (N.prepare_inline_parent limits allocate source index used
        (length (M.block_children (firstn index blocks))) (length (P.compiled_parent_children (fst block)))) =
        N.PreparationReady granted) ->
  exists granted,
    (granted = initial \/
      N.preparation_result (N.prepare_inline_parent limits allocate source index used
        (length (M.block_children (firstn index blocks))) (length (P.compiled_parent_children (fst block)))) =
        N.PreparationReady granted) /\
    forall count,
      length (M.block_children (firstn index blocks) ++ firstn count (P.compiled_parent_children (fst block))) <= granted.
Proof.
  intros limits allocate source used initial base schemas observations fields nodes children blocks index block
    Hfields Hblock Hinitial Hinline_ready.
  destruct (successful_initial_parent_storage_retains_its_requested_lower_bound _ _ _ _ _ Hinitial)
    as [Hcapacity [Hinitial_count [Hinitial_bound Hallocate]]].
  pose proof (M.field_blocks_retain_all_four_source_roster_lengths _ _ _ _ _ _ _ _ _ Hfields) as Hlengths.
  pose proof Hfields as [Hcompatible [_ [Hcompile _]]].
  assert (Hfield_count : length fields = length schemas) by lia.
  destruct (U.every_admitted_row_has_the_existing_parent_capacity_strategy
    _ _ _ _ _ _ Hcompatible Hfield_count Hcompile) as [Hordinary|Hinline].
  - exists initial. split; [left; reflexivity|].
    apply every_partial_parent_append_fits_the_completed_contribution_bound.
    pose proof (T.every_pending_parent_append_is_part_of_the_same_main_children
      _ _ _ _ _ _ _ _ _ _ _ Hfields Hblock). lia.
  - destruct Hinline as (schema & observation & field & Hschemas & Hobservations & Hfield_roster & Hinline & Hadditional).
    subst schemas observations fields.
    assert (Hindex : index = 0).
    { assert (index < length blocks) by (apply nth_error_Some; rewrite Hblock; discriminate).
      cbn in Hlengths. lia. }
    subst index.
    destruct (Hinline_ready schema observation field eq_refl eq_refl eq_refl Hinline) as (granted & Hready).
    exists granted. split; [right; exact Hready|].
    apply every_partial_parent_append_fits_the_completed_contribution_bound.
    pose proof (proj1 (successful_inline_parent_storage_retains_its_requested_lower_bound
      _ _ _ _ _ _ _ _ Hready)). lia.
Qed.

Theorem completed_continuations_retain_their_successful_preparation :
  forall X (preparation : N.LocalObservation X) before continuation calls after,
  F.ContinueAfterPreparation preparation before continuation calls (F.FieldCompleted after) ->
  exists value, N.preparation_result preparation = N.PreparationReady value.
Proof. intros. inversion H; subst. eauto. Qed.

Theorem completed_pathmap_preparation_retains_the_actual_inline_reservation :
  forall limits allocate source field used current entries granted,
  N.preparation_result (N.prepare_pathmap_parent limits allocate source field used current entries) = N.PreparationReady granted ->
  N.preparation_result (N.prepare_inline_parent limits allocate source field used current (entries + 1)) = N.PreparationReady granted.
Proof.
  intros limits allocate source field used current entries granted Hready.
  unfold N.prepare_pathmap_parent in Hready.
  destruct (U.checked_add (U.word_ceiling limits) entries 1) as [additional|] eqn:Hadditional; [|discriminate].
  apply U.a_successful_checked_sum_is_exact_and_representable in Hadditional.
  destruct Hadditional as [-> Hbound]. exact Hready.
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

Inductive FieldsObserved allocate source_index (originals : list C.Field)
    (observations : list Q.FieldObservation) (blocks : list M.FieldBlock) base
    : nat -> U.BuilderState -> list nat -> bool -> option (list nat * bool) ->
      list N.PreparationCall -> F.FieldExit -> Prop :=
| fields_finished : forall before parent order,
    length observations = length originals -> length blocks = length originals ->
    FieldsObserved allocate source_index originals observations blocks base (length originals)
      before parent order (Some (parent, order)) [] (F.FieldCompleted before)
| fields_next : forall index original observation block before parent order contribution next_order
    field_calls after output later_calls result,
    nth_error originals index = Some original ->
    nth_error observations index = Some observation -> nth_error blocks index = Some block ->
    D.FieldPreparationObserved context labels sources emitted roots chunks concrete limits allocations
      allocate source_index index original observation (base + length (M.block_nodes (firstn index blocks)))
      before (length parent) order (Some (contribution, next_order)) field_calls (F.FieldCompleted after) ->
    FieldsObserved allocate source_index originals observations blocks base (S index)
      after (parent ++ contribution) next_order output later_calls result ->
    FieldsObserved allocate source_index originals observations blocks base index
      before parent order output (field_calls ++ later_calls) result
| fields_refused : forall index original observation block before parent order calls result,
    nth_error originals index = Some original ->
    nth_error observations index = Some observation -> nth_error blocks index = Some block ->
    D.FieldPreparationObserved context labels sources emitted roots chunks concrete limits allocations
      allocate source_index index original observation (base + length (M.block_nodes (firstn index blocks)))
      before (length parent) order None calls result ->
    (forall after, result <> F.FieldCompleted after) ->
    FieldsObserved allocate source_index originals observations blocks base index
      before parent order None calls result.

Theorem field_index_refusal_stops_the_loop_without_later_readiness :
  forall allocate source_index originals observations blocks base index original observation block before parent order,
  nth_error originals index = Some original ->
  nth_error observations index = Some observation -> nth_error blocks index = Some block ->
  U.index_ceiling limits < index ->
  FieldsObserved allocate source_index originals observations blocks base index before parent order None []
    (F.FieldPreparationRefused (N.PreparationFieldIndexFailure index) before).
Proof.
  intros. eapply fields_refused; try eassumption; [|intros; discriminate].
  apply D.field_index_refusal_prevents_dispatch_and_exposes_no_parent_output. assumption.
Qed.

Theorem a_refused_field_loop_never_exposes_a_completed_parent :
  forall allocate source_index originals observations blocks base index before parent order output calls result,
  FieldsObserved allocate source_index originals observations blocks base index before parent order output calls result ->
  (forall after, result <> F.FieldCompleted after) -> output = None.
Proof.
  intros allocate source_index originals observations blocks base index before parent order output calls result Hloop.
  induction Hloop; intros Hrefused; [exfalso; eapply Hrefused; reflexivity|eauto|reflexivity].
Qed.

Theorem successful_field_steps_compose_the_original_roster_in_order :
  forall allocate source_index originals schemas observations mapped_fields nodes children blocks base,
  M.FieldsMaterialization 0 (length schemas) base schemas observations mapped_fields nodes children blocks ->
  length originals = length mapped_fields ->
  (forall index original observation block before,
    nth_error originals index = Some original ->
    nth_error observations index = Some observation -> nth_error blocks index = Some block ->
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
      (base + length (M.block_nodes (firstn index blocks))) before ->
    exists calls after,
      D.FieldPreparationObserved context labels sources emitted roots chunks concrete limits allocations
        allocate source_index index original observation (base + length (M.block_nodes (firstn index blocks)))
        before (length (M.block_children (firstn index blocks))) (Q.main_canonicalize (firstn index observations))
        (Some (P.compiled_parent_children (fst block),
          D.completed_parent_order observation (Q.main_canonicalize (firstn index observations)))) calls (F.FieldCompleted after) /\
      V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
        (base + length (M.block_nodes (firstn index blocks)) + length (P.compiled_field_nodes (fst block))) after) ->
  forall remaining index before, length originals = index + remaining ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
    (base + length (M.block_nodes (firstn index blocks))) before ->
  exists calls after,
    FieldsObserved allocate source_index originals observations blocks base index before
      (M.block_children (firstn index blocks)) (Q.main_canonicalize (firstn index observations))
      (Some (M.block_children blocks, Q.main_canonicalize observations)) calls (F.FieldCompleted after) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
      (base + length (M.block_nodes blocks)) after.
Proof.
  intros allocate source_index originals schemas observations mapped_fields nodes children blocks base Hfields Hlength Hstep.
  pose proof (M.field_blocks_retain_all_four_source_roster_lengths _ _ _ _ _ _ _ _ _ Hfields) as Hlengths.
  pose proof Hfields as [Hcompatible [_ [_ [_ [_ [_ Hat]]]]]].
  induction remaining as [|remaining IH]; intros index before Hremaining Hprefix.
  - assert (Hblocks : firstn index blocks = blocks) by (apply firstn_all2; lia).
    assert (Hobservations : firstn index observations = observations) by (apply firstn_all2; lia).
    rewrite Hblocks in Hprefix. exists [], before. split; [|exact Hprefix].
    rewrite Hblocks, Hobservations. replace index with (length originals) by lia. constructor; lia.
  - assert (Horiginal_bound : index < length originals) by lia.
    assert (Hblock_bound : index < length blocks) by lia.
    destruct (E.bounded_positions_select_existing_nodes _ _ _ Horiginal_bound) as (original & Horiginal).
    destruct (E.bounded_positions_select_existing_nodes _ _ _ Hblock_bound) as (block & Hblock).
    destruct (Hat _ _ Hblock) as (schema & observation & mapped & Hschema & Hobservation & Hmapped & Hcompiled_prefix & Hcompile & Hmaterial).
    destruct (Hstep index original observation block before Horiginal Hobservation Hblock Hprefix)
      as (field_calls & after_field & Hfield & Hafter_field).
    pose proof (D.a_successful_dispatch_retains_the_existing_next_parent_order
      _ _ _ _ _ Hcompatible Hschema Hobservation) as Horder.
    rewrite Horder in Hfield.
    destruct (T.a_completed_field_extends_both_exact_caller_prefixes _ _ _ Hblock) as [Hnodes Hchildren].
    assert (Hnext : V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
      (base + length (M.block_nodes (firstn (S index) blocks))) after_field).
    { rewrite Hnodes, length_app. replace (base + (length (M.block_nodes (firstn index blocks)) +
        length (P.compiled_field_nodes (fst block)))) with
        (base + length (M.block_nodes (firstn index blocks)) + length (P.compiled_field_nodes (fst block))) by lia.
      exact Hafter_field. }
    assert (Hnext_length : length originals = S index + remaining) by lia.
    destruct (IH (S index) after_field Hnext_length Hnext) as (later_calls & after & Hlater & Hafter).
    exists (field_calls ++ later_calls), after. split; [|exact Hafter].
    eapply fields_next; [exact Horiginal|exact Hobservation|exact Hblock|exact Hfield|].
    now rewrite <- Hchildren.
Qed.

Theorem actual_source_callers_complete_the_original_field_loop :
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
      (forall index original observation block,
        nth_error (C.node_fields (snd source)) index = Some original ->
        nth_error (Q.machine_fields projection) index = Some observation -> nth_error blocks index = Some block ->
        index <= U.index_ceiling limits /\
        I.FieldHelpersReady allocate source_index index original (Q.observed_projection observation) /\
        I.FieldPushesReady context labels sources roots chunks allocations
          (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn index blocks))) (fst block)) ->
      exists calls after,
        FieldsObserved allocate source_index (C.node_fields (snd source)) (Q.machine_fields projection) blocks
          (length (A.chunk_nodes (firstn source_index chunks))) 0 before [] false
          (Some (children, Q.main_canonicalize (Q.machine_fields projection))) calls (F.FieldCompleted after) /\
        V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
          (length (A.chunk_nodes (firstn source_index chunks)) + length nodes) after.
Proof.
  intros source_index source Harena Hlabels Hsource.
  destruct (I.actual_source_callers_complete_each_field_without_assuming_helper_success
    context labels sources emitted roots chunks concrete limits allocations source_index source Harena Hlabels Hsource)
    as (declaration & projection & mapped_fields & nodes & children & blocks & Hrow & Hmapping & Hfields & Hstep).
  exists declaration, projection, mapped_fields, nodes, children, blocks.
  split; [exact Hrow|]. split; [exact Hmapping|]. split; [exact Hfields|].
  intros allocate before Hprefix Hbounds Hready.
  pose proof (E.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hmapping) as Hlength.
  assert (Hsteps : forall index original observation block state,
    nth_error (C.node_fields (snd source)) index = Some original ->
    nth_error (Q.machine_fields projection) index = Some observation -> nth_error blocks index = Some block ->
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
      (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn index blocks))) state ->
    exists calls after,
      D.FieldPreparationObserved context labels sources emitted roots chunks concrete limits allocations
        allocate source_index index original observation
        (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn index blocks)))
        state (length (M.block_children (firstn index blocks))) (Q.main_canonicalize (firstn index (Q.machine_fields projection)))
        (Some (P.compiled_parent_children (fst block),
          D.completed_parent_order observation (Q.main_canonicalize (firstn index (Q.machine_fields projection))))) calls (F.FieldCompleted after) /\
      V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
        (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn index blocks)) +
          length (P.compiled_field_nodes (fst block))) after).
  { intros index original observation block state Horiginal Hobservation Hblock Hstate.
    destruct (Hready index original observation block Horiginal Hobservation Hblock) as [Hindex [Hhelpers Hpushes]].
    exact (Hstep index block original observation allocate state (Q.main_canonicalize (firstn index (Q.machine_fields projection)))
      Hblock Horiginal Hobservation Hstate Hbounds Hindex Hhelpers Hpushes). }
  assert (Hinitial : V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
    (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn 0 blocks))) before).
  { cbn. now rewrite Nat.add_0_r. }
  destruct (successful_field_steps_compose_the_original_roster_in_order allocate source_index
    (C.node_fields (snd source)) (Q.signature_fields declaration) (Q.machine_fields projection) mapped_fields
    nodes children blocks (length (A.chunk_nodes (firstn source_index chunks))) Hfields Hlength Hsteps
    (length (C.node_fields (snd source))) 0 before eq_refl Hinitial) as (calls & after & Hloop & Hafter).
  destruct (M.field_blocks_retain_exact_ordered_outputs _ _ _ _ _ _ _ _ _ Hfields) as [Hnodes Hchildren].
  exists calls, after. rewrite Hnodes, Hchildren. split; assumption.
Qed.

Theorem completed_inline_dispatch_retains_its_actual_parent_reservation :
  forall allocate source_index field_index position before current original projection contribution calls after,
  U.inline_projection projection = true ->
  D.FieldDispatchObserved context labels sources emitted roots chunks concrete limits allocations
    allocate source_index field_index position before current original projection contribution calls (F.FieldCompleted after) ->
  exists additional granted,
    U.inline_additional_children projection original = Some additional /\
    N.preparation_result (N.prepare_inline_parent limits allocate source_index field_index
      (U.used_children before) current additional) = N.PreparationReady granted.
Proof.
  intros allocate source_index field_index position before current original projection contribution calls after Hinline Hdispatch.
  inversion Hdispatch; subst; cbn [U.inline_projection] in Hinline; try discriminate.
  - match goal with Hpayload : L.PayloadLeafObserved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct Hpayload as [Hleaf Hpayload]
    end.
    destruct projection; cbn [U.inline_projection] in Hinline; try discriminate;
      match goal with Hrole : E.FieldRole _ _ _ _ _ _ |- _ => inversion Hrole; subst end; inversion Hleaf.
  - match goal with Hvector : L.VectorFieldInput _ _ _ |- _ => inversion Hvector; subst end; discriminate.
  - match goal with Hexecute : context [J.InlinePairObserved] |- _ =>
      unfold J.InlinePairObserved in Hexecute;
      destruct (completed_continuations_retain_their_successful_preparation _ _ _ _ _ _ Hexecute) as [granted Hready]
    end.
    do 2 eexists. split; [reflexivity|exact Hready].
  - match goal with Hexecute : context [J.InlineValueObserved] |- _ =>
      unfold J.InlineValueObserved in Hexecute;
      destruct (completed_continuations_retain_their_successful_preparation _ _ _ _ _ _ Hexecute) as [granted Hready]
    end.
    do 2 eexists. split; [reflexivity|exact Hready].
  - match goal with Hexecute : context [H.PathMapObserved] |- _ =>
      unfold H.PathMapObserved, H.PathMapModeObserved in Hexecute;
      destruct (completed_continuations_retain_their_successful_preparation _ _ _ _ _ _ Hexecute) as [granted Hready]
    end.
    eexists; exists granted. split; [reflexivity|].
    replace (S (length entries)) with (length entries + 1) by lia.
    eapply completed_pathmap_preparation_retains_the_actual_inline_reservation. exact Hready.
Qed.

Theorem completed_actual_fields_supply_their_own_append_storage :
  forall allocate source_index fields schemas observations nodes children blocks base index block
    original mapped observation before order next_order calls after initial,
  M.FieldsMaterialization 0 (length schemas) base schemas observations fields nodes children blocks ->
  nth_error blocks index = Some block -> nth_error observations index = Some observation ->
  R.FieldReferencesMapped (R.SourceRoots (firstn source_index roots)) original mapped ->
  P.compile_field (base + length (M.block_nodes (firstn index blocks))) (Q.observed_projection observation) mapped = Some (fst block) ->
  N.preparation_result (N.prepare_initial_parent (U.word_ceiling limits) allocate source_index (length fields)) = N.PreparationReady initial ->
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
Proof.
  intros allocate source_index fields schemas observations nodes children blocks base index block
    original mapped observation before order next_order calls after initial Hfields Hblock Hobservation Hmapping Hcompile Hinitial Hcomplete.
  destruct (D.completed_field_preparation_retains_the_actual_source_selection
    context labels sources emitted roots chunks concrete limits allocations allocate source_index index original observation
    (base + length (M.block_nodes (firstn index blocks))) before (length (M.block_children (firstn index blocks))) order
    (Some (P.compiled_parent_children (fst block), next_order)) calls after Hcomplete)
    as [Hindex [Hselection [contribution [Houtput Hdispatch]]]].
  eapply admitted_field_appends_fit_existing_initial_or_inline_storage; [exact Hfields|exact Hblock|exact Hinitial|].
  intros schema selected field Hschema Hselected Hfield Hinline.
  assert (selected = observation) by congruence. subst selected.
  destruct (completed_inline_dispatch_retains_its_actual_parent_reservation
    allocate source_index index (base + length (M.block_nodes (firstn index blocks))) before
    (length (M.block_children (firstn index blocks))) original (Q.observed_projection observation)
    contribution calls after Hinline Hdispatch) as (additional & granted & Hadditional & Hready).
  pose proof (I.compiled_inline_parent_counts_come_from_original_entries _ _ _ _ _ _ Hmapping Hinline Hcompile) as Hcount.
  assert (additional = length (P.compiled_parent_children (fst block))) by congruence. subst additional.
  exists granted. exact Hready.
Qed.

End ExistingArena.
End RewriteProjectionFieldLoop.
