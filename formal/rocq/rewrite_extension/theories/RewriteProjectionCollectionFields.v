From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionPairPreparation.
Import ListNotations.
Module K := RewriteProjectionPairPreparation.RewriteProjectionPairPreparation.
Module L := RewriteProjectionPairPreparation.L.
Module F := RewriteProjectionPairPreparation.F.
Module N := RewriteProjectionPairPreparation.N.
Module V := RewriteProjectionPairPreparation.V.
Module U := RewriteProjectionPairPreparation.U.
Module B := RewriteProjectionPairPreparation.B.
Module C := RewriteProjectionPairPreparation.C.
Module M := RewriteProjectionPairPreparation.M.
Module P := RewriteProjectionPairPreparation.P.
Module R := RewriteProjectionPairPreparation.R.
Module A := RewriteProjectionPairPreparation.A.
Module E := RewriteProjectionPairPreparation.E.
Module Q := RewriteProjectionPairPreparation.Q.

Module RewriteProjectionCollectionFields.

Definition CollectionPair (entry : C.CollectionEntry) key value := entry = C.CollectionKeyValue key value.

Theorem original_pair_shapes_follow_from_the_existing_compiler :
  forall resolve original mapped base template nodes entry_roots,
  Forall2 (R.CollectionEntryMapped resolve) original mapped ->
  P.compile_pair_entries base template mapped = Some (nodes, entry_roots) ->
  Forall (fun entry => exists key value, CollectionPair entry key value) original.
Proof.
  intros resolve original mapped base template nodes entry_roots Hmapping.
  revert base nodes entry_roots. induction Hmapping; intros base nodes entry_roots Hcompile; [constructor|].
  inversion H; subst; cbn [P.compile_pair_entries] in Hcompile; [discriminate|].
  destruct (P.compile_pair_entries (S base) template l') as [[later_nodes later_roots]|] eqn:Hlater; [|discriminate].
  constructor; [do 2 eexists; reflexivity|]. eapply IHHmapping. exact Hlater.
Qed.

Theorem a_pair_collection_compiles_its_exact_original_entry_count_and_final_spine :
  forall resolve kind entries mapped base spine pair order compiled,
  R.FieldReferencesMapped resolve (C.CollectionRefs kind entries) mapped ->
  P.compile_field base (P.ProjectPairCollection kind spine pair order) mapped = Some compiled ->
  exists pair_nodes,
    length pair_nodes = length entries /\
    P.compiled_field_nodes compiled = pair_nodes ++ [P.machine_node spine (seq base (length entries)) order] /\
    P.compiled_parent_children compiled = [base + length entries] /\
    Forall (fun entry => exists key value, CollectionPair entry key value) entries.
Proof.
  intros resolve kind entries mapped base spine pair order compiled Hmapping Hcompile.
  inversion Hmapping; subst. cbn [P.compile_field] in Hcompile. rewrite Nat.eqb_refl in Hcompile.
  destruct (P.compile_pair_entries base pair targets) as [[nodes entry_roots]|] eqn:Hpairs; [|discriminate].
  injection Hcompile as <-.
  destruct (E.existing_pair_compilation_preserves_each_entry_and_root _ _ _ _ _ Hpairs) as [Hnodes [Hroots Hentries]].
  match goal with Hentries_mapped : Forall2 (R.CollectionEntryMapped resolve) entries targets |- _ =>
    pose proof (E.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hentries_mapped) as Hlength end.
  exists nodes. cbn [P.compiled_field_nodes P.compiled_parent_children].
  split; [lia|]. split; [now rewrite Hroots, <- Hlength|]. split; [f_equal; lia|].
  eapply original_pair_shapes_follow_from_the_existing_compiler; eauto.
Qed.

Theorem collection_field_roles_have_no_dynamic_payload : forall projection kind entries offset slot tokens segments,
  E.FieldRole projection (C.CollectionRefs kind entries) offset slot tokens segments -> tokens = [] /\ segments = [].
Proof. intros. inversion H; auto. Qed.

Theorem inline_pair_compilation_retains_the_original_count_and_returned_roots :
  forall resolve kind entries mapped base pair compiled,
  R.FieldReferencesMapped resolve (C.CollectionRefs kind entries) mapped ->
  P.compile_field base (P.ProjectInlinePairCollection kind pair) mapped = Some compiled ->
  length (P.compiled_field_nodes compiled) = length entries /\
  P.compiled_parent_children compiled = seq base (length entries) /\
  Forall (fun entry => exists key value, CollectionPair entry key value) entries.
Proof.
  intros resolve kind entries mapped base pair compiled Hmapping Hcompile.
  inversion Hmapping; subst. cbn [P.compile_field] in Hcompile. rewrite Nat.eqb_refl in Hcompile.
  destruct (P.compile_pair_entries base pair targets) as [[nodes entry_roots]|] eqn:Hpairs; [|discriminate].
  injection Hcompile as <-.
  destruct (E.existing_pair_compilation_preserves_each_entry_and_root _ _ _ _ _ Hpairs) as [Hnodes [Hroots Hentries]].
  match goal with Hentries_mapped : Forall2 (R.CollectionEntryMapped resolve) entries targets |- _ =>
    pose proof (E.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hentries_mapped) as Hlength end.
  cbn [P.compiled_field_nodes P.compiled_parent_children].
  split; [lia|]. split; [now rewrite Hroots, <- Hlength|].
  eapply original_pair_shapes_follow_from_the_existing_compiler; eauto.
Qed.

Definition CollectionValue (entry : C.CollectionEntry) reference := entry = C.CollectionValue reference.

Theorem compiled_values_retain_every_original_direct_reference :
  forall resolve original mapped,
  Forall2 (R.CollectionEntryMapped resolve) original mapped ->
  forall references, P.value_references mapped = Some references ->
  Forall2 (fun entry target => exists reference, CollectionValue entry reference /\ resolve reference = Some target)
    original references.
Proof.
  intros resolve original mapped Hmapping. induction Hmapping; intros references Hreferences.
  - injection Hreferences as <-. constructor.
  - inversion H; subst; cbn [P.value_references] in Hreferences; [|discriminate].
    destruct (P.value_references l') as [later|] eqn:Hlater; [|discriminate].
    injection Hreferences as <-. constructor; [eexists; split; [reflexivity|eassumption]|].
    apply IHHmapping. reflexivity.
Qed.

Inductive DirectEntriesObserved {Entry : Type} (is_value : Entry -> nat -> Prop) prior_roots
    : list Entry -> U.BuilderState ->
      (list nat -> list N.PreparationCall -> F.FieldExit -> Prop) ->
      list N.PreparationCall -> F.FieldExit -> Prop :=
| direct_entries_done : forall before continuation calls result,
    continuation [] calls result -> DirectEntriesObserved is_value prior_roots [] before continuation calls result
| direct_entries_next : forall entry rest reference before continuation calls result,
    is_value entry reference ->
    F.ContinueAfterPreparation (N.prepare_direct_reference prior_roots reference) before
      (fun target => DirectEntriesObserved is_value prior_roots rest before
        (fun later => continuation (target :: later))) calls result ->
    DirectEntriesObserved is_value prior_roots (entry :: rest) before continuation calls result.

Theorem original_direct_entries_preserve_order_without_child_storage :
  forall Entry (is_value : Entry -> nat -> Prop) prior_roots entries targets,
  Forall2 (fun entry target => exists reference, is_value entry reference /\ R.SourceRoots prior_roots reference = Some target)
    entries targets ->
  forall before continuation calls result, continuation targets calls result ->
  DirectEntriesObserved is_value prior_roots entries before continuation calls result.
Proof.
  intros Entry is_value prior_roots entries targets Hmapping. induction Hmapping; intros before continuation calls result Hlater.
  - constructor. exact Hlater.
  - destruct H as (reference & Hentry & Htarget). apply direct_entries_next with (reference := reference); [exact Hentry|].
    rewrite (N.direct_reference_preparation_retains_the_exact_existing_mapping _ _ _ Htarget).
    apply F.continue_after_preparation with (value := y) (later_calls := calls); [reflexivity|].
    apply IHHmapping. exact Hlater.
Qed.

Theorem a_missing_direct_entry_prevents_the_remaining_entries :
  forall Entry (is_value : Entry -> nat -> Prop) prior_roots entry rest reference before continuation,
  is_value entry reference -> R.SourceRoots prior_roots reference = None ->
  DirectEntriesObserved is_value prior_roots (entry :: rest) before continuation []
    (F.FieldPreparationRefused (N.PreparationReferenceFailure reference) before).
Proof.
  intros. apply direct_entries_next with (reference := reference); [exact H|].
  apply F.stop_after_preparation. unfold N.prepare_direct_reference. now rewrite H0.
Qed.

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

Theorem every_original_source_field_has_its_actual_compilation_and_auxiliary_sites :
  forall source_index source field_index original,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  nth_error sources source_index = Some source ->
  nth_error (C.node_fields (snd source)) field_index = Some original ->
  exists base schema observation mapped compiled,
    Q.FieldCompatible field_index (length (C.node_fields (snd source))) schema observation /\
    E.FieldPayloadFits schema original /\
    R.FieldReferencesMapped (R.SourceRoots (firstn source_index roots)) original mapped /\
    L.SourceFieldProjectionAt context sources source_index field_index (Q.observed_projection observation) /\
    P.compile_field base (Q.observed_projection observation) mapped = Some compiled /\
    forall local node, nth_error (P.compiled_field_nodes compiled) local = Some node ->
      exists observed, L.SourceAuxiliaryAt context sources roots chunks source_index field_index local original
        (base + local) node observed.
Proof.
  intros source_index source field_index original Harena Hsource Horiginal.
  pose proof Harena as [_ [Hchunk_count [_ [_ Hchunks]]]].
  assert (Hsource_bound : source_index < length chunks).
  { rewrite Hchunk_count. apply nth_error_Some. rewrite Hsource. discriminate. }
  destruct (E.bounded_positions_select_existing_nodes _ _ _ Hsource_bound) as (chunk & Hchunk).
  destruct (Hchunks _ _ Hchunk) as (actual_source & root & Hactual_source & Hroot & Hselected).
  assert (actual_source = source) by congruence. subst actual_source.
  destruct Hselected as [declaration projection mapped_fields auxiliaries children blocks tokens segments main main_observation
    Hrow Hheader Hmapping Hfields Hpayload Hcompile_node Hmain Hsuffix Hconcrete Hroot_position].
  pose proof (E.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hmapping) as Hmapping_length.
  pose proof Hfields as [Hcompatible [Hfits [_ [Hblock_count [_ [_ Hat]]]]]].
  assert (Hfield_bound : field_index < length blocks).
  { rewrite Hblock_count, <- Hmapping_length. apply nth_error_Some. rewrite Horiginal. discriminate. }
  destruct (E.bounded_positions_select_existing_nodes _ _ _ Hfield_bound) as (block & Hblock).
  destruct (F.field_entry_retains_original_inputs_even_without_auxiliary_nodes
    (firstn source_index roots) (length (A.chunk_nodes (firstn source_index chunks)))
    (Q.signature_fields declaration) (Q.machine_fields projection)
    (C.node_fields (snd source)) mapped_fields blocks field_index block original Hmapping Horiginal (Hat _ _ Hblock))
    as (schema & observation & mapped & Hschema & Hobservation & Hmapped & Htransport & Hprefix & Hcompile & Hmaterial).
  destruct (Q.every_checked_field_position_retains_its_exact_schema _ _ _ _ _ _ Hcompatible Hschema)
    as (actual_observation & Hactual_observation & Hfield_compatible).
  assert (actual_observation = observation) by congruence. subst actual_observation.
  pose proof (E.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hfits) as Hschema_length.
  assert (Hfield_fits : E.FieldPayloadFits schema original).
  { apply (proj2 (E.source_reference_transport_preserves_payload_admission _ _ _ _ Htransport)).
    exact (A.ordered_related_rosters_retain_both_lookups _ _ _ _ _ Hfits field_index schema mapped Hschema Hmapped). }
  exists (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn field_index blocks))),
    schema, observation, mapped, (fst block).
  split.
  - replace (length (C.node_fields (snd source))) with (length (Q.signature_fields declaration)) by lia.
    exact Hfield_compatible.
  - split; [exact Hfield_fits|]. split; [exact Htransport|]. split.
    + exists source, declaration, projection, observation. auto.
    + split; [exact Hcompile|].
      intros local node Hlocal.
      pose proof (E.field_materialization_has_exactly_one_observation_per_existing_node _ _ _ _ _ Hmaterial) as Hcounts.
      assert (Hlocal_bound : local < length (snd block)).
      { rewrite Hcounts. apply nth_error_Some. rewrite Hlocal. discriminate. }
      destruct (E.bounded_positions_select_existing_nodes _ _ _ Hlocal_bound) as (observed & Hobserved).
      destruct (M.field_and_local_offsets_select_the_same_global_node_and_observation
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfields Hblock Hlocal Hobserved) as [Hglobal_node Hglobal_observed].
      pose proof (M.composed_field_observations_retain_every_emitted_node _ _ _ _ _ _ _ _ _ Hfields) as Hglobal_counts.
      assert (Hglobal_bound : length (M.block_nodes (firstn field_index blocks)) + local < length auxiliaries).
      { apply nth_error_Some. rewrite Hglobal_node. discriminate. }
      destruct (A.each_field_observation_retains_the_exact_local_source_origin _ _ _ _ _ _ _ _ Hmaterial Hlocal Hobserved)
        as (template & local_tokens & local_segments & Horigin & Hnode_material).
      exists observed. exists source, chunk, (length (M.block_nodes (firstn field_index blocks)) + local), root.
      split; [exact Hsource|]. split; [exact Hchunk|]. split; [exact Hroot|]. split; [lia|]. split.
      * rewrite Hsuffix, nth_error_app1 by exact Hglobal_bound. exact Hglobal_node.
      * split.
        -- rewrite Hconcrete, nth_error_app1 by lia. exact Hglobal_observed.
        -- split; [lia|]. split; [exact Horiginal|].
           exists declaration, projection. split; [exact Hrow|]. split; [exact Hheader|].
           exists original, schema, observation, template, local_tokens, local_segments,
             mapped_fields, mapped, (M.block_nodes (firstn field_index blocks)),
             (M.block_children (firstn field_index blocks)), (fst block).
           split; [exact Horiginal|]. split; [exact Hschema|]. split; [exact Hobservation|].
           split; [exact Horigin|]. split; [exact Hnode_material|]. split; [exact Hmapping|].
           split; [exact Hmapped|]. split; [exact Hprefix|]. split; [exact Hcompile|].
           split; [exact Hlocal|reflexivity].
Qed.

Definition PairCollectionObserved allocate source field prior_roots entries position before returned_children calls result :=
  F.ContinueAfterPreparation (N.observe_reservation allocate (N.PairRoots source field) (length entries) tt) before
    (fun _ => K.PairEntriesObserved context labels sources emitted roots chunks concrete limits allocations
      CollectionPair allocate source field prior_roots 0 position entries before
      (fun pair_roots after_pairs =>
        F.ContinueAfterExistingPush context labels sources emitted roots chunks concrete limits allocations
          (position + length entries) [] pair_roots after_pairs
          (fun root after => L.CompleteField [root] returned_children after))) calls result.

Theorem pair_root_storage_refusal_prevents_every_entry_and_the_final_spine :
  forall allocate source field prior_roots entries position before returned_children,
  allocate (N.PairRoots source field) (length entries) = false ->
  PairCollectionObserved allocate source field prior_roots entries position before returned_children
    [(N.PairRoots source field, length entries)]
    (F.FieldPreparationRefused (N.PreparationAllocationFailure (N.PairRoots source field)) before).
Proof.
  intros. unfold PairCollectionObserved. apply F.stop_after_preparation.
  unfold N.observe_reservation. now rewrite H.
Qed.

Theorem an_existing_pair_collection_completes_with_one_root_reservation_and_its_final_spine :
  forall allocate source_index field_index kind entries mapped position spine pair order compiled before,
  R.FieldReferencesMapped (R.SourceRoots (firstn source_index roots)) (C.CollectionRefs kind entries) mapped ->
  L.SourceFieldProjectionAt context sources source_index field_index (P.ProjectPairCollection kind spine pair order) ->
  P.compile_field position (P.ProjectPairCollection kind spine pair order) mapped = Some compiled ->
  (forall local node, nth_error (P.compiled_field_nodes compiled) local = Some node ->
    exists observation, L.SourceAuxiliaryAt context sources roots chunks source_index field_index local
      (C.CollectionRefs kind entries) (position + local) node observation) ->
  A.ArenaMaterialization context sources emitted roots chunks concrete -> V.SourceLabelsCover context labels ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete ->
  allocate (N.PairRoots source_index field_index) (length entries) = true ->
  (forall entry, entry < length entries -> allocate (N.PairChildren source_index field_index entry) 2 = true) ->
  (forall offset node observation input, offset <= length entries ->
    V.AnnotationAt context labels sources roots chunks (position + offset) node observation input ->
    V.PushAllocationsReady (allocations (position + offset)) input) ->
  exists after,
    PairCollectionObserved allocate source_index field_index (firstn source_index roots) entries position before
      (P.compiled_parent_children compiled)
      ((N.PairRoots source_index field_index, length entries) ::
        map (fun entry => (N.PairChildren source_index field_index entry, 2)) (seq 0 (length entries)))
      (F.FieldCompleted after) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
      (position + length (P.compiled_field_nodes compiled)) after.
Proof.
  intros allocate source_index field_index kind entries mapped position spine pair order compiled before
    Hmapping Hselected Hcompile Hsource_sites Harena Hlabels Hprefix Hbounds Hroots_allocate Hpair_allocate Hpush_allocate.
  destruct (a_pair_collection_compiles_its_exact_original_entry_count_and_final_spine
    _ _ _ _ _ _ _ _ _ Hmapping Hcompile) as (pair_nodes & Hpair_count & Hnodes & Hparent & Hshape).
  assert (Hsites : forall offset original key value,
    nth_error entries offset = Some original -> CollectionPair original key value ->
    exists local field selected node observation,
      L.SourceAuxiliaryAt context sources roots chunks source_index field_index local field (position + offset) node observation /\
      L.SourceFieldProjectionAt context sources source_index field_index selected /\
      K.PairAuxiliaryInput selected field local (0 + offset) key value).
  { intros offset original key value Hentry Hpair. unfold CollectionPair in Hpair. subst original.
    assert (Hbound : offset < length (P.compiled_field_nodes compiled)).
    { rewrite Hnodes, length_app. assert (offset < length entries) by (apply nth_error_Some; rewrite Hentry; discriminate).
      cbn [length]. lia. }
    destruct (E.bounded_positions_select_existing_nodes _ _ _ Hbound) as (node & Hnode).
    destruct (Hsource_sites offset node Hnode) as (observation & Hsource).
    exists offset, (C.CollectionRefs kind entries), (P.ProjectPairCollection kind spine pair order), node, observation.
    split; [exact Hsource|]. split; [exact Hselected|]. constructor. exact Hentry. }
  destruct (K.source_bound_pair_entries_complete_in_original_order
    context labels sources emitted roots chunks concrete limits allocations
    C.CollectionEntry CollectionPair entries allocate source_index field_index 0 position before
    Hshape Hsites Harena Hlabels Hprefix Hbounds Hpair_allocate
    (fun offset node observation input Hoffset Hannotation =>
      Hpush_allocate offset node observation input (Nat.lt_le_incl _ _ Hoffset) Hannotation))
    as (after_pairs & Hpair_prefix & Hloop).
  assert (Hspine_node : nth_error (P.compiled_field_nodes compiled) (length entries) =
    Some (P.machine_node spine (seq position (length entries)) order)).
  { rewrite Hnodes, nth_error_app2 by lia. rewrite Hpair_count, Nat.sub_diag. reflexivity. }
  destruct (Hsource_sites (length entries) _ Hspine_node) as (spine_observation & Hspine_source).
  destruct (L.a_source_auxiliary_supplies_its_actual_push_and_original_payload
    context labels sources emitted roots chunks concrete source_index field_index (length entries)
    (C.CollectionRefs kind entries) (position + length entries)
    (P.machine_node spine (seq position (length entries)) order) spine_observation Hspine_source Harena Hlabels)
    as (input & actual_projection & slot & tokens & Hglobal_node & Hglobal_observation & Hannotation & Hrole & Hactual_projection).
  pose proof (proj2 (collection_field_roles_have_no_dynamic_payload _ _ _ _ _ _ _ Hrole)) as Hsegments.
  destruct (F.finite_bounds_and_actual_allocations_supply_the_existing_prepared_push
    context labels sources emitted roots chunks concrete limits allocations
    (position + length entries) _ spine_observation input after_pairs
    Hglobal_node Hglobal_observation Hannotation Hpair_prefix Hbounds
    (Hpush_allocate (length entries) _ _ _ (Nat.le_refl _) Hannotation)) as (after & Hpush).
  exists after. split.
  - unfold PairCollectionObserved, N.observe_reservation. rewrite Hroots_allocate. rewrite Hparent.
    apply F.continue_after_preparation with (value := tt)
      (later_calls := map (fun entry => (N.PairChildren source_index field_index entry, 2)) (seq 0 (length entries)));
      [reflexivity|].
    rewrite <- (app_nil_r (map (fun entry => (N.PairChildren source_index field_index entry, 2)) (seq 0 (length entries)))).
    apply Hloop.
    apply F.continue_after_existing_push with (index := position + length entries) (after := after).
    + rewrite <- Hsegments. exact Hpush.
    + unfold L.CompleteField. auto.
  - rewrite Hnodes, length_app, Hpair_count. cbn [length].
    replace (position + (length entries + 1)) with (S (position + length entries)) by lia.
    exact (proj2 (F.successful_prepared_push_extends_the_existing_global_prefix
      context labels sources emitted roots chunks concrete limits allocations
      (position + length entries) (V.push_segments input) (seq position (length entries))
      after_pairs (position + length entries) after Hpair_prefix Hpush)).
Qed.

Definition InlinePairObserved allocate source field prior_roots entries position before current returned_children calls result :=
  F.ContinueAfterPreparation
    (N.prepare_inline_parent limits allocate source field (U.used_children before) current (length entries)) before
    (fun _ => K.PairEntriesObserved context labels sources emitted roots chunks concrete limits allocations
      CollectionPair allocate source field prior_roots 0 position entries before
      (fun pair_roots after_pairs => L.CompleteField pair_roots returned_children after_pairs)) calls result.

Theorem inline_pair_reservation_failure_prevents_every_pair :
  forall allocate source field prior_roots entries position before current returned_children error,
  N.preparation_result
    (N.prepare_inline_parent limits allocate source field (U.used_children before) current (length entries)) =
      N.PreparationRefused error ->
  InlinePairObserved allocate source field prior_roots entries position before current returned_children
    (N.attempted_calls (N.prepare_inline_parent limits allocate source field (U.used_children before) current (length entries)))
    (F.FieldPreparationRefused error before).
Proof. intros. unfold InlinePairObserved. apply F.stop_after_preparation. exact H. Qed.

Theorem an_existing_inline_pair_field_reserves_its_parent_then_emits_only_pairs :
  forall allocate source_index source field_index kind entries mapped position pair compiled before current,
  nth_error sources source_index = Some source ->
  nth_error (C.node_fields (snd source)) field_index = Some (C.CollectionRefs kind entries) ->
  R.FieldReferencesMapped (R.SourceRoots (firstn source_index roots)) (C.CollectionRefs kind entries) mapped ->
  L.SourceFieldProjectionAt context sources source_index field_index (P.ProjectInlinePairCollection kind pair) ->
  P.compile_field position (P.ProjectInlinePairCollection kind pair) mapped = Some compiled ->
  (forall local node, nth_error (P.compiled_field_nodes compiled) local = Some node ->
    exists observation, L.SourceAuxiliaryAt context sources roots chunks source_index field_index local
      (C.CollectionRefs kind entries) (position + local) node observation) ->
  A.ArenaMaterialization context sources emitted roots chunks concrete -> V.SourceLabelsCover context labels ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete ->
  current + length entries <= U.word_ceiling limits ->
  U.used_children before + (current + length entries) <= U.word_ceiling limits ->
  U.used_children before + (current + length entries) <= U.projected_child_limit limits ->
  allocate (N.InlineParent source_index field_index) (length entries) = true ->
  (forall entry, entry < length entries -> allocate (N.PairChildren source_index field_index entry) 2 = true) ->
  (forall offset node observation input, offset < length entries ->
    V.AnnotationAt context labels sources roots chunks (position + offset) node observation input ->
    V.PushAllocationsReady (allocations (position + offset)) input) ->
  exists after,
    InlinePairObserved allocate source_index field_index (firstn source_index roots) entries position before current
      (P.compiled_parent_children compiled)
      ((N.InlineParent source_index field_index, length entries) ::
        map (fun entry => (N.PairChildren source_index field_index entry, 2)) (seq 0 (length entries)))
      (F.FieldCompleted after) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
      (position + length (P.compiled_field_nodes compiled)) after.
Proof.
  intros allocate source_index source field_index kind entries mapped position pair compiled before current
    Hsource_lookup Horiginal Hmapping Hselected Hcompile Hsource_sites Harena Hlabels Hprefix Hbounds
    Hpending Hword Hchild_limit Hparent_allocate Hpair_allocate Hpush_allocate.
  destruct (inline_pair_compilation_retains_the_original_count_and_returned_roots
    _ _ _ _ _ _ _ Hmapping Hcompile) as (Hcount & Hparent & Hshape).
  assert (Hsites : forall offset original key value,
    nth_error entries offset = Some original -> CollectionPair original key value ->
    exists local field selected node observation,
      L.SourceAuxiliaryAt context sources roots chunks source_index field_index local field (position + offset) node observation /\
      L.SourceFieldProjectionAt context sources source_index field_index selected /\
      K.PairAuxiliaryInput selected field local (0 + offset) key value).
  { intros offset original key value Hentry Hpair. unfold CollectionPair in Hpair. subst original.
    assert (Hbound : offset < length (P.compiled_field_nodes compiled)).
    { rewrite Hcount. apply nth_error_Some. rewrite Hentry. discriminate. }
    destruct (E.bounded_positions_select_existing_nodes _ _ _ Hbound) as (node & Hnode).
    destruct (Hsource_sites offset node Hnode) as (observation & Hsource).
    exists offset, (C.CollectionRefs kind entries), (P.ProjectInlinePairCollection kind pair), node, observation.
    split; [exact Hsource|]. split; [exact Hselected|]. constructor. exact Hentry. }
  destruct (K.source_bound_pair_entries_complete_in_original_order
    context labels sources emitted roots chunks concrete limits allocations
    C.CollectionEntry CollectionPair entries allocate source_index field_index 0 position before
    Hshape Hsites Harena Hlabels Hprefix Hbounds Hpair_allocate Hpush_allocate) as (after & Hafter & Hloop).
  exists after. split.
  - unfold InlinePairObserved.
    rewrite (N.inline_parent_preparation_requires_only_its_actual_additional_allocation
      limits allocate source_index field_index (U.used_children before) current (length entries)
      Hpending Hword Hchild_limit Hparent_allocate), Hparent.
    apply F.continue_after_preparation with (value := current + length entries)
      (later_calls := map (fun entry => (N.PairChildren source_index field_index entry, 2)) (seq 0 (length entries)));
      [reflexivity|].
    rewrite <- (app_nil_r (map (fun entry => (N.PairChildren source_index field_index entry, 2)) (seq 0 (length entries)))).
    apply Hloop. unfold L.CompleteField. auto.
  - now rewrite Hcount.
Qed.

Definition InlineValueObserved allocate source field prior_roots entries before current returned_children calls result :=
  F.ContinueAfterPreparation
    (N.prepare_inline_parent limits allocate source field (U.used_children before) current (length entries)) before
    (fun _ => DirectEntriesObserved CollectionValue prior_roots entries before
      (fun references => L.CompleteField references returned_children before)) calls result.

Theorem inline_value_reservation_failure_prevents_every_lookup :
  forall allocate source field prior_roots entries before current returned_children error,
  N.preparation_result
    (N.prepare_inline_parent limits allocate source field (U.used_children before) current (length entries)) =
      N.PreparationRefused error ->
  InlineValueObserved allocate source field prior_roots entries before current returned_children
    (N.attempted_calls (N.prepare_inline_parent limits allocate source field (U.used_children before) current (length entries)))
    (F.FieldPreparationRefused error before).
Proof. intros. unfold InlineValueObserved. apply F.stop_after_preparation. exact H. Qed.

Theorem an_existing_inline_value_field_reserves_only_the_parent_and_preserves_the_builder :
  forall allocate source_index source field kind entries mapped position compiled before current,
  nth_error sources source_index = Some source ->
  nth_error (C.node_fields (snd source)) field = Some (C.CollectionRefs kind entries) ->
  R.FieldReferencesMapped (R.SourceRoots (firstn source_index roots)) (C.CollectionRefs kind entries) mapped ->
  L.SourceFieldProjectionAt context sources source_index field (P.ProjectInlineValueCollection kind) ->
  P.compile_field position (P.ProjectInlineValueCollection kind) mapped = Some compiled ->
  current + length entries <= U.word_ceiling limits ->
  U.used_children before + (current + length entries) <= U.word_ceiling limits ->
  U.used_children before + (current + length entries) <= U.projected_child_limit limits ->
  allocate (N.InlineParent source_index field) (length entries) = true ->
  P.compiled_field_nodes compiled = [] /\
  InlineValueObserved allocate source_index field (firstn source_index roots) entries before current (P.compiled_parent_children compiled)
    [(N.InlineParent source_index field, length entries)] (F.FieldCompleted before).
Proof.
  intros allocate source_index source field kind entries mapped position compiled before current
    Hsource Horiginal Hmapping Hselected Hcompile Hpending Hword Hchild_limit Hparent_allocate.
  inversion Hmapping; subst. cbn [P.compile_field] in Hcompile. rewrite Nat.eqb_refl in Hcompile.
  destruct (P.value_references targets) as [references|] eqn:Hreferences; [|discriminate].
  cbn [option_map] in Hcompile. injection Hcompile as <-. split; [reflexivity|].
  unfold InlineValueObserved.
  rewrite (N.inline_parent_preparation_requires_only_its_actual_additional_allocation
    limits allocate source_index field (U.used_children before) current (length entries)
    Hpending Hword Hchild_limit Hparent_allocate).
  apply F.continue_after_preparation with (value := current + length entries) (later_calls := []); [reflexivity|].
  eapply original_direct_entries_preserve_order_without_child_storage.
  - eapply compiled_values_retain_every_original_direct_reference; eauto.
  - unfold L.CompleteField. auto.
Qed.

End ExistingArena.
Example inline_values_preserve_duplicates_without_allocating_a_child_vector :
  InlineValueObserved V.variable_scope_limits (fun _ _ => true) 2 3 [4;8]
    [C.CollectionValue 1; C.CollectionValue 1; C.CollectionValue 0] U.empty_builder 0 [8;8;4]
    [(N.InlineParent 2 3, 3)] (F.FieldCompleted U.empty_builder).
Proof.
  unfold InlineValueObserved.
  change (F.ContinueAfterPreparation
    (N.local_observation [(N.InlineParent 2 3, 3)] (N.PreparationReady 3)) U.empty_builder
    (fun _ => DirectEntriesObserved CollectionValue [4;8]
      [C.CollectionValue 1; C.CollectionValue 1; C.CollectionValue 0] U.empty_builder
      (fun references => L.CompleteField references [8;8;4] U.empty_builder))
    [(N.InlineParent 2 3, 3)] (F.FieldCompleted U.empty_builder)).
  apply F.continue_after_preparation with (value := 3) (later_calls := []); [reflexivity|].
  apply original_direct_entries_preserve_order_without_child_storage with (targets := [8;8;4]).
  - constructor; [exists 1; split; reflexivity|].
    constructor; [exists 1; split; reflexivity|].
    constructor; [exists 0; split; reflexivity|constructor].
  - unfold L.CompleteField. auto.
Qed.

Example empty_pair_and_inline_pair_collections_have_distinct_compiler_contributions :
  P.compile_field 7 (P.ProjectPairCollection 3 (P.machine_op 20 []) (P.machine_op 21 []) false)
    (C.CollectionRefs 3 []) =
      Some (P.compiled_field [P.machine_node (P.machine_op 20 []) [] false] [7]) /\
  P.compile_field 7 (P.ProjectInlinePairCollection 3 (P.machine_op 21 [])) (C.CollectionRefs 3 []) =
      Some (P.compiled_field [] []).
Proof. split; reflexivity. Qed.

Example an_empty_inline_value_field_still_reserves_the_parent :
  InlineValueObserved V.variable_scope_limits (fun _ _ => true) 2 3 [] [] U.empty_builder 0 []
    [(N.InlineParent 2 3, 0)]
    (F.FieldCompleted U.empty_builder).
Proof.
  unfold InlineValueObserved.
  change (F.ContinueAfterPreparation
    (N.local_observation [(N.InlineParent 2 3, 0)] (N.PreparationReady 0)) U.empty_builder
    (fun _ => DirectEntriesObserved CollectionValue [] [] U.empty_builder
      (fun references => L.CompleteField references [] U.empty_builder))
    [(N.InlineParent 2 3, 0)] (F.FieldCompleted U.empty_builder)).
  apply F.continue_after_preparation with (value := 0) (later_calls := []); [reflexivity|].
  apply direct_entries_done. unfold L.CompleteField. auto.
Qed.

End RewriteProjectionCollectionFields.
