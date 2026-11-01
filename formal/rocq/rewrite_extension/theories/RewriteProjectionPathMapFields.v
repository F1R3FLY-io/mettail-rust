From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionCollectionFields.
Import ListNotations.
Module J := RewriteProjectionCollectionFields.RewriteProjectionCollectionFields.
Module K := RewriteProjectionCollectionFields.K.
Module L := RewriteProjectionCollectionFields.L.
Module F := RewriteProjectionCollectionFields.F.
Module N := RewriteProjectionCollectionFields.N.
Module V := RewriteProjectionCollectionFields.V.
Module U := RewriteProjectionCollectionFields.U.
Module B := RewriteProjectionCollectionFields.B.
Module C := RewriteProjectionCollectionFields.C.
Module M := RewriteProjectionCollectionFields.M.
Module P := RewriteProjectionCollectionFields.P.
Module R := RewriteProjectionCollectionFields.R.
Module A := RewriteProjectionCollectionFields.A.
Module E := RewriteProjectionCollectionFields.E.
Module Q := RewriteProjectionCollectionFields.Q.

Module RewriteProjectionPathMapFields.

Definition PathMapPair (entry : C.PathMapEntry) key value := entry = C.PathMapKeyValue key value.
Definition PathMapKey (entry : C.PathMapEntry) reference := entry = C.PathMapKey reference.

Theorem original_pathmap_pair_shapes_follow_from_the_existing_compiler :
  forall resolve original mapped base template nodes entry_roots,
  Forall2 (R.PathMapEntryMapped resolve) original mapped ->
  P.compile_pathmap_pair_entries base template mapped = Some (nodes, entry_roots) ->
  Forall (fun entry => exists key value, PathMapPair entry key value) original.
Proof.
  intros resolve original mapped base template nodes entry_roots Hmapping.
  revert base nodes entry_roots. induction Hmapping; intros base nodes entry_roots Hcompile; [constructor|].
  inversion H; subst; cbn [P.compile_pathmap_pair_entries] in Hcompile; [discriminate|].
  destruct (P.compile_pathmap_pair_entries (S base) template l') as [[later_nodes later_roots]|] eqn:Hlater; [|discriminate].
  constructor; [do 2 eexists; reflexivity|]. eapply IHHmapping. exact Hlater.
Qed.

Theorem compiled_pathmap_keys_retain_every_original_direct_reference :
  forall resolve original mapped,
  Forall2 (R.PathMapEntryMapped resolve) original mapped ->
  forall references, P.pathmap_set_references mapped = Some references ->
  Forall2 (fun entry target => exists reference, PathMapKey entry reference /\ resolve reference = Some target)
    original references.
Proof.
  intros resolve original mapped Hmapping. induction Hmapping; intros references Hreferences.
  - injection Hreferences as <-. constructor.
  - inversion H; subst; cbn [P.pathmap_set_references] in Hreferences; [|discriminate].
    destruct (P.pathmap_set_references l') as [later|] eqn:Hlater; [|discriminate].
    injection Hreferences as <-. constructor; [eexists; split; [reflexivity|eassumption]|].
    apply IHHmapping. reflexivity.
Qed.

Theorem pathmap_map_compilation_places_the_mode_before_original_pairs :
  forall resolve entries mapped base empty set map pair compiled,
  R.FieldReferencesMapped resolve (C.PathMapRefs C.PathMapMapMode entries) mapped ->
  P.compile_field base (P.ProjectInlinePathMap empty set map pair) mapped = Some compiled ->
  exists nodes,
    length nodes = length entries /\
    P.compiled_field_nodes compiled = P.leaf map :: nodes /\
    P.compiled_parent_children compiled = base :: seq (S base) (length entries) /\
    Forall (fun entry => exists key value, PathMapPair entry key value) entries.
Proof.
  intros resolve entries mapped base empty set map pair compiled Hmapping Hcompile.
  inversion Hmapping; subst. cbn [P.compile_field] in Hcompile.
  destruct (P.compile_pathmap_pair_entries (S base) pair targets) as [[nodes entry_roots]|] eqn:Hpairs; [|discriminate].
  injection Hcompile as <-.
  destruct (E.existing_pathmap_pair_compilation_preserves_each_entry_and_root _ _ _ _ _ Hpairs) as [Hnodes [Hroots Hentries]].
  match goal with Hentries_mapped : Forall2 (R.PathMapEntryMapped resolve) entries targets |- _ =>
    pose proof (E.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hentries_mapped) as Hlength end.
  exists nodes. cbn [P.compiled_field_nodes P.compiled_parent_children].
  split; [lia|]. split; [reflexivity|]. split; [now rewrite Hroots, <- Hlength|].
  eapply original_pathmap_pair_shapes_follow_from_the_existing_compiler; eauto.
Qed.

Theorem pathmap_set_compilation_places_the_mode_before_original_keys :
  forall resolve entries mapped base empty set map pair compiled,
  R.FieldReferencesMapped resolve (C.PathMapRefs C.PathMapSetMode entries) mapped ->
  P.compile_field base (P.ProjectInlinePathMap empty set map pair) mapped = Some compiled ->
  exists references,
    P.compiled_field_nodes compiled = [P.leaf set] /\
    P.compiled_parent_children compiled = base :: references /\
    Forall2 (fun entry target => exists reference, PathMapKey entry reference /\ resolve reference = Some target)
      entries references.
Proof.
  intros resolve entries mapped base empty set map pair compiled Hmapping Hcompile.
  inversion Hmapping; subst. cbn [P.compile_field] in Hcompile.
  destruct (P.pathmap_set_references targets) as [references|] eqn:Hreferences; [|discriminate].
  injection Hcompile as <-. exists references. split; [reflexivity|]. split; [reflexivity|].
  eapply compiled_pathmap_keys_retain_every_original_direct_reference; eauto.
Qed.

Theorem admitted_neutral_pathmap_compilation_has_only_the_mode :
  forall resolve entries mapped base empty set map pair compiled,
  R.FieldReferencesMapped resolve (C.PathMapRefs C.PathMapNeutralEmpty entries) mapped ->
  P.compile_field base (P.ProjectInlinePathMap empty set map pair) mapped = Some compiled ->
  entries = [] /\ compiled = P.compiled_field [P.leaf empty] [base].
Proof.
  intros. inversion H; subst. destruct targets; [|discriminate].
  match goal with Hentries : Forall2 _ _ [] |- _ => inversion Hentries; subst end.
  injection H0 as <-. split; reflexivity.
Qed.

Theorem pathmap_roles_have_no_dynamic_payload : forall projection mode entries offset slot tokens segments,
  E.FieldRole projection (C.PathMapRefs mode entries) offset slot tokens segments -> tokens = [] /\ segments = [].
Proof. intros. inversion H; auto. Qed.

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

Definition PathMapModeObserved allocate source field entries position before current continuation calls result :=
  F.ContinueAfterPreparation
    (N.prepare_pathmap_parent limits allocate source field (U.used_children before) current entries) before
    (fun _ => F.ContinueAfterExistingPush context labels sources emitted roots chunks concrete limits allocations
      position [] [] before continuation) calls result.

Definition PathMapEntriesObserved allocate source field prior_roots mode entries position mode_root after_mode returned_children calls result :=
  match mode with
  | C.PathMapNeutralEmpty => entries = [] /\ L.CompleteField [mode_root] returned_children after_mode calls result
  | C.PathMapSetMode => J.DirectEntriesObserved PathMapKey prior_roots entries after_mode
      (fun references => L.CompleteField (mode_root :: references) returned_children after_mode) calls result
  | C.PathMapMapMode => K.PairEntriesObserved context labels sources emitted roots chunks concrete limits allocations
      PathMapPair allocate source field prior_roots 0 (S position) entries after_mode
      (fun pair_roots after => L.CompleteField (mode_root :: pair_roots) returned_children after) calls result
  end.

Definition PathMapObserved allocate source field prior_roots mode entries position before current returned_children calls result :=
  PathMapModeObserved allocate source field (length entries) position before current
    (fun mode_root after_mode => PathMapEntriesObserved allocate source field prior_roots mode entries position
      mode_root after_mode returned_children) calls result.

Theorem pathmap_parent_refusal_prevents_the_mode_and_all_entries :
  forall allocate source field prior_roots mode entries position before current returned_children error,
  N.preparation_result
    (N.prepare_pathmap_parent limits allocate source field (U.used_children before) current (length entries)) =
      N.PreparationRefused error ->
  PathMapObserved allocate source field prior_roots mode entries position before current returned_children
    (N.attempted_calls (N.prepare_pathmap_parent limits allocate source field (U.used_children before) current (length entries)))
    (F.FieldPreparationRefused error before).
Proof. intros. unfold PathMapObserved, PathMapModeObserved. apply F.stop_after_preparation. exact H. Qed.

Theorem a_source_bound_pathmap_mode_precedes_its_entry_continuation :
  forall allocate source field mode entries position template observation before current,
  L.SourceAuxiliaryAt context sources roots chunks source field 0 (C.PathMapRefs mode entries)
    position (P.leaf template) observation ->
  A.ArenaMaterialization context sources emitted roots chunks concrete -> V.SourceLabelsCover context labels ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete ->
  current + (length entries + 1) <= U.word_ceiling limits ->
  U.used_children before + (current + (length entries + 1)) <= U.word_ceiling limits ->
  U.used_children before + (current + (length entries + 1)) <= U.projected_child_limit limits ->
  allocate (N.InlineParent source field) (length entries + 1) = true ->
  (forall input, V.AnnotationAt context labels sources roots chunks position (P.leaf template) observation input ->
    V.PushAllocationsReady (allocations position) input) ->
  exists after_mode,
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (S position) after_mode /\
    forall continuation later_calls result, continuation position after_mode later_calls result ->
      PathMapModeObserved allocate source field (length entries) position before current continuation
        ((N.InlineParent source field, length entries + 1) :: later_calls) result.
Proof.
  intros allocate source field mode entries position template observation before current
    Hsource Harena Hlabels Hprefix Hbounds Hpending Hword Hlimit Hallocate Hpush_allocate.
  destruct (L.a_source_auxiliary_supplies_its_actual_push_and_original_payload
    context labels sources emitted roots chunks concrete source field 0 (C.PathMapRefs mode entries)
    position (P.leaf template) observation Hsource Harena Hlabels)
    as (input & projection & slot & tokens & Hnode & Hobservation & Hannotation & Hrole & Hselected).
  pose proof (proj2 (pathmap_roles_have_no_dynamic_payload _ _ _ _ _ _ _ Hrole)) as Hsegments.
  destruct (F.finite_bounds_and_actual_allocations_supply_the_existing_prepared_push
    context labels sources emitted roots chunks concrete limits allocations position (P.leaf template) observation input before
    Hnode Hobservation Hannotation Hprefix Hbounds (Hpush_allocate input Hannotation)) as (after_mode & Hpush).
  exists after_mode. split.
  - exact (proj2 (F.successful_prepared_push_extends_the_existing_global_prefix
      context labels sources emitted roots chunks concrete limits allocations position (V.push_segments input) []
      before position after_mode Hprefix Hpush)).
  - intros continuation later_calls result Hlater. unfold PathMapModeObserved.
    rewrite N.pathmap_additional_capacity_checks_the_mode_slot_before_reservation by lia.
    rewrite (N.inline_parent_preparation_requires_only_its_actual_additional_allocation
      limits allocate source field (U.used_children before) current (length entries + 1)
      Hpending Hword Hlimit Hallocate).
    apply F.continue_after_preparation with (value := current + (length entries + 1)) (later_calls := later_calls);
      [reflexivity|].
    apply F.continue_after_existing_push with (index := position) (after := after_mode); [|exact Hlater].
    rewrite <- Hsegments. exact Hpush.
Qed.

Theorem a_refused_pathmap_mode_prevents_entry_processing :
  forall allocate source field prior_roots mode entries position before current returned_children pending error after,
  N.preparation_result
    (N.prepare_pathmap_parent limits allocate source field (U.used_children before) current (length entries)) =
      N.PreparationReady pending ->
  F.ExistingPushAt context labels sources emitted roots chunks concrete limits allocations
    position [] [] before (U.PushRefused error after) ->
  PathMapObserved allocate source field prior_roots mode entries position before current returned_children
    (N.attempted_calls (N.prepare_pathmap_parent limits allocate source field (U.used_children before) current (length entries)))
    (F.FieldPushRefused error after).
Proof.
  intros. unfold PathMapObserved, PathMapModeObserved.
  rewrite <- (app_nil_r (N.attempted_calls
    (N.prepare_pathmap_parent limits allocate source field (U.used_children before) current (length entries)))).
  apply F.continue_after_preparation with (value := pending); [exact H|].
  apply F.stop_after_existing_push. exact H0.
Qed.

Theorem an_existing_pathmap_field_emits_its_mode_before_original_entries :
  forall allocate source_index field_index mode entries mapped position empty set map pair compiled before current,
  R.FieldReferencesMapped (R.SourceRoots (firstn source_index roots)) (C.PathMapRefs mode entries) mapped ->
  L.SourceFieldProjectionAt context sources source_index field_index (P.ProjectInlinePathMap empty set map pair) ->
  P.compile_field position (P.ProjectInlinePathMap empty set map pair) mapped = Some compiled ->
  (forall local node, nth_error (P.compiled_field_nodes compiled) local = Some node ->
    exists observation, L.SourceAuxiliaryAt context sources roots chunks source_index field_index local
      (C.PathMapRefs mode entries) (position + local) node observation) ->
  A.ArenaMaterialization context sources emitted roots chunks concrete -> V.SourceLabelsCover context labels ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete ->
  current + (length entries + 1) <= U.word_ceiling limits ->
  U.used_children before + (current + (length entries + 1)) <= U.word_ceiling limits ->
  U.used_children before + (current + (length entries + 1)) <= U.projected_child_limit limits ->
  allocate (N.InlineParent source_index field_index) (length entries + 1) = true ->
  (forall entry, mode = C.PathMapMapMode -> entry < length entries ->
    allocate (N.PairChildren source_index field_index entry) 2 = true) ->
  (forall offset node observation input, offset < length (P.compiled_field_nodes compiled) ->
    V.AnnotationAt context labels sources roots chunks (position + offset) node observation input ->
    V.PushAllocationsReady (allocations (position + offset)) input) ->
  exists after,
    PathMapObserved allocate source_index field_index (firstn source_index roots) mode entries position before current
      (P.compiled_parent_children compiled)
      ((N.InlineParent source_index field_index, length entries + 1) ::
        match mode with
        | C.PathMapMapMode => List.map (fun entry => (N.PairChildren source_index field_index entry, 2)) (seq 0 (length entries))
        | _ => []
        end)
      (F.FieldCompleted after) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
      (position + length (P.compiled_field_nodes compiled)) after.
Proof.
  intros allocate source_index field_index mode entries mapped position empty set map pair compiled before current
    Hmapping Hselected Hcompile Hsource_sites Harena Hlabels Hprefix Hbounds
    Hpending Hword Hlimit Hparent_allocate Hpair_allocate Hpush_allocate.
  assert (Hmode_step : forall template rest,
    P.compiled_field_nodes compiled = P.leaf template :: rest ->
    exists after_mode,
      V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (S position) after_mode /\
      forall continuation later_calls result, continuation position after_mode later_calls result ->
        PathMapModeObserved allocate source_index field_index (length entries) position before current continuation
          ((N.InlineParent source_index field_index, length entries + 1) :: later_calls) result).
  { intros template rest Hnodes.
    assert (Hfirst : nth_error (P.compiled_field_nodes compiled) 0 = Some (P.leaf template)).
    { rewrite Hnodes. reflexivity. }
    destruct (Hsource_sites 0 _ Hfirst) as (observation & Hsource).
    rewrite Nat.add_0_r in Hsource.
    eapply a_source_bound_pathmap_mode_precedes_its_entry_continuation; try eassumption.
    intros input Hannotation.
    specialize (Hpush_allocate 0 (P.leaf template) observation input).
    rewrite Nat.add_0_r in Hpush_allocate. apply Hpush_allocate; [rewrite Hnodes; cbn; lia|exact Hannotation]. }
  destruct mode.
  - destruct (admitted_neutral_pathmap_compilation_has_only_the_mode _ _ _ _ _ _ _ _ _ Hmapping Hcompile)
      as [Hempty Hcompiled]. subst entries compiled.
    destruct (Hmode_step empty [] eq_refl) as (after & Hafter & Hfinish).
    exists after. split.
    + unfold PathMapObserved. apply Hfinish. cbn [PathMapEntriesObserved P.compiled_parent_children].
      split; [reflexivity|]. unfold L.CompleteField. auto.
    + cbn [P.compiled_field_nodes length]. replace (position + 1) with (S position) by lia. exact Hafter.
  - destruct (pathmap_set_compilation_places_the_mode_before_original_keys _ _ _ _ _ _ _ _ _ Hmapping Hcompile)
      as (references & Hnodes & Hparent & Hreferences).
    destruct (Hmode_step set [] Hnodes) as (after & Hafter & Hfinish).
    exists after. split.
    + unfold PathMapObserved. apply Hfinish.
      cbn [PathMapEntriesObserved]. rewrite Hparent.
      apply J.original_direct_entries_preserve_order_without_child_storage with (targets := references);
        [exact Hreferences|]. unfold L.CompleteField. auto.
    + rewrite Hnodes. cbn [length]. replace (position + 1) with (S position) by lia. exact Hafter.
  - destruct (pathmap_map_compilation_places_the_mode_before_original_pairs _ _ _ _ _ _ _ _ _ Hmapping Hcompile)
      as (pair_nodes & Hcount & Hnodes & Hparent & Hshape).
    destruct (Hmode_step map pair_nodes Hnodes) as (after_mode & Hafter_mode & Hfinish_mode).
    assert (Hsites : forall offset original key value,
      nth_error entries offset = Some original -> PathMapPair original key value ->
      exists local field selected node observation,
        L.SourceAuxiliaryAt context sources roots chunks source_index field_index local field (S position + offset) node observation /\
        L.SourceFieldProjectionAt context sources source_index field_index selected /\
        K.PairAuxiliaryInput selected field local (0 + offset) key value).
    { intros offset original key value Hentry Hpair. unfold PathMapPair in Hpair. subst original.
      assert (Hbound : S offset < length (P.compiled_field_nodes compiled)).
      { rewrite Hnodes. cbn [length]. rewrite Hcount.
        assert (offset < length entries) by (apply nth_error_Some; rewrite Hentry; discriminate). lia. }
      destruct (E.bounded_positions_select_existing_nodes _ _ _ Hbound) as (node & Hnode).
      destruct (Hsource_sites (S offset) node Hnode) as (observation & Hsource).
      exists (S offset), (C.PathMapRefs C.PathMapMapMode entries), (P.ProjectInlinePathMap empty set map pair), node, observation.
      split; [replace (S position + offset) with (position + S offset) by lia; exact Hsource|].
      split; [exact Hselected|]. constructor. exact Hentry. }
    assert (Hpairs_allocate : forall offset, offset < length entries ->
      allocate (N.PairChildren source_index field_index (0 + offset)) 2 = true).
    { intros offset Hoffset. apply Hpair_allocate; [reflexivity|exact Hoffset]. }
    assert (Hpairs_push : forall offset node observation input, offset < length entries ->
      V.AnnotationAt context labels sources roots chunks (S position + offset) node observation input ->
      V.PushAllocationsReady (allocations (S position + offset)) input).
    { intros offset node observation input Hoffset Hannotation.
      replace (S position + offset) with (position + S offset) in Hannotation |- * by lia.
      apply (Hpush_allocate (S offset) node observation input); [rewrite Hnodes; cbn [length]; lia|exact Hannotation]. }
    destruct (K.source_bound_pair_entries_complete_in_original_order
      context labels sources emitted roots chunks concrete limits allocations
      C.PathMapEntry PathMapPair entries allocate source_index field_index 0 (S position) after_mode
      Hshape Hsites Harena Hlabels Hafter_mode Hbounds Hpairs_allocate Hpairs_push) as (after & Hafter & Hfinish_pairs).
    exists after. split.
    + unfold PathMapObserved. apply Hfinish_mode. cbn [PathMapEntriesObserved].
      rewrite <- (app_nil_r (List.map (fun entry => (N.PairChildren source_index field_index entry, 2)) (seq 0 (length entries)))).
      apply Hfinish_pairs. unfold L.CompleteField. rewrite Hparent. auto.
    + rewrite Hnodes. cbn [length]. rewrite Hcount.
      replace (position + S (length entries)) with (S position + length entries) by lia. exact Hafter.
Qed.

End ExistingArena.
Example empty_pathmap_modes_keep_distinct_mode_nodes :
  P.compile_field 7 (P.ProjectInlinePathMap (P.machine_op 10 []) (P.machine_op 11 [])
    (P.machine_op 12 []) (P.machine_op 13 [])) (C.PathMapRefs C.PathMapNeutralEmpty []) =
    Some (P.compiled_field [P.leaf (P.machine_op 10 [])] [7]) /\
  P.compile_field 7 (P.ProjectInlinePathMap (P.machine_op 10 []) (P.machine_op 11 [])
    (P.machine_op 12 []) (P.machine_op 13 [])) (C.PathMapRefs C.PathMapSetMode []) =
    Some (P.compiled_field [P.leaf (P.machine_op 11 [])] [7]) /\
  P.compile_field 7 (P.ProjectInlinePathMap (P.machine_op 10 []) (P.machine_op 11 [])
    (P.machine_op 12 []) (P.machine_op 13 [])) (C.PathMapRefs C.PathMapMapMode []) =
    Some (P.compiled_field [P.leaf (P.machine_op 12 [])] [7]).
Proof. repeat split; reflexivity. Qed.

Example pathmap_pairs_follow_the_mode_under_a_nonidentity_root_map :
  R.FieldReferencesMapped (R.SourceRoots [4;8])
    (C.PathMapRefs C.PathMapMapMode [C.PathMapKeyValue 0 1; C.PathMapKeyValue 1 0])
    (C.PathMapRefs C.PathMapMapMode [C.PathMapKeyValue 4 8; C.PathMapKeyValue 8 4]) /\
  P.compile_field 10 (P.ProjectInlinePathMap (P.machine_op 10 []) (P.machine_op 11 [])
    (P.machine_op 12 []) (P.machine_op 13 []))
    (C.PathMapRefs C.PathMapMapMode [C.PathMapKeyValue 4 8; C.PathMapKeyValue 8 4]) =
    Some (P.compiled_field
      [P.leaf (P.machine_op 12 []); P.machine_node (P.machine_op 13 []) [4;8] false;
        P.machine_node (P.machine_op 13 []) [8;4] false] [10;11;12]).
Proof. split; [repeat constructor|reflexivity]. Qed.

Example pathmap_set_keys_preserve_duplicates_without_child_storage :
  J.DirectEntriesObserved PathMapKey [4;8] [C.PathMapKey 1; C.PathMapKey 1; C.PathMapKey 0] U.empty_builder
    (fun references => L.CompleteField (7 :: references) [7;8;8;4] U.empty_builder) []
    (F.FieldCompleted U.empty_builder).
Proof.
  apply J.original_direct_entries_preserve_order_without_child_storage with (targets := [8;8;4]).
  - constructor; [exists 1; split; reflexivity|].
    constructor; [exists 1; split; reflexivity|].
    constructor; [exists 0; split; reflexivity|constructor].
  - unfold L.CompleteField. auto.
Qed.

End RewriteProjectionPathMapFields.
