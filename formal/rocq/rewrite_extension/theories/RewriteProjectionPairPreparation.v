From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionFieldCases.
Import ListNotations.
Module L := RewriteProjectionFieldCases.RewriteProjectionFieldCases.
Module F := RewriteProjectionFieldCases.F.
Module N := RewriteProjectionFieldCases.N.
Module V := RewriteProjectionFieldCases.V.
Module U := RewriteProjectionFieldCases.U.
Module B := RewriteProjectionFieldCases.B.
Module C := RewriteProjectionFieldCases.C.
Module M := RewriteProjectionFieldCases.M.
Module P := RewriteProjectionFieldCases.P.
Module R := RewriteProjectionFieldCases.R.
Module A := RewriteProjectionFieldCases.A.
Module E := RewriteProjectionFieldCases.E.
Module Q := RewriteProjectionFieldCases.Q.

Module RewriteProjectionPairPreparation.

Theorem a_related_roster_supplies_the_same_position :
  forall (X Y : Type) (relation : X -> Y -> Prop) original mapped position value,
  Forall2 relation original mapped -> nth_error original position = Some value ->
  exists target, nth_error mapped position = Some target /\ relation value target.
Proof.
  intros X Y relation original mapped position value Hmapping Horiginal.
  pose proof (E.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hmapping) as Hlength.
  assert (Hposition : position < length original) by (apply nth_error_Some; rewrite Horiginal; discriminate).
  destruct (E.bounded_positions_select_existing_nodes Y mapped position ltac:(lia)) as [target Htarget].
  exists target. split; [exact Htarget|].
  exact (A.ordered_related_rosters_retain_both_lookups _ _ _ _ _ Hmapping position value target Horiginal Htarget).
Qed.

Theorem collection_pair_compilation_retains_the_original_key_and_value :
  forall resolve original mapped position key value base template nodes entry_roots,
  Forall2 (R.CollectionEntryMapped resolve) original mapped ->
  nth_error original position = Some (C.CollectionKeyValue key value) ->
  P.compile_pair_entries base template mapped = Some (nodes, entry_roots) ->
  exists mapped_key mapped_value,
    resolve key = Some mapped_key /\ resolve value = Some mapped_value /\
    nth_error nodes position = Some (P.machine_node template [mapped_key; mapped_value] false).
Proof.
  intros resolve original mapped position key value base template nodes entry_roots Hmapping Hentry Hcompile.
  destruct (a_related_roster_supplies_the_same_position _ _ _ _ _ _ _ Hmapping Hentry)
    as (mapped_entry & Hmapped_entry & Htransport).
  inversion Htransport; subst.
  destruct (E.existing_pair_compilation_preserves_each_entry_and_root _ _ _ _ _ Hcompile) as [_ [_ Hnodes]].
  destruct (a_related_roster_supplies_the_same_position _ _ _ _ _ _ _ Hnodes Hmapped_entry)
    as (node & Hnode & Hshape).
  cbn [E.CollectionPairNode] in Hshape. subst node. eauto.
Qed.

Theorem pathmap_pair_compilation_retains_the_original_key_and_value :
  forall resolve original mapped position key value base template nodes entry_roots,
  Forall2 (R.PathMapEntryMapped resolve) original mapped ->
  nth_error original position = Some (C.PathMapKeyValue key value) ->
  P.compile_pathmap_pair_entries base template mapped = Some (nodes, entry_roots) ->
  exists mapped_key mapped_value,
    resolve key = Some mapped_key /\ resolve value = Some mapped_value /\
    nth_error nodes position = Some (P.machine_node template [mapped_key; mapped_value] false).
Proof.
  intros resolve original mapped position key value base template nodes entry_roots Hmapping Hentry Hcompile.
  destruct (a_related_roster_supplies_the_same_position _ _ _ _ _ _ _ Hmapping Hentry)
    as (mapped_entry & Hmapped_entry & Htransport).
  inversion Htransport; subst.
  destruct (E.existing_pathmap_pair_compilation_preserves_each_entry_and_root _ _ _ _ _ Hcompile) as [_ [_ Hnodes]].
  destruct (a_related_roster_supplies_the_same_position _ _ _ _ _ _ _ Hnodes Hmapped_entry)
    as (node & Hnode & Hshape).
  cbn [E.PathMapPairNode] in Hshape. subst node. eauto.
Qed.

Inductive PairAuxiliaryInput : P.FieldProjection -> C.Field -> nat -> nat -> nat -> nat -> Prop :=
| pair_collection_input : forall kind spine pair order entries entry key value,
    nth_error entries entry = Some (C.CollectionKeyValue key value) ->
    PairAuxiliaryInput (P.ProjectPairCollection kind spine pair order) (C.CollectionRefs kind entries) entry entry key value
| inline_pair_input : forall kind pair entries entry key value,
    nth_error entries entry = Some (C.CollectionKeyValue key value) ->
    PairAuxiliaryInput (P.ProjectInlinePairCollection kind pair) (C.CollectionRefs kind entries) entry entry key value
| pathmap_pair_input : forall empty set map pair entries entry key value,
    nth_error entries entry = Some (C.PathMapKeyValue key value) ->
    PairAuxiliaryInput (P.ProjectInlinePathMap empty set map pair) (C.PathMapRefs C.PathMapMapMode entries)
      (S entry) entry key value.

Theorem pair_auxiliary_roles_have_no_dynamic_payload :
  forall projection field local_offset entry key value slot tokens segments,
  PairAuxiliaryInput projection field local_offset entry key value ->
  E.FieldRole projection field local_offset slot tokens segments -> tokens = [] /\ segments = [].
Proof.
  intros projection field local_offset entry key value slot tokens segments Hinput Hrole.
  inversion Hinput; subst; inversion Hrole; subst; auto.
Qed.

Theorem an_existing_pair_auxiliary_has_exactly_the_original_mapped_key_then_value :
  forall resolve original mapped projection local_offset entry key value base compiled node,
  R.FieldReferencesMapped resolve original mapped ->
  PairAuxiliaryInput projection original local_offset entry key value ->
  P.compile_field base projection mapped = Some compiled ->
  nth_error (P.compiled_field_nodes compiled) local_offset = Some node ->
  exists mapped_key mapped_value,
    resolve key = Some mapped_key /\ resolve value = Some mapped_value /\
    P.machine_node_children node = [mapped_key; mapped_value] /\ P.machine_node_canonicalize node = false.
Proof.
  intros resolve original mapped projection local_offset entry key value base compiled node Hmapping Hinput Hcompile Hnode.
  inversion Hinput; subst; inversion Hmapping; subst; cbn [P.compile_field] in Hcompile.
  - rewrite Nat.eqb_refl in Hcompile.
    destruct (P.compile_pair_entries base pair targets) as [[nodes entry_roots]|] eqn:Hpairs; [|discriminate].
    injection Hcompile as <-. cbn [P.compiled_field_nodes] in Hnode.
    destruct (collection_pair_compilation_retains_the_original_key_and_value
      resolve entries targets entry key value base pair nodes entry_roots H3 H Hpairs)
      as (mapped_key & mapped_value & Hkey & Hvalue & Hpair).
    assert (Hentry_bound : entry < length nodes) by (apply nth_error_Some; rewrite Hpair; discriminate).
    rewrite nth_error_app1 in Hnode by exact Hentry_bound.
    rewrite Hpair in Hnode. injection Hnode as <-. exists mapped_key, mapped_value. auto.
  - rewrite Nat.eqb_refl in Hcompile.
    destruct (P.compile_pair_entries base pair targets) as [[nodes entry_roots]|] eqn:Hpairs; [|discriminate].
    injection Hcompile as <-. cbn [P.compiled_field_nodes] in Hnode.
    destruct (collection_pair_compilation_retains_the_original_key_and_value
      resolve entries targets entry key value base pair nodes entry_roots H3 H Hpairs)
      as (mapped_key & mapped_value & Hkey & Hvalue & Hpair).
    rewrite Hpair in Hnode. injection Hnode as <-. exists mapped_key, mapped_value. auto.
  - destruct (P.compile_pathmap_pair_entries (S base) pair targets) as [[nodes entry_roots]|] eqn:Hpairs; [|discriminate].
    injection Hcompile as <-. cbn [P.compiled_field_nodes nth_error] in Hnode.
    destruct (pathmap_pair_compilation_retains_the_original_key_and_value
      resolve entries targets entry key value (S base) pair nodes entry_roots H3 H Hpairs)
      as (mapped_key & mapped_value & Hkey & Hvalue & Hpair).
    rewrite Hpair in Hnode. injection Hnode as <-. exists mapped_key, mapped_value. auto.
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

Definition PairEntryObserved allocate source field entry prior_roots key value position before continuation calls result :=
  exists preparation,
    N.ReferencesPreparationObserved allocate (N.PairChildren source field entry) prior_roots [key; value] preparation /\
    F.ContinueAfterPreparation preparation before
      (fun children => F.ContinueAfterExistingPush context labels sources emitted roots chunks concrete limits allocations
        position [] children before continuation) calls result.

Theorem an_admitted_pair_push_precedes_its_continuation :
  forall allocate source field entry prior_roots key value mapped_key mapped_value position node observation input before,
  R.SourceRoots prior_roots key = Some mapped_key -> R.SourceRoots prior_roots value = Some mapped_value ->
  allocate (N.PairChildren source field entry) 2 = true ->
  V.push_segments input = [] -> P.machine_node_children node = [mapped_key; mapped_value] ->
  nth_error emitted position = Some node -> nth_error concrete position = Some observation ->
  V.AnnotationAt context labels sources roots chunks position node observation input ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete -> V.PushAllocationsReady (allocations position) input ->
  exists after,
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (S position) after /\
    forall continuation later_calls result, continuation position after later_calls result ->
      PairEntryObserved allocate source field entry prior_roots key value position before continuation
        ((N.PairChildren source field entry, 2) :: later_calls) result.
Proof.
  intros allocate source field entry prior_roots key value mapped_key mapped_value position node observation input before
    Hkey Hvalue Hallocate Hsegments Hchildren Hnode Hobservation Hannotation Hprefix Hbounds Hpush_allocate.
  destruct (F.finite_bounds_and_actual_allocations_supply_the_existing_prepared_push
    context labels sources emitted roots chunks concrete limits allocations
    position node observation input before Hnode Hobservation Hannotation Hprefix Hbounds Hpush_allocate) as [after Hpush].
  exists after. split.
  - exact (proj2 (F.successful_prepared_push_extends_the_existing_global_prefix
      context labels sources emitted roots chunks concrete limits allocations position (V.push_segments input)
      (P.machine_node_children node) before position after Hprefix Hpush)).
  - intros continuation later_calls result Hlater.
    exists (N.local_observation [(N.PairChildren source field entry, 2)] (N.PreparationReady [mapped_key; mapped_value])).
    split; [apply N.references_prepared; [exact Hallocate|repeat constructor; assumption]|].
    change (F.ContinueAfterPreparation
      (N.local_observation [(N.PairChildren source field entry, 2)] (N.PreparationReady [mapped_key; mapped_value])) before
      (fun children => F.ContinueAfterExistingPush context labels sources emitted roots chunks concrete limits allocations
        position [] children before continuation) ([(N.PairChildren source field entry, 2)] ++ later_calls) result).
    apply F.continue_after_preparation with (value := [mapped_key; mapped_value]); [reflexivity|].
    apply F.continue_after_existing_push with (index := position) (after := after); [|exact Hlater].
    rewrite <- Hsegments, <- Hchildren. exact Hpush.
Qed.

Theorem a_source_bound_pair_uses_its_original_entry_and_actual_auxiliary_offset :
  forall allocate source_index field_index local_offset field selected entry key value position node observation before,
  L.SourceAuxiliaryAt context sources roots chunks source_index field_index local_offset field position node observation ->
  L.SourceFieldProjectionAt context sources source_index field_index selected ->
  PairAuxiliaryInput selected field local_offset entry key value ->
  A.ArenaMaterialization context sources emitted roots chunks concrete -> V.SourceLabelsCover context labels ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete -> allocate (N.PairChildren source_index field_index entry) 2 = true ->
  (forall input, V.AnnotationAt context labels sources roots chunks position node observation input ->
    V.PushAllocationsReady (allocations position) input) ->
  exists after,
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (S position) after /\
    forall continuation later_calls result, continuation position after later_calls result ->
      PairEntryObserved allocate source_index field_index entry (firstn source_index roots) key value position before continuation
        ((N.PairChildren source_index field_index entry, 2) :: later_calls) result.
Proof.
  intros allocate source_index field_index local_offset field selected entry key value position node observation before
    Hsource Hselected Hpair Harena Hlabels Hprefix Hbounds Hallocate Hpush_allocate.
  destruct (L.a_source_auxiliary_supplies_its_actual_push_and_original_payload
    context labels sources emitted roots chunks concrete source_index field_index local_offset field position node observation
    Hsource Harena Hlabels) as (input & actual & slot & tokens & Hnode & Hobservation & Hannotation & Hrole & Hactual).
  pose proof (L.a_source_field_has_one_selected_projection context sources _ _ _ _ Hactual Hselected) as ->.
  pose proof (proj2 (pair_auxiliary_roles_have_no_dynamic_payload
    selected field local_offset entry key value slot tokens (V.push_segments input) Hpair Hrole)) as Hsegments.
  destruct (L.a_source_auxiliary_retains_its_selected_field_compilation
    context sources roots chunks source_index field_index local_offset field position node observation selected Hsource Hselected)
    as (mapped & base & compiled & Hmapping & Hcompile & Hlocal_node & Hposition).
  destruct (an_existing_pair_auxiliary_has_exactly_the_original_mapped_key_then_value
    (R.SourceRoots (firstn source_index roots)) field mapped selected local_offset entry key value base compiled node
    Hmapping Hpair Hcompile Hlocal_node) as (mapped_key & mapped_value & Hkey & Hvalue & Hchildren & Horder).
  exact (an_admitted_pair_push_precedes_its_continuation
    allocate source_index field_index entry (firstn source_index roots) key value mapped_key mapped_value
    position node observation input before Hkey Hvalue Hallocate Hsegments Hchildren Hnode Hobservation Hannotation
    Hprefix Hbounds (Hpush_allocate input Hannotation)).
Qed.

Theorem pair_storage_failure_prevents_both_lookups_push_and_continuation :
  forall allocate source field entry prior_roots key value position before continuation,
  allocate (N.PairChildren source field entry) 2 = false ->
  PairEntryObserved allocate source field entry prior_roots key value position before continuation
    [(N.PairChildren source field entry, 2)]
    (F.FieldPreparationRefused (N.PreparationAllocationFailure (N.PairChildren source field entry)) before).
Proof.
  intros. exists (N.local_observation [(N.PairChildren source field entry, 2)]
    (N.PreparationRefused (N.PreparationAllocationFailure (N.PairChildren source field entry)))).
  split; [apply N.references_storage_refused; exact H|]. apply F.stop_after_preparation. reflexivity.
Qed.

Theorem a_refused_pair_reservation_has_only_its_exact_failure_observation :
  forall allocate source field entry prior_roots key value position before continuation calls result,
  allocate (N.PairChildren source field entry) 2 = false ->
  PairEntryObserved allocate source field entry prior_roots key value position before continuation calls result ->
  calls = [(N.PairChildren source field entry, 2)] /\
  result = F.FieldPreparationRefused (N.PreparationAllocationFailure (N.PairChildren source field entry)) before.
Proof.
  intros allocate source field entry prior_roots key value position before continuation calls result Hallocate
    (preparation & Hpreparation & Hobserved).
  pose proof (N.reference_storage_failure_precedes_the_first_lookup
    allocate (N.PairChildren source field entry) prior_roots [key; value] preparation Hallocate Hpreparation) as ->.
  exact (F.preparation_refusal_preserves_its_exact_private_state_and_call_prefix
    (list nat) (N.local_observation [(N.PairChildren source field entry, 2)]
      (N.PreparationRefused (N.PreparationAllocationFailure (N.PairChildren source field entry))))
    before _ calls result (N.PreparationAllocationFailure (N.PairChildren source field entry)) eq_refl Hobserved).
Qed.

Theorem a_first_missing_pair_reference_prevents_push_and_continuation :
  forall allocate source field entry prior_roots key value missing position before continuation,
  allocate (N.PairChildren source field entry) 2 = true -> V.FirstMissingRoot prior_roots [key; value] missing ->
  PairEntryObserved allocate source field entry prior_roots key value position before continuation
    [(N.PairChildren source field entry, 2)]
    (F.FieldPreparationRefused (N.PreparationReferenceFailure missing) before).
Proof.
  intros. exists (N.local_observation [(N.PairChildren source field entry, 2)]
    (N.PreparationRefused (N.PreparationReferenceFailure missing))).
  split; [apply N.references_lookup_refused; assumption|]. apply F.stop_after_preparation. reflexivity.
Qed.

Theorem a_refused_pair_push_keeps_its_actual_private_state_without_the_continuation :
  forall allocate source field entry prior_roots key value mapped_key mapped_value position before error after continuation,
  allocate (N.PairChildren source field entry) 2 = true ->
  R.SourceRoots prior_roots key = Some mapped_key -> R.SourceRoots prior_roots value = Some mapped_value ->
  F.ExistingPushAt context labels sources emitted roots chunks concrete limits allocations position []
    [mapped_key; mapped_value] before (U.PushRefused error after) ->
  PairEntryObserved allocate source field entry prior_roots key value position before continuation
    [(N.PairChildren source field entry, 2)] (F.FieldPushRefused error after).
Proof.
  intros. exists (N.local_observation [(N.PairChildren source field entry, 2)] (N.PreparationReady [mapped_key; mapped_value])).
  split; [apply N.references_prepared; [exact H|repeat constructor; assumption]|].
  change (F.ContinueAfterPreparation
    (N.local_observation [(N.PairChildren source field entry, 2)] (N.PreparationReady [mapped_key; mapped_value])) before
    (fun children => F.ContinueAfterExistingPush context labels sources emitted roots chunks concrete limits allocations
      position [] children before continuation) ([(N.PairChildren source field entry, 2)] ++ []) (F.FieldPushRefused error after)).
  apply F.continue_after_preparation with (value := [mapped_key; mapped_value]); [reflexivity|].
  apply F.stop_after_existing_push. exact H2.
Qed.

Inductive PairEntriesObserved {Entry : Type} (is_pair : Entry -> nat -> nat -> Prop)
    allocate source field prior_roots
    : nat -> nat -> list Entry -> U.BuilderState ->
      (list nat -> U.BuilderState -> list N.PreparationCall -> F.FieldExit -> Prop) ->
      list N.PreparationCall -> F.FieldExit -> Prop :=
| pair_entries_done : forall entry position before continuation calls result,
    continuation [] before calls result ->
    PairEntriesObserved is_pair allocate source field prior_roots entry position [] before continuation calls result
| pair_entries_next : forall entry position original rest key value before continuation calls result,
    is_pair original key value ->
    PairEntryObserved allocate source field entry prior_roots key value position before
      (fun index after => PairEntriesObserved is_pair allocate source field prior_roots (S entry) (S position) rest after
        (fun later_roots final_state => continuation (index :: later_roots) final_state)) calls result ->
    PairEntriesObserved is_pair allocate source field prior_roots entry position (original :: rest) before continuation calls result.

Theorem a_pair_entry_storage_refusal_prevents_the_remaining_entries :
  forall Entry (is_pair : Entry -> nat -> nat -> Prop) allocate source field prior_roots
    entry position original rest key value before continuation,
  is_pair original key value -> allocate (N.PairChildren source field entry) 2 = false ->
  PairEntriesObserved is_pair allocate source field prior_roots entry position (original :: rest) before continuation
    [(N.PairChildren source field entry, 2)]
    (F.FieldPreparationRefused (N.PreparationAllocationFailure (N.PairChildren source field entry)) before).
Proof.
  intros. apply pair_entries_next with (key := key) (value := value); [exact H|].
  apply pair_storage_failure_prevents_both_lookups_push_and_continuation. exact H0.
Qed.

Theorem source_bound_pair_entries_complete_in_original_order :
  forall Entry (is_pair : Entry -> nat -> nat -> Prop) entries allocate source_index field_index entry position before,
  Forall (fun original => exists key value, is_pair original key value) entries ->
  (forall offset original key value,
    nth_error entries offset = Some original -> is_pair original key value ->
    exists local_offset field selected node observation,
      L.SourceAuxiliaryAt context sources roots chunks source_index field_index local_offset field (position + offset) node observation /\
      L.SourceFieldProjectionAt context sources source_index field_index selected /\
      PairAuxiliaryInput selected field local_offset (entry + offset) key value) ->
  A.ArenaMaterialization context sources emitted roots chunks concrete -> V.SourceLabelsCover context labels ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete ->
  (forall offset, offset < length entries -> allocate (N.PairChildren source_index field_index (entry + offset)) 2 = true) ->
  (forall offset node observation input, offset < length entries ->
    V.AnnotationAt context labels sources roots chunks (position + offset) node observation input ->
    V.PushAllocationsReady (allocations (position + offset)) input) ->
  exists after,
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (position + length entries) after /\
    forall continuation later_calls result, continuation (seq position (length entries)) after later_calls result ->
      PairEntriesObserved is_pair allocate source_index field_index (firstn source_index roots) entry position entries before continuation
        (map (fun index => (N.PairChildren source_index field_index index, 2)) (seq entry (length entries)) ++ later_calls) result.
Proof.
  intros Entry is_pair entries. induction entries as [|original rest IH];
    intros allocate source_index field_index entry position before Hshape Hsites Harena Hlabels Hprefix Hbounds Hallocate Hpush_allocate.
  - exists before. split; [now rewrite Nat.add_0_r|]. intros continuation later_calls result Hlater.
    apply pair_entries_done. exact Hlater.
  - inversion Hshape as [|actual actual_rest Hfirst Hrest]; subst. destruct Hfirst as (key & value & Hpair).
    destruct (Hsites 0 original key value eq_refl Hpair) as (local_offset & field & selected & node & observation & Hsource & Hselected & Hinput).
    rewrite Nat.add_0_r in Hsource, Hinput.
    assert (Hfirst_allocate : allocate (N.PairChildren source_index field_index entry) 2 = true).
    { specialize (Hallocate 0 ltac:(cbn; lia)). now rewrite Nat.add_0_r in Hallocate. }
    assert (Hfirst_push : forall input,
      V.AnnotationAt context labels sources roots chunks position node observation input ->
      V.PushAllocationsReady (allocations position) input).
    { intros input Hannotation. specialize (Hpush_allocate 0 node observation input ltac:(cbn; lia)).
      rewrite Nat.add_0_r in Hpush_allocate. apply Hpush_allocate. exact Hannotation. }
    destruct (a_source_bound_pair_uses_its_original_entry_and_actual_auxiliary_offset
      allocate source_index field_index local_offset field selected entry key value position node observation before
      Hsource Hselected Hinput Harena Hlabels Hprefix Hbounds Hfirst_allocate
      Hfirst_push) as (next & Hnext & Hstep).
    assert (Hrest_sites : forall offset item k v,
      nth_error rest offset = Some item -> is_pair item k v ->
      exists local field selected node observation,
        L.SourceAuxiliaryAt context sources roots chunks source_index field_index local field (S position + offset) node observation /\
        L.SourceFieldProjectionAt context sources source_index field_index selected /\
        PairAuxiliaryInput selected field local (S entry + offset) k v).
    { intros offset item k v Hitem Hkv.
      destruct (Hsites (S offset) item k v Hitem Hkv) as (local & field' & selected' & node' & observation' & Hsource' & Hselected' & Hinput').
      exists local, field', selected', node', observation'.
      replace (S position + offset) with (position + S offset) by lia.
      replace (S entry + offset) with (entry + S offset) by lia. auto. }
    assert (Hrest_allocate : forall offset, offset < length rest ->
      allocate (N.PairChildren source_index field_index (S entry + offset)) 2 = true).
    { intros offset Hoffset. replace (S entry + offset) with (entry + S offset) by lia.
      apply Hallocate. cbn. lia. }
    assert (Hrest_push : forall offset node observation input, offset < length rest ->
      V.AnnotationAt context labels sources roots chunks (S position + offset) node observation input ->
      V.PushAllocationsReady (allocations (S position + offset)) input).
    { intros offset node' observation' input Hoffset Hannotation.
      replace (S position + offset) with (position + S offset) in Hannotation |- * by lia.
      apply (Hpush_allocate (S offset) node' observation' input); [cbn; lia|exact Hannotation]. }
    destruct (IH allocate source_index field_index (S entry) (S position) next Hrest Hrest_sites
      Harena Hlabels Hnext Hbounds Hrest_allocate Hrest_push) as (after & Hafter & Hfinish).
    exists after. split.
    + replace (position + length (original :: rest)) with (S position + length rest) by (cbn; lia). exact Hafter.
    + intros continuation later_calls result Hlater.
      apply pair_entries_next with (key := key) (value := value); [exact Hpair|].
      cbn [length seq map app]. apply Hstep.
      apply Hfinish. exact Hlater.
Qed.

End ExistingArena.

Example two_original_pairs_keep_key_value_order_under_a_nonidentity_root_map :
  Forall2 (R.CollectionEntryMapped (R.SourceRoots [4;8]))
    [C.CollectionKeyValue 0 1; C.CollectionKeyValue 1 0]
    [C.CollectionKeyValue 4 8; C.CollectionKeyValue 8 4] /\
  P.compile_pair_entries 10 (P.machine_op 20 []) [C.CollectionKeyValue 4 8; C.CollectionKeyValue 8 4] =
    Some ([P.machine_node (P.machine_op 20 []) [4;8] false;
           P.machine_node (P.machine_op 20 []) [8;4] false], [10;11]).
Proof. split; [repeat constructor|reflexivity]. Qed.

Example pathmap_entry_zero_uses_auxiliary_one_after_its_mode :
  PairAuxiliaryInput
    (P.ProjectInlinePathMap (P.machine_op 10 []) (P.machine_op 11 []) (P.machine_op 12 []) (P.machine_op 13 []))
    (C.PathMapRefs C.PathMapMapMode [C.PathMapKeyValue 0 1]) 1 0 0 1.
Proof. constructor. reflexivity. Qed.

End RewriteProjectionPairPreparation.
