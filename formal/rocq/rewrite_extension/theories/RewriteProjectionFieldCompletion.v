From Stdlib Require Import List PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionFieldDispatch.
Import ListNotations.
Module D := RewriteProjectionFieldDispatch.RewriteProjectionFieldDispatch.
Module T := RewriteProjectionFieldDispatch.T.
Module H := RewriteProjectionFieldDispatch.H.
Module J := RewriteProjectionFieldDispatch.J.
Module L := RewriteProjectionFieldDispatch.L.
Module F := RewriteProjectionFieldDispatch.F.
Module N := RewriteProjectionFieldDispatch.N.
Module V := RewriteProjectionFieldDispatch.V.
Module U := RewriteProjectionFieldDispatch.U.
Module B := RewriteProjectionFieldDispatch.B.
Module C := RewriteProjectionFieldDispatch.C.
Module M := RewriteProjectionFieldDispatch.M.
Module P := RewriteProjectionFieldDispatch.P.
Module R := RewriteProjectionFieldDispatch.R.
Module A := RewriteProjectionFieldDispatch.A.
Module E := RewriteProjectionFieldDispatch.E.
Module Q := RewriteProjectionFieldDispatch.Q.

Module RewriteProjectionFieldCompletion.

Theorem payload_leaf_roles_preserve_the_same_original_dynamic_segments :
  forall original left right left_slot right_slot left_tokens right_tokens left_segments right_segments,
  L.PayloadLeaf original ->
  E.FieldRole left original 0 left_slot left_tokens left_segments ->
  E.FieldRole right original 0 right_slot right_tokens right_segments -> left_segments = right_segments.
Proof.
  intros original left right left_slot right_slot left_tokens right_tokens left_segments right_segments Hleaf Hleft Hright.
  inversion Hleaf; subst; inversion Hleft; subst; inversion Hright; subst; reflexivity.
Qed.

Theorem source_mapping_preserves_the_inline_reservation_count :
  forall resolve original mapped projection,
  R.FieldReferencesMapped resolve original mapped ->
  U.inline_additional_children projection original = U.inline_additional_children projection mapped.
Proof.
  intros resolve original mapped projection Hmapping.
  destruct Hmapping; destruct projection; cbn [U.inline_additional_children]; try reflexivity.
  all: match goal with Hentries : Forall2 _ ?entries ?targets |- _ =>
    pose proof (E.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hentries) as Hlength
  end; now rewrite Hlength.
Qed.

Theorem compiled_inline_parent_counts_come_from_original_entries :
  forall resolve original mapped projection position compiled,
  R.FieldReferencesMapped resolve original mapped ->
  U.inline_projection projection = true ->
  P.compile_field position projection mapped = Some compiled ->
  U.inline_additional_children projection original = Some (length (P.compiled_parent_children compiled)).
Proof.
  intros. rewrite (source_mapping_preserves_the_inline_reservation_count _ _ _ _ H).
  eapply U.an_inline_field_reserves_its_exact_parent_child_roster; eauto.
Qed.

Theorem scope_compilation_retains_one_arity_leaf_and_the_original_body_mapping :
  forall resolve domain arity body mapped position template compiled,
  R.FieldReferencesMapped resolve (C.ScopeRef domain arity body) mapped ->
  P.compile_field position (P.ProjectScope domain template) mapped = Some compiled ->
  exists target node, resolve body = Some target /\ compiled = P.compiled_field [node] [position; target].
Proof.
  intros resolve domain arity body mapped position template compiled Hmapping Hcompile.
  inversion Hmapping; subst. cbn [P.compile_field] in Hcompile. rewrite Nat.eqb_refl in Hcompile.
  injection Hcompile as <-. do 2 eexists. split; [eassumption|reflexivity].
Qed.

Definition FieldHelpersReady allocate source field original projection :=
  (L.PayloadLeaf original -> forall slot tokens segments,
    E.FieldRole projection original 0 slot tokens segments ->
    L.PayloadAllocationsReady allocate source field segments) /\
  (forall requested, L.VectorFieldInput projection original requested ->
    allocate (N.FieldChildren source field) (length requested) = true) /\
  match projection, original with
  | P.ProjectScope _ _, C.ScopeRef _ _ _ =>
      allocate (N.DynamicBytes source (Some field)) 4 = true /\
      allocate (N.DynamicSegments source (Some field)) 1 = true
  | P.ProjectPairCollection _ _ _ _, C.CollectionRefs _ entries =>
      allocate (N.PairRoots source field) (length entries) = true /\
      forall entry, entry < length entries -> allocate (N.PairChildren source field entry) 2 = true
  | P.ProjectInlinePairCollection _ _, C.CollectionRefs _ entries =>
      allocate (N.InlineParent source field) (length entries) = true /\
      forall entry, entry < length entries -> allocate (N.PairChildren source field entry) 2 = true
  | P.ProjectInlineValueCollection _, C.CollectionRefs _ entries =>
      allocate (N.InlineParent source field) (length entries) = true
  | P.ProjectInlinePathMap _ _ _ _, C.PathMapRefs mode entries =>
      allocate (N.InlineParent source field) (length entries + 1) = true /\
      forall entry, mode = C.PathMapMapMode -> entry < length entries ->
        allocate (N.PairChildren source field entry) 2 = true
  | _, _ => True
  end.

Definition ParentContributionBounds limits before current compiled :=
  current + length (P.compiled_parent_children compiled) <= U.word_ceiling limits /\
  U.used_children before + (current + length (P.compiled_parent_children compiled)) <= U.word_ceiling limits /\
  U.used_children before + (current + length (P.compiled_parent_children compiled)) <= U.projected_child_limit limits.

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

Definition FieldPushesReady position compiled :=
  forall offset node observation input, offset < length (P.compiled_field_nodes compiled) ->
    V.AnnotationAt context labels sources roots chunks (position + offset) node observation input ->
    V.PushAllocationsReady (allocations (position + offset)) input.

Theorem actual_scope_auxiliaries_supply_the_existing_scope_source_interface :
  forall source_index field_index domain arity body position node observation,
  L.SourceAuxiliaryAt context sources roots chunks source_index field_index 0
    (C.ScopeRef domain arity body) position node observation ->
  F.SourceScopeAt context sources roots chunks source_index field_index position node observation arity body.
Proof.
  intros source_index field_index domain arity body position node observation
    (source & chunk & offset & root & Hsource & Hchunk & Hroot & Hposition & Hnode & Hobservation & Hnotroot & Hfield & Horigin).
  exists source, chunk, offset, root, domain. repeat split; assumption.
Qed.

Theorem actual_fields_complete_through_the_existing_branch_helpers :
  forall allocate source_index source field_index original projection mapped position compiled before current,
  nth_error sources source_index = Some source ->
  nth_error (C.node_fields (snd source)) field_index = Some original ->
  R.FieldReferencesMapped (R.SourceRoots (firstn source_index roots)) original mapped ->
  L.SourceFieldProjectionAt context sources source_index field_index projection ->
  P.compile_field position projection mapped = Some compiled ->
  (forall local node, nth_error (P.compiled_field_nodes compiled) local = Some node ->
    exists observation, L.SourceAuxiliaryAt context sources roots chunks source_index field_index local
      original (position + local) node observation) ->
  A.ArenaMaterialization context sources emitted roots chunks concrete -> V.SourceLabelsCover context labels ->
  V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
  V.ArenaBounds limits concrete ->
  ParentContributionBounds limits before current compiled ->
  FieldHelpersReady allocate source_index field_index original projection -> FieldPushesReady position compiled ->
  exists calls after,
    D.FieldDispatchObserved context labels sources emitted roots chunks concrete limits allocations
      allocate source_index field_index position before current original projection
      (P.compiled_parent_children compiled) calls (F.FieldCompleted after) /\
    V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
      (position + length (P.compiled_field_nodes compiled)) after.
Proof.
  intros allocate source_index source field_index original projection mapped position compiled before current
    Hsource Horiginal Hmapping Hselected Hcompile Hsites Harena Hlabels Hprefix Hbounds Hparent Hhelpers Hpushes.
  pose proof (D.existing_compilation_and_mapping_cover_every_original_field _ _ _ _ _ _ Hmapping Hcompile) as Hcase.
  destruct Hcase as [reference|none reference|projection original Hleaf|projection original requested Hvector|
    domain template arity body|kind spine pair order entries|kind pair entries|kind entries|empty set map pair mode entries].
  - destruct (L.a_mapped_direct_field_has_exactly_the_existing_compiler_contribution
      (firstn source_index roots) _ reference mapped position _ compiled before
      (L.direct_child reference) Hmapping Hcompile) as (target & Htarget & Hnodes & Hchildren & Hdirect).
    exists [], before. split.
    + rewrite Hchildren. constructor. exact Hdirect.
    + rewrite Hnodes, Nat.add_0_r. exact Hprefix.
  - destruct (L.a_mapped_direct_field_has_exactly_the_existing_compiler_contribution
      (firstn source_index roots) _ reference mapped position _ compiled before
      (L.direct_optional reference) Hmapping Hcompile) as (target & Htarget & Hnodes & Hchildren & Hdirect).
    exists [], before. split.
    + rewrite Hchildren. constructor. exact Hdirect.
    + rewrite Hnodes, Nat.add_0_r. exact Hprefix.
  - pose proof (L.payload_leaf_mapping_preserves_the_complete_original_field _ _ _ Hleaf Hmapping) as ->.
    destruct (L.a_payload_leaf_compiles_to_one_childless_node_and_its_actual_root
      _ _ _ _ Hleaf Hcompile) as (node & Hcompiled & Hchildren & Horder).
    assert (Hlocal : nth_error (P.compiled_field_nodes compiled) 0 = Some node) by (rewrite Hcompiled; reflexivity).
    destruct (Hsites 0 node Hlocal) as (observation & Hsite). rewrite Nat.add_0_r in Hsite.
    destruct (L.a_source_auxiliary_supplies_its_actual_push_and_original_payload
      context labels sources emitted roots chunks concrete source_index field_index 0 original position node observation
      Hsite Harena Hlabels) as (input & actual & slot & tokens & Hnode & Hobservation & Hannotation & Hrole & Hactual).
    pose proof (L.a_source_field_has_one_selected_projection context sources source_index field_index _ _ Hactual Hselected) as ->.
    assert (Hpayload : forall selected chosen_slot chosen_tokens segments,
      E.FieldRole selected original 0 chosen_slot chosen_tokens segments ->
      L.PayloadAllocationsReady allocate source_index field_index segments).
    { intros selected chosen_slot chosen_tokens segments Hchosen.
      pose proof (payload_leaf_roles_preserve_the_same_original_dynamic_segments
        _ _ _ _ _ _ _ _ _ Hleaf Hchosen Hrole) as ->.
      exact (proj1 Hhelpers Hleaf slot tokens _ Hrole). }
    assert (Hpush : forall actual_input,
      V.AnnotationAt context labels sources roots chunks position node observation actual_input ->
      V.PushAllocationsReady (allocations position) actual_input).
    { intros actual_input Hactual_input.
      pose proof (Hpushes 0 node observation actual_input) as Hready. rewrite Nat.add_0_r in Hready.
      apply Hready; [rewrite Hcompiled; cbn; lia|exact Hactual_input]. }
    destruct (L.a_source_bound_payload_leaf_uses_its_actual_bytes_and_existing_push
      context labels sources emitted roots chunks concrete limits allocations allocate source_index field_index original
      position node observation before Hsite Hleaf Harena Hlabels Hprefix Hbounds Hpayload Hpush)
      as (segments & calls & after & (selected & chosen_slot & chosen_tokens & Hchosen_projection & Hchosen_role) & Hexecute & Hafter).
    pose proof (L.a_source_field_has_one_selected_projection context sources source_index field_index _ _ Hchosen_projection Hselected) as ->.
    exists calls, after. split.
    + rewrite Hcompiled. cbn [P.compiled_parent_children]. eapply D.dispatch_payload; [exact Hchosen_role|exact Hexecute|reflexivity].
    + rewrite Hcompiled. cbn [P.compiled_field_nodes length]. replace (position + 1) with (S position) by lia. exact Hafter.
  - destruct (L.vector_field_input_retains_its_original_ordered_mapping _ _ _ _ _ Hvector Hmapping)
      as (resolved & Hmapped_vector & Hresolved).
    destruct (L.a_vector_field_compiles_to_one_spine_with_the_resolved_children
      _ _ _ _ _ Hmapped_vector Hcompile) as (node & Hcompiled & Hchildren).
    assert (Hlocal : nth_error (P.compiled_field_nodes compiled) 0 = Some node) by (rewrite Hcompiled; reflexivity).
    destruct (Hsites 0 node Hlocal) as (observation & Hsite). rewrite Nat.add_0_r in Hsite.
    assert (Hpush : forall input, V.AnnotationAt context labels sources roots chunks position node observation input ->
      V.PushAllocationsReady (allocations position) input).
    { intros input Hinput.
      pose proof (Hpushes 0 node observation input) as Hready. rewrite Nat.add_0_r in Hready.
      apply Hready; [rewrite Hcompiled; cbn; lia|exact Hinput]. }
    destruct (L.a_source_bound_vector_field_resolves_original_references_before_its_spine
      context labels sources emitted roots chunks concrete limits allocations allocate source_index field_index original
      projection requested position node observation before Hsite Hselected Hvector Harena Hlabels Hprefix Hbounds
      (proj1 (proj2 Hhelpers) requested Hvector) Hpush) as (after & Hexecute & Hafter).
    exists [(N.FieldChildren source_index field_index, length requested)], after. split.
    + rewrite Hcompiled. cbn [P.compiled_parent_children]. eapply D.dispatch_vector; [exact Hvector|exact Hexecute|reflexivity].
    + rewrite Hcompiled. cbn [P.compiled_field_nodes length]. replace (position + 1) with (S position) by lia. exact Hafter.
  - destruct (scope_compilation_retains_one_arity_leaf_and_the_original_body_mapping
      _ _ _ _ _ _ _ _ Hmapping Hcompile) as (target & node & Htarget & Hcompiled).
    assert (Hlocal : nth_error (P.compiled_field_nodes compiled) 0 = Some node) by (rewrite Hcompiled; reflexivity).
    destruct (Hsites 0 node Hlocal) as (observation & Hsite). rewrite Nat.add_0_r in Hsite.
    pose proof (actual_scope_auxiliaries_supply_the_existing_scope_source_interface _ _ _ _ _ _ _ _ Hsite) as Hscope.
    destruct Hhelpers as [_ [_ [Hbytes Hsegments]]].
    assert (Hpush : forall input, V.AnnotationAt context labels sources roots chunks position node observation input ->
      V.PushAllocationsReady (allocations position) input).
    { intros input Hinput.
      pose proof (Hpushes 0 node observation input) as Hready. rewrite Nat.add_0_r in Hready.
      apply Hready; [rewrite Hcompiled; cbn; lia|exact Hinput]. }
    destruct (F.a_source_bound_scope_succeeds_with_the_existing_arity_and_body
      context labels sources emitted roots chunks concrete limits allocations allocate source_index field_index position node observation
      arity body before Hscope Harena Hlabels Hprefix Hbounds Hbytes Hsegments Hpush)
      as (actual_target & after & Hactual_target & Harity & Hexecute & Hafter).
    assert (actual_target = target) by congruence. subst actual_target.
    exists [(N.DynamicBytes source_index (Some field_index), 4); (N.DynamicSegments source_index (Some field_index), 1)], after.
    split.
    + rewrite Hcompiled. cbn [P.compiled_parent_children]. constructor. exact Hexecute.
    + rewrite Hcompiled. cbn [P.compiled_field_nodes length]. replace (position + 1) with (S position) by lia. exact Hafter.
  - destruct Hhelpers as [_ [_ [Hroots Hpairs]]].
    destruct (J.a_pair_collection_compiles_its_exact_original_entry_count_and_final_spine
      _ _ _ _ _ _ _ _ _ Hmapping Hcompile) as (pair_nodes & Hcount & Hnodes & Hchildren & Hshape).
    assert (Hpush : forall offset node observation input, offset <= length entries ->
      V.AnnotationAt context labels sources roots chunks (position + offset) node observation input ->
      V.PushAllocationsReady (allocations (position + offset)) input).
    { intros. eapply Hpushes; [rewrite Hnodes, length_app; cbn; lia|eassumption]. }
    destruct (J.an_existing_pair_collection_completes_with_one_root_reservation_and_its_final_spine
      context labels sources emitted roots chunks concrete limits allocations allocate source_index field_index kind entries mapped
      position spine pair order compiled before Hmapping Hselected Hcompile Hsites Harena Hlabels Hprefix Hbounds Hroots Hpairs Hpush)
      as (after & Hexecute & Hafter).
    eexists; exists after. split; [constructor; exact Hexecute|exact Hafter].
  - pose proof (compiled_inline_parent_counts_come_from_original_entries _ _ _
      (P.ProjectInlinePairCollection kind pair) _ _ Hmapping eq_refl Hcompile) as Hcount.
    cbn [U.inline_additional_children] in Hcount. injection Hcount as Hcount.
    destruct Hparent as [Hpending [Hword Hlimit]]. rewrite <- Hcount in Hpending, Hword, Hlimit.
    destruct Hhelpers as [_ [_ [Hallocate Hpairs]]].
    pose proof (proj1 (J.inline_pair_compilation_retains_the_original_count_and_returned_roots
      _ _ _ _ _ _ _ Hmapping Hcompile)) as Hnodes.
    assert (Hpush : forall offset node observation input, offset < length entries ->
      V.AnnotationAt context labels sources roots chunks (position + offset) node observation input ->
      V.PushAllocationsReady (allocations (position + offset)) input).
    { intros. eapply Hpushes; [now rewrite Hnodes|eassumption]. }
    destruct (J.an_existing_inline_pair_field_reserves_its_parent_then_emits_only_pairs
      context labels sources emitted roots chunks concrete limits allocations allocate source_index source field_index kind entries
      mapped position pair compiled before current Hsource Horiginal Hmapping Hselected Hcompile Hsites Harena Hlabels Hprefix Hbounds
      Hpending Hword Hlimit Hallocate Hpairs Hpush) as (after & Hexecute & Hafter).
    eexists; exists after. split; [constructor; exact Hexecute|exact Hafter].
  - pose proof (compiled_inline_parent_counts_come_from_original_entries _ _ _
      (P.ProjectInlineValueCollection kind) _ _ Hmapping eq_refl Hcompile) as Hcount.
    cbn [U.inline_additional_children] in Hcount. injection Hcount as Hcount.
    destruct Hparent as [Hpending [Hword Hlimit]]. rewrite <- Hcount in Hpending, Hword, Hlimit.
    destruct Hhelpers as [_ [_ Hallocate]].
    destruct (J.an_existing_inline_value_field_reserves_only_the_parent_and_preserves_the_builder
      context sources roots limits allocate source_index source field_index kind entries mapped position compiled before current
      Hsource Horiginal Hmapping Hselected Hcompile Hpending Hword Hlimit Hallocate) as [Hnodes Hexecute].
    eexists; exists before. split; [constructor; exact Hexecute|now rewrite Hnodes, Nat.add_0_r].
  - pose proof (compiled_inline_parent_counts_come_from_original_entries _ _ _
      (P.ProjectInlinePathMap empty set map pair) _ _ Hmapping eq_refl Hcompile) as Hcount.
    cbn [U.inline_additional_children] in Hcount. injection Hcount as Hcount.
    destruct Hparent as [Hpending [Hword Hlimit]]. rewrite <- Hcount in Hpending, Hword, Hlimit.
    replace (S (length entries)) with (length entries + 1) in Hpending, Hword, Hlimit by lia.
    destruct Hhelpers as [_ [_ [Hallocate Hpairs]]].
    destruct (H.an_existing_pathmap_field_emits_its_mode_before_original_entries
      context labels sources emitted roots chunks concrete limits allocations allocate source_index field_index mode entries mapped
      position empty set map pair compiled before current Hmapping Hselected Hcompile Hsites Harena Hlabels Hprefix Hbounds
      Hpending Hword Hlimit Hallocate Hpairs Hpushes) as (after & Hexecute & Hafter).
    eexists; exists after. split; [constructor; exact Hexecute|exact Hafter].
Qed.

Theorem one_actual_source_witness_supplies_every_field_and_its_parent_bounds :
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
    forall field_index block original,
      nth_error blocks field_index = Some block ->
      nth_error (C.node_fields (snd source)) field_index = Some original ->
      exists schema observation mapped,
        nth_error (Q.signature_fields declaration) field_index = Some schema /\
        nth_error (Q.machine_fields projection) field_index = Some observation /\
        nth_error mapped_fields field_index = Some mapped /\
        D.SourceFieldSelectionAt context sources source_index field_index original observation /\
        R.FieldReferencesMapped (R.SourceRoots (firstn source_index roots)) original mapped /\
        L.SourceFieldProjectionAt context sources source_index field_index (Q.observed_projection observation) /\
        P.compile_field
          (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn field_index blocks)))
          (Q.observed_projection observation) mapped = Some (fst block) /\
        (forall local node, nth_error (P.compiled_field_nodes (fst block)) local = Some node ->
          exists observed, L.SourceAuxiliaryAt context sources roots chunks source_index field_index local original
            (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn field_index blocks)) + local)
            node observed) /\
        forall before,
          V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
            (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn field_index blocks))) before ->
          V.ArenaBounds limits concrete ->
          ParentContributionBounds limits before (length (M.block_children (firstn field_index blocks))) (fst block).
Proof.
  intros source_index source Harena Hsource.
  pose proof Harena as [_ [Hchunk_count [_ [_ Hchunks]]]].
  assert (Hsource_bound : source_index < length chunks).
  { rewrite Hchunk_count. apply nth_error_Some. rewrite Hsource. discriminate. }
  destruct (E.bounded_positions_select_existing_nodes _ _ _ Hsource_bound) as (chunk & Hchunk).
  destruct (Hchunks _ _ Hchunk) as (actual_source & root & Hactual_source & Hroot & Hselected).
  assert (actual_source = source) by congruence. subst actual_source.
  destruct Hselected as [declaration projection mapped_fields nodes children blocks tokens segments main main_observation
    Hrow Hheader Hmapping Hfields Hpayload Hcompile_node Hmain_material Hsuffix Hconcrete Hroot_position].
  pose proof Hfields as [Hcompatible [Hfits [Hcompile_fields [Hblock_count [_ [_ Hat]]]]]].
  rewrite Hsuffix, Hroot_position in Hcompile_node.
  destruct (T.existing_node_compilation_retains_the_exact_parent_children_and_order
    _ _ _ _ _ _ _ Hcompile_fields Hcompile_node) as [Hmain_children Hmain_order].
  destruct (E.materialization_preserves_the_existing_node_shape _ _ _ _ _ Hmain_material)
    as [Hobserved_children Hobserved_order].
  assert (Hlocal_main : nth_error (fst chunk) (length nodes) = Some main).
  { rewrite Hsuffix, nth_error_app2, Nat.sub_diag; [reflexivity|lia]. }
  pose proof (M.composed_field_observations_retain_every_emitted_node _ _ _ _ _ _ _ _ _ Hfields) as Hglobal_counts.
  assert (Hlocal_main_observation : nth_error (snd chunk) (length nodes) = Some main_observation).
  { rewrite Hconcrete, nth_error_app2 by lia.
    replace (length nodes - length (M.block_observations blocks)) with 0 by lia. reflexivity. }
  destruct (A.source_and_local_offsets_select_the_same_arena_node_and_observation
    _ _ _ _ _ _ _ _ _ _ _ _ _ Harena Hchunk Hlocal_main Hlocal_main_observation)
    as [Hglobal_main Hglobal_main_observation].
  exists declaration, projection, mapped_fields, nodes, children, blocks.
  split; [exact Hrow|]. split; [exact Hmapping|]. split; [exact Hfields|].
  intros field_index block original Hblock Horiginal.
  destruct (F.field_entry_retains_original_inputs_even_without_auxiliary_nodes
    (firstn source_index roots) (length (A.chunk_nodes (firstn source_index chunks)))
    (Q.signature_fields declaration) (Q.machine_fields projection)
    (C.node_fields (snd source)) mapped_fields blocks field_index block original Hmapping Horiginal (Hat _ _ Hblock))
    as (schema & observation & mapped & Hschema & Hobservation & Hmapped & Htransport & Hprefix & Hcompile & Hmaterial).
  exists schema, observation, mapped.
  split; [exact Hschema|]. split; [exact Hobservation|]. split; [exact Hmapped|]. split.
  - exists source, declaration, projection, schema.
    split; [exact Hsource|]. split; [exact Horiginal|]. split; [exact Hrow|]. auto.
  - split; [exact Htransport|]. split.
    + exists source, declaration, projection, observation. auto.
    + split; [exact Hcompile|]. split.
      * intros local node Hlocal.
        pose proof (E.field_materialization_has_exactly_one_observation_per_existing_node _ _ _ _ _ Hmaterial) as Hcounts.
        assert (Hlocal_bound : local < length (snd block)).
        { rewrite Hcounts. apply nth_error_Some. rewrite Hlocal. discriminate. }
        destruct (E.bounded_positions_select_existing_nodes _ _ _ Hlocal_bound) as (observed & Hobserved).
        destruct (M.field_and_local_offsets_select_the_same_global_node_and_observation
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfields Hblock Hlocal Hobserved) as [Hglobal_node Hglobal_observed].
        assert (Hglobal_bound : length (M.block_nodes (firstn field_index blocks)) + local < length nodes).
        { apply nth_error_Some. rewrite Hglobal_node. discriminate. }
        destruct (A.each_field_observation_retains_the_exact_local_source_origin _ _ _ _ _ _ _ _ Hmaterial Hlocal Hobserved)
          as (template & local_tokens & local_segments & Horigin & Hnode_material).
        exists observed. exists source, chunk, (length (M.block_nodes (firstn field_index blocks)) + local), root.
        split; [exact Hsource|]. split; [exact Hchunk|]. split; [exact Hroot|]. split; [lia|]. split.
        -- rewrite Hsuffix, nth_error_app1 by exact Hglobal_bound. exact Hglobal_node.
        -- split.
           ++ rewrite Hconcrete, nth_error_app1 by lia. exact Hglobal_observed.
           ++ split; [lia|]. split; [exact Horiginal|].
              exists declaration, projection. split; [exact Hrow|]. split; [exact Hheader|].
              exists original, schema, observation, template, local_tokens, local_segments,
                mapped_fields, mapped, (M.block_nodes (firstn field_index blocks)),
                (M.block_children (firstn field_index blocks)), (fst block).
              split; [exact Horiginal|]. split; [exact Hschema|]. split; [exact Hobservation|].
              split; [exact Horigin|]. split; [exact Hnode_material|]. split; [exact Hmapping|].
              split; [exact Hmapped|]. split; [exact Hprefix|]. split; [exact Hcompile|].
              split; [exact Hlocal|reflexivity].
      * intros before Hbefore Hbounds.
        eapply T.source_field_blocks_supply_the_actual_parent_reservation_bounds; eauto.
        unfold U.observation_children. congruence.
Qed.

Theorem actual_source_callers_complete_each_field_without_assuming_helper_success :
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
    forall field_index block original observation allocate before order,
      nth_error blocks field_index = Some block ->
      nth_error (C.node_fields (snd source)) field_index = Some original ->
      nth_error (Q.machine_fields projection) field_index = Some observation ->
      V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
        (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn field_index blocks))) before ->
      V.ArenaBounds limits concrete -> field_index <= U.index_ceiling limits ->
      FieldHelpersReady allocate source_index field_index original (Q.observed_projection observation) ->
      FieldPushesReady
        (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn field_index blocks))) (fst block) ->
      exists calls after,
        D.FieldPreparationObserved context labels sources emitted roots chunks concrete limits allocations
          allocate source_index field_index original observation
          (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn field_index blocks)))
          before (length (M.block_children (firstn field_index blocks))) order
          (Some (P.compiled_parent_children (fst block), D.completed_parent_order observation order))
          calls (F.FieldCompleted after) /\
        V.SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations
          (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn field_index blocks)) +
            length (P.compiled_field_nodes (fst block))) after.
Proof.
  intros source_index source Harena Hlabels Hsource.
  destruct (one_actual_source_witness_supplies_every_field_and_its_parent_bounds source_index source Harena Hsource)
    as (declaration & projection & mapped_fields & nodes & children & blocks & Hrow & Hmapping & Hfields & Hinputs).
  exists declaration, projection, mapped_fields, nodes, children, blocks.
  split; [exact Hrow|]. split; [exact Hmapping|]. split; [exact Hfields|].
  intros field_index block original observation allocate before order Hblock Horiginal Hobservation Hprefix Hbounds Hindex Hhelpers Hpushes.
  destruct (Hinputs field_index block original Hblock Horiginal)
    as (schema & actual_observation & mapped & Hschema & Hactual_observation & Hmapped & Hselection & Htransport & Hselected & Hcompile & Hsites & Hparent).
  assert (actual_observation = observation) by congruence. subst actual_observation.
  destruct (actual_fields_complete_through_the_existing_branch_helpers allocate source_index source field_index original
    (Q.observed_projection observation) mapped
    (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn field_index blocks)))
    (fst block) before (length (M.block_children (firstn field_index blocks)))
    Hsource Horiginal Htransport Hselected Hcompile Hsites Harena Hlabels Hprefix Hbounds
    (Hparent before Hprefix Hbounds) Hhelpers Hpushes) as (calls & after & Hdispatch & Hafter).
  exists calls, after. split; [|exact Hafter].
  exact (D.a_checked_field_index_passes_the_original_field_to_its_existing_dispatch
    context labels sources emitted roots chunks concrete limits allocations allocate source_index field_index original observation
    (length (A.chunk_nodes (firstn source_index chunks)) + length (M.block_nodes (firstn field_index blocks)))
    before (length (M.block_children (firstn field_index blocks))) order
    (P.compiled_parent_children (fst block)) calls (F.FieldCompleted after) Hindex Hselection Hdispatch).
Qed.

End ExistingArena.
End RewriteProjectionFieldCompletion.
