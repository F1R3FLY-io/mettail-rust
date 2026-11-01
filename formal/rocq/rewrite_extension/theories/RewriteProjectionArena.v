From Stdlib Require Import List Arith.Compare_dec PeanoNat Lia.
From IntegratedRewrite Require Import RewriteProjectionComposition.
Import ListNotations.
Module M := RewriteProjectionComposition.RewriteProjectionComposition.
Module E := RewriteProjectionComposition.E.
Module Q := RewriteProjectionComposition.Q.
Module B := RewriteProjectionComposition.B.
Module P := RewriteProjectionComposition.P.
Module C := RewriteProjectionComposition.C.
Module R := RewriteProjectionComposition.R.

Module RewriteProjectionArena.

Theorem every_existing_source_position_has_its_exact_compilation_prefix :
  forall sources emitted roots index table source,
  R.ProjectionPrefix sources emitted roots -> nth_error sources index = Some (table, source) ->
  exists before_nodes before_roots mapped_fields suffix root later_nodes later_roots,
    R.ProjectionPrefix (firstn index sources) before_nodes before_roots /\
    length before_roots = index /\
    roots = before_roots ++ root :: later_roots /\
    emitted = before_nodes ++ suffix ++ later_nodes /\
    R.SourceRoots roots index = Some root /\
    Forall2 (R.FieldReferencesMapped (R.SourceRoots before_roots)) (C.node_fields source) mapped_fields /\
    P.compile_node (length before_nodes) table (C.node (C.node_op source) mapped_fields) = Some (suffix, root).
Proof.
  intros sources emitted roots index table source Hprefix. revert index table source.
  induction Hprefix as [|sources emitted roots table source mapped_fields suffix root Hprefix IH Hmapped Hcompile];
    intros index wanted_table wanted_source Hposition.
  - destruct index; discriminate.
  - destruct (lt_dec index (length sources)) as [Hprior|Hlast].
    + rewrite nth_error_app1 in Hposition by exact Hprior.
      destruct (IH _ _ _ Hposition) as (before_nodes & before_roots & fields & block & selected_root & later_nodes & later_roots &
        Hbefore & Hlength & Hroots & Hnodes & Hlookup & Hfields & Hblock).
      exists before_nodes, before_roots, fields, block, selected_root, (later_nodes ++ suffix), (later_roots ++ [root]).
      split.
      * rewrite firstn_app. replace (index - length sources) with 0 by lia. cbn. rewrite app_nil_r. exact Hbefore.
      * split; [exact Hlength|]. split.
        -- rewrite Hroots. rewrite <- app_assoc. reflexivity.
        -- split.
           ++ rewrite Hnodes. repeat rewrite <- app_assoc. reflexivity.
           ++ split.
              ** unfold R.SourceRoots in *. rewrite nth_error_app1; [exact Hlookup|].
                 rewrite (R.projection_prefix_has_one_root_per_source_node _ _ _ Hprefix). exact Hprior.
              ** split; assumption.
    + rewrite nth_error_app2 in Hposition by lia.
      destruct (index - length sources) as [|offset] eqn:Hoffset.
      * cbn in Hposition. injection Hposition as Htable Hsource. subst wanted_table wanted_source.
        assert (index = length sources) by lia. subst index.
        exists emitted, roots, mapped_fields, suffix, root, [], [].
        split.
        -- rewrite firstn_app, Nat.sub_diag, firstn_all. cbn. rewrite app_nil_r. exact Hprefix.
        -- split; [eapply R.projection_prefix_has_one_root_per_source_node; exact Hprefix|].
           split; [reflexivity|]. split; [now rewrite app_nil_r|]. split.
           ++ exact (proj1 (R.the_next_source_index_selects_the_emitted_main_root _ _ _ _ _ _ _ _ Hprefix Hcompile)).
           ++ split; assumption.
      * destruct offset; discriminate.
Qed.

Definition SourceChunk := (list P.MachineNode * list E.NodeObservation)%type.
Definition chunk_nodes (chunks : list SourceChunk) := concat (map fst chunks).
Definition chunk_observations (chunks : list SourceChunk) := concat (map snd chunks).

Definition SourceChunkAt {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    sources roots chunks index chunk :=
  exists source root,
    nth_error sources index = Some source /\ nth_error roots index = Some root /\
    M.SelectedNodeMaterialization context source (firstn index roots)
      (length (chunk_nodes (firstn index chunks))) (fst chunk) root (snd chunk).

Definition ArenaMaterialization {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    sources emitted roots chunks concrete :=
  Q.SelectedProjectionPrefix context sources emitted roots /\
  length chunks = length sources /\ emitted = chunk_nodes chunks /\ concrete = chunk_observations chunks /\
  forall index chunk, nth_error chunks index = Some chunk -> SourceChunkAt context sources roots chunks index chunk.

Definition LocalPayloadReady {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings) source :=
  exists declaration projection tokens segments,
    Q.SelectedProjectionRow context (fst source) declaration projection /\
    Forall2 E.FieldPayloadFits (Q.signature_fields declaration) (C.node_fields (snd source)) /\
    E.MainPayloadOrigin (Q.signature_payload_schema declaration) (C.core_payload (C.node_op (snd source))) tokens segments.

Lemma a_prefix_below_the_append_boundary_is_unchanged : forall (A : Type) (before later : list A) index,
  index <= length before -> firstn index (before ++ later) = firstn index before.
Proof. intros. rewrite firstn_app. replace (index - length before) with 0 by lia. cbn. now rewrite app_nil_r. Qed.

Lemma chunk_nodes_append : forall before later,
  chunk_nodes (before ++ later) = chunk_nodes before ++ chunk_nodes later.
Proof. intros. unfold chunk_nodes. now rewrite map_app, concat_app. Qed.

Lemma chunk_observations_append : forall before later,
  chunk_observations (before ++ later) = chunk_observations before ++ chunk_observations later.
Proof. intros. unfold chunk_observations. now rewrite map_app, concat_app. Qed.

Theorem the_empty_existing_arena_has_empty_materialization : forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings),
  ArenaMaterialization context [] [] [] [] [].
Proof.
  intros Grammar Bindings context. split; [exists []; split; constructor|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros [|index] chunk H; discriminate.
Qed.

Theorem one_materialized_source_appends_one_arena_chunk :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots chunks concrete source suffix root observed_suffix,
  ArenaMaterialization context sources emitted roots chunks concrete ->
  M.SelectedNodeMaterialization context source roots (length emitted) suffix root observed_suffix ->
  ArenaMaterialization context (sources ++ [source]) (emitted ++ suffix) (roots ++ [root])
    (chunks ++ [(suffix, observed_suffix)]) (concrete ++ observed_suffix).
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete source suffix root observed_suffix
    [Hprefix [Hlength [Hnodes [Hconcrete Hat]]]] Hnode.
  pose proof (Q.selected_prefix_retains_one_root_per_actual_source_node _ _ _ _ _ _ Hprefix) as Hroots_length.
  split; [eapply M.a_materialized_source_extends_the_existing_selected_prefix; eauto|].
  split; [repeat rewrite length_app; cbn [length]; lia|].
  split.
  - rewrite chunk_nodes_append. cbn [chunk_nodes map concat fst]. rewrite app_nil_r. now rewrite Hnodes.
  - split.
    + rewrite chunk_observations_append. cbn [chunk_observations map concat snd]. rewrite app_nil_r. now rewrite Hconcrete.
    + intros index chunk Hchunk. destruct (lt_dec index (length chunks)) as [Hprior|Hlast].
      * rewrite nth_error_app1 in Hchunk by exact Hprior.
        destruct (Hat _ _ Hchunk) as (prior_source & prior_root & Hsource & Hroot & Hmaterialized).
        exists prior_source, prior_root. split.
        -- rewrite nth_error_app1; [exact Hsource|lia].
        -- split; [rewrite nth_error_app1; [exact Hroot|lia]|].
           repeat rewrite a_prefix_below_the_append_boundary_is_unchanged by lia. exact Hmaterialized.
      * rewrite nth_error_app2 in Hchunk by lia.
        destruct (index - length chunks) as [|offset] eqn:Hoffset; [|destruct offset; discriminate].
        cbn in Hchunk. injection Hchunk as <-.
        assert (index = length chunks) by lia. subst index.
        exists source, root. split.
        -- rewrite Hlength, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
        -- split.
           ++ rewrite <- Hroots_length in Hlength. rewrite Hlength, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
           ++ cbn [fst snd].
              rewrite a_prefix_below_the_append_boundary_is_unchanged by lia.
              rewrite a_prefix_below_the_append_boundary_is_unchanged by lia.
              rewrite firstn_all. replace (length chunks) with (length roots) by lia. rewrite firstn_all.
              rewrite <- Hnodes. exact Hnode.
Qed.

Theorem every_existing_selected_arena_has_a_concrete_materialization :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots,
  Q.SelectedProjectionPrefix context sources emitted roots ->
  Forall (LocalPayloadReady context) sources ->
  exists chunks concrete, ArenaMaterialization context sources emitted roots chunks concrete.
Proof.
  intros Grammar Bindings context sources emitted roots [projected [Hselected Hprefix]].
  revert sources Hselected.
  induction Hprefix as [|projected emitted roots table source mapped_fields suffix root Hprefix IH Hmapped Hcompile];
    intros sources Hselected Hready.
  - inversion Hselected; subst. exists [], []. apply the_empty_existing_arena_has_empty_materialization.
  - apply Forall2_app_inv_r in Hselected as (prior_sources & final_sources & Hprior & Hfinal & Hsources).
    assert (Hfinal_length : length final_sources = 1) by
      (pose proof (E.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hfinal); cbn in *; lia).
    destruct final_sources as [|actual_source [|extra rest]]; cbn in Hfinal_length; try discriminate.
    inversion Hfinal as [|actual projected_source remaining projected_rest Hactual Hempty]; subst.
    rewrite Forall_app in Hready. destruct Hready as [Hprior_ready Hfinal_ready].
    inversion Hfinal_ready as [|actual rest Hactual_ready Hempty_ready]; subst.
    destruct (IH _ Hprior Hprior_ready) as (chunks & concrete & Harena).
    destruct Hactual as (declaration & projection & Hrow & Hheader & Hpair).
    injection Hpair as Htable Hsource. subst table source.
    destruct Hactual_ready as (ready_declaration & ready_projection & tokens & segments & Hready_row & Hfits & Hpayload).
    destruct (Q.selected_rows_are_determined_by_their_context_and_index _ _ _ _ _ _ _ _ Hrow Hready_row)
      as [Hdeclaration Hprojection]. subst ready_declaration ready_projection.
    destruct (M.a_successful_selected_node_has_exact_concrete_observations _ _ _ _ _ _ _ _ _ _ _ _ _
      Hrow Hheader Hmapped Hfits Hpayload Hcompile) as (observed_suffix & Hnode).
    exists (chunks ++ [(suffix, observed_suffix)]), (concrete ++ observed_suffix).
    eapply one_materialized_source_appends_one_arena_chunk; eauto.
Qed.

Theorem every_arena_chunk_is_nonempty_and_has_one_observation_per_node :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots chunks concrete,
  ArenaMaterialization context sources emitted roots chunks concrete ->
  Forall (fun chunk => 0 < length (fst chunk) /\ length (snd chunk) = length (fst chunk)) chunks.
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete [_ [_ [_ [_ Hat]]]].
  rewrite Forall_forall. intros chunk Hin. apply In_nth_error in Hin as [index Hindex].
  destruct (Hat _ _ Hindex) as (source & root & Hsource & Hroot & Hnode).
  pose proof (M.selected_node_observations_cover_the_complete_suffix _ _ _ _ _ _ _ _ _ Hnode) as Hlength.
  pose proof (M.selected_node_main_root_is_fresh_and_last _ _ _ _ _ _ _ _ _ Hnode) as Hposition.
  split; [lia|exact Hlength].
Qed.

Lemma equal_chunk_counts_compose : forall chunks,
  Forall (fun chunk => 0 < length (fst chunk) /\ length (snd chunk) = length (fst chunk)) chunks ->
  length (chunk_observations chunks) = length (chunk_nodes chunks).
Proof.
  intros chunks H. induction H; [reflexivity|]. destruct H as [Hnonempty Hlength].
  cbn [chunk_observations chunk_nodes map concat]. repeat rewrite length_app.
  unfold chunk_observations, chunk_nodes in IHForall. lia.
Qed.

Lemma equal_chunk_counts_compose_at_every_prefix : forall chunks,
  Forall (fun chunk => 0 < length (fst chunk) /\ length (snd chunk) = length (fst chunk)) chunks ->
  forall index, length (chunk_observations (firstn index chunks)) = length (chunk_nodes (firstn index chunks)).
Proof.
  intros chunks H. induction H; intros [|index]; try reflexivity.
  destruct H as [Hnonempty Hlength]. cbn [firstn chunk_observations chunk_nodes map concat]. repeat rewrite length_app.
  specialize (IHForall index). unfold chunk_observations, chunk_nodes in IHForall. lia.
Qed.

Theorem the_concrete_arena_has_exactly_one_observation_per_emitted_node :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots chunks concrete,
  ArenaMaterialization context sources emitted roots chunks concrete -> length concrete = length emitted.
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete H.
  pose proof (every_arena_chunk_is_nonempty_and_has_one_observation_per_node _ _ _ _ _ _ _ _ H) as Hcounts.
  destruct H as [_ [_ [-> [-> _]]]]. apply equal_chunk_counts_compose. exact Hcounts.
Qed.

Theorem each_source_root_is_the_final_position_of_its_chunk :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots chunks concrete index chunk,
  ArenaMaterialization context sources emitted roots chunks concrete -> nth_error chunks index = Some chunk ->
  exists source root,
    nth_error sources index = Some source /\ nth_error roots index = Some root /\
    root + 1 = length (chunk_nodes (firstn index chunks)) + length (fst chunk).
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete index chunk [_ [_ [_ [_ Hat]]]] Hindex.
  destruct (Hat _ _ Hindex) as (source & root & Hsource & Hroot & Hnode).
  exists source, root. split; [exact Hsource|]. split; [exact Hroot|].
  exact (proj1 (proj2 (M.selected_node_main_root_is_fresh_and_last _ _ _ _ _ _ _ _ _ Hnode))).
Qed.

Lemma every_concatenated_position_has_a_source_block :
  forall (A B : Type) (contents : A -> list B) items position value,
  nth_error (concat (map contents items)) position = Some value ->
  exists index item offset,
    nth_error items index = Some item /\ nth_error (contents item) offset = Some value /\
    position = length (concat (map contents (firstn index items))) + offset.
Proof.
  intros A B contents items. induction items as [|first rest IH]; intros position value Hposition.
  - destruct position; discriminate.
  - cbn [map concat] in Hposition. destruct (lt_dec position (length (contents first))) as [Hfirst|Hlater].
    + rewrite nth_error_app1 in Hposition by exact Hfirst. exists 0, first, position. repeat split; assumption || reflexivity.
    + rewrite nth_error_app2 in Hposition by lia.
      destruct (IH _ _ Hposition) as (index & item & offset & Hitem & Hlocal & Hglobal).
      exists (S index), item, offset. split; [exact Hitem|]. split; [exact Hlocal|].
      cbn [firstn map concat]. rewrite length_app. lia.
Qed.

Lemma a_later_block_starts_after_the_complete_earlier_block :
  forall (A B : Type) (contents : A -> list B) items left right item,
  left < right -> nth_error items left = Some item ->
  length (concat (map contents (firstn left items))) + length (contents item) <=
    length (concat (map contents (firstn right items))).
Proof.
  intros A B contents items. induction items as [|first rest IH]; intros [|left] [|right] item Horder Hitem;
    try lia; try discriminate.
  - cbn in Hitem. injection Hitem as <-. cbn [firstn map concat length]. rewrite length_app. lia.
  - cbn in Hitem. specialize (IH left right item ltac:(lia) Hitem).
    cbn [firstn map concat]. repeat rewrite length_app. lia.
Qed.

Theorem a_global_position_has_one_block_index_and_local_offset :
  forall (A B : Type) (contents : A -> list B) items left right left_item right_item left_offset right_offset,
  nth_error items left = Some left_item -> nth_error items right = Some right_item ->
  left_offset < length (contents left_item) -> right_offset < length (contents right_item) ->
  length (concat (map contents (firstn left items))) + left_offset =
    length (concat (map contents (firstn right items))) + right_offset ->
  left = right /\ left_offset = right_offset.
Proof.
  intros A B contents items left right left_item right_item left_offset right_offset Hleft Hright Hleft_bound Hright_bound Hequal.
  destruct (Nat.lt_trichotomy left right) as [Hbefore|[Heq|Hafter]].
  - pose proof (a_later_block_starts_after_the_complete_earlier_block A B contents _ _ _ _ Hbefore Hleft). lia.
  - subst right. split; [reflexivity|lia].
  - pose proof (a_later_block_starts_after_the_complete_earlier_block A B contents _ _ _ _ Hafter Hright). lia.
Qed.

Theorem source_and_local_offsets_select_the_same_arena_node_and_observation :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots chunks concrete index chunk offset node observation,
  ArenaMaterialization context sources emitted roots chunks concrete -> nth_error chunks index = Some chunk ->
  nth_error (fst chunk) offset = Some node -> nth_error (snd chunk) offset = Some observation ->
  nth_error emitted (length (chunk_nodes (firstn index chunks)) + offset) = Some node /\
  nth_error concrete (length (chunk_nodes (firstn index chunks)) + offset) = Some observation.
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete index chunk offset node observation H Hchunk Hnode Hobservation.
  pose proof (every_arena_chunk_is_nonempty_and_has_one_observation_per_node _ _ _ _ _ _ _ _ H) as Hcounts.
  destruct H as [_ [_ [Hnodes [Hconcrete _]]]]. split.
  - rewrite Hnodes. unfold chunk_nodes.
    rewrite M.concatenated_block_lookup_retains_its_local_position with (block := chunk); auto.
    apply nth_error_Some. rewrite Hnode. discriminate.
  - rewrite Hconcrete. replace (length (chunk_nodes (firstn index chunks)))
      with (length (chunk_observations (firstn index chunks)))
      by (apply equal_chunk_counts_compose_at_every_prefix; exact Hcounts).
    unfold chunk_observations.
    rewrite M.concatenated_block_lookup_retains_its_local_position with (block := chunk); auto.
    apply nth_error_Some. rewrite Hobservation. discriminate.
Qed.

Theorem every_arena_output_retains_its_source_position_and_matching_observation :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots chunks concrete position node,
  ArenaMaterialization context sources emitted roots chunks concrete -> nth_error emitted position = Some node ->
  exists index source chunk offset root observation,
    nth_error sources index = Some source /\ nth_error chunks index = Some chunk /\ nth_error roots index = Some root /\
    M.SelectedNodeMaterialization context source (firstn index roots)
      (length (chunk_nodes (firstn index chunks))) (fst chunk) root (snd chunk) /\
    position = length (chunk_nodes (firstn index chunks)) + offset /\
    nth_error (fst chunk) offset = Some node /\ nth_error (snd chunk) offset = Some observation /\
    nth_error concrete position = Some observation.
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete position node Harena Hposition.
  pose proof Harena as [_ [_ [Hnodes [_ Hat]]]]. rewrite Hnodes in Hposition.
  destruct (every_concatenated_position_has_a_source_block _ _ _ _ _ _ Hposition)
    as (index & chunk & offset & Hchunk & Hnode & Hglobal).
  destruct (Hat _ _ Hchunk) as (source & root & Hsource & Hroot & Hmaterialized).
  pose proof (M.selected_node_observations_cover_the_complete_suffix _ _ _ _ _ _ _ _ _ Hmaterialized) as Hlength.
  assert (Hbound : offset < length (snd chunk)).
  { rewrite Hlength. apply nth_error_Some. rewrite Hnode. discriminate. }
  destruct (E.bounded_positions_select_existing_nodes _ _ _ Hbound) as (observation & Hobservation).
  exists index, source, chunk, offset, root, observation.
  split; [exact Hsource|]. split; [exact Hchunk|]. split; [exact Hroot|]. split; [exact Hmaterialized|].
  split; [exact Hglobal|]. split; [exact Hnode|]. split; [exact Hobservation|].
  rewrite Hglobal. exact (proj2 (source_and_local_offsets_select_the_same_arena_node_and_observation
    _ _ _ _ _ _ _ _ _ _ _ _ _ Harena Hchunk Hnode Hobservation)).
Qed.

Lemma ordered_related_rosters_retain_both_lookups :
  forall (A B : Type) (relation : A -> B -> Prop) sources targets,
  Forall2 relation sources targets -> forall index source target,
  nth_error sources index = Some source -> nth_error targets index = Some target -> relation source target.
Proof.
  intros A B relation sources targets H. induction H; intros [|index] source target Hsource Htarget;
    cbn in Hsource, Htarget; try discriminate.
  - injection Hsource as <-. injection Htarget as <-. exact H.
  - eapply IHForall2; eauto.
Qed.

Lemma indexed_rosters_retain_the_same_local_lookup : forall (A : Type) (nodes : list A) start offset node,
  nth_error nodes offset = Some node ->
  nth_error (combine (seq start (length nodes)) nodes) offset = Some (start + offset, node).
Proof.
  intros A nodes. induction nodes as [|first rest IH]; intros start [|offset] node Hnode; cbn in Hnode; try discriminate.
  - injection Hnode as <-. cbn. now rewrite Nat.add_0_r.
  - cbn. replace (start + S offset) with (S start + offset) by lia. apply IH. exact Hnode.
Qed.

Theorem each_field_observation_retains_the_exact_local_source_origin :
  forall schema observation field compiled concrete offset node observed,
  E.FieldMaterialization schema observation field compiled concrete ->
  nth_error (P.compiled_field_nodes compiled) offset = Some node -> nth_error concrete offset = Some observed ->
  E.IndexedNodeMaterializes schema observation field (offset, node) observed.
Proof.
  intros schema observation field compiled concrete offset node observed Hmaterialized Hnode Hobserved.
  eapply ordered_related_rosters_retain_both_lookups; [exact Hmaterialized| |exact Hobserved].
  change (nth_error (combine (seq 0 (length (P.compiled_field_nodes compiled))) (P.compiled_field_nodes compiled))
    offset = Some (0 + offset, node)).
  apply indexed_rosters_retain_the_same_local_lookup. exact Hnode.
Qed.

Definition SelectedOutputOrigin {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    source roots base offset (role : option (nat * nat)) node observation :=
  exists declaration projection,
    Q.SelectedProjectionRow context (fst source) declaration projection /\
    Q.HeaderMatches declaration (C.node_op (snd source)) /\
    match role with
    | None => exists tokens segments,
        E.MainPayloadOrigin (Q.signature_payload_schema declaration) (C.core_payload (C.node_op (snd source))) tokens segments /\
        E.NodeMaterializes (Q.machine_main projection) tokens segments node observation
    | Some (field_index, local_offset) => exists source_field schema field_observation template tokens segments
        mapped_fields mapped_field before_nodes before_children compiled,
        nth_error (C.node_fields (snd source)) field_index = Some source_field /\
        nth_error (Q.signature_fields declaration) field_index = Some schema /\
        nth_error (Q.machine_fields projection) field_index = Some field_observation /\
        E.FieldOrigin schema field_observation source_field local_offset template tokens segments /\
        E.NodeMaterializes template tokens segments node observation /\
        Forall2 (R.FieldReferencesMapped (R.SourceRoots roots)) (C.node_fields (snd source)) mapped_fields /\
        nth_error mapped_fields field_index = Some mapped_field /\
        P.compile_fields base (firstn field_index (map Q.observed_projection (Q.machine_fields projection)))
          (firstn field_index mapped_fields) = Some (before_nodes, before_children) /\
        P.compile_field (base + length before_nodes) (Q.observed_projection field_observation) mapped_field = Some compiled /\
        nth_error (P.compiled_field_nodes compiled) local_offset = Some node /\
        offset = length before_nodes + local_offset
    end.

Theorem every_selected_node_output_has_its_original_source_origin :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) source roots base suffix root concrete offset node observation,
  M.SelectedNodeMaterialization context source roots base suffix root concrete ->
  nth_error suffix offset = Some node -> nth_error concrete offset = Some observation ->
  exists role, SelectedOutputOrigin context source roots base offset role node observation /\ (role = None <-> base + offset = root).
Proof.
  intros Grammar Bindings context source roots base suffix root concrete offset node observation Hmaterialized Hnode Hobserved.
  destruct Hmaterialized as [declaration projection mapped auxiliaries children blocks tokens segments main main_observation
    Hrow Hheader Hmapped Hfields Hpayload Hcompile Hmain Hsuffix Hconcrete Hroot].
  pose proof (M.composed_field_observations_retain_every_emitted_node _ _ _ _ _ _ _ _ _ Hfields) as Hobserved_length.
  destruct (lt_dec offset (length auxiliaries)) as [Hauxiliary|Hfinal].
  - rewrite Hsuffix, nth_error_app1 in Hnode by exact Hauxiliary.
    pose proof Hfields as [Hchecked [Hfits [Hfields_compile [Hblock_count [Hauxiliaries [Hchildren Hat]]]]]].
    rewrite Hauxiliaries in Hnode.
    destruct (every_concatenated_position_has_a_source_block _ _ _ _ _ _ Hnode)
      as (field_index & block & local_offset & Hblock & Hlocal_node & Hglobal).
    destruct (Hat _ _ Hblock) as (schema & field_observation & mapped_field & Hschema & Hfield_observation & Hmapped_field & Hprefix & Hfield_compile & Hfield_materialized).
    pose proof (E.field_materialization_has_exactly_one_observation_per_existing_node _ _ _ _ _ Hfield_materialized) as Hfield_count.
    assert (Hlocal_bound : local_offset < length (snd block)).
    { rewrite Hfield_count. apply nth_error_Some. rewrite Hlocal_node. discriminate. }
    destruct (E.bounded_positions_select_existing_nodes _ _ _ Hlocal_bound) as (local_observation & Hlocal_observation).
    pose proof (proj2 (M.field_and_local_offsets_select_the_same_global_node_and_observation
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfields Hblock Hlocal_node Hlocal_observation)) as Hglobal_observation.
    rewrite Hconcrete, nth_error_app1 in Hobserved by lia.
    replace (length (M.block_nodes (firstn field_index blocks)) + local_offset) with offset
      in Hglobal_observation by exact Hglobal.
    assert (local_observation = observation) by congruence. subst local_observation.
    destruct (each_field_observation_retains_the_exact_local_source_origin _ _ _ _ _ _ _ _ Hfield_materialized Hlocal_node Hlocal_observation)
      as (template & local_tokens & local_segments & Horigin & Hlocal_materialized).
    pose proof (E.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hmapped) as Hmapped_length.
    assert (Hsource_bound : field_index < length (C.node_fields (snd source))).
    { rewrite Hmapped_length. apply nth_error_Some. rewrite Hmapped_field. discriminate. }
    destruct (E.bounded_positions_select_existing_nodes _ _ _ Hsource_bound) as (source_field & Hsource_field).
    destruct (R.field_transport_retains_every_source_position _ _ _ Hmapped _ _ Hsource_field)
      as (actual_mapped & Hactual_mapped & Htransport).
    assert (actual_mapped = mapped_field) by congruence. subst actual_mapped.
    apply (proj2 (M.arena_reference_transport_preserves_exact_source_origins _ _ _ _ _ _ _ _ _ Htransport)) in Horigin.
    exists (Some (field_index, local_offset)). split.
    + exists declaration, projection. split; [exact Hrow|]. split; [exact Hheader|].
      exists source_field, schema, field_observation, template, local_tokens, local_segments,
        mapped, mapped_field, (M.block_nodes (firstn field_index blocks)), (M.block_children (firstn field_index blocks)), (fst block).
      split; [exact Hsource_field|]. split; [exact Hschema|]. split; [exact Hfield_observation|].
      split; [exact Horigin|]. split; [exact Hlocal_materialized|]. split; [exact Hmapped|].
      split; [exact Hmapped_field|]. split; [exact Hprefix|]. split; [exact Hfield_compile|].
      split; [exact Hlocal_node|exact Hglobal].
    + split; intros Hequal; [discriminate|]. rewrite Hroot in Hequal. lia.
  - rewrite Hsuffix, nth_error_app2 in Hnode by lia.
    destruct (offset - length auxiliaries) as [|later] eqn:Hoffset; [|destruct later; discriminate].
    cbn in Hnode. injection Hnode as <-.
    assert (offset = length auxiliaries) by lia. subst offset.
    rewrite Hconcrete, nth_error_app2 in Hobserved by lia.
    replace (length auxiliaries - length (M.block_observations blocks)) with 0 in Hobserved by lia.
    cbn in Hobserved. injection Hobserved as <-.
    exists None. split.
    + exists declaration, projection. split; [exact Hrow|]. split; [exact Hheader|].
      exists tokens, segments. split; assumption.
    + split; intros; [exact (eq_sym Hroot)|reflexivity].
Qed.

Theorem every_arena_output_retains_its_actual_source_role :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots chunks concrete position node,
  ArenaMaterialization context sources emitted roots chunks concrete -> nth_error emitted position = Some node ->
  exists index source chunk offset root role observation,
    nth_error sources index = Some source /\ nth_error chunks index = Some chunk /\ nth_error roots index = Some root /\
    position = length (chunk_nodes (firstn index chunks)) + offset /\
    nth_error (fst chunk) offset = Some node /\ nth_error (snd chunk) offset = Some observation /\
    nth_error concrete position = Some observation /\
    SelectedOutputOrigin context source (firstn index roots) (length (chunk_nodes (firstn index chunks))) offset role node observation /\
    (role = None <-> position = root).
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete position node Harena Hposition.
  destruct (every_arena_output_retains_its_source_position_and_matching_observation _ _ _ _ _ _ _ _ _ _ Harena Hposition)
    as (index & source & chunk & offset & root & observation & Hsource & Hchunk & Hroot & Hmaterialized & Hglobal & Hnode & Hobserved & Hconcrete).
  destruct (every_selected_node_output_has_its_original_source_origin _ _ _ _ _ _ _ _ _ _ _ _ Hmaterialized Hnode Hobserved)
    as (role & Horigin & Hmain).
  exists index, source, chunk, offset, root, role, observation.
  split; [exact Hsource|]. split; [exact Hchunk|]. split; [exact Hroot|]. split; [exact Hglobal|].
  split; [exact Hnode|]. split; [exact Hobserved|]. split; [exact Hconcrete|]. split; [exact Horigin|].
  rewrite Hglobal. exact Hmain.
Qed.

Lemma a_successful_lookup_extends_its_exact_prefix : forall (A : Type) (items : list A) index item,
  nth_error items index = Some item -> firstn (S index) items = firstn index items ++ [item].
Proof.
  intros A items. induction items as [|first rest IH]; intros [|index] item H; cbn in H; try discriminate.
  - injection H as <-. reflexivity.
  - cbn. f_equal. apply IH. exact H.
Qed.

Theorem every_chunk_prefix_is_an_existing_selected_projection_prefix :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots chunks concrete,
  ArenaMaterialization context sources emitted roots chunks concrete -> forall count,
  Q.SelectedProjectionPrefix context (firstn count sources) (chunk_nodes (firstn count chunks)) (firstn count roots).
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete [Hprefix [Hlength [Hnodes [Hconcrete Hat]]]] count.
  pose proof (Q.selected_prefix_retains_one_root_per_actual_source_node _ _ _ _ _ _ Hprefix) as Hroot_length.
  induction count as [|count IH].
  - exists []. split; constructor.
  - destruct (lt_dec count (length chunks)) as [Hinside|Houtside].
    + destruct (E.bounded_positions_select_existing_nodes _ _ _ Hinside) as (chunk & Hchunk).
      destruct (Hat _ _ Hchunk) as (source & root & Hsource & Hroot & Hmaterialized).
      rewrite (a_successful_lookup_extends_its_exact_prefix _ _ _ _ Hsource),
        (a_successful_lookup_extends_its_exact_prefix _ _ _ _ Hroot),
        (a_successful_lookup_extends_its_exact_prefix _ _ _ _ Hchunk).
      rewrite chunk_nodes_append. cbn [chunk_nodes map concat fst]. rewrite app_nil_r.
      eapply M.a_materialized_source_extends_the_existing_selected_prefix; eauto.
    + repeat rewrite firstn_all2 by lia. rewrite <- Hnodes. exact Hprefix.
Qed.

Theorem every_arena_prefix_retains_its_exact_materialization :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots chunks concrete,
  ArenaMaterialization context sources emitted roots chunks concrete -> forall count,
  ArenaMaterialization context (firstn count sources) (chunk_nodes (firstn count chunks)) (firstn count roots)
    (firstn count chunks) (chunk_observations (firstn count chunks)).
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete H count.
  split; [eapply every_chunk_prefix_is_an_existing_selected_projection_prefix; exact H|].
  destruct H as [_ [Hlength [_ [_ Hat]]]]. split; [now repeat rewrite length_firstn; rewrite Hlength|].
  split; [reflexivity|]. split; [reflexivity|]. intros index chunk Hchunk.
  rewrite nth_error_firstn in Hchunk. destruct (Nat.ltb index count) eqn:Hinside; [|discriminate].
  destruct (Hat _ _ Hchunk) as (source & root & Hsource & Hroot & Hmaterialized).
  exists source, root. split; [now rewrite nth_error_firstn, Hinside|].
  split; [now rewrite nth_error_firstn, Hinside|].
  repeat rewrite firstn_firstn. rewrite Nat.min_l; [exact Hmaterialized|apply Nat.ltb_lt in Hinside; lia].
Qed.

Lemma a_selected_concatenated_block_is_its_exact_slice :
  forall (A B : Type) (contents : A -> list B) items index item,
  nth_error items index = Some item ->
  firstn (length (contents item))
    (skipn (length (concat (map contents (firstn index items)))) (concat (map contents items))) = contents item.
Proof.
  intros A B contents items. induction items as [|first rest IH]; intros [|index] item Hitem; try discriminate.
  - cbn in Hitem. injection Hitem as <-. cbn [firstn map concat length skipn].
    rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. now rewrite app_nil_r.
  - cbn in Hitem. cbn [firstn map concat]. rewrite length_app, skipn_app.
    rewrite skipn_all2 by lia. cbn [app].
    replace (length (contents first) + length (concat (map contents (firstn index rest))) - length (contents first))
      with (length (concat (map contents (firstn index rest)))) by lia.
    apply IH. exact Hitem.
Qed.

Theorem a_fixed_source_arena_and_roots_have_one_materialization :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots left left_concrete right right_concrete,
  ArenaMaterialization context sources emitted roots left left_concrete ->
  ArenaMaterialization context sources emitted roots right right_concrete ->
  left = right /\ left_concrete = right_concrete.
Proof.
  intros Grammar Bindings context sources emitted roots left left_concrete right right_concrete
    [Hleft_prefix [Hleft_length [Hleft_nodes [Hleft_concrete Hleft]]]]
    [Hright_prefix [Hright_length [Hright_nodes [Hright_concrete Hright]]]].
  assert (Hprefixes : forall count, count <= length left -> firstn count left = firstn count right).
  { induction count as [|count IH]; intros Hbound; [reflexivity|].
    assert (Hbefore : firstn count left = firstn count right) by (apply IH; lia).
    destruct (E.bounded_positions_select_existing_nodes _ left count ltac:(lia)) as (left_chunk & Hleft_chunk).
    destruct (E.bounded_positions_select_existing_nodes _ right count ltac:(lia)) as (right_chunk & Hright_chunk).
    destruct (Hleft _ _ Hleft_chunk) as (source & root & Hsource & Hroot & Hleft_materialized).
    destruct (Hright _ _ Hright_chunk) as (source' & root' & Hsource' & Hroot' & Hright_materialized).
    assert (source = source') by congruence. assert (root = root') by congruence. subst source' root'.
    pose proof (M.selected_node_main_root_is_fresh_and_last _ _ _ _ _ _ _ _ _ Hleft_materialized) as Hleft_end.
    pose proof (M.selected_node_main_root_is_fresh_and_last _ _ _ _ _ _ _ _ _ Hright_materialized) as Hright_end.
    rewrite Hbefore in Hleft_end.
    assert (Hchunk_length : length (fst left_chunk) = length (fst right_chunk)) by lia.
    pose proof (a_selected_concatenated_block_is_its_exact_slice _ _ (@fst (list P.MachineNode) (list E.NodeObservation))
      _ _ _ Hleft_chunk) as Hleft_slice.
    pose proof (a_selected_concatenated_block_is_its_exact_slice _ _ (@fst (list P.MachineNode) (list E.NodeObservation))
      _ _ _ Hright_chunk) as Hright_slice.
    change (firstn (length (fst left_chunk)) (skipn (length (chunk_nodes (firstn count left))) (chunk_nodes left)) = fst left_chunk) in Hleft_slice.
    change (firstn (length (fst right_chunk)) (skipn (length (chunk_nodes (firstn count right))) (chunk_nodes right)) = fst right_chunk) in Hright_slice.
    rewrite <- Hleft_nodes, Hbefore, Hchunk_length in Hleft_slice. rewrite <- Hright_nodes in Hright_slice.
    assert (Habstract : fst left_chunk = fst right_chunk) by congruence.
    rewrite Hbefore, Habstract in Hleft_materialized.
    assert (Hobserved : snd left_chunk = snd right_chunk) by
      (eapply M.selected_node_materialization_has_one_concrete_suffix; [exact Hleft_materialized|exact Hright_materialized]).
    assert (Hchunk : left_chunk = right_chunk).
    { destruct left_chunk, right_chunk. cbn in Habstract, Hobserved. subst. reflexivity. }
    rewrite (a_successful_lookup_extends_its_exact_prefix _ _ _ _ Hleft_chunk),
      (a_successful_lookup_extends_its_exact_prefix _ _ _ _ Hright_chunk), Hbefore, Hchunk. reflexivity. }
  pose proof (Hprefixes (length left) (Nat.le_refl _)) as Hchunks.
  rewrite firstn_all in Hchunks. rewrite firstn_all2 in Hchunks by lia. subst right.
  split; [reflexivity|congruence].
Qed.

Example the_selected_variable_source_has_independent_payload_readiness :
  LocalPayloadReady Q.example_context (0, R.example_variable_source).
Proof.
  exists Q.example_variable_declaration, Q.example_variable_projection, [], [].
  split; [exact (proj1 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection))|].
  split.
  - constructor; [|constructor]. unfold E.FieldPayloadFits, B.VariableFits, B.U32Fits, B.WordFits. split; vm_compute; reflexivity.
  - constructor.
Qed.

Example the_selected_scope_source_has_independent_payload_readiness :
  LocalPayloadReady Q.example_context (1, R.example_scope_source).
Proof.
  exists Q.example_scope_declaration, Q.example_scope_projection, [], [].
  split; [exact (proj2 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection))|].
  split.
  - constructor; [|constructor]. unfold E.FieldPayloadFits, B.U32Fits, B.WordFits. vm_compute. reflexivity.
  - constructor.
Qed.

Example the_selected_variable_and_scope_arena_has_complete_concrete_materialization :
  exists chunks concrete, ArenaMaterialization Q.example_context
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1; 3] chunks concrete.
Proof.
  apply every_existing_selected_arena_has_a_concrete_materialization.
  - exact M.the_same_selected_variable_and_scope_rows_compose_with_nonidentity_roots.
  - constructor; [exact the_selected_variable_source_has_independent_payload_readiness|].
    constructor; [exact the_selected_scope_source_has_independent_payload_readiness|constructor].
Qed.

Definition repeated_variable_machine :=
  [P.leaf (P.instantiate (Q.abstract_template Q.example_variable_template) (P.encode_variable (C.BoundVariable 0 1)));
   P.machine_node (Q.abstract_template (Q.machine_main Q.example_variable_projection)) [2] false].

Example a_repeated_operator_id_has_a_separate_materialized_main_root :
  exists concrete, M.SelectedNodeMaterialization Q.example_context (0, R.example_variable_source) [1] 2 repeated_variable_machine 3 concrete.
Proof.
  eapply M.a_successful_selected_node_has_exact_concrete_observations with
    (declaration := Q.example_variable_declaration) (projection := Q.example_variable_projection)
    (mapped_fields := [C.VariableField (C.BoundVariable 0 1)]) (tokens := []) (segments := []).
  - exact (proj1 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection)).
  - repeat split; reflexivity.
  - constructor; constructor.
  - constructor; [|constructor]. unfold E.FieldPayloadFits, B.VariableFits, B.U32Fits, B.WordFits. split; vm_compute; reflexivity.
  - constructor.
  - reflexivity.
Qed.

Example repeated_operator_ids_retain_two_source_chunks_and_distinct_main_roots :
  exists chunks concrete, ArenaMaterialization Q.example_context
    [(0, R.example_variable_source); (0, R.example_variable_source)]
    (M.selected_variable_machine ++ repeated_variable_machine) [1; 3] chunks concrete /\ length chunks = 2.
Proof.
  assert (Hprefix : Q.SelectedProjectionPrefix Q.example_context
    [(0, R.example_variable_source); (0, R.example_variable_source)]
    (M.selected_variable_machine ++ repeated_variable_machine) [1; 3]).
  { destruct M.the_selected_variable_row_constructs_its_actual_materialization as (first & Hfirst).
    destruct a_repeated_operator_id_has_a_separate_materialized_main_root as (second & Hsecond).
    eapply M.a_materialized_source_extends_the_existing_selected_prefix with
      (sources := [(0, R.example_variable_source)]) (roots := [1]) (concrete := second).
    - change (Q.SelectedProjectionPrefix Q.example_context ([] ++ [(0, R.example_variable_source)])
        ([] ++ M.selected_variable_machine) ([] ++ [1])).
      eapply M.a_materialized_source_extends_the_existing_selected_prefix; [|exact Hfirst].
      exists []. split; constructor.
    - exact Hsecond. }
  assert (Hready : Forall (LocalPayloadReady Q.example_context)
    [(0, R.example_variable_source); (0, R.example_variable_source)])
    by (repeat constructor; exact the_selected_variable_source_has_independent_payload_readiness).
  destruct (every_existing_selected_arena_has_a_concrete_materialization _ _ _ _ _ _ Hprefix Hready)
    as (chunks & concrete & Harena).
  exists chunks, concrete. split; [exact Harena|]. destruct Harena as [_ [Hlength _]]. exact Hlength.
Qed.

Example empty_bytes_and_present_empty_main_payload_have_a_complete_arena :
  exists chunks concrete, ArenaMaterialization M.empty_payload_context [(0, M.empty_payload_source)]
    M.empty_payload_machine [1] chunks concrete.
Proof.
  apply every_existing_selected_arena_has_a_concrete_materialization.
  - destruct M.an_empty_bytes_field_and_present_empty_main_payload_compose as (observations & Hnode).
    change (Q.SelectedProjectionPrefix M.empty_payload_context ([] ++ [(0, M.empty_payload_source)])
      ([] ++ M.empty_payload_machine) ([] ++ [1])).
    eapply M.a_materialized_source_extends_the_existing_selected_prefix; [|exact Hnode].
    exists []. split; constructor.
  - constructor; [|constructor]. exists M.empty_payload_declaration, M.empty_payload_projection, [17], [[]].
    split; [repeat constructor; vm_compute; reflexivity|]. split; repeat constructor.
Qed.

End RewriteProjectionArena.
