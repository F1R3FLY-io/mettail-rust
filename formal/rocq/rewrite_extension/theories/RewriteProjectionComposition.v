From Stdlib Require Import List Strings.Ascii NArith PeanoNat Lia.
From IntegratedRewrite Require Import RewriteProjectionEmission.
Import ListNotations.
Module E := RewriteProjectionEmission.RewriteProjectionEmission.
Module Q := RewriteProjectionEmission.Q.
Module B := RewriteProjectionEmission.B.
Module P := RewriteProjectionEmission.P.
Module C := RewriteProjectionEmission.C.
Module R := RewriteProjectionEmission.R.

Module RewriteProjectionComposition.

#[local] Hint Constructors E.FieldRole : emission_roles.

Theorem arena_reference_transport_preserves_every_emission_role :
  forall resolve source target projection offset slot tokens segments,
  R.FieldReferencesMapped resolve source target ->
  (E.FieldRole projection source offset slot tokens segments <->
   E.FieldRole projection target offset slot tokens segments).
Proof.
  intros resolve source target projection offset slot tokens segments Hmapped.
  inversion Hmapped; subst;
    try match goal with H : Forall2 _ ?sources ?targets |- _ =>
      pose proof (E.ordered_related_rosters_have_equal_lengths _ _ _ _ _ H) as Hlength
    end;
    split; intros Hrole; inversion Hrole; subst; try solve [eauto with emission_roles].
  all: try match goal with H : Forall2 _ [] _ |- _ => inversion H; subst end.
  all: try match goal with H : Forall2 _ _ [] |- _ => inversion H; subst end.
  all: try rewrite Hlength in *.
  all: try solve [eauto with emission_roles].
  all: try rewrite <- Hlength in *.
  all: eauto with emission_roles.
Qed.

Theorem arena_reference_transport_preserves_exact_source_origins :
  forall resolve source target schema observation offset template tokens segments,
  R.FieldReferencesMapped resolve source target ->
  (E.FieldOrigin schema observation source offset template tokens segments <->
   E.FieldOrigin schema observation target offset template tokens segments).
Proof.
  intros resolve source target schema observation offset template tokens segments Hmapped.
  unfold E.FieldOrigin.
  rewrite (E.source_reference_transport_preserves_payload_admission _ _ _ _ Hmapped).
  split; intros [Hfits [slot [Hrole Htemplate]]]; split; [exact Hfits| |exact Hfits|]; exists slot; split; try exact Htemplate.
  - apply (proj1 (arena_reference_transport_preserves_every_emission_role _ _ _ _ _ _ _ _ Hmapped)). exact Hrole.
  - apply (proj2 (arena_reference_transport_preserves_every_emission_role _ _ _ _ _ _ _ _ Hmapped)). exact Hrole.
Qed.

Theorem source_and_mapped_fields_annotate_the_same_existing_node :
  forall resolve source target schema observation indexed concrete,
  R.FieldReferencesMapped resolve source target ->
  (E.IndexedNodeMaterializes schema observation source indexed concrete <->
   E.IndexedNodeMaterializes schema observation target indexed concrete).
Proof.
  intros resolve source target schema observation indexed concrete Hmapped.
  unfold E.IndexedNodeMaterializes.
  split; intros [template [tokens [segments [Horigin Hnode]]]]; exists template, tokens, segments; split; try exact Hnode.
  - apply (proj1 (arena_reference_transport_preserves_exact_source_origins _ _ _ _ _ _ _ _ _ Hmapped)). exact Horigin.
  - apply (proj2 (arena_reference_transport_preserves_exact_source_origins _ _ _ _ _ _ _ _ _ Hmapped)). exact Horigin.
Qed.

Lemma ordered_relations_preserve_equivalent_annotations : forall (A B : Type) (left right : A -> B -> Prop),
  (forall source target, left source target <-> right source target) ->
  forall sources targets, Forall2 left sources targets <-> Forall2 right sources targets.
Proof.
  intros A B left right Hequivalent sources targets.
  split; intros H; induction H; constructor; try assumption; apply Hequivalent; assumption.
Qed.

Theorem arena_reference_transport_preserves_the_complete_observation_roster :
  forall resolve source target schema observation compiled concrete,
  R.FieldReferencesMapped resolve source target ->
  (E.FieldMaterialization schema observation source compiled concrete <->
   E.FieldMaterialization schema observation target compiled concrete).
Proof.
  intros resolve source target schema observation compiled concrete Hmapped.
  unfold E.FieldMaterialization. apply ordered_relations_preserve_equivalent_annotations.
  intros. eapply source_and_mapped_fields_annotate_the_same_existing_node. exact Hmapped.
Qed.

Theorem a_canonical_source_annotates_its_actual_mapped_field_output :
  forall resolve source target position width schema observation base compiled,
  R.FieldReferencesMapped resolve source target ->
  Q.FieldCompatible position width schema observation -> E.FieldPayloadFits schema source ->
  P.compile_field base (Q.observed_projection observation) target = Some compiled ->
  exists concrete, E.FieldMaterialization schema observation source compiled concrete.
Proof.
  intros resolve source target position width schema observation base compiled Hmapped Hchecked Hfits Hcompile.
  apply (E.source_reference_transport_preserves_payload_admission _ _ _ _ Hmapped) in Hfits.
  destruct (E.successful_field_projection_has_an_exact_concrete_observation_roster
    position width schema observation target base compiled Hchecked Hfits Hcompile) as [concrete Hconcrete].
  exists concrete. apply (proj2 (arena_reference_transport_preserves_the_complete_observation_roster _ _ _ _ _ _ _ Hmapped)).
  exact Hconcrete.
Qed.

Definition FieldBlock := (P.CompiledField * list E.NodeObservation)%type.
Definition block_nodes (blocks : list FieldBlock) := concat (map (fun block => P.compiled_field_nodes (fst block)) blocks).
Definition block_children (blocks : list FieldBlock) := concat (map (fun block => P.compiled_parent_children (fst block)) blocks).
Definition block_observations (blocks : list FieldBlock) := concat (map snd blocks).

Definition BlockAt base schemas observations fields blocks index block :=
  exists schema observation field,
    nth_error schemas index = Some schema /\
    nth_error observations index = Some observation /\
    nth_error fields index = Some field /\
    P.compile_fields base (firstn index (map Q.observed_projection observations)) (firstn index fields) =
      Some (block_nodes (firstn index blocks), block_children (firstn index blocks)) /\
    P.compile_field (base + length (block_nodes (firstn index blocks))) (Q.observed_projection observation) field = Some (fst block) /\
    E.FieldMaterialization schema observation field (fst block) (snd block).

Definition FieldsMaterialization position width base schemas observations fields nodes children blocks :=
  Q.FieldsCompatible position width schemas observations /\
  Forall2 E.FieldPayloadFits schemas fields /\
  P.compile_fields base (map Q.observed_projection observations) fields = Some (nodes, children) /\
  length blocks = length fields /\
  nodes = block_nodes blocks /\ children = block_children blocks /\
  forall index block, nth_error blocks index = Some block -> BlockAt base schemas observations fields blocks index block.

Theorem successful_field_list_compilation_has_exact_observation_blocks :
  forall schemas observations fields position width base nodes children,
  Q.FieldsCompatible position width schemas observations ->
  Forall2 E.FieldPayloadFits schemas fields ->
  P.compile_fields base (map Q.observed_projection observations) fields = Some (nodes, children) ->
  exists blocks, FieldsMaterialization position width base schemas observations fields nodes children blocks.
Proof.
  induction schemas as [|schema schemas IH]; intros observations fields position width base nodes children Hchecked Hfits Hcompile;
    destruct observations as [|observation observations]; cbn [Q.FieldsCompatible] in Hchecked; try contradiction.
  - inversion Hfits; subst. cbn [map P.compile_fields] in Hcompile. inversion Hcompile; subst nodes children.
    exists []. unfold FieldsMaterialization. split; [exact I|]. split; [constructor|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    intros index block Hblock. destruct index; discriminate.
  - inversion Hfits as [|schema' field schemas' fields' Hfirst_fits Hlater_fits]; subst.
    destruct Hchecked as [Hfirst_checked Hlater_checked].
    cbn [map P.compile_fields] in Hcompile.
    destruct (P.compile_field base (Q.observed_projection observation) field) as [compiled|] eqn:Hfirst; [|discriminate].
    destruct (P.compile_fields (base + length (P.compiled_field_nodes compiled))
      (map Q.observed_projection observations) fields') as [[later_nodes later_children]|] eqn:Hlater; [|discriminate].
    inversion Hcompile; subst nodes children.
    destruct (IH observations fields' (S position) width (base + length (P.compiled_field_nodes compiled))
      later_nodes later_children Hlater_checked Hlater_fits Hlater) as [blocks Hblocks].
    destruct Hblocks as [Hchecked [Hfits_rest [Hcompile_rest [Hlength [Hnodes [Hchildren Hat]]]]]].
    destruct (E.successful_field_projection_has_an_exact_concrete_observation_roster
      position width schema observation field base compiled Hfirst_checked Hfirst_fits Hfirst) as [concrete Hconcrete].
    exists ((compiled, concrete) :: blocks). unfold FieldsMaterialization.
    split; [split; assumption|]. split; [constructor; assumption|].
    split.
    + cbn [map P.compile_fields]. rewrite Hfirst, Hlater. reflexivity.
    + split; [cbn; lia|]. split.
      * cbn [block_nodes map concat fst]. now rewrite Hnodes.
      * split.
        -- cbn [block_children map concat fst]. now rewrite Hchildren.
        -- intros [|index] block Hblock.
           ++ cbn in Hblock. inversion Hblock; subst block.
              exists schema, observation, field. repeat split; try reflexivity.
              ** cbn [block_nodes firstn map concat length fst]. now rewrite Nat.add_0_r.
              ** exact Hconcrete.
           ++ cbn in Hblock. destruct (Hat _ _ Hblock) as [later_schema [later_observation [later_field
                [Hschema [Hobservation [Hfield [Hprefix [Hselected Hmaterialized]]]]]]]].
              exists later_schema, later_observation, later_field.
              split; [exact Hschema|]. split; [exact Hobservation|]. split; [exact Hfield|].
              split.
              ** cbn [firstn map P.compile_fields]. rewrite Hfirst, Hprefix. reflexivity.
              ** split; [|exact Hmaterialized].
                 change (P.compile_field
                   (base + length (P.compiled_field_nodes compiled ++ block_nodes (firstn index blocks)))
                   (Q.observed_projection later_observation) later_field = Some (fst block)).
                 rewrite length_app. replace (base + (length (P.compiled_field_nodes compiled) + length (block_nodes (firstn index blocks))))
                   with ((base + length (P.compiled_field_nodes compiled)) + length (block_nodes (firstn index blocks))) by lia.
                 exact Hselected.
Qed.

Theorem field_blocks_retain_all_four_source_roster_lengths :
  forall position width base schemas observations fields nodes children blocks,
  FieldsMaterialization position width base schemas observations fields nodes children blocks ->
  length schemas = length observations /\ length observations = length fields /\ length fields = length blocks.
Proof.
  intros position width base schemas observations fields nodes children blocks [Hchecked [Hfits [_ [Hlength _]]]].
  pose proof (Q.checked_field_rosters_have_equal_lengths _ _ _ _ Hchecked) as Hschema_observations.
  pose proof (E.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hfits) as Hschema_fields.
  repeat split; lia.
Qed.

Theorem field_blocks_retain_exact_ordered_outputs :
  forall position width base schemas observations fields nodes children blocks,
  FieldsMaterialization position width base schemas observations fields nodes children blocks ->
  nodes = block_nodes blocks /\ children = block_children blocks.
Proof. intros position width base schemas observations fields nodes children blocks [_ [_ [_ [_ [Hnodes [Hchildren _]]]]]]. auto. Qed.

Lemma equal_position_lookups_determine_a_list : forall (A : Type) (left right : list A),
  (forall index, nth_error left index = nth_error right index) -> left = right.
Proof.
  intros A left. induction left as [|first rest IH]; intros [|other later] Hequal; try reflexivity;
    try (specialize (Hequal 0); discriminate).
  assert (first = other) by (specialize (Hequal 0); injection Hequal; auto).
  subst other. f_equal. apply IH. intros index. exact (Hequal (S index)).
Qed.

Theorem the_existing_prefix_and_source_position_determine_each_field_block :
  forall base schemas observations fields left_blocks right_blocks index left right,
  BlockAt base schemas observations fields left_blocks index left ->
  BlockAt base schemas observations fields right_blocks index right -> left = right.
Proof.
  intros base schemas observations fields left_blocks right_blocks index [left_compiled left_concrete] [right_compiled right_concrete]
    [left_schema [left_observation [left_field [Hleft_schema [Hleft_observation [Hleft_field [Hleft_prefix [Hleft_compile Hleft_materialize]]]]]]]]
    [right_schema [right_observation [right_field [Hright_schema [Hright_observation [Hright_field [Hright_prefix [Hright_compile Hright_materialize]]]]]]]].
  assert (left_schema = right_schema) by congruence.
  assert (left_observation = right_observation) by congruence.
  assert (left_field = right_field) by congruence. subst right_schema right_observation right_field.
  rewrite Hleft_prefix in Hright_prefix. injection Hright_prefix as Hnodes Hchildren.
  cbn [fst snd] in Hleft_compile, Hright_compile, Hleft_materialize, Hright_materialize.
  rewrite Hnodes in Hleft_compile. rewrite Hleft_compile in Hright_compile. injection Hright_compile as Hcompiled.
  subst right_compiled. f_equal. eapply E.successful_field_materialization_is_determined; eauto.
Qed.

Theorem field_list_materialization_has_one_ordered_block_roster :
  forall position width base schemas observations fields nodes children left right,
  FieldsMaterialization position width base schemas observations fields nodes children left ->
  FieldsMaterialization position width base schemas observations fields nodes children right -> left = right.
Proof.
  intros position width base schemas observations fields nodes children left right
    [_ [_ [_ [Hleft_length [_ [_ Hleft]]]]]] [_ [_ [_ [Hright_length [_ [_ Hright]]]]]].
  apply equal_position_lookups_determine_a_list. intros index.
  destruct (nth_error left index) as [left_block|] eqn:Hleft_block;
    destruct (nth_error right index) as [right_block|] eqn:Hright_block; try reflexivity.
  - f_equal. eapply the_existing_prefix_and_source_position_determine_each_field_block; eauto.
  - apply nth_error_None in Hright_block.
    assert (index < length left) by (apply nth_error_Some; rewrite Hleft_block; discriminate). lia.
  - apply nth_error_None in Hleft_block.
    assert (index < length right) by (apply nth_error_Some; rewrite Hright_block; discriminate). lia.
Qed.

Theorem every_field_block_has_equal_node_and_observation_counts :
  forall position width base schemas observations fields nodes children blocks,
  FieldsMaterialization position width base schemas observations fields nodes children blocks ->
  Forall (fun block => length (snd block) = length (P.compiled_field_nodes (fst block))) blocks.
Proof.
  intros position width base schemas observations fields nodes children blocks [_ [_ [_ [_ [_ [_ Hat]]]]]].
  rewrite Forall_forall. intros block Hin. apply In_nth_error in Hin. destruct Hin as [index Hindex].
  destruct (Hat _ _ Hindex) as [schema [observation [field [_ [_ [_ [_ [_ Hmaterialize]]]]]]]].
  eapply E.field_materialization_has_exactly_one_observation_per_existing_node. exact Hmaterialize.
Qed.

Lemma block_observation_and_node_counts_compose : forall blocks,
  Forall (fun block => length (snd block) = length (P.compiled_field_nodes (fst block))) blocks ->
  length (block_observations blocks) = length (block_nodes blocks).
Proof.
  intros blocks H. induction H; [reflexivity|].
  cbn [block_observations block_nodes map concat]. repeat rewrite length_app.
  unfold block_observations, block_nodes in IHForall. lia.
Qed.

Lemma block_prefixes_retain_equal_node_and_observation_counts : forall blocks,
  Forall (fun block => length (snd block) = length (P.compiled_field_nodes (fst block))) blocks ->
  forall index, length (block_observations (firstn index blocks)) = length (block_nodes (firstn index blocks)).
Proof.
  intros blocks H. induction H; intros [|index]; try reflexivity.
  cbn [firstn block_observations block_nodes map concat]. repeat rewrite length_app.
  specialize (IHForall index). unfold block_observations, block_nodes in IHForall. lia.
Qed.

Theorem composed_field_observations_retain_every_emitted_node :
  forall position width base schemas observations fields nodes children blocks,
  FieldsMaterialization position width base schemas observations fields nodes children blocks ->
  length (block_observations blocks) = length nodes.
Proof.
  intros position width base schemas observations fields nodes children blocks H.
  pose proof (every_field_block_has_equal_node_and_observation_counts _ _ _ _ _ _ _ _ _ H) as Hcounts.
  destruct H as [_ [_ [_ [_ [Hnodes _]]]]]. rewrite Hnodes. now apply block_observation_and_node_counts_compose.
Qed.

Theorem every_block_is_part_of_the_same_whole_field_compilation :
  forall position width base schemas observations fields nodes children blocks index block,
  FieldsMaterialization position width base schemas observations fields nodes children blocks ->
  nth_error blocks index = Some block ->
  exists later_nodes later_children,
    nodes = block_nodes (firstn index blocks) ++ P.compiled_field_nodes (fst block) ++ later_nodes /\
    children = block_children (firstn index blocks) ++ P.compiled_parent_children (fst block) ++ later_children.
Proof.
  intros position width base schemas observations fields nodes children blocks index block
    [_ [_ [Hcompile [_ [_ [_ Hat]]]]]] Hblock.
  destruct (Hat _ _ Hblock) as [schema [observation [field [Hschema [Hobservation [Hfield [Hprefix [Hselected Hmaterialize]]]]]]]].
  destruct (R.compiled_fields_retain_each_exact_auxiliary_block index base (map Q.observed_projection observations)
    fields nodes children (Q.observed_projection observation) field Hcompile)
    as [before_nodes [later_nodes [before_children [later_children [actual [Hbefore [Hactual [Hnodes Hchildren]]]]]]]].
  - rewrite nth_error_map, Hobservation. reflexivity.
  - exact Hfield.
  - rewrite Hprefix in Hbefore. injection Hbefore as Hbefore_nodes Hbefore_children.
    subst before_nodes before_children. rewrite Hselected in Hactual. injection Hactual as Hactual. subst actual.
    exists later_nodes, later_children. auto.
Qed.

Lemma concatenated_block_lookup_retains_its_local_position : forall (A B : Type) (contents : A -> list B) blocks index block offset,
  nth_error blocks index = Some block -> offset < length (contents block) ->
  nth_error (concat (map contents blocks))
    (length (concat (map contents (firstn index blocks))) + offset) = nth_error (contents block) offset.
Proof.
  intros A B contents blocks. induction blocks as [|first rest IH]; intros [|index] block offset Hblock Hbound; try discriminate.
  - cbn in Hblock. injection Hblock as <-. cbn [firstn map concat length Nat.add].
    now rewrite nth_error_app1.
  - cbn [nth_error] in Hblock. cbn [firstn map concat]. rewrite length_app.
    rewrite nth_error_app2 by lia.
    replace (length (contents first) + length (concat (map contents (firstn index rest))) + offset - length (contents first))
      with (length (concat (map contents (firstn index rest))) + offset) by lia.
    eapply IH; eauto.
Qed.

Theorem field_and_local_offsets_select_the_same_global_node_and_observation :
  forall position width base schemas observations fields nodes children blocks index block offset node concrete,
  FieldsMaterialization position width base schemas observations fields nodes children blocks ->
  nth_error blocks index = Some block ->
  nth_error (P.compiled_field_nodes (fst block)) offset = Some node ->
  nth_error (snd block) offset = Some concrete ->
  nth_error nodes (length (block_nodes (firstn index blocks)) + offset) = Some node /\
  nth_error (block_observations blocks) (length (block_nodes (firstn index blocks)) + offset) = Some concrete.
Proof.
  intros position width base schemas observations fields nodes children blocks index block offset node concrete H Hblock Hnode Hconcrete.
  pose proof (every_field_block_has_equal_node_and_observation_counts _ _ _ _ _ _ _ _ _ H) as Hcounts.
  destruct H as [_ [_ [_ [_ [Hnodes _]]]]]. split.
  - rewrite Hnodes. unfold block_nodes. rewrite concatenated_block_lookup_retains_its_local_position with (block := block); auto.
    apply nth_error_Some. rewrite Hnode. discriminate.
  - replace (length (block_nodes (firstn index blocks)))
      with (length (block_observations (firstn index blocks)))
      by (apply block_prefixes_retain_equal_node_and_observation_counts; exact Hcounts).
    unfold block_observations. rewrite concatenated_block_lookup_retains_its_local_position with (block := block); auto.
    apply nth_error_Some. rewrite Hconcrete. discriminate.
Qed.

Theorem source_reference_transport_preserves_the_payload_fit_roster :
  forall resolve sources targets schemas,
  Forall2 (R.FieldReferencesMapped resolve) sources targets ->
  Forall2 E.FieldPayloadFits schemas sources -> Forall2 E.FieldPayloadFits schemas targets.
Proof.
  intros resolve sources targets schemas Hmapped. revert schemas.
  induction Hmapped; intros schemas Hfits; inversion Hfits as [|schema source schemas' sources' Hfirst Hlater]; subst;
    constructor; [|eauto].
  apply (E.source_reference_transport_preserves_payload_admission _ _ _ _ H). exact Hfirst.
Qed.

Inductive SelectedNodeMaterialization {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    (source : Q.SourceNode) roots base suffix root concrete : Prop :=
| selected_node_materialization : forall declaration projection mapped_fields auxiliaries children blocks tokens segments main observation,
    Q.SelectedProjectionRow context (fst source) declaration projection ->
    Q.HeaderMatches declaration (C.node_op (snd source)) ->
    Forall2 (R.FieldReferencesMapped (R.SourceRoots roots)) (C.node_fields (snd source)) mapped_fields ->
    FieldsMaterialization 0 (length (Q.signature_fields declaration)) base
      (Q.signature_fields declaration) (Q.machine_fields projection) mapped_fields auxiliaries children blocks ->
    E.MainPayloadOrigin (Q.signature_payload_schema declaration) (C.core_payload (C.node_op (snd source))) tokens segments ->
    P.compile_node base (Q.abstract_row projection) (C.node (C.node_op (snd source)) mapped_fields) = Some (suffix, root) ->
    E.NodeMaterializes (Q.machine_main projection) tokens segments main observation ->
    suffix = auxiliaries ++ [main] ->
    concrete = block_observations blocks ++ [observation] ->
    root = base + length auxiliaries ->
    SelectedNodeMaterialization context source roots base suffix root concrete.

Theorem a_successful_selected_node_has_exact_concrete_observations :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) source roots base declaration projection
    mapped_fields tokens segments suffix root,
  Q.SelectedProjectionRow context (fst source) declaration projection ->
  Q.HeaderMatches declaration (C.node_op (snd source)) ->
  Forall2 (R.FieldReferencesMapped (R.SourceRoots roots)) (C.node_fields (snd source)) mapped_fields ->
  Forall2 E.FieldPayloadFits (Q.signature_fields declaration) (C.node_fields (snd source)) ->
  E.MainPayloadOrigin (Q.signature_payload_schema declaration) (C.core_payload (C.node_op (snd source))) tokens segments ->
  P.compile_node base (Q.abstract_row projection) (C.node (C.node_op (snd source)) mapped_fields) = Some (suffix, root) ->
  exists concrete, SelectedNodeMaterialization context source roots base suffix root concrete.
Proof.
  intros Grammar Bindings context source roots base declaration projection mapped_fields tokens segments suffix root
    Hselected Hheader Hmapped Hfits Hpayload Hcompile.
  pose proof (R.compiled_node_appends_its_main_root_after_every_auxiliary _ _ _ _ _ Hcompile) as Hshape.
  destruct Hshape as [auxiliaries [children [Hfields [Hsuffix Hroot]]]].
  cbn [Q.abstract_row P.projection_fields C.node_fields] in Hfields.
  pose proof Hselected as Hchecked.
  destruct Hchecked as [_ [_ [_ [_ [_ [_ [_ [_ Hchecked]]]]]]]].
  pose proof (source_reference_transport_preserves_the_payload_fit_roster _ _ _ _ Hmapped Hfits) as Hmapped_fits.
  destruct (successful_field_list_compilation_has_exact_observation_blocks _ _ _ _ _ _ _ _ Hchecked Hmapped_fits Hfields)
    as [blocks Hblocks].
  set (main := P.machine_node
    (P.project_main_operator (Q.abstract_template (Q.machine_main projection)) (C.node_op (snd source)))
    children (Q.main_canonicalize (Q.machine_fields projection))).
  set (observation :=
    (B.materialize_segments (fst (Q.machine_main projection)) (snd (Q.machine_main projection)) segments,
      children, Q.main_canonicalize (Q.machine_fields projection)) : E.NodeObservation).
  exists (block_observations blocks ++ [observation]).
  eapply selected_node_materialization with (declaration := declaration) (projection := projection)
    (mapped_fields := mapped_fields) (auxiliaries := auxiliaries) (children := children)
    (blocks := blocks) (tokens := tokens) (segments := segments) (main := main) (observation := observation).
  - exact Hselected.
  - exact Hheader.
  - exact Hmapped.
  - exact Hblocks.
  - exact Hpayload.
  - exact Hcompile.
  - unfold E.NodeMaterializes, main, observation. cbn [P.machine_node_op P.machine_node_children P.machine_node_canonicalize].
    split; [eapply E.main_origin_agrees_with_the_existing_abstract_projection; exact Hpayload|reflexivity].
  - exact Hsuffix.
  - reflexivity.
  - exact Hroot.
Qed.

Theorem selected_node_observations_cover_the_complete_suffix :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) source roots base suffix root concrete,
  SelectedNodeMaterialization context source roots base suffix root concrete -> length concrete = length suffix.
Proof.
  intros Grammar Bindings context source roots base suffix root concrete H.
  destruct H as [declaration projection mapped_fields auxiliaries children blocks tokens segments main observation
    Hselected Hheader Hmapped Hfields Hpayload Hcompile Hmain Hsuffix Hconcrete Hroot].
  pose proof (composed_field_observations_retain_every_emitted_node _ _ _ _ _ _ _ _ _ Hfields) as Hlength.
  rewrite Hsuffix, Hconcrete. repeat rewrite length_app. cbn [length]. lia.
Qed.

Theorem selected_node_main_root_is_fresh_and_last :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) source roots base suffix root concrete,
  SelectedNodeMaterialization context source roots base suffix root concrete ->
  base <= root /\ root + 1 = base + length suffix /\ root + 1 = base + length concrete.
Proof.
  intros Grammar Bindings context source roots base suffix root concrete H.
  pose proof (selected_node_observations_cover_the_complete_suffix _ _ _ _ _ _ _ _ _ H) as Hcount.
  destruct H. apply R.compiled_main_root_is_new_and_in_range in H4. lia.
Qed.

Theorem a_materialized_source_extends_the_existing_selected_prefix :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots source suffix root concrete,
  Q.SelectedProjectionPrefix context sources emitted roots ->
  SelectedNodeMaterialization context source roots (length emitted) suffix root concrete ->
  Q.SelectedProjectionPrefix context (sources ++ [source]) (emitted ++ suffix) (roots ++ [root]).
Proof.
  intros Grammar Bindings context sources emitted roots source suffix root concrete [projected [Hselected Hprefix]] Hnode.
  destruct Hnode as [declaration projection mapped_fields auxiliaries children blocks tokens segments main observation
    Hrow Hheader Hmapped Hfields Hpayload Hcompile Hmain Hsuffix Hconcrete Hroot].
  exists (projected ++ [(Q.abstract_row projection, snd source)]). split.
  - apply Forall2_app; [exact Hselected|]. constructor; [|constructor].
    exists declaration, projection. split; [exact Hrow|]. split; [exact Hheader|reflexivity].
  - eapply R.projection_prefix_next; eauto.
Qed.

Theorem the_new_source_position_selects_the_materialized_main_root :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots source suffix root concrete,
  Q.SelectedProjectionPrefix context sources emitted roots ->
  SelectedNodeMaterialization context source roots (length emitted) suffix root concrete ->
  R.SourceRoots (roots ++ [root]) (length sources) = Some root.
Proof.
  intros Grammar Bindings context sources emitted roots source suffix root concrete Hprefix Hnode.
  pose proof (Q.selected_prefix_retains_one_root_per_actual_source_node _ _ _ _ _ _ Hprefix) as Hlength.
  unfold R.SourceRoots. rewrite <- Hlength, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

Theorem selected_node_materialization_has_one_concrete_suffix :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) source roots base suffix root left right,
  SelectedNodeMaterialization context source roots base suffix root left ->
  SelectedNodeMaterialization context source roots base suffix root right -> left = right.
Proof.
  intros Grammar Bindings context source roots base suffix root left right Hleft Hright.
  destruct Hleft as [declaration projection mapped auxiliaries children blocks tokens segments main observation
    Hrow Hheader Hmapped Hfields Hpayload Hcompile Hmain Hsuffix Hleft Hroot].
  destruct Hright as [declaration' projection' mapped' auxiliaries' children' blocks' tokens' segments' main' observation'
    Hrow' Hheader' Hmapped' Hfields' Hpayload' Hcompile' Hmain' Hsuffix' Hright Hroot'].
  destruct (Q.selected_rows_are_determined_by_their_context_and_index _ _ _ _ _ _ _ _ Hrow Hrow') as [Hd Hp].
  subst declaration' projection'.
  assert (mapped = mapped') as Hmapped_equal.
  { eapply R.ordered_relation_is_functional; [|exact Hmapped|exact Hmapped'].
    intros. eapply R.field_reference_transport_is_determined; eauto. }
  subst mapped'.
  assert (auxiliaries = auxiliaries' /\ children = children') as [Haux Hchildren].
  { destruct Hfields as [_ [_ [Hfields _]]]. destruct Hfields' as [_ [_ [Hfields' _]]]. split; congruence. }
  subst auxiliaries' children'.
  assert (blocks = blocks') as Hblocks by (eapply field_list_materialization_has_one_ordered_block_roster; eauto).
  subst blocks'.
  destruct (E.a_main_payload_has_one_exact_observation _ _ _ _ _ _ Hpayload Hpayload') as [Htokens Hsegments].
  subst tokens' segments'.
  assert (main = main') as Hmain_equal.
  { rewrite Hsuffix in Hsuffix'. apply app_inv_head in Hsuffix'. injection Hsuffix'. auto. }
  subst main'.
  assert (observation = observation') as Hobservation by
    (eapply E.one_existing_node_has_one_observation_for_fixed_payloads; eauto).
  subst observation'. congruence.
Qed.

Theorem the_selected_main_schema_and_payload_occupy_the_exact_root :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) source roots base suffix root concrete,
  SelectedNodeMaterialization context source roots base suffix root concrete ->
  exists declaration projection tokens segments main observation,
    Q.SelectedProjectionRow context (fst source) declaration projection /\
    E.MainPayloadOrigin (Q.signature_payload_schema declaration) (C.core_payload (C.node_op (snd source))) tokens segments /\
    E.NodeMaterializes (Q.machine_main projection) tokens segments main observation /\
    nth_error suffix (root - base) = Some main /\ nth_error concrete (root - base) = Some observation.
Proof.
  intros Grammar Bindings context source roots base suffix root concrete H.
  destruct H as [declaration projection mapped auxiliaries children blocks tokens segments main observation
    Hrow Hheader Hmapped Hfields Hpayload Hcompile Hmain Hsuffix Hconcrete Hroot].
  exists declaration, projection, tokens, segments, main, observation.
  split; [exact Hrow|]. split; [exact Hpayload|]. split; [exact Hmain|].
  pose proof (composed_field_observations_retain_every_emitted_node _ _ _ _ _ _ _ _ _ Hfields) as Hlength.
  rewrite Hroot. replace (base + length auxiliaries - base) with (length auxiliaries) by lia.
  split.
  - rewrite Hsuffix, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
  - rewrite Hconcrete, nth_error_app2 by lia. replace (length auxiliaries - length (block_observations blocks)) with 0 by lia. reflexivity.
Qed.

Theorem selected_prefix_extension_preserves_every_backward_reference :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) sources emitted roots source suffix root concrete position node,
  Q.SelectedProjectionPrefix context sources emitted roots ->
  SelectedNodeMaterialization context source roots (length emitted) suffix root concrete ->
  nth_error (emitted ++ suffix) position = Some node ->
  Forall (fun child => child < position) (P.machine_node_children node).
Proof.
  intros Grammar Bindings context sources emitted roots source suffix root concrete position node Hprefix Hnode Hposition.
  eapply Q.selected_prefix_preserves_all_existing_backward_reference_laws; [|exact Hposition].
  eapply a_materialized_source_extends_the_existing_selected_prefix; eauto.
Qed.

Definition selected_variable_machine :=
  [P.leaf (P.instantiate (Q.abstract_template Q.example_variable_template) (P.encode_variable (C.BoundVariable 0 1)));
   P.machine_node (Q.abstract_template (Q.machine_main Q.example_variable_projection)) [0] false].
Definition selected_scope_machine :=
  [P.leaf (P.instantiate (Q.abstract_template Q.example_scope_template) [2]);
   P.machine_node (Q.abstract_template (Q.machine_main Q.example_scope_projection)) [2; 1] false].

Example the_selected_variable_row_constructs_its_actual_materialization :
  exists concrete, SelectedNodeMaterialization Q.example_context (0, R.example_variable_source) [] 0 selected_variable_machine 1 concrete.
Proof.
  eapply a_successful_selected_node_has_exact_concrete_observations with
    (declaration := Q.example_variable_declaration) (projection := Q.example_variable_projection)
    (mapped_fields := [C.VariableField (C.BoundVariable 0 1)]) (tokens := []) (segments := []).
  - exact (proj1 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection)).
  - repeat split; reflexivity.
  - constructor; constructor.
  - constructor; [|constructor]. unfold E.FieldPayloadFits, B.VariableFits, B.U32Fits, B.WordFits.
    split; vm_compute; reflexivity.
  - constructor.
  - reflexivity.
Qed.

Example the_selected_scope_row_materializes_the_mapped_body_reference :
  exists concrete, SelectedNodeMaterialization Q.example_context (1, R.example_scope_source) [1] 2 selected_scope_machine 3 concrete.
Proof.
  eapply a_successful_selected_node_has_exact_concrete_observations with
    (declaration := Q.example_scope_declaration) (projection := Q.example_scope_projection)
    (mapped_fields := [C.ScopeRef 0 2 1]) (tokens := []) (segments := []).
  - exact (proj2 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection)).
  - repeat split; reflexivity.
  - constructor; [constructor; reflexivity|constructor].
  - constructor; [|constructor]. unfold E.FieldPayloadFits, B.U32Fits, B.WordFits. vm_compute. reflexivity.
  - constructor.
  - reflexivity.
Qed.

Example the_same_selected_variable_and_scope_rows_compose_with_nonidentity_roots :
  Q.SelectedProjectionPrefix Q.example_context
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (selected_variable_machine ++ selected_scope_machine) [1; 3].
Proof.
  destruct the_selected_variable_row_constructs_its_actual_materialization as [variable_observations Hvariable].
  destruct the_selected_scope_row_materializes_the_mapped_body_reference as [scope_observations Hscope].
  eapply a_materialized_source_extends_the_existing_selected_prefix with
    (sources := [(0, R.example_variable_source)]) (roots := [1]) (concrete := scope_observations).
  - change (Q.SelectedProjectionPrefix Q.example_context ([] ++ [(0, R.example_variable_source)])
      ([] ++ selected_variable_machine) ([] ++ [1])).
    eapply a_materialized_source_extends_the_existing_selected_prefix; [|exact Hvariable].
    exists []. split; constructor.
  - exact Hscope.
Qed.

Definition byte_field_observation template :=
  Q.field_observation (P.ProjectBytes (Q.abstract_template template)) [template] false.
Definition child_field_observation := Q.field_observation P.ProjectChild [] false.

Example an_empty_auxiliary_block_keeps_its_middle_field_position : forall template,
  B.OperatorFits template ->
  exists blocks,
    FieldsMaterialization 0 3 7 [Q.SchemaBytes; Q.SchemaChild 0; Q.SchemaBytes]
      [byte_field_observation template; child_field_observation; byte_field_observation template]
      [C.ByteString [7]; C.ChildRef 4; C.ByteString []]
      [P.leaf (P.instantiate (Q.abstract_template template) [7]); P.leaf (P.instantiate (Q.abstract_template template) [])]
      [7; 4; 8] blocks /\
    exists middle, nth_error blocks 1 = Some middle /\
      P.compiled_field_nodes (fst middle) = [] /\ P.compiled_parent_children (fst middle) = [4] /\ snd middle = [].
Proof.
  intros template Hfits.
  assert (Hchecked : Q.FieldsCompatible 0 3 [Q.SchemaBytes; Q.SchemaChild 0; Q.SchemaBytes]
    [byte_field_observation template; child_field_observation; byte_field_observation template]).
  { cbn [Q.FieldsCompatible]. split.
    - apply Q.bytes_schema_has_a_checked_existing_projection. exact Hfits.
    - split; [repeat constructor|]. split; [apply Q.bytes_schema_has_a_checked_existing_projection; exact Hfits|exact I]. }
  assert (Hpayload : Forall2 E.FieldPayloadFits [Q.SchemaBytes; Q.SchemaChild 0; Q.SchemaBytes]
    [C.ByteString [7]; C.ChildRef 4; C.ByteString []]).
  { repeat constructor. }
  destruct (successful_field_list_compilation_has_exact_observation_blocks _ _ _ _ _ 7 _ _ Hchecked Hpayload eq_refl)
    as [blocks Hblocks].
  exists blocks. split; [exact Hblocks|].
  pose proof (field_blocks_retain_all_four_source_roster_lengths _ _ _ _ _ _ _ _ _ Hblocks) as [_ [_ Hlength]].
  destruct (E.bounded_positions_select_existing_nodes _ blocks 1) as [middle Hmiddle]; [cbn in Hlength; lia|].
  exists middle. split; [exact Hmiddle|].
  destruct Hblocks as [_ [_ [_ [_ [_ [_ Hat]]]]]].
  destruct (Hat _ _ Hmiddle) as [schema [observation [field [Hschema [Hobservation [Hfield [Hprefix [Hcompile Hmaterialize]]]]]]]].
  cbn in Hschema, Hobservation, Hfield. injection Hschema as <-. injection Hobservation as <-. injection Hfield as <-.
  cbn [child_field_observation Q.observed_projection P.compile_field] in Hcompile.
  injection Hcompile as Hcompiled. rewrite <- Hcompiled in Hmaterialize |- *.
  split; [reflexivity|]. split; [reflexivity|].
  eapply E.zero_auxiliary_fields_have_an_empty_observation_roster; [|exact Hmaterialize]. reflexivity.
Qed.

Definition empty_payload_declaration := Q.signature_row 0 (RewriteProjectionRows.A.operator_layout 0 0 9 None)
  [] (inl 0) (Some 17) [Q.SchemaBytes].
Definition empty_payload_projection := Q.machine_row 0 (9%N, []) [] [byte_field_observation (10%N, [])].
Definition empty_payload_context : Q.ProjectionContext unit unit :=
  Q.projection_context unit unit tt tt [empty_payload_declaration] [empty_payload_projection].
Definition empty_payload_source := C.node (C.core_op 0 0 9 (Some (C.scalar 17 []))) [C.ByteString []].
Definition empty_payload_machine :=
  [P.leaf (P.instantiate (Q.abstract_template (10%N, [])) []);
   P.machine_node (P.instantiate (Q.abstract_template (9%N, [])) [17]) [0] false].

Example an_empty_bytes_field_and_present_empty_main_payload_compose :
  exists concrete, SelectedNodeMaterialization empty_payload_context (0, empty_payload_source) [] 0 empty_payload_machine 1 concrete.
Proof.
  eapply a_successful_selected_node_has_exact_concrete_observations with
    (declaration := empty_payload_declaration) (projection := empty_payload_projection)
    (mapped_fields := [C.ByteString []]) (tokens := [17]) (segments := [[]]).
  - repeat constructor; vm_compute; reflexivity.
  - repeat split; reflexivity.
  - constructor; constructor.
  - constructor; constructor.
  - constructor. constructor.
  - reflexivity.
Qed.

Example the_present_empty_main_payload_keeps_one_segment_at_its_root : forall concrete,
  SelectedNodeMaterialization empty_payload_context (0, empty_payload_source) [] 0 empty_payload_machine 1 concrete ->
  nth_error concrete 1 = Some ((9%N, [[]]), [0], false).
Proof.
  intros concrete H.
  destruct (the_selected_main_schema_and_payload_occupy_the_exact_root _ _ _ _ _ _ _ _ _ H)
    as [declaration [projection [tokens [segments [main [observation [Hrow [Hpayload [Hmain [Hmain_position Hposition]]]]]]]]]].
  destruct Hrow as [Hdeclaration [Hprojection Hrow]].
  cbn in Hdeclaration, Hprojection. injection Hdeclaration as <-. injection Hprojection as <-.
  cbn in Hmain_position. injection Hmain_position as <-.
  cbn [fst snd empty_payload_source C.node_op C.core_payload empty_payload_declaration Q.signature_payload_schema] in Hpayload.
  inversion Hpayload; subst. destruct Hmain as [_ Hobservation].
  rewrite Hobservation in Hposition. exact Hposition.
Qed.

End RewriteProjectionComposition.
