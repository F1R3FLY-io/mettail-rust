From Stdlib Require Import List Strings.Ascii NArith PeanoNat Bool.Bool Lia.
From IntegratedRewrite Require Import RewriteProjectionResources.
Import ListNotations.
Module U := RewriteProjectionResources.RewriteProjectionResources.
Module A := RewriteProjectionResources.A.
Module M := RewriteProjectionResources.M.
Module E := RewriteProjectionResources.E.
Module Q := RewriteProjectionResources.Q.
Module B := RewriteProjectionResources.B.
Module P := RewriteProjectionResources.P.
Module C := RewriteProjectionResources.C.
Module R := RewriteProjectionResources.R.

Module RewriteProjectionPublication.

Definition SelectedPayloadChoice {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    source (role : option (nat * nat)) template tokens segments :=
  exists declaration projection,
    Q.SelectedProjectionRow context (fst source) declaration projection /\
    Q.HeaderMatches declaration (C.node_op (snd source)) /\
    match role with
    | None => template = Q.machine_main projection /\
        E.MainPayloadOrigin (Q.signature_payload_schema declaration)
          (C.core_payload (C.node_op (snd source))) tokens segments
    | Some (field_index, local_offset) => exists source_field schema field_observation,
        nth_error (C.node_fields (snd source)) field_index = Some source_field /\
        nth_error (Q.signature_fields declaration) field_index = Some schema /\
        nth_error (Q.machine_fields projection) field_index = Some field_observation /\
        E.FieldOrigin schema field_observation source_field local_offset template tokens segments
    end.

Theorem an_existing_source_origin_supplies_the_same_push_inputs :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    source roots base offset role node observation,
  A.SelectedOutputOrigin context source roots base offset role node observation ->
  exists template tokens segments,
    SelectedPayloadChoice context source role template tokens segments /\
    E.NodeMaterializes template tokens segments node observation.
Proof.
  intros Grammar Bindings context source roots base offset role node observation
    (declaration & projection & Hrow & Hheader & Hrole).
  destruct role as [[field_index local_offset]|].
  - destruct Hrole as (source_field & schema & field_observation & template & tokens & segments &
      mapped_fields & mapped_field & before_nodes & before_children & compiled &
      Hfield & Hschema & Hobservation & Horigin & Hmaterial & Hrest).
    exists template, tokens, segments. split; [|exact Hmaterial].
    exists declaration, projection. split; [exact Hrow|]. split; [exact Hheader|].
    exists source_field, schema, field_observation. auto.
  - destruct Hrole as (tokens & segments & Hpayload & Hmaterial).
    exists (Q.machine_main projection), tokens, segments. split; [|exact Hmaterial].
    exists declaration, projection. split; [exact Hrow|]. split; [exact Hheader|]. auto.
Qed.

Theorem the_selected_source_and_role_determine_the_push_payload_split :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings) source role
    left_template left_tokens left_segments right_template right_tokens right_segments,
  SelectedPayloadChoice context source role left_template left_tokens left_segments ->
  SelectedPayloadChoice context source role right_template right_tokens right_segments ->
  left_template = right_template /\ left_tokens = right_tokens /\ left_segments = right_segments.
Proof.
  intros Grammar Bindings context source role left_template left_tokens left_segments right_template right_tokens right_segments
    (declaration & projection & Hrow & Hheader & Hleft)
    (other_declaration & other_projection & Hother_row & Hother_header & Hright).
  destruct (Q.selected_rows_are_determined_by_their_context_and_index _ _ _ _ _ _ _ _ Hrow Hother_row)
    as [Hdeclaration Hprojection]. subst other_declaration other_projection.
  destruct role as [[field_index local_offset]|].
  - destruct Hleft as (field & schema & observation & Hfield & Hschema & Hobservation & Horigin).
    destruct Hright as (other_field & other_schema & other_observation & Hother_field & Hother_schema & Hother_observation & Hother_origin).
    assert (field = other_field) by congruence. assert (schema = other_schema) by congruence.
    assert (observation = other_observation) by congruence. subst other_field other_schema other_observation.
    eapply E.every_source_origin_retains_one_exact_template_and_payload; eauto.
  - destruct Hleft as [Htemplate Hpayload]. destruct Hright as [Hother_template Hother_payload].
    split; [congruence|]. eapply E.a_main_payload_has_one_exact_observation; eauto.
Qed.

Theorem every_existing_arena_position_has_exact_source_push_inputs :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    sources emitted roots chunks concrete position node,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  nth_error emitted position = Some node ->
  exists source_index source chunk offset root role observation template tokens segments,
    nth_error sources source_index = Some source /\
    nth_error chunks source_index = Some chunk /\
    nth_error roots source_index = Some root /\
    position = length (A.chunk_nodes (firstn source_index chunks)) + offset /\
    nth_error (fst chunk) offset = Some node /\
    nth_error (snd chunk) offset = Some observation /\
    nth_error concrete position = Some observation /\
    A.SelectedOutputOrigin context source (firstn source_index roots)
      (length (A.chunk_nodes (firstn source_index chunks))) offset role node observation /\
    SelectedPayloadChoice context source role template tokens segments /\
    E.NodeMaterializes template tokens segments node observation /\
    (role = None <-> position = root).
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete position node Harena Hnode.
  destruct (A.every_arena_output_retains_its_actual_source_role _ _ _ _ _ _ _ _ _ _ Harena Hnode)
    as (source_index & source & chunk & offset & root & role & observation & Hsource & Hchunk & Hroot & Hposition & Hlocal & Hlocalobs & Hglobalobs & Horigin & Hmain).
  destruct (an_existing_source_origin_supplies_the_same_push_inputs _ _ _ _ _ _ _ _ _ _ Horigin)
    as (template & tokens & segments & Hchoice & Hmaterial).
  exists source_index, source, chunk, offset, root, role, observation, template, tokens, segments.
  split; [exact Hsource|]. split; [exact Hchunk|]. split; [exact Hroot|]. split; [exact Hposition|].
  split; [exact Hlocal|]. split; [exact Hlocalobs|]. split; [exact Hglobalobs|]. split; [exact Horigin|].
  split; [exact Hchoice|]. split; [exact Hmaterial|exact Hmain].
Qed.

Theorem resource_push_preserves_the_existing_arena_observation_at_its_position :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    source roots base offset role node observation template tokens segments
    limits allocate label_length before index after,
  A.SelectedOutputOrigin context source roots base offset role node observation ->
  SelectedPayloadChoice context source role template tokens segments ->
  U.checked_push limits allocate label_length template segments
    (P.machine_node_children node) (P.machine_node_canonicalize node) before = U.NodePushed index after ->
  U.emitted_nodes after = U.emitted_nodes before ++ [observation] /\
  index = length (U.emitted_nodes before).
Proof.
  intros Grammar Bindings context source roots base offset role node observation template tokens segments
    limits allocate label_length before index after Horigin Hchoice Hpush.
  destruct (an_existing_source_origin_supplies_the_same_push_inputs _ _ _ _ _ _ _ _ _ _ Horigin)
    as (actual_template & actual_tokens & actual_segments & Hactual_choice & Hmaterial).
  destruct (the_selected_source_and_role_determine_the_push_payload_split _ _ _ _ _ _ _ _ _ _ _ Hactual_choice Hchoice)
    as [Htemplate [Htokens Hsegments]]. subst actual_template actual_tokens actual_segments.
  eapply U.a_successful_push_of_an_existing_materialization_preserves_it; eauto.
Qed.

Definition LabelFits (label : B.Bytes) := 0 < length label /\ length label <= 512.
Definition LabelledTemplate := (B.OperatorObservation * B.Bytes)%type.
Record BorrowedRowLabels := borrowed_row_labels {
  labelled_main : LabelledTemplate;
  labelled_fields : list (list LabelledTemplate)
}.

Definition RowLabelsMatch projection labels :=
  fst (labelled_main labels) = Q.machine_main projection /\
  snd (labelled_main labels) = Q.machine_label projection /\
  LabelFits (snd (labelled_main labels)) /\
  Forall2 (fun observation templates =>
    map fst templates = Q.observed_templates observation /\
    Forall (fun template => LabelFits (snd template)) templates)
    (Q.machine_fields projection) (labelled_fields labels).

Definition SourceLabelsCover {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings) labels :=
  Forall2 RowLabelsMatch (Q.context_image context) labels.

Lemma every_related_source_position_has_its_matching_target :
  forall (X Y : Type) (relation : X -> Y -> Prop) sources targets,
  Forall2 relation sources targets -> forall index source,
  nth_error sources index = Some source ->
  exists target, nth_error targets index = Some target /\ relation source target.
Proof.
  intros X Y relation sources targets H. induction H; intros [|index] source Hsource;
    cbn in Hsource; try discriminate.
  - injection Hsource as <-. exists y. auto.
  - destruct (IHForall2 _ _ Hsource) as (target & Htarget & Hrelated). exists target. auto.
Qed.

Definition LabelledPayloadChoice {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    labels (source : Q.SourceNode) (role : option (nat * nat)) template tokens segments label :=
  exists declaration projection row_labels,
    Q.SelectedProjectionRow context (fst source) declaration projection /\
    nth_error labels (fst source) = Some row_labels /\
    match role with
    | None => labelled_main row_labels = (template, label)
    | Some (field_index, local_offset) => exists source_field observation slot templates,
        nth_error (C.node_fields (snd source)) field_index = Some source_field /\
        nth_error (Q.machine_fields projection) field_index = Some observation /\
        E.FieldRole (Q.observed_projection observation) source_field local_offset slot tokens segments /\
        nth_error (labelled_fields row_labels) field_index = Some templates /\
        nth_error templates slot = Some (template, label)
    end.

Theorem exact_source_label_coverage_supplies_the_selected_label :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels source role template tokens segments,
  SourceLabelsCover context labels ->
  SelectedPayloadChoice context source role template tokens segments ->
  exists label, LabelledPayloadChoice context labels source role template tokens segments label /\ LabelFits label.
Proof.
  intros Grammar Bindings context labels source role template tokens segments Hlabels
    (declaration & projection & Hrow & Hheader & Hchoice).
  pose proof Hrow as [_ [Hprojection _]].
  destruct (every_related_source_position_has_its_matching_target _ _ _ _ _ Hlabels _ _ Hprojection)
    as (row_labels & Hrow_labels & Hmatch).
  destruct Hmatch as (Hmain & Hmain_label & Hmain_fits & Hfields).
  destruct role as [[field_index local_offset]|].
  - destruct Hchoice as (source_field & schema & observation & Hsource_field & Hschema & Hobservation & Horigin).
    destruct (every_related_source_position_has_its_matching_target _ _ _ _ _ Hfields _ _ Hobservation)
      as (templates & Htemplates & Herasure & Hfits).
    destruct Horigin as [_ [slot [Hrole Htemplate]]].
    assert (Hlabelled : nth_error (map fst templates) slot = Some template) by (rewrite Herasure; exact Htemplate).
    rewrite nth_error_map in Hlabelled.
    destruct (nth_error templates slot) as [[actual label]|] eqn:Hlookup; try discriminate.
    cbn in Hlabelled. injection Hlabelled as Hactual. subst actual.
    exists label. split.
    + exists declaration, projection, row_labels. split; [exact Hrow|]. split; [exact Hrow_labels|].
      exists source_field, observation, slot, templates. auto.
    + apply Forall_forall with (x := (template, label)) in Hfits.
      * exact Hfits.
      * eapply nth_error_In; eauto.
  - destruct Hchoice as [Htemplate Hpayload].
    exists (snd (labelled_main row_labels)). split; [|exact Hmain_fits].
    exists declaration, projection, row_labels. split; [exact Hrow|]. split; [exact Hrow_labels|].
    destruct (labelled_main row_labels) as [actual label]. cbn in *. subst template. now rewrite Hmain.
Qed.

Theorem a_selected_label_is_determined_by_its_source_occurrence :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels source role template tokens segments left right,
  LabelledPayloadChoice context labels source role template tokens segments left ->
  LabelledPayloadChoice context labels source role template tokens segments right -> left = right.
Proof.
  intros Grammar Bindings context labels source role template tokens segments left right
    (declaration & projection & row_labels & Hrow & Hlabels & Hleft)
    (other_declaration & other_projection & other_labels & Hother_row & Hother_labels & Hright).
  destruct (Q.selected_rows_are_determined_by_their_context_and_index _ _ _ _ _ _ _ _ Hrow Hother_row)
    as [Hdeclaration Hprojection]. subst other_declaration other_projection.
  assert (row_labels = other_labels) by congruence. subst other_labels.
  destruct role as [[field_index local_offset]|]; [|congruence].
  destruct Hleft as (field & observation & slot & templates & Hfield & Hobservation & Hrole & Htemplates & Hlabel).
  destruct Hright as (other_field & other_observation & other_slot & other_templates & Hother_field & Hother_observation & Hother_role & Hother_templates & Hother_label).
  assert (field = other_field) by congruence. assert (observation = other_observation) by congruence.
  assert (templates = other_templates) by congruence. subst other_field other_observation other_templates.
  destruct (E.every_source_field_position_has_one_emission_role _ _ _ _ _ _ _ _ _ Hrole Hother_role) as [Hslot _].
  subst other_slot. congruence.
Qed.

Record PushInput := push_input {
  push_template : B.OperatorObservation;
  push_segments : list B.Bytes;
  push_label_length : nat
}.

Definition AnnotationAt {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    labels sources roots chunks position node observation input :=
  exists source_index source chunk offset root role tokens label,
    nth_error sources source_index = Some source /\
    nth_error chunks source_index = Some chunk /\
    nth_error roots source_index = Some root /\
    position = length (A.chunk_nodes (firstn source_index chunks)) + offset /\
    nth_error (fst chunk) offset = Some node /\ nth_error (snd chunk) offset = Some observation /\
    A.SelectedOutputOrigin context source (firstn source_index roots)
      (length (A.chunk_nodes (firstn source_index chunks))) offset role node observation /\
    SelectedPayloadChoice context source role (push_template input) tokens (push_segments input) /\
    LabelledPayloadChoice context labels source role (push_template input) tokens (push_segments input) label /\
    E.NodeMaterializes (push_template input) tokens (push_segments input) node observation /\
    push_label_length input = length label /\ LabelFits label /\
    (role = None <-> position = root).

Theorem every_existing_arena_position_has_a_source_labelled_resource_annotation :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels sources emitted roots chunks concrete position node,
  A.ArenaMaterialization context sources emitted roots chunks concrete -> SourceLabelsCover context labels ->
  nth_error emitted position = Some node ->
  exists observation input, nth_error concrete position = Some observation /\
    AnnotationAt context labels sources roots chunks position node observation input.
Proof.
  intros Grammar Bindings context labels sources emitted roots chunks concrete position node Harena Hlabels Hnode.
  destruct (every_existing_arena_position_has_exact_source_push_inputs _ _ _ _ _ _ _ _ _ _ Harena Hnode)
    as (source_index & source & chunk & offset & root & role & observation & template & tokens & segments &
      Hsource & Hchunk & Hroot & Hposition & Hlocal & Hlocalobs & Hglobalobs & Horigin & Hchoice & Hmaterial & Hmain).
  destruct (exact_source_label_coverage_supplies_the_selected_label _ _ _ _ _ _ _ _ _ Hlabels Hchoice)
    as (label & Hlabel & Hfits).
  exists observation, (push_input template segments (length label)). split; [exact Hglobalobs|].
  exists source_index, source, chunk, offset, root, role, tokens, label.
  split; [exact Hsource|]. split; [exact Hchunk|]. split; [exact Hroot|]. split; [exact Hposition|].
  split; [exact Hlocal|]. split; [exact Hlocalobs|]. split; [exact Horigin|]. split; [exact Hchoice|].
  split; [exact Hlabel|]. split; [exact Hmaterial|]. split; [reflexivity|].
  split; [exact Hfits|exact Hmain].
Qed.

Theorem source_labelled_annotation_preserves_the_existing_push_observation :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels sources roots chunks position node observation input limits allocate before index after,
  AnnotationAt context labels sources roots chunks position node observation input ->
  U.checked_push limits allocate (push_label_length input) (push_template input) (push_segments input)
    (P.machine_node_children node) (P.machine_node_canonicalize node) before = U.NodePushed index after ->
  U.emitted_nodes after = U.emitted_nodes before ++ [observation] /\ index = length (U.emitted_nodes before).
Proof.
  intros Grammar Bindings context labels sources roots chunks position node observation input limits allocate before index after
    (source_index & source & chunk & offset & root & role & tokens & label &
      Hsource & Hchunk & Hroot & Hposition & Hnode & Hobservation & Horigin & Hchoice & Hlabel & Hmaterial & Hlength & Hfits & Hmain) Hpush.
  eapply U.a_successful_push_of_an_existing_materialization_preserves_it; eauto.
Qed.

Theorem a_source_annotation_advances_the_exact_existing_output_prefix :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels sources roots chunks concrete position node observation input limits allocate before index after,
  AnnotationAt context labels sources roots chunks position node observation input ->
  nth_error concrete position = Some observation ->
  U.emitted_nodes before = firstn position concrete ->
  U.checked_push limits allocate (push_label_length input) (push_template input) (push_segments input)
    (P.machine_node_children node) (P.machine_node_canonicalize node) before = U.NodePushed index after ->
  index = position /\ U.emitted_nodes after = firstn (S position) concrete.
Proof.
  intros Grammar Bindings context labels sources roots chunks concrete position node observation input limits allocate before index after
    Hannotation Hlookup Hbefore Hpush.
  destruct (source_labelled_annotation_preserves_the_existing_push_observation
    Grammar Bindings context labels sources roots chunks position node observation input limits allocate before index after
    Hannotation Hpush)
    as [Hafter Hindex].
  assert (Hbound : position < length concrete) by (apply nth_error_Some; congruence).
  rewrite Hbefore, length_firstn, Nat.min_l in Hindex by lia.
  split; [exact Hindex|]. rewrite Hafter, Hbefore.
  symmetry. eapply A.a_successful_lookup_extends_its_exact_prefix; exact Hlookup.
Qed.

Inductive SuccessfulPushPrefix {Grammar Bindings} (context : Q.ProjectionContext Grammar Bindings)
    labels sources emitted roots chunks concrete limits (allocations : nat -> U.AllocationResults)
    : nat -> U.BuilderState -> Prop :=
| empty_push_prefix : SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations 0 U.empty_builder
| extend_push_prefix : forall position before node observation input index after,
    SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position before ->
    nth_error emitted position = Some node -> nth_error concrete position = Some observation ->
    AnnotationAt context labels sources roots chunks position node observation input ->
    U.checked_push limits (allocations position) (push_label_length input) (push_template input) (push_segments input)
      (P.machine_node_children node) (P.machine_node_canonicalize node) before = U.NodePushed index after ->
    SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (S position) after.

Theorem successful_resource_annotations_preserve_exact_prefixes_and_counters :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels sources emitted roots chunks concrete limits allocations position state,
  SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position state ->
  U.emitted_nodes state = firstn position concrete /\
  length (U.emitted_nodes state) = position /\ U.CountersExact state.
Proof.
  intros Grammar Bindings context labels sources emitted roots chunks concrete limits allocations position state H.
  induction H as [|position before node observation input index after Hprefix IH Hnode Hobservation Hannotation Hpush].
  - repeat split; reflexivity.
  - destruct IH as [Hbefore [Hlength Hcounters]].
    destruct (a_source_annotation_advances_the_exact_existing_output_prefix
      Grammar Bindings context labels sources roots chunks concrete position node observation input limits (allocations position) before index after
      Hannotation Hobservation Hbefore Hpush) as [Hindex Hafter].
    split; [exact Hafter|]. split.
    + rewrite Hafter, length_firstn, Nat.min_l; [reflexivity|].
      assert (position < length concrete) by (apply nth_error_Some; congruence). lia.
    + eapply U.a_successful_push_preserves_exact_arena_counters; eauto.
Qed.

Theorem complete_resource_annotations_retain_the_same_whole_output :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels sources emitted roots chunks concrete limits allocations state,
  SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (length concrete) state ->
  U.emitted_nodes state = concrete /\
  U.used_children state = U.arena_child_count concrete /\
  U.used_payload_bytes state = U.arena_payload_bytes concrete.
Proof.
  intros Grammar Bindings context labels sources emitted roots chunks concrete limits allocations state H.
  apply successful_resource_annotations_preserve_exact_prefixes_and_counters in H.
  destruct H as [Hnodes [_ [Hchildren Hpayload]]]. rewrite firstn_all in Hnodes.
  rewrite Hnodes in Hchildren, Hpayload. auto.
Qed.

Definition ObservationBounds limits observation :=
  length (U.observation_segments observation) <= U.word_ceiling limits /\
  length (U.observation_segments observation) <= U.segment_count_limit limits /\
  Forall (fun segment => length segment <= U.segment_byte_limit limits)
    (U.observation_segments observation).

Record ArenaBounds limits concrete : Prop := arena_bounds {
  bounded_node_word : length concrete <= U.word_ceiling limits;
  bounded_node_limit : length concrete <= U.projected_node_limit limits;
  bounded_child_word : U.arena_child_count concrete <= U.word_ceiling limits;
  bounded_child_limit : U.arena_child_count concrete <= U.projected_child_limit limits;
  bounded_payload_word : U.arena_payload_bytes concrete <= U.word_ceiling limits;
  bounded_payload_limit : U.arena_payload_bytes concrete <= U.projected_payload_limit limits;
  bounded_observations : Forall (ObservationBounds limits) concrete;
  bounded_old_indices : forall position, position < length concrete -> position <= U.index_ceiling limits
}.

Theorem every_initial_arena_slice_has_bounded_child_and_payload_totals : forall position concrete,
  U.arena_child_count (firstn position concrete) <= U.arena_child_count concrete /\
  U.arena_payload_bytes (firstn position concrete) <= U.arena_payload_bytes concrete.
Proof.
  intros position concrete.
  pose proof (U.every_emitted_prefix_has_bounded_child_and_payload_totals
    (firstn position concrete) (skipn position concrete)) as H.
  rewrite firstn_skipn in H. exact H.
Qed.

Theorem a_selected_next_observation_has_exact_cumulative_totals : forall position concrete observation,
  nth_error concrete position = Some observation ->
  U.arena_child_count (firstn position concrete) + U.observation_child_count observation =
    U.arena_child_count (firstn (S position) concrete) /\
  U.arena_payload_bytes (firstn position concrete) + U.observation_payload_bytes observation =
    U.arena_payload_bytes (firstn (S position) concrete).
Proof.
  intros position concrete observation H.
  rewrite (A.a_successful_lookup_extends_its_exact_prefix _ _ _ _ H).
  rewrite U.child_accounting_preserves_arena_concatenation,
    U.raw_payload_accounting_preserves_arena_concatenation.
  unfold U.arena_child_count, U.arena_payload_bytes.
  cbn [fold_right]. split; lia.
Qed.

Theorem a_source_annotation_retains_its_exact_materialization :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels sources roots chunks position node observation input,
  AnnotationAt context labels sources roots chunks position node observation input ->
  exists tokens, E.NodeMaterializes (push_template input) tokens (push_segments input) node observation.
Proof.
  intros Grammar Bindings context labels sources roots chunks position node observation input
    (source_index & source & chunk & offset & root & role & tokens & label &
      Hsource & Hchunk & Hroot & Hposition & Hnode & Hobservation & Horigin & Hchoice & Hlabel & Hmaterial & Hrest).
  exists tokens. exact Hmaterial.
Qed.

Theorem a_source_annotation_retains_its_exact_resource_observations :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels sources roots chunks position node observation input,
  AnnotationAt context labels sources roots chunks position node observation input ->
  U.observation_child_count observation = length (P.machine_node_children node) /\
  U.observation_segments observation = snd (push_template input) ++ push_segments input /\
  U.observation_payload_bytes observation = U.raw_payload_bytes (snd (push_template input) ++ push_segments input).
Proof.
  intros Grammar Bindings context labels sources roots chunks position node observation input H.
  destruct (a_source_annotation_retains_its_exact_materialization _ _ _ _ _ _ _ _ _ _ _ H) as [tokens Hmaterial].
  apply U.a_materialized_node_uses_the_same_successful_push_observation in Hmaterial.
  rewrite Hmaterial. repeat split; reflexivity.
Qed.

Definition FixedCopiesReady (allocate : U.AllocationResults) start (fixed : list B.Bytes) :=
  forall offset bytes, nth_error fixed offset = Some bytes ->
    allocate (U.FixedSegmentBytes (start + offset)) (length bytes) = true.

Definition PushAllocationsReady (allocate : U.AllocationResults) input :=
  allocate U.PayloadSegmentSlots (length (snd (push_template input)) + length (push_segments input)) = true /\
  FixedCopiesReady allocate 0 (snd (push_template input)) /\
  allocate U.NodeSlot 1 = true /\ allocate U.LabelBytes (push_label_length input) = true.

Theorem successful_fixed_copy_readiness_advances_to_the_next_segment :
  forall allocate start segment later,
  FixedCopiesReady allocate start (segment :: later) ->
  allocate (U.FixedSegmentBytes start) (length segment) = true /\
  FixedCopiesReady allocate (S start) later.
Proof.
  intros allocate start segment later H. split.
  - specialize (H 0 segment eq_refl). now rewrite Nat.add_0_r in H.
  - intros offset bytes Hbytes. specialize (H (S offset) bytes Hbytes).
    replace (start + S offset) with (S start + offset) in H by lia. exact H.
Qed.

Theorem segment_charges_only_require_their_actual_fixed_copy_calls :
  forall segments dynamic limits allocate position used,
  (dynamic = false -> FixedCopiesReady allocate position segments) ->
  U.charge_segments dynamic limits allocate position used segments =
    U.charge_segments dynamic limits (fun _ _ => true) position used segments.
Proof.
  induction segments as [|segment later IH]; intros dynamic limits allocate position used Hready.
  - reflexivity.
  - destruct dynamic.
    + cbn [U.charge_segments].
      destruct (negb (Nat.leb (length segment) (U.segment_byte_limit limits))); [reflexivity|].
      destruct (U.charge_payload limits used (length segment)); [|reflexivity].
      cbn [orb]. apply IH. discriminate.
    + destruct (successful_fixed_copy_readiness_advances_to_the_next_segment
        _ _ _ _ (Hready eq_refl)) as [Hcopy Hlater].
      cbn [U.charge_segments].
      destruct (U.charge_payload limits used (length segment)); [|reflexivity].
      rewrite Hcopy. cbn [orb]. apply IH. intros _. exact Hlater.
Qed.

Theorem a_push_only_requires_its_actual_allocation_calls :
  forall limits allocate input children order before,
  PushAllocationsReady allocate input ->
  U.checked_push limits allocate (push_label_length input) (push_template input) (push_segments input)
    children order before =
  U.checked_push limits (fun _ _ => true) (push_label_length input) (push_template input) (push_segments input)
    children order before.
Proof.
  intros limits allocate input children order before (Hslots & Hfixed & Hnode & Hlabel).
  unfold U.checked_push.
  destruct (U.checked_add (U.word_ceiling limits) (length (U.emitted_nodes before)) 1); [|reflexivity].
  destruct (negb (Nat.leb n (U.projected_node_limit limits))); [reflexivity|].
  destruct (U.checked_add (U.word_ceiling limits) (U.used_children before) (length children)); [|reflexivity].
  destruct (negb (Nat.leb n0 (U.projected_child_limit limits))); [reflexivity|].
  destruct (U.checked_add (U.word_ceiling limits)
    (length (snd (push_template input))) (length (push_segments input))) eqn:Hsegments; [|reflexivity].
  apply U.a_successful_checked_sum_is_exact_and_representable in Hsegments.
  destruct Hsegments as [-> Hbound].
  rewrite Hslots.
  destruct (negb (Nat.leb (length (snd (push_template input)) + length (push_segments input))
    (U.segment_count_limit limits))); [reflexivity|].
  cbn [negb].
  rewrite (segment_charges_only_require_their_actual_fixed_copy_calls
    _ false limits allocate 0 (U.used_payload_bytes before)) by (intros _; exact Hfixed).
  destruct (U.charge_segments false limits (fun _ _ => true) 0 (U.used_payload_bytes before)
    (snd (push_template input))) as [fixed_total|error total]; [|reflexivity].
  rewrite (segment_charges_only_require_their_actual_fixed_copy_calls
    _ true limits allocate 0 fixed_total) by discriminate.
  rewrite Hnode, Hlabel. reflexivity.
Qed.

Theorem a_bounded_source_annotation_has_a_successful_push :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels sources roots chunks concrete position node observation input limits allocate before,
  AnnotationAt context labels sources roots chunks position node observation input ->
  nth_error concrete position = Some observation ->
  U.emitted_nodes before = firstn position concrete -> U.CountersExact before ->
  ArenaBounds limits concrete -> PushAllocationsReady allocate input ->
  exists after,
    U.checked_push limits allocate (push_label_length input) (push_template input) (push_segments input)
      (P.machine_node_children node) (P.machine_node_canonicalize node) before = U.NodePushed position after.
Proof.
  intros Grammar Bindings context labels sources roots chunks concrete position node observation input limits allocate before
    Hannotation Hlookup Hbefore [Husedchildren Husedpayload]
    [Hnodeword Hnodelimit Hchildword Hchildlimit Hpayloadword Hpayloadlimit Hobservations Hindices] Hallocate.
  assert (Hposition : position < length concrete) by (apply nth_error_Some; congruence).
  assert (Hlength : length (U.emitted_nodes before) = position).
  { rewrite Hbefore, length_firstn, Nat.min_l; lia. }
  rewrite Hbefore in Husedchildren, Husedpayload.
  destruct (a_source_annotation_retains_its_exact_resource_observations
    _ _ _ _ _ _ _ _ _ _ _ Hannotation) as [Hchildren [Hsegments Hpayload]].
  destruct (a_selected_next_observation_has_exact_cumulative_totals _ _ _ Hlookup) as [Hnextchildren Hnextpayload].
  destruct (every_initial_arena_slice_has_bounded_child_and_payload_totals (S position) concrete) as [Hprefixchildren Hprefixpayload].
  apply Forall_forall with (x := observation) in Hobservations; [|eapply nth_error_In; exact Hlookup].
  destruct Hobservations as [Hsegmentword [Hsegmentlimit Hsegmentbytes]].
  exists (U.builder_state
    (U.emitted_nodes before ++ [U.push_observation (push_template input) (push_segments input)
      (P.machine_node_children node) (P.machine_node_canonicalize node)])
    (U.used_children before + length (P.machine_node_children node))
    (U.used_payload_bytes before + U.raw_payload_bytes (snd (push_template input) ++ push_segments input))).
  rewrite (a_push_only_requires_its_actual_allocation_calls _ _ _ _ _ _ Hallocate).
  rewrite <- Hlength.
  apply U.checked_push_succeeds_when_its_actual_checks_and_allocations_succeed.
  - rewrite Hlength. lia.
  - rewrite Hlength. lia.
  - rewrite Husedchildren, <- Hchildren. lia.
  - rewrite Husedchildren, <- Hchildren. lia.
  - rewrite <- length_app, <- Hsegments. exact Hsegmentword.
  - rewrite <- length_app, <- Hsegments. exact Hsegmentlimit.
  - rewrite Husedpayload, <- Hpayload. lia.
  - rewrite Husedpayload, <- Hpayload. lia.
  - rewrite <- Hsegments. exact Hsegmentbytes.
  - rewrite Hlength. apply Hindices. exact Hposition.
  - reflexivity.
Qed.

Theorem finite_source_bounds_and_actual_allocations_construct_every_output_prefix :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels sources emitted roots chunks concrete limits allocations,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  SourceLabelsCover context labels -> ArenaBounds limits concrete ->
  (forall position node observation input,
    nth_error emitted position = Some node -> nth_error concrete position = Some observation ->
    AnnotationAt context labels sources roots chunks position node observation input ->
    PushAllocationsReady (allocations position) input) ->
  forall position, position <= length concrete -> exists state,
    SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position state.
Proof.
  intros Grammar Bindings context labels sources emitted roots chunks concrete limits allocations
    Harena Hlabels Hbounds Hallocations position.
  induction position as [|position IH]; intros Hposition.
  - exists U.empty_builder. constructor.
  - destruct (IH ltac:(lia)) as [before Hprefix].
    pose proof (A.the_concrete_arena_has_exactly_one_observation_per_emitted_node
      _ _ _ _ _ _ _ _ Harena) as Hcount.
    destruct (E.bounded_positions_select_existing_nodes _ emitted position ltac:(lia)) as [node Hnode].
    destruct (every_existing_arena_position_has_a_source_labelled_resource_annotation
      _ _ _ _ _ _ _ _ _ _ _ Harena Hlabels Hnode) as (observation & input & Hobservation & Hannotation).
    destruct (successful_resource_annotations_preserve_exact_prefixes_and_counters
      _ _ _ _ _ _ _ _ _ _ _ _ _ Hprefix) as [Hbefore [Hlength Hcounters]].
    destruct (a_bounded_source_annotation_has_a_successful_push
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hannotation Hobservation Hbefore Hcounters Hbounds
      (Hallocations _ _ _ _ Hnode Hobservation Hannotation)) as [after Hpush].
    exists after. econstructor; eauto.
Qed.

Theorem finite_source_bounds_and_actual_allocations_retain_the_whole_existing_output :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels sources emitted roots chunks concrete limits allocations,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  SourceLabelsCover context labels -> ArenaBounds limits concrete ->
  (forall position node observation input,
    nth_error emitted position = Some node -> nth_error concrete position = Some observation ->
    AnnotationAt context labels sources roots chunks position node observation input ->
    PushAllocationsReady (allocations position) input) ->
  exists state,
    SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (length concrete) state /\
    U.emitted_nodes state = concrete /\
    U.used_children state = U.arena_child_count concrete /\ U.used_payload_bytes state = U.arena_payload_bytes concrete.
Proof.
  intros Grammar Bindings context labels sources emitted roots chunks concrete limits allocations Harena Hlabels Hbounds Hallocations.
  destruct (finite_source_bounds_and_actual_allocations_construct_every_output_prefix
    _ _ _ _ _ _ _ _ _ _ _ Harena Hlabels Hbounds Hallocations (length concrete) ltac:(lia)) as [state Hprefix].
  exists state. split; [exact Hprefix|].
  eapply complete_resource_annotations_retain_the_same_whole_output; exact Hprefix.
Qed.

Theorem admitted_final_roots_have_an_existing_ordered_resolution :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    sources emitted roots chunks concrete requested,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  Forall (fun source => source < length sources) requested ->
  exists resolved, RewriteProjectionRoots.K.ChildrenRemapped (R.SourceRoots roots) requested resolved /\
    length requested = length resolved.
Proof.
  intros Grammar Bindings context sources emitted roots chunks concrete requested [Hprefix Hrest] Hrequested.
  pose proof (Q.selected_prefix_retains_one_root_per_actual_source_node _ _ _ _ _ _ Hprefix) as Hlength.
  assert (Havailable : R.ReferencesAvailable (R.SourceRoots roots) requested).
  { apply Forall_forall. intros source Hin. apply Forall_forall with (x := source) in Hrequested; [|exact Hin].
    unfold R.SourceRoots. destruct (nth_error roots source) eqn:Hlookup; [eauto|].
    apply nth_error_None in Hlookup. lia. }
  destruct (R.available_children_have_a_mapping _ _ Havailable) as [resolved Hresolved].
  exists resolved. split; [exact Hresolved|].
  exact (proj1 (R.root_resolution_preserves_requested_order_and_duplicates _ _ _ Hresolved)).
Qed.

Theorem missing_final_roots_cannot_have_a_successful_resolution : forall roots requested resolved missing,
  In missing requested -> R.SourceRoots roots missing = None ->
  ~ RewriteProjectionRoots.K.ChildrenRemapped (R.SourceRoots roots) requested resolved.
Proof.
  intros roots requested resolved missing Hin Hmissing Hresolved.
  apply R.remapped_children_have_available_references in Hresolved.
  apply Forall_forall with (x := missing) in Hresolved; [|exact Hin].
  destruct Hresolved as [target Htarget]. congruence.
Qed.

Example final_root_resolution_retains_duplicates_and_requested_order :
  RewriteProjectionRoots.K.ChildrenRemapped (R.SourceRoots [1;3]) [1;0;1] [3;1;3].
Proof. repeat constructor. Qed.

Definition FirstMissingRoot roots requested missing :=
  exists prefix mapped suffix,
    requested = prefix ++ missing :: suffix /\
    RewriteProjectionRoots.K.ChildrenRemapped (R.SourceRoots roots) prefix mapped /\
    R.SourceRoots roots missing = None.

Theorem ordered_root_resolution_is_complete_or_has_a_first_missing_reference : forall roots requested,
  (exists resolved, RewriteProjectionRoots.K.ChildrenRemapped (R.SourceRoots roots) requested resolved) \/
  (exists missing, FirstMissingRoot roots requested missing).
Proof.
  intros roots requested. induction requested as [|source later IH].
  - left. exists []. constructor.
  - destruct (R.SourceRoots roots source) as [target|] eqn:Hsource.
    + destruct IH as [[resolved Hresolved]|[missing [prefix [mapped [suffix [Hlater [Hmapped Hmissing]]]]]]].
      * left. exists (target :: resolved). constructor; assumption.
      * right. exists missing, (source :: prefix), (target :: mapped), suffix.
        split; [cbn; now rewrite Hlater|]. split; [constructor; assumption|exact Hmissing].
    + right. exists source, [], [], later. split; [reflexivity|]. split; [constructor|exact Hsource].
Qed.

Theorem a_first_missing_root_has_an_exact_position_and_available_prior_roots :
  forall roots requested missing,
  FirstMissingRoot roots requested missing -> exists position,
    nth_error requested position = Some missing /\ R.SourceRoots roots missing = None /\
    forall earlier source, earlier < position -> nth_error requested earlier = Some source ->
      exists target, R.SourceRoots roots source = Some target.
Proof.
  intros roots requested missing (prefix & mapped & suffix & Hrequested & Hmapped & Hmissing).
  exists (length prefix). split.
  - rewrite Hrequested, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
  - split; [exact Hmissing|]. intros earlier source Hearlier Hsource.
    rewrite Hrequested, nth_error_app1 in Hsource by exact Hearlier.
    destruct (proj2 (R.root_resolution_preserves_requested_order_and_duplicates _ _ _ Hmapped)
      _ _ Hsource) as (target & Htarget & Hlookup). eauto.
Qed.

Theorem the_first_missing_root_is_determined_by_the_existing_roster : forall roots requested left right,
  FirstMissingRoot roots requested left -> FirstMissingRoot roots requested right -> left = right.
Proof.
  intros roots requested left right Hleft Hright.
  destruct (a_first_missing_root_has_an_exact_position_and_available_prior_roots _ _ _ Hleft)
    as (left_position & Hleft_lookup & Hleft_missing & Hleft_prior).
  destruct (a_first_missing_root_has_an_exact_position_and_available_prior_roots _ _ _ Hright)
    as (right_position & Hright_lookup & Hright_missing & Hright_prior).
  destruct (Nat.lt_trichotomy left_position right_position) as [Hless|[Hequal|Hgreater]].
  - destruct (Hright_prior _ _ Hless Hleft_lookup) as [target Htarget]. congruence.
  - subst right_position. congruence.
  - destruct (Hleft_prior _ _ Hgreater Hright_lookup) as [target Htarget]. congruence.
Qed.

Theorem a_first_missing_root_excludes_complete_resolution : forall roots requested missing resolved,
  FirstMissingRoot roots requested missing ->
  ~ RewriteProjectionRoots.K.ChildrenRemapped (R.SourceRoots roots) requested resolved.
Proof.
  intros roots requested missing resolved (prefix & mapped & suffix & Hrequested & Hmapped & Hmissing).
  eapply missing_final_roots_cannot_have_a_successful_resolution; [|exact Hmissing].
  rewrite Hrequested. apply in_or_app. right. left. reflexivity.
Qed.

Inductive PublicationFailure :=
| ResourceTraversalFailure (error : U.ProjectionFailure)
| FinalRootAllocationFailure
| FinalRootReferenceFailure (missing : nat).

Inductive PublicationResult :=
| ForestPublished (nodes : list E.NodeObservation) (roots : list nat)
| ForestRefused (error : PublicationFailure) (private_state : U.BuilderState).

Definition published_forest result :=
  match result with
  | ForestPublished nodes roots => Some (nodes, roots)
  | ForestRefused _ _ => None
  end.

Inductive FinalizationObserved roots requested state (allocate : nat -> bool) : PublicationResult -> Prop :=
| final_root_allocation_refused :
    allocate (length requested) = false ->
    FinalizationObserved roots requested state allocate (ForestRefused FinalRootAllocationFailure state)
| final_root_reference_refused : forall missing,
    allocate (length requested) = true -> FirstMissingRoot roots requested missing ->
    FinalizationObserved roots requested state allocate (ForestRefused (FinalRootReferenceFailure missing) state)
| complete_forest_published : forall resolved,
    allocate (length requested) = true ->
    RewriteProjectionRoots.K.ChildrenRemapped (R.SourceRoots roots) requested resolved ->
    FinalizationObserved roots requested state allocate (ForestPublished (U.emitted_nodes state) resolved).

Theorem final_root_observation_has_a_total_outcome : forall roots requested state allocate,
  exists result, FinalizationObserved roots requested state allocate result.
Proof.
  intros roots requested state allocate. destruct (allocate (length requested)) eqn:Hallocate.
  - destruct (ordered_root_resolution_is_complete_or_has_a_first_missing_reference roots requested)
      as [[resolved Hresolved]|[missing Hmissing]].
    + eexists. apply complete_forest_published; eauto.
    + eexists. apply final_root_reference_refused; eauto.
  - eexists. apply final_root_allocation_refused; eauto.
Qed.

Theorem final_root_observation_has_one_determined_outcome : forall roots requested state allocate left right,
  FinalizationObserved roots requested state allocate left ->
  FinalizationObserved roots requested state allocate right -> left = right.
Proof.
  intros roots requested state allocate left right Hleft Hright.
  destruct Hleft; inversion Hright; subst; try congruence.
  - f_equal. f_equal. eapply the_first_missing_root_is_determined_by_the_existing_roster; eauto.
  - exfalso. eapply a_first_missing_root_excludes_complete_resolution; eauto.
  - exfalso. eapply a_first_missing_root_excludes_complete_resolution; eauto.
  - f_equal. eapply R.remapped_children_are_determined; eauto.
Qed.

Theorem failed_final_allocation_precedes_all_root_lookups : forall roots requested state allocate result,
  allocate (length requested) = false -> FinalizationObserved roots requested state allocate result ->
  result = ForestRefused FinalRootAllocationFailure state.
Proof. intros roots requested state allocate result Hallocate H. inversion H; subst; congruence. Qed.

Theorem a_missing_final_root_publishes_no_partial_forest : forall roots requested state allocate missing result,
  allocate (length requested) = true -> FirstMissingRoot roots requested missing ->
  FinalizationObserved roots requested state allocate result ->
  result = ForestRefused (FinalRootReferenceFailure missing) state /\ published_forest result = None.
Proof.
  intros roots requested state allocate missing result Hallocate Hmissing H.
  assert (Hresult : result = ForestRefused (FinalRootReferenceFailure missing) state).
  { eapply final_root_observation_has_one_determined_outcome; [exact H|].
    apply final_root_reference_refused; assumption. }
  rewrite Hresult. split; reflexivity.
Qed.

Theorem successful_finalization_preserves_the_whole_arena_and_each_requested_root :
  forall roots requested state allocate nodes resolved,
  FinalizationObserved roots requested state allocate (ForestPublished nodes resolved) ->
  nodes = U.emitted_nodes state /\ length requested = length resolved /\
  forall position source, nth_error requested position = Some source ->
    exists target, nth_error resolved position = Some target /\ R.SourceRoots roots source = Some target.
Proof.
  intros roots requested state allocate nodes resolved H. inversion H; subst.
  split; [reflexivity|]. eapply R.root_resolution_preserves_requested_order_and_duplicates; eauto.
Qed.

Inductive ResourceTraversalResult :=
| ResourceTraversalComplete (state : U.BuilderState)
| ResourceTraversalRefused (error : U.ProjectionFailure) (state : U.BuilderState).

Inductive PublicationObserved roots requested allocate : ResourceTraversalResult -> PublicationResult -> Prop :=
| stopped_traversal_publishes_no_forest : forall error state,
    PublicationObserved roots requested allocate (ResourceTraversalRefused error state)
      (ForestRefused (ResourceTraversalFailure error) state)
| completed_traversal_uses_finalization : forall state result,
    FinalizationObserved roots requested state allocate result ->
    PublicationObserved roots requested allocate (ResourceTraversalComplete state) result.

Theorem stopped_resource_traversal_retains_its_failure_without_finalization :
  forall roots requested allocate error state result,
  PublicationObserved roots requested allocate (ResourceTraversalRefused error state) result ->
  result = ForestRefused (ResourceTraversalFailure error) state /\ published_forest result = None.
Proof. intros. inversion H; subst. split; reflexivity. Qed.

Theorem a_refused_push_does_not_append_or_publish_its_pending_node :
  forall limits allocate label_length template dynamic children order before error after roots requested final_allocate result,
  U.checked_push limits allocate label_length template dynamic children order before = U.PushRefused error after ->
  PublicationObserved roots requested final_allocate (ResourceTraversalRefused error after) result ->
  U.emitted_nodes after = U.emitted_nodes before /\ published_forest result = None.
Proof.
  intros limits allocate label_length template dynamic children order before error after roots requested final_allocate result Hpush Hpublication.
  split; [eapply U.a_refused_push_does_not_append_its_pending_node; eauto|].
  exact (proj2 (stopped_resource_traversal_retains_its_failure_without_finalization _ _ _ _ _ _ Hpublication)).
Qed.

Theorem admitted_roots_and_successful_final_allocation_publish_a_complete_resource_traversal :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels sources emitted roots chunks concrete limits allocations state requested final_allocate,
  A.ArenaMaterialization context sources emitted roots chunks concrete ->
  SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations (length concrete) state ->
  Forall (fun source => source < length sources) requested -> final_allocate (length requested) = true ->
  exists resolved,
    PublicationObserved roots requested final_allocate (ResourceTraversalComplete state) (ForestPublished concrete resolved) /\
    RewriteProjectionRoots.K.ChildrenRemapped (R.SourceRoots roots) requested resolved /\
    U.used_children state = U.arena_child_count concrete /\ U.used_payload_bytes state = U.arena_payload_bytes concrete.
Proof.
  intros Grammar Bindings context labels sources emitted roots chunks concrete limits allocations state requested final_allocate
    Harena Hprefix Hrequested Hallocate.
  destruct (complete_resource_annotations_retain_the_same_whole_output _ _ _ _ _ _ _ _ _ _ _ _ Hprefix)
    as [Hnodes [Hchildren Hpayload]].
  destruct (admitted_final_roots_have_an_existing_ordered_resolution _ _ _ _ _ _ _ _ _ Harena Hrequested)
    as [resolved [Hresolved Hlength]].
  exists resolved. split.
  - rewrite <- Hnodes. apply completed_traversal_uses_finalization. apply complete_forest_published; assumption.
  - auto.
Qed.

Example final_allocation_failure_wins_even_when_a_root_is_missing :
  FinalizationObserved [] [0] U.empty_builder (fun _ => false)
    (ForestRefused FinalRootAllocationFailure U.empty_builder).
Proof. constructor. reflexivity. Qed.

Example a_missing_root_after_an_ordered_duplicate_prefix_publishes_nothing :
  FinalizationObserved [1;3] [1;1;2;0] U.empty_builder (fun _ => true)
    (ForestRefused (FinalRootReferenceFailure 2) U.empty_builder).
Proof.
  apply final_root_reference_refused; [reflexivity|].
  exists [1;1], [3;3], [0]. split; [reflexivity|]. split; [repeat constructor|reflexivity].
Qed.

Example empty_requested_roots_still_observe_the_zero_length_allocation_call :
  FinalizationObserved [1;3] [] U.empty_builder (fun _ => false)
    (ForestRefused FinalRootAllocationFailure U.empty_builder).
Proof. constructor. reflexivity. Qed.

Theorem one_checked_field_retains_its_explicit_materialization_block :
  forall base schema observation field compiled concrete,
  Q.FieldsCompatible 0 1 [schema] [observation] -> E.FieldPayloadFits schema field ->
  P.compile_field base (Q.observed_projection observation) field = Some compiled ->
  E.FieldMaterialization schema observation field compiled concrete ->
  M.FieldsMaterialization 0 1 base [schema] [observation] [field]
    (P.compiled_field_nodes compiled) (P.compiled_parent_children compiled) [(compiled, concrete)].
Proof.
  intros base schema observation field compiled concrete Hchecked Hfits Hcompile Hmaterial.
  unfold M.FieldsMaterialization. split; [exact Hchecked|].
  split; [constructor; [exact Hfits|constructor]|]. split.
  - cbn [map P.compile_fields]. rewrite Hcompile. cbn [P.compile_fields].
    repeat rewrite app_nil_r. reflexivity.
  - split; [reflexivity|]. split.
    + unfold M.block_nodes. cbn. now rewrite app_nil_r.
    + split.
      * unfold M.block_children. cbn. now rewrite app_nil_r.
      * intros [|index] block Hblock; [|destruct index; discriminate].
        cbn in Hblock. injection Hblock as <-. exists schema, observation, field.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [cbn; now rewrite Nat.add_0_r|exact Hmaterial].
Qed.

Definition variable_observations :=
  [U.push_observation Q.example_variable_template [B.variable_bytes (C.BoundVariable 0 1)] [] false;
   U.push_observation (Q.machine_main Q.example_variable_projection) [] [0] false].
Definition scope_observations :=
  [U.push_observation Q.example_scope_template [B.scope_bytes 2] [] false;
   U.push_observation (Q.machine_main Q.example_scope_projection) [] [2;1] false].
Definition variable_scope_observations := variable_observations ++ scope_observations.
Definition variable_scope_chunks : list A.SourceChunk :=
  [(M.selected_variable_machine, variable_observations); (M.selected_scope_machine, scope_observations)].
Definition variable_scope_labels :=
  [borrowed_row_labels (Q.machine_main Q.example_variable_projection, Q.machine_label Q.example_variable_projection)
     [[(Q.example_variable_template, [ascii_of_nat 118])]];
   borrowed_row_labels (Q.machine_main Q.example_scope_projection, Q.machine_label Q.example_scope_projection)
     [[(Q.example_scope_template, [ascii_of_nat 115])]]].
Definition variable_scope_limits := U.projection_limits 255 3 4 3 2 9 14.

Example the_existing_variable_source_has_the_explicit_observation_roster :
  M.SelectedNodeMaterialization Q.example_context (0, R.example_variable_source) [] 0
    M.selected_variable_machine 1 variable_observations.
Proof.
  pose proof (proj1 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection)) as Hrow.
  pose proof Hrow as (_ & _ & _ & _ & _ & _ & _ & _ & Hchecked).
  set (auxiliary := P.leaf (P.instantiate (Q.abstract_template Q.example_variable_template)
    (P.encode_variable (C.BoundVariable 0 1)))).
  set (observed := U.push_observation Q.example_variable_template [B.variable_bytes (C.BoundVariable 0 1)] [] false).
  assert (Hfits : E.FieldPayloadFits (Q.SchemaVariable 0) (C.VariableField (C.BoundVariable 0 1))).
  { unfold E.FieldPayloadFits, B.VariableFits, B.U32Fits, B.WordFits. split; vm_compute; reflexivity. }
  eapply M.selected_node_materialization with
    (declaration := Q.example_variable_declaration) (projection := Q.example_variable_projection)
    (mapped_fields := [C.VariableField (C.BoundVariable 0 1)])
    (auxiliaries := [auxiliary]) (children := [0])
    (blocks := [(P.compiled_field [auxiliary] [0], [observed])]) (tokens := []) (segments := [])
    (main := P.machine_node (Q.abstract_template (Q.machine_main Q.example_variable_projection)) [0] false)
    (observation := U.push_observation (Q.machine_main Q.example_variable_projection) [] [0] false).
  - exact Hrow.
  - repeat split; reflexivity.
  - constructor; constructor.
  - apply one_checked_field_retains_its_explicit_materialization_block with
      (compiled := P.compiled_field [auxiliary] [0]); try exact Hchecked; try exact Hfits; try reflexivity.
    constructor; [|constructor]. exists Q.example_variable_template,
      (P.encode_variable (C.BoundVariable 0 1)), [B.variable_bytes (C.BoundVariable 0 1)].
    split.
    + split; [exact Hfits|]. exists 0. split; [constructor|reflexivity].
    + split; reflexivity.
  - constructor.
  - reflexivity.
  - split; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Example the_existing_scope_source_has_the_explicit_observation_roster :
  M.SelectedNodeMaterialization Q.example_context (1, R.example_scope_source) [1] 2
    M.selected_scope_machine 3 scope_observations.
Proof.
  pose proof (proj2 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection)) as Hrow.
  pose proof Hrow as (_ & _ & _ & _ & _ & _ & _ & _ & Hchecked).
  set (auxiliary := P.leaf (P.instantiate (Q.abstract_template Q.example_scope_template) [2])).
  set (observed := U.push_observation Q.example_scope_template [B.scope_bytes 2] [] false).
  assert (Hfits : E.FieldPayloadFits (Q.SchemaScope (RewriteProjectionRows.O.scope_schema 0 0 0 None)) (C.ScopeRef 0 2 1)).
  { unfold E.FieldPayloadFits, B.U32Fits, B.WordFits. vm_compute. reflexivity. }
  eapply M.selected_node_materialization with
    (declaration := Q.example_scope_declaration) (projection := Q.example_scope_projection)
    (mapped_fields := [C.ScopeRef 0 2 1])
    (auxiliaries := [auxiliary]) (children := [2;1])
    (blocks := [(P.compiled_field [auxiliary] [2;1], [observed])]) (tokens := []) (segments := [])
    (main := P.machine_node (Q.abstract_template (Q.machine_main Q.example_scope_projection)) [2;1] false)
    (observation := U.push_observation (Q.machine_main Q.example_scope_projection) [] [2;1] false).
  - exact Hrow.
  - repeat split; reflexivity.
  - constructor; [constructor; reflexivity|constructor].
  - apply one_checked_field_retains_its_explicit_materialization_block with
      (compiled := P.compiled_field [auxiliary] [2;1]); try exact Hchecked; try exact Hfits; try reflexivity.
    constructor; [|constructor]. exists Q.example_scope_template, [2], [B.scope_bytes 2].
    split.
    + split; [exact Hfits|]. exists 0. split; [constructor|reflexivity].
    + split; reflexivity.
  - constructor.
  - reflexivity.
  - split; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Example the_existing_variable_and_scope_arena_has_the_explicit_concrete_roster :
  A.ArenaMaterialization Q.example_context
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3]
    variable_scope_chunks variable_scope_observations.
Proof.
  unfold A.ArenaMaterialization. split.
  - exact M.the_same_selected_variable_and_scope_rows_compose_with_nonidentity_roots.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    intros [|[|index]] chunk Hchunk; try (destruct index; discriminate).
    + cbn in Hchunk. injection Hchunk as <-. exists (0, R.example_variable_source), 1.
      split; [reflexivity|]. split; [reflexivity|].
      exact the_existing_variable_source_has_the_explicit_observation_roster.
    + cbn in Hchunk. injection Hchunk as <-. exists (1, R.example_scope_source), 3.
      split; [reflexivity|]. split; [reflexivity|].
      exact the_existing_scope_source_has_the_explicit_observation_roster.
Qed.

Example the_example_labels_retain_both_main_and_auxiliary_templates :
  SourceLabelsCover Q.example_context variable_scope_labels.
Proof. repeat constructor; vm_compute; lia. Qed.

Example the_combined_variable_and_scope_output_fits_its_exact_resource_limits :
  ArenaBounds variable_scope_limits variable_scope_observations.
Proof.
  constructor; try (vm_compute; lia).
  - repeat constructor; vm_compute; lia.
Qed.

Example the_combined_output_has_four_nodes_three_child_occurrences_and_fourteen_raw_bytes :
  length variable_scope_observations = 4 /\ U.arena_child_count variable_scope_observations = 3 /\
  U.arena_payload_bytes variable_scope_observations = 14 /\
  map (fun observation => length (U.observation_segments observation)) variable_scope_observations = [2;0;2;1].
Proof. repeat split; reflexivity. Qed.

Theorem an_existing_resource_prefix_ignores_later_allocation_outcomes :
  forall Grammar Bindings (context : Q.ProjectionContext Grammar Bindings)
    labels sources emitted roots chunks concrete limits allocations position state,
  SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits allocations position state ->
  forall other_allocations,
  (forall earlier, earlier < position -> allocations earlier = other_allocations earlier) ->
  SuccessfulPushPrefix context labels sources emitted roots chunks concrete limits other_allocations position state.
Proof.
  intros Grammar Bindings context labels sources emitted roots chunks concrete limits allocations position state H.
  induction H as [|position before node observation input index after Hprefix IH Hnode Hobservation Hannotation Hpush];
    intros other Hagree.
  - constructor.
  - econstructor.
    + apply IH. intros earlier Hearlier. apply Hagree. lia.
    + exact Hnode.
    + exact Hobservation.
    + exact Hannotation.
    + rewrite <- Hagree by lia. exact Hpush.
Qed.

Definition successful_push_allocations (_ : nat) : U.AllocationResults := fun _ _ => true.
Definition variable_scope_prefix_state position := U.builder_state (firstn position variable_scope_observations)
  (U.arena_child_count (firstn position variable_scope_observations))
  (U.arena_payload_bytes (firstn position variable_scope_observations)).

Example every_prefix_of_the_existing_example_has_its_exact_resource_state : forall position,
  position <= 4 ->
  SuccessfulPushPrefix Q.example_context variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] variable_scope_chunks
    variable_scope_observations variable_scope_limits successful_push_allocations position
    (variable_scope_prefix_state position).
Proof.
  intros position Hposition.
  destruct (finite_source_bounds_and_actual_allocations_construct_every_output_prefix
    unit unit Q.example_context variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] variable_scope_chunks
    variable_scope_observations variable_scope_limits successful_push_allocations
    the_existing_variable_and_scope_arena_has_the_explicit_concrete_roster
    the_example_labels_retain_both_main_and_auxiliary_templates
    the_combined_variable_and_scope_output_fits_its_exact_resource_limits
    ltac:(intros; repeat split; reflexivity) position Hposition)
    as [state Hprefix].
  pose proof (successful_resource_annotations_preserve_exact_prefixes_and_counters
    _ _ _ _ _ _ _ _ _ _ _ _ _ Hprefix) as [Hnodes [_ [Hchildren Hpayload]]].
  rewrite Hnodes in Hchildren, Hpayload. destruct state as [nodes children payload].
  cbn [U.emitted_nodes U.used_children U.used_payload_bytes] in Hnodes, Hchildren, Hpayload.
  subst nodes children payload. exact Hprefix.
Qed.

Example the_complete_example_publishes_its_exact_arena_and_duplicate_roots :
  SuccessfulPushPrefix Q.example_context variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] variable_scope_chunks
    variable_scope_observations variable_scope_limits successful_push_allocations 4
    (variable_scope_prefix_state 4) /\
  PublicationObserved [1;3] [1;1] (fun _ => true) (ResourceTraversalComplete (variable_scope_prefix_state 4))
    (ForestPublished variable_scope_observations [3;3]).
Proof.
  split.
  - apply every_prefix_of_the_existing_example_has_its_exact_resource_state. lia.
  - apply completed_traversal_uses_finalization.
    change (FinalizationObserved [1;3] [1;1] (variable_scope_prefix_state 4) (fun _ => true)
      (ForestPublished (U.emitted_nodes (variable_scope_prefix_state 4)) [3;3])).
    apply complete_forest_published; [reflexivity|repeat constructor].
Qed.

Definition fail_last_label position : U.AllocationResults :=
  fun site _ => if Nat.eqb position 3 then match site with U.LabelBytes => false | _ => true end else true.
Definition last_label_failure_state := U.builder_state (firstn 3 variable_scope_observations) 3 14.

Example the_late_label_failure_keeps_the_first_three_existing_nodes :
  SuccessfulPushPrefix Q.example_context variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] variable_scope_chunks
    variable_scope_observations variable_scope_limits fail_last_label 3 (variable_scope_prefix_state 3) /\
  U.checked_push variable_scope_limits (fail_last_label 3) 1
    (Q.machine_main Q.example_scope_projection) [] [2;1] false (variable_scope_prefix_state 3) =
    U.PushRefused (U.AllocationFailure U.LabelBytes) last_label_failure_state /\
  PublicationObserved [1;3] [1;1] (fun _ => true)
    (ResourceTraversalRefused (U.AllocationFailure U.LabelBytes) last_label_failure_state)
    (ForestRefused (ResourceTraversalFailure (U.AllocationFailure U.LabelBytes)) last_label_failure_state).
Proof.
  split.
  - eapply an_existing_resource_prefix_ignores_later_allocation_outcomes
      with (allocations := successful_push_allocations).
    + apply every_prefix_of_the_existing_example_has_its_exact_resource_state. lia.
    + intros earlier Hearlier. unfold fail_last_label, successful_push_allocations.
      assert (Nat.eqb earlier 3 = false) as Hneq by (apply Nat.eqb_neq; lia). now rewrite Hneq.
  - split; [reflexivity|constructor].
Qed.

Example final_root_allocation_failure_retains_the_complete_private_arena :
  SuccessfulPushPrefix Q.example_context variable_scope_labels
    [(0, R.example_variable_source); (1, R.example_scope_source)]
    (M.selected_variable_machine ++ M.selected_scope_machine) [1;3] variable_scope_chunks
    variable_scope_observations variable_scope_limits successful_push_allocations 4
    (variable_scope_prefix_state 4) /\
  PublicationObserved [1;3] [1;1] (fun _ => false) (ResourceTraversalComplete (variable_scope_prefix_state 4))
    (ForestRefused FinalRootAllocationFailure (variable_scope_prefix_state 4)).
Proof.
  split; [apply every_prefix_of_the_existing_example_has_its_exact_resource_state; lia|].
  apply completed_traversal_uses_finalization. apply final_root_allocation_refused. reflexivity.
Qed.

End RewriteProjectionPublication.
