From Stdlib Require Import List PeanoNat Lia.
From IntegratedRewrite Require Import RewriteBinderFieldBridge RewriteProjectionAdmission.
Import ListNotations.
Module B := RewriteBinderFieldBridge.RewriteBinderFieldBridge.
Module Q := RewriteBinderFieldBridge.Q.
Module O := RewriteBinderFieldBridge.O.
Module G := RewriteBinderFieldBridge.G.
Module C := RewriteBinderFieldBridge.C.
Module F := RewriteBinderFieldBridge.F.
Module A := RewriteProjectionAdmission.RewriteProjectionAdmission.
Module D := RewriteObjectScopeView.D.
Module Readback := RewriteCanonicalFieldReadback.RewriteCanonicalFieldReadback.
Module Checks := RewriteCanonicalFieldReadback.V.
Module Roots := RewriteCanonicalFieldReadback.R.
Module Payload := RewriteProjectionAdmission.E.
Module Bytes := RewriteProjectionAdmission.B.
Module P := RewriteBinderFieldBridge.P.
Module T := RewriteObjectScopeView.T.

Module RewriteFieldOccurrences.

Definition NonScope field := forall domain arity body, field <> C.ScopeRef domain arity body.

Inductive FieldFrames category_sorts sorts arena limits frames ambient roster :
    Q.SchemaView -> C.Field -> list O.Frame -> Prop :=
| ordinary_field_frames : forall schema field,
    NonScope field ->
    FieldFrames category_sorts sorts arena limits frames ambient roster schema field frames
| scoped_field_frames : forall schema domain arity body extended,
    O.ScopeView category_sorts sorts arena schema limits frames ambient roster
      (C.ScopeRef domain arity body) body extended ->
    FieldFrames category_sorts sorts arena limits frames ambient roster
      (Q.SchemaScope schema) (C.ScopeRef domain arity body) extended.

Theorem ordinary_fields_keep_the_incoming_lexical_frames : forall category_sorts sorts arena limits frames ambient roster schema field extended,
  NonScope field -> FieldFrames category_sorts sorts arena limits frames ambient roster schema field extended -> extended = frames.
Proof.
  intros category_sorts sorts arena limits frames ambient roster schema field extended Hordinary Hframes.
  inversion Hframes; subst; [reflexivity|]. exfalso. eapply Hordinary. reflexivity.
Qed.

Theorem scope_fields_use_exactly_the_fixed_binder_roster : forall category_sorts sorts arena limits frames ambient roster schema domain arity body extended,
  FieldFrames category_sorts sorts arena limits frames ambient roster schema (C.ScopeRef domain arity body) extended ->
  extended = O.frame domain roster :: frames /\ arity = List.length roster.
Proof.
  intros category_sorts sorts arena limits frames ambient roster schema domain arity body extended Hframes.
  inversion Hframes; subst.
  - exfalso. match goal with H : NonScope _ |- _ => eapply H; reflexivity end.
  - match goal with H : O.ScopeView _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof (O.a_scope_view_preserves_its_exact_body_and_single_frame _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [_ Hresult]; exact Hresult end.
Qed.

Theorem fixed_source_fields_and_binder_rosters_determine_the_child_frames :
  forall category_sorts sorts arena limits frames ambient roster schema field left right,
  FieldFrames category_sorts sorts arena limits frames ambient roster schema field left ->
  FieldFrames category_sorts sorts arena limits frames ambient roster schema field right -> left = right.
Proof.
  intros category_sorts sorts arena limits frames ambient roster schema field left right Hleft Hright.
  destruct Hleft as [schema field Hordinary|schema domain arity body left Hview].
  - symmetry. eapply ordinary_fields_keep_the_incoming_lexical_frames; eauto.
  - assert (Hleft : left = O.frame domain roster :: frames).
    { exact (proj1 (proj2 (O.a_scope_view_preserves_its_exact_body_and_single_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Hview))). }
    pose proof (scope_fields_use_exactly_the_fixed_binder_roster _ _ _ _ _ _ _ _ _ _ _ _ Hright) as [Hright_frames _].
    congruence.
Qed.

Section SelectedFields.
Context {Grammar Bindings : Type}.
Variable context : Q.ProjectionContext Grammar Bindings.
Variable sources : list Q.SourceNode.
Variable codecs : G.CodecEnvironment.

Record SelectedField parent position source row_index row projection schema field typed : Prop := {
  selected_source : nth_error sources parent = Some source;
  selected_source_row : fst source = row_index;
  selected_projection_row : Q.SelectedProjectionRow context row_index row projection;
  selected_header : Q.HeaderMatches row (C.node_op (snd source));
  selected_original_field : nth_error (C.node_fields (snd source)) position = Some field;
  selected_schema : nth_error (Q.signature_fields row) position = Some schema;
  selected_admission : A.FieldAdmission context sources parent schema field;
  selected_typed_decode : G.decode_typed_field codecs (Q.erase_schema schema) field = Some typed
}.

Theorem a_selected_typed_field_recovers_the_complete_original_field :
  forall parent position source row_index row projection schema field typed,
  SelectedField parent position source row_index row projection schema field typed ->
  G.encode_typed_field codecs (Q.erase_schema schema) typed = Some field.
Proof. intros. destruct H. now apply G.encode_decode_typed_field. Qed.

Theorem complete_field_decode_does_not_identify_distinct_carriers :
  forall parent position source row_index row projection schema left right typed,
  SelectedField parent position source row_index row projection schema left typed ->
  G.decode_typed_field codecs (Q.erase_schema schema) right = Some typed -> left = right.
Proof.
  intros parent position source row_index row projection schema left right typed Hselected Hright.
  pose proof (a_selected_typed_field_recovers_the_complete_original_field _ _ _ _ _ _ _ _ _ Hselected).
  apply G.encode_decode_typed_field in Hright. congruence.
Qed.

Theorem selected_field_categories_cover_every_reference_occurrence :
  forall parent position source row_index row projection schema field typed,
  SelectedField parent position source row_index row projection schema field typed ->
  List.length (A.reference_categories schema field) = List.length (C.field_refs field).
Proof. intros. destruct H as [_ _ _ _ _ _ [_ Hrefs]]. now apply Forall2_length in Hrefs. Qed.

Theorem fixed_parent_and_field_positions_select_one_complete_typed_field :
  forall parent position source index row projection schema field typed source' index' row' projection' schema' field' typed',
  SelectedField parent position source index row projection schema field typed ->
  SelectedField parent position source' index' row' projection' schema' field' typed' ->
  source = source' /\ index = index' /\ row = row' /\ projection = projection' /\
  schema = schema' /\ field = field' /\ typed = typed'.
Proof.
  intros parent position source index row projection schema field typed source' index' row' projection' schema' field' typed'
    [Hsource Hindex Hrow Hheader Hfield Hschema Hadmission Hdecode]
    [Hsource' Hindex' Hrow' Hheader' Hfield' Hschema' Hadmission' Hdecode'].
  assert (source = source') by congruence. subst source'.
  subst index index'.
  destruct (Q.selected_rows_are_determined_by_their_context_and_index _ _ _ _ _ _ _ _ Hrow Hrow') as [Hroweq Hprojection].
  subst row' projection'. assert (field = field') by congruence. subst field'.
  assert (schema = schema') by congruence. subst schema'.
  repeat split; try reflexivity; congruence.
Qed.

Lemma every_right_occurrence_has_its_exact_left_observation : forall X Y (relation : X -> Y -> Prop) left right,
  Forall2 relation left right -> forall index reference,
  nth_error right index = Some reference ->
  exists category, nth_error left index = Some category /\ relation category reference.
Proof.
  intros X Y relation left right H. induction H as [|category reference categories references Hhead Htail IH];
    intros [|index] selected Hnth; try discriminate.
  - cbn in Hnth. injection Hnth as <-. exists category. split; [reflexivity|exact Hhead].
  - cbn in Hnth. destruct (IH index selected Hnth) as [found [Hfound Hrelation]].
    exists found. split; assumption.
Qed.

Record FieldCarrierAt category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed extended : Prop := {
  carrier_selected_field : SelectedField parent position source row_index row projection schema field typed;
  carrier_arena : C.well_formed_arena (map snd sources);
  carrier_unique_operators : Q.UniqueOperatorPairs (Q.context_signature context);
  carrier_child_frames : FieldFrames category_sorts sorts (map snd sources) limits frames ambient roster schema field extended
}.

Definition FieldOccurrenceAt category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed
    occurrence reference category extended :=
  FieldCarrierAt category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed extended /\
  nth_error (C.field_refs field) occurrence = Some reference /\
  nth_error (A.reference_categories schema field) occurrence = Some category.

Theorem every_original_reference_has_its_exact_category_and_frame_transition :
  forall category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed extended occurrence reference,
  FieldCarrierAt category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed extended ->
  nth_error (C.field_refs field) occurrence = Some reference ->
  exists category,
    FieldOccurrenceAt category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed
      occurrence reference category extended /\ A.TypedReference context sources parent category reference.
Proof.
  intros category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed extended occurrence reference
    Hcarrier Hreference.
  pose proof Hcarrier as [Hselected]. destruct Hselected as [_ _ _ _ _ _ [_ Hrefs]].
  destruct (every_right_occurrence_has_its_exact_left_observation _ _ _ _ _ Hrefs occurrence reference Hreference)
    as [category [Hcategory Htyped]].
  exists category. split; [unfold FieldOccurrenceAt; auto|exact Htyped].
Qed.

Theorem each_field_occurrence_retains_its_actual_backward_source_target :
  forall category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed occurrence reference category extended,
  FieldOccurrenceAt category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed
    occurrence reference category extended ->
  exists target declaration,
    reference < parent /\ nth_error sources reference = Some target /\
    nth_error (Q.context_signature context) (fst target) = Some declaration /\
    Q.signature_operator_id declaration = fst target /\ Q.HeaderMatches declaration (C.node_op (snd target)) /\
    C.core_category (C.node_op (snd target)) = category.
Proof.
  intros category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed occurrence reference category extended
    [Hcarrier [Hreference Hcategory]].
  destruct (every_original_reference_has_its_exact_category_and_frame_transition _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcarrier Hreference)
    as [actual [[_ [_ Hactual]] Htyped]].
  assert (actual = category) by congruence. subst actual.
  eapply A.typed_reference_uses_its_actual_target_and_declared_category; exact Htyped.
Qed.

Theorem fixed_field_occurrences_cannot_change_their_reference_category_or_frames :
  forall category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed occurrence
    left_ref left_cat left_frames right_ref right_cat right_frames,
  FieldOccurrenceAt category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed
    occurrence left_ref left_cat left_frames ->
  FieldOccurrenceAt category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed
    occurrence right_ref right_cat right_frames ->
  left_ref = right_ref /\ left_cat = right_cat /\ left_frames = right_frames.
Proof.
  intros category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed occurrence
    left_ref left_cat left_frames right_ref right_cat right_frames [Hleft [Hlref Hlcat]] [Hright [Hrref Hrcat]].
  split; [congruence|]. split; [congruence|].
  destruct Hleft as [_ _ _ Hlframes]. destruct Hright as [_ _ _ Hrframes].
  eapply fixed_source_fields_and_binder_rosters_determine_the_child_frames; eauto.
Qed.

Theorem selected_scope_occurrences_reuse_the_original_scope_at_relation :
  forall category_sorts sorts limits frames ambient roster parent position source row_index row projection scope domain arity body typed extended,
  FieldCarrierAt category_sorts sorts limits frames ambient roster parent position source row_index row projection
    (Q.SchemaScope scope) (C.ScopeRef domain arity body) typed extended ->
  O.ScopeAt category_sorts sorts (map snd sources) (Q.scope_schema_lookup (Q.context_signature context))
    limits frames ambient roster parent position body extended.
Proof.
  intros category_sorts sorts limits frames ambient roster parent position source row_index row projection scope domain arity body typed extended
    [Hselected Harena Hunique Hframes].
  destruct Hselected as [Hsource Hindex Hrow Hheader Hfield Hschema Hadmitted Hdecode].
  assert (Hnode : nth_error (map snd sources) parent = Some (snd source)).
  { rewrite List.nth_error_map. exact (f_equal (option_map (@snd nat (C.Node C.CoreOp))) Hsource). }
  inversion Hframes; subst.
  - exfalso. match goal with H : NonScope _ |- _ => eapply H; reflexivity end.
  - eapply Q.selected_scope_schema_supplies_the_existing_scope_relation; eauto.
Qed.

Theorem a_scope_has_one_body_occurrence_in_its_declared_body_category :
  forall category_sorts sorts limits frames ambient roster parent position source row_index row projection scope domain arity body typed
    occurrence reference category extended,
  FieldOccurrenceAt category_sorts sorts limits frames ambient roster parent position source row_index row projection
    (Q.SchemaScope scope) (C.ScopeRef domain arity body) typed occurrence reference category extended ->
  occurrence = 0 /\ reference = body /\ category = O.scope_body_category scope /\
  extended = O.frame domain roster :: frames /\ arity = List.length roster.
Proof.
  intros category_sorts sorts limits frames ambient roster parent position source row_index row projection scope domain arity body typed
    occurrence reference category extended [[Hselected Harena Hunique Hframes] [Hreference Hcategory]].
  destruct occurrence as [|[|occurrence]]; cbn in Hreference; try discriminate.
  injection Hreference as <-. cbn in Hcategory. injection Hcategory as <-.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  eapply scope_fields_use_exactly_the_fixed_binder_roster; exact Hframes.
Qed.

Theorem a_field_without_arena_references_has_no_child_occurrence :
  forall category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed
    occurrence reference category extended,
  C.field_refs field = [] ->
  ~ FieldOccurrenceAt category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed
    occurrence reference category extended.
Proof.
  intros category_sorts sorts limits frames ambient roster parent position source row_index row projection schema field typed
    occurrence reference category extended Hempty [_ [Hreference _]].
  rewrite Hempty in Hreference. destruct occurrence; discriminate Hreference.
Qed.

End SelectedFields.

Example duplicate_sequence_references_keep_distinct_occurrence_positions : forall reference,
  nth_error (C.field_refs (C.SequenceRefs [reference; reference])) 0 = Some reference /\
  nth_error (C.field_refs (C.SequenceRefs [reference; reference])) 1 = Some reference /\
  0 <> 1.
Proof. intros. split; [reflexivity|]. split; [reflexivity|discriminate]. Qed.

Example pair_fields_retain_key_then_value_categories_and_references : forall kind key_category value_category key value,
  A.reference_categories (Q.SchemaCollection kind (Some key_category) value_category)
    (C.CollectionRefs (Q.collection_code kind) [C.CollectionKeyValue key value]) = [key_category; value_category] /\
  C.field_refs (C.CollectionRefs (Q.collection_code kind) [C.CollectionKeyValue key value]) = [key; value].
Proof. intros. split; reflexivity. Qed.

Example absent_and_present_empty_sequences_share_no_occurrences_but_remain_distinct :
  C.field_refs (C.OptionalSequenceRefs None) = [] /\
  C.field_refs (C.OptionalSequenceRefs (Some [])) = [] /\
  C.OptionalSequenceRefs None <> C.OptionalSequenceRefs (Some []).
Proof. split; [reflexivity|]. split; [reflexivity|discriminate]. Qed.

Example empty_pathmap_modes_share_no_occurrences_but_remain_distinct :
  C.field_refs (C.PathMapRefs C.PathMapNeutralEmpty []) = [] /\
  C.field_refs (C.PathMapRefs C.PathMapSetMode []) = [] /\
  C.field_refs (C.PathMapRefs C.PathMapMapMode []) = [] /\
  C.PathMapRefs C.PathMapNeutralEmpty [] <> C.PathMapRefs C.PathMapSetMode [] /\
  C.PathMapRefs C.PathMapSetMode [] <> C.PathMapRefs C.PathMapMapMode [].
Proof. repeat split; try reflexivity; discriminate. Qed.

Example opaque_payloads_have_no_arena_children_but_remain_observable : forall codec left right,
  C.field_refs (C.OpaqueField codec left) = [] /\
  (left <> right -> C.OpaqueField codec left <> C.OpaqueField codec right).
Proof. intros. split; [reflexivity|]. intros Hdifferent Hequal. injection Hequal. contradiction. Qed.

Example the_checked_two_slot_scope_has_an_inhabited_field_carrier : forall codecs,
  FieldCarrierAt Q.example_context Checks.example_raw codecs O.example_category_sorts O.example_sorts (O.scope_limits 8 8)
    [] [] [F.binding 10 0; F.binding 11 0] 1 0 (1, Roots.example_scope_source) 1
    Q.example_scope_declaration Q.example_scope_projection (Q.SchemaScope (O.scope_schema 0 0 0 None))
    (C.ScopeRef 0 2 0) (G.TypedScope 0 2 0) [O.example_two_binder_frame].
Proof.
  intros codecs. constructor.
  - constructor; try reflexivity.
    + exact (proj2 (proj2 Q.variable_and_scope_rows_have_constructive_checked_selection)).
    + repeat split; reflexivity.
    + split.
      * split.
        -- split; [reflexivity|]. split; [cbn; lia|]. intros maximum Hmaximum. discriminate Hmaximum.
        -- unfold Payload.FieldPayloadFits, Bytes.U32Fits, Bytes.WordFits. vm_compute. reflexivity.
      * constructor; [|constructor]. split; [lia|].
        exists (0, Roots.example_variable_source), Q.example_variable_declaration. repeat split; reflexivity.
  - exact O.example_reference_arena_has_backward_references.
  - exact Q.the_example_source_roster_has_unique_operator_pairs.
  - constructor.
    destruct O.the_two_binder_scope_preserves_its_reference_body
      as [_ [node [schema [field [Hnode [Hfield [Hschema Hview]]]]]]].
    cbn in Hnode. inversion Hnode; subst node. cbn in Hfield. inversion Hfield; subst field.
    cbn in Hschema. inversion Hschema; subst schema. exact Hview.
Qed.

Example the_same_two_slot_carrier_keeps_its_original_body_before_machine_root_translation : forall codecs,
  FieldOccurrenceAt Q.example_context Checks.example_raw codecs O.example_category_sorts O.example_sorts (O.scope_limits 8 8)
    [] [] [F.binding 10 0; F.binding 11 0] 1 0 (1, Roots.example_scope_source) 1
    Q.example_scope_declaration Q.example_scope_projection (Q.SchemaScope (O.scope_schema 0 0 0 None))
    (C.ScopeRef 0 2 0) (G.TypedScope 0 2 0) 0 0 0 [O.example_two_binder_frame] /\
  exists compiled,
    Readback.DecodedSourceField [1] 2 (P.ProjectScope 0 Roots.example_arity_template) (C.ScopeRef 0 2 0) compiled /\
    P.decode_field 2 (P.ProjectScope 0 Roots.example_arity_template) compiled = Some (C.ScopeRef 0 2 1).
Proof.
  intros codecs. split.
  - split; [apply the_checked_two_slot_scope_has_an_inhabited_field_carrier|]. split; reflexivity.
  - pose proof (Readback.the_nonidentity_scope_control_keeps_machine_and_canonical_bodies_distinct codecs) as [Hdecoded [Hdecode _]].
    eexists. split; eassumption.
Qed.

Example the_closed_empty_scope_still_pushes_an_empty_frame :
  FieldFrames O.example_category_sorts O.example_sorts (O.example_scope_arena 0) (O.scope_limits 8 8)
    [] [] [] (Q.SchemaScope (O.scope_schema 0 1 0 None)) (C.ScopeRef 0 0 0) [O.frame 0 []].
Proof.
  constructor.
  destruct O.an_empty_multibinder_scope_is_constructively_admitted
    as [_ [node [schema [field [Hnode [Hfield [Hschema Hview]]]]]]].
  cbn in Hnode. inversion Hnode; subst node. cbn in Hfield. inversion Hfield; subst field.
  cbn in Hschema. inversion Hschema; subst schema. exact Hview.
Qed.

Example a_variable_leaf_has_lexical_meaning_without_an_arena_child :
  C.field_refs (C.VariableField (C.BoundVariable 0 1)) = [] /\
  O.ReferenceAt O.example_category_sorts O.example_sorts 8 [O.example_two_binder_frame] [] (fun _ => None)
    O.example_reference_arena O.example_reference_schemas 0 0 (F.binding 11 0).
Proof. split; [reflexivity|exact O.the_two_binder_reference_body_selects_its_second_binding]. Qed.

Example an_exact_codec_round_trip_does_not_supply_a_missing_support_observation :
  forall codecs codec bytes typed observe literal name,
  G.decode_typed_field codecs (G.LayoutOpaque codec) (C.OpaqueField codec bytes) = Some typed ->
  observe literal = None ->
  G.encode_typed_field codecs (G.LayoutOpaque codec) typed = Some (C.OpaqueField codec bytes) /\
  T.check_fresh observe name (F.Atom literal) = false.
Proof.
  intros codecs codec bytes typed observe literal name Hdecode Hunknown. split.
  - now apply G.encode_decode_typed_field.
  - now apply T.unknown_atom_support_never_proves_freshness.
Qed.

Definition fixture_codec : G.ExactCodec.
Proof.
  refine (G.exact_codec (fun value => Some [value])
    (fun bytes => match bytes with [value] => Some value | _ => None end) _ _).
  - intros value bytes Hencoded. injection Hencoded as <-. reflexivity.
  - intros [|value [|extra rest]] decoded Hdecoded; try discriminate.
    injection Hdecoded as <-. reflexivity.
Defined.

Example exact_opaque_transport_retains_both_codec_identity_and_payload :
  let codecs := fun codec => if Nat.eqb codec 19 then Some fixture_codec else None in
  G.decode_typed_field codecs (G.LayoutOpaque 19) (C.OpaqueField 19 [73]) = Some (G.TypedOpaque 19 73) /\
  G.encode_typed_field codecs (G.LayoutOpaque 19) (G.TypedOpaque 19 73) = Some (C.OpaqueField 19 [73]) /\
  G.decode_typed_field codecs (G.LayoutOpaque 19) (C.OpaqueField 20 [73]) = None /\
  G.decode_typed_field codecs (G.LayoutOpaque 19) (C.OpaqueField 19 [73; 74]) = None.
Proof. repeat split; reflexivity. Qed.

End RewriteFieldOccurrences.
