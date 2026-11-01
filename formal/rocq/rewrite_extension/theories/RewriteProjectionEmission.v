From Stdlib Require Import List Strings.Ascii NArith PeanoNat Lia.
From IntegratedRewrite Require Import RewriteProjectionRows.
Import ListNotations.
Module Q := RewriteProjectionRows.RewriteProjectionRows.
Module B := RewriteProjectionRows.B.
Module P := RewriteProjectionRows.P.
Module C := RewriteProjectionRows.C.
Module R := RewriteProjectionRows.R.

Module RewriteProjectionEmission.

Definition NodeObservation := (B.OperatorObservation * list nat * bool)%type.

Definition NodeMaterializes template abstract_dynamic concrete_dynamic
    (node : P.MachineNode) (observation : NodeObservation) :=
  P.machine_node_op node = P.instantiate (Q.abstract_template template) abstract_dynamic /\
  observation = (B.materialize_segments (fst template) (snd template) concrete_dynamic,
    P.machine_node_children node, P.machine_node_canonicalize node).

Lemma a_static_template_needs_no_abstract_dynamic_tokens : forall template,
  P.instantiate template [] = template.
Proof. intros [discriminant payload]. unfold P.instantiate. cbn. now rewrite app_nil_r. Qed.

Theorem materialization_preserves_the_existing_node_shape : forall template tokens segments node observation,
  NodeMaterializes template tokens segments node observation ->
  snd (fst observation) = P.machine_node_children node /\
  snd observation = P.machine_node_canonicalize node.
Proof. intros template tokens segments node observation [_ ->]. split; reflexivity. Qed.

Theorem materialization_retains_exact_fixed_and_dynamic_segments : forall template tokens segments node observation,
  NodeMaterializes template tokens segments node observation ->
  fst (fst (fst observation)) = fst template /\
  firstn (length (snd template)) (snd (fst (fst observation))) = snd template /\
  skipn (length (snd template)) (snd (fst (fst observation))) = segments.
Proof. intros template tokens segments node observation [_ ->]. apply B.materialization_preserves_segment_positions. Qed.

Theorem one_existing_node_has_one_observation_for_fixed_payloads : forall template tokens segments node first second,
  NodeMaterializes template tokens segments node first ->
  NodeMaterializes template tokens segments node second -> first = second.
Proof. intros template tokens segments node first second [_ ->] [_ ->]. reflexivity. Qed.

Theorem matching_abstract_operator_has_a_materialization : forall template tokens segments node,
  P.machine_node_op node = P.instantiate (Q.abstract_template template) tokens ->
  exists observation, NodeMaterializes template tokens segments node observation.
Proof. intros. eexists. split; [eassumption|reflexivity]. Qed.

Definition FieldPayloadFits schema field :=
  match field with
  | C.ScopeRef _ arity _ => B.U32Fits arity
  | C.VariableField variable => B.VariableFits variable
  | C.ScalarField value => schema = Q.SchemaAtom (C.scalar_tag value) /\ B.Octets (C.scalar_bytes value)
  | C.OpaqueField codec bytes => schema = Q.SchemaOpaque codec /\ B.Octets bytes
  | C.TokenText bytes | C.ByteString bytes | C.OptionalTokenText (Some bytes) => B.Octets bytes
  | _ => True
  end.

Inductive FieldRole : P.FieldProjection -> C.Field -> nat -> nat -> list nat -> list B.Bytes -> Prop :=
| SequenceRole : forall template references,
    FieldRole (P.ProjectSequence template) (C.SequenceRefs references) 0 0 [] []
| ValueCollectionRole : forall kind template order entries,
    FieldRole (P.ProjectValueCollection kind template order) (C.CollectionRefs kind entries) 0 0 [] []
| PairCollectionEntryRole : forall kind spine pair order entries offset,
    offset < length entries ->
    FieldRole (P.ProjectPairCollection kind spine pair order) (C.CollectionRefs kind entries) offset 1 [] []
| PairCollectionSpineRole : forall kind spine pair order entries,
    FieldRole (P.ProjectPairCollection kind spine pair order) (C.CollectionRefs kind entries) (length entries) 0 [] []
| InlinePairEntryRole : forall kind pair entries offset,
    offset < length entries ->
    FieldRole (P.ProjectInlinePairCollection kind pair) (C.CollectionRefs kind entries) offset 0 [] []
| PathMapEmptyRole : forall empty set map pair,
    FieldRole (P.ProjectInlinePathMap empty set map pair) (C.PathMapRefs C.PathMapNeutralEmpty []) 0 0 [] []
| PathMapSetRole : forall empty set map pair entries,
    FieldRole (P.ProjectInlinePathMap empty set map pair) (C.PathMapRefs C.PathMapSetMode entries) 0 1 [] []
| PathMapMapRole : forall empty set map pair entries,
    FieldRole (P.ProjectInlinePathMap empty set map pair) (C.PathMapRefs C.PathMapMapMode entries) 0 2 [] []
| PathMapPairRole : forall empty set map pair entries offset,
    offset < length entries ->
    FieldRole (P.ProjectInlinePathMap empty set map pair) (C.PathMapRefs C.PathMapMapMode entries) (S offset) 3 [] []
| OptionalNoneRole : forall template,
    FieldRole (P.ProjectOptional template) (C.OptionalRef None) 0 0 [] []
| OptionalSequenceNoneRole : forall none spine,
    FieldRole (P.ProjectOptionalSequence none spine) (C.OptionalSequenceRefs None) 0 0 [] []
| OptionalSequenceSomeRole : forall none spine references,
    FieldRole (P.ProjectOptionalSequence none spine) (C.OptionalSequenceRefs (Some references)) 0 1 [] []
| OptionalTokenNoneRole : forall none leaf,
    FieldRole (P.ProjectOptionalToken none leaf) (C.OptionalTokenText None) 0 0 [] []
| OptionalTokenSomeRole : forall none leaf bytes,
    FieldRole (P.ProjectOptionalToken none leaf) (C.OptionalTokenText (Some bytes)) 0 1 bytes [B.octet_bytes bytes]
| ScopeRole : forall domain template arity body,
    FieldRole (P.ProjectScope domain template) (C.ScopeRef domain arity body) 0 0 [arity] [B.scope_bytes arity]
| VariableRole : forall template variable,
    FieldRole (P.ProjectVariable template) (C.VariableField variable) 0 0 (P.encode_variable variable) [B.variable_bytes variable]
| AtomRole : forall template value,
    FieldRole (P.ProjectScalar template) (C.ScalarField value) 0 0
      (C.scalar_tag value :: C.scalar_bytes value) [B.octet_bytes (C.scalar_bytes value)]
| TokenRole : forall template bytes,
    FieldRole (P.ProjectToken template) (C.TokenText bytes) 0 0 bytes [B.octet_bytes bytes]
| OpaqueRole : forall codec template bytes,
    FieldRole (P.ProjectOpaque codec template) (C.OpaqueField codec bytes) 0 0 bytes [B.octet_bytes bytes]
| UnitRole : forall template,
    FieldRole (P.ProjectUnit template) C.UnitField 0 0 [] []
| BytesRole : forall template bytes,
    FieldRole (P.ProjectBytes template) (C.ByteString bytes) 0 0 bytes [B.octet_bytes bytes].

Definition FieldOrigin schema observation field offset template tokens segments :=
  FieldPayloadFits schema field /\
  exists slot, FieldRole (Q.observed_projection observation) field offset slot tokens segments /\
    nth_error (Q.observed_templates observation) slot = Some template.

Theorem every_source_field_position_has_one_emission_role :
  forall projection field offset left_slot left_tokens left_segments right_slot right_tokens right_segments,
  FieldRole projection field offset left_slot left_tokens left_segments ->
  FieldRole projection field offset right_slot right_tokens right_segments ->
  left_slot = right_slot /\ left_tokens = right_tokens /\ left_segments = right_segments.
Proof.
  intros projection field offset left_slot left_tokens left_segments right_slot right_tokens right_segments Hleft Hright.
  inversion Hleft; subst; inversion Hright; subst; try (repeat split; reflexivity); lia.
Qed.

Theorem every_source_origin_retains_one_exact_template_and_payload :
  forall schema observation field offset left_template left_tokens left_segments right_template right_tokens right_segments,
  FieldOrigin schema observation field offset left_template left_tokens left_segments ->
  FieldOrigin schema observation field offset right_template right_tokens right_segments ->
  left_template = right_template /\ left_tokens = right_tokens /\ left_segments = right_segments.
Proof.
  intros schema observation field offset left_template left_tokens left_segments right_template right_tokens right_segments
    [_ [left_slot [Hleft Hleft_template]]] [_ [right_slot [Hright Hright_template]]].
  destruct (every_source_field_position_has_one_emission_role _ _ _ _ _ _ _ _ _ Hleft Hright) as [Hslot [Htokens Hsegments]].
  subst. repeat split; congruence.
Qed.

Theorem direct_reference_fields_have_no_auxiliary_origin : forall schema observation reference offset template tokens segments,
  Q.observed_projection observation = P.ProjectChild ->
  ~ FieldOrigin schema observation (C.ChildRef reference) offset template tokens segments.
Proof. intros schema observation reference offset template tokens segments Hprojection [_ [slot [Hrole _]]]. rewrite Hprojection in Hrole. inversion Hrole. Qed.

Theorem present_ordinary_optionals_have_no_auxiliary_origin : forall schema observation none reference offset template tokens segments,
  Q.observed_projection observation = P.ProjectOptional none ->
  ~ FieldOrigin schema observation (C.OptionalRef (Some reference)) offset template tokens segments.
Proof. intros schema observation none reference offset template tokens segments Hprojection [_ [slot [Hrole _]]]. rewrite Hprojection in Hrole. inversion Hrole. Qed.

Theorem source_reference_transport_preserves_payload_admission : forall mapping source mapped schema,
  R.FieldReferencesMapped mapping source mapped ->
  (FieldPayloadFits schema source <-> FieldPayloadFits schema mapped).
Proof. intros mapping source mapped schema Hmapped. inversion Hmapped; subst; cbn [FieldPayloadFits]; tauto. Qed.

Inductive MainPayloadOrigin : option nat -> option C.Scalar -> list nat -> list B.Bytes -> Prop :=
| MainAbsent : MainPayloadOrigin None None [] []
| MainPresent : forall schema bytes,
    B.Octets bytes ->
    MainPayloadOrigin (Some schema) (Some (C.scalar schema bytes)) (schema :: bytes) [B.octet_bytes bytes].

Theorem a_main_payload_has_one_exact_observation : forall schema payload left_tokens left_segments right_tokens right_segments,
  MainPayloadOrigin schema payload left_tokens left_segments ->
  MainPayloadOrigin schema payload right_tokens right_segments ->
  left_tokens = right_tokens /\ left_segments = right_segments.
Proof. intros schema payload left_tokens left_segments right_tokens right_segments Hleft Hright. inversion Hleft; subst; inversion Hright; subst; split; reflexivity. Qed.

Theorem main_origin_agrees_with_the_existing_abstract_projection : forall schema operator tokens segments template,
  MainPayloadOrigin schema (C.core_payload operator) tokens segments ->
  P.project_main_operator template operator = P.instantiate template tokens.
Proof.
  intros schema [category constructor discriminant payload] tokens segments template Horigin.
  cbn in Horigin. destruct Horigin; reflexivity.
Qed.

Theorem a_declared_main_schema_requires_a_present_matching_payload : forall schema payload tokens segments,
  MainPayloadOrigin (Some schema) payload tokens segments ->
  exists bytes, payload = Some (C.scalar schema bytes) /\ B.Octets bytes /\
    tokens = schema :: bytes /\ segments = [B.octet_bytes bytes].
Proof. intros schema payload tokens segments H. inversion H; subst. eexists. repeat split; eauto. Qed.

Theorem no_main_schema_requires_no_payload_or_dynamic_segments : forall payload tokens segments,
  MainPayloadOrigin None payload tokens segments -> payload = None /\ tokens = [] /\ segments = [].
Proof. intros payload tokens segments H. inversion H; subst. repeat split; reflexivity. Qed.

Theorem the_selected_main_schema_and_concrete_segments_recover_the_payload :
  forall schema left right left_tokens right_tokens segments,
  MainPayloadOrigin schema left left_tokens segments ->
  MainPayloadOrigin schema right right_tokens segments -> left = right.
Proof.
  intros schema left right left_tokens right_tokens segments Hleft Hright.
  inversion Hleft; subst; inversion Hright; subst; [reflexivity|].
  f_equal. f_equal. eapply B.admitted_octet_encoding_is_injective; eauto.
Qed.

Example empty_main_payload_has_one_empty_dynamic_segment : forall schema,
  MainPayloadOrigin (Some schema) (Some (C.scalar schema [])) [schema] [[]].
Proof. intros. constructor. constructor. Qed.

Example an_atom_schema_tag_is_not_a_runtime_payload_byte :
  FieldOrigin (Q.SchemaAtom 17)
    (Q.field_observation (P.ProjectScalar (Q.abstract_template (3%N, []))) [(3%N, [])] false)
    (C.ScalarField (C.scalar 17 [65])) 0 (3%N, []) [17; 65] [B.octet_bytes [65]].
Proof.
  split.
  - split; [reflexivity|]. repeat constructor.
  - exists 0. split; [constructor|reflexivity].
Qed.

Definition CollectionPairNode template entry node :=
  match entry with
  | C.CollectionKeyValue key value => node = P.machine_node template [key; value] false
  | _ => False
  end.

Definition PathMapPairNode template entry node :=
  match entry with
  | C.PathMapKeyValue key value => node = P.machine_node template [key; value] false
  | _ => False
  end.

Theorem existing_pair_compilation_preserves_each_entry_and_root : forall entries base template nodes roots,
  P.compile_pair_entries base template entries = Some (nodes, roots) ->
  length nodes = length entries /\ roots = seq base (length entries) /\
  Forall2 (CollectionPairNode template) entries nodes.
Proof.
  induction entries as [|entry rest IH]; intros base template nodes roots Hcompile.
  - cbn in Hcompile. inversion Hcompile; subst. repeat split; constructor.
  - destruct entry as [reference|key value]; cbn in Hcompile; [discriminate|].
    destruct (P.compile_pair_entries (S base) template rest) as [[later_nodes later_roots]|] eqn:Hlater; [|discriminate].
    inversion Hcompile; subst.
    destruct (IH _ _ _ _ Hlater) as [Hlength [Hroots Hentries]].
    cbn. split; [lia|]. split; [now rewrite Hroots|]. constructor; [reflexivity|exact Hentries].
Qed.

Theorem existing_pathmap_pair_compilation_preserves_each_entry_and_root : forall entries base template nodes roots,
  P.compile_pathmap_pair_entries base template entries = Some (nodes, roots) ->
  length nodes = length entries /\ roots = seq base (length entries) /\
  Forall2 (PathMapPairNode template) entries nodes.
Proof.
  induction entries as [|entry rest IH]; intros base template nodes roots Hcompile.
  - cbn in Hcompile. inversion Hcompile; subst. repeat split; constructor.
  - destruct entry as [reference|key value]; cbn in Hcompile; [discriminate|].
    destruct (P.compile_pathmap_pair_entries (S base) template rest) as [[later_nodes later_roots]|] eqn:Hlater; [|discriminate].
    inversion Hcompile; subst.
    destruct (IH _ _ _ _ Hlater) as [Hlength [Hroots Hentries]].
    cbn. split; [lia|]. split; [now rewrite Hroots|]. constructor; [reflexivity|exact Hentries].
Qed.

Lemma bounded_positions_select_existing_nodes : forall (A : Type) (nodes : list A) offset,
  offset < length nodes -> exists node, nth_error nodes offset = Some node.
Proof.
  intros A nodes offset Hbound. destruct (nth_error nodes offset) eqn:Hnode; [eauto|].
  apply nth_error_None in Hnode. lia.
Qed.

Lemma collection_pair_rosters_retain_the_selected_template : forall template entries nodes,
  Forall2 (CollectionPairNode template) entries nodes ->
  Forall (fun node => P.machine_node_op node = template /\ P.machine_node_canonicalize node = false) nodes.
Proof.
  intros template entries nodes H. induction H; [constructor|].
  constructor; [|exact IHForall2]. destruct x; cbn [CollectionPairNode] in H; [contradiction|]. subst. split; reflexivity.
Qed.

Lemma pathmap_pair_rosters_retain_the_selected_template : forall template entries nodes,
  Forall2 (PathMapPairNode template) entries nodes ->
  Forall (fun node => P.machine_node_op node = template /\ P.machine_node_canonicalize node = false) nodes.
Proof.
  intros template entries nodes H. induction H; [constructor|].
  constructor; [|exact IHForall2]. destruct x; cbn [PathMapPairNode] in H; [contradiction|]. subst. split; reflexivity.
Qed.

Lemma an_existing_collection_pair_position_retains_its_template : forall entries base template nodes roots offset,
  P.compile_pair_entries base template entries = Some (nodes, roots) -> offset < length entries ->
  exists node, nth_error nodes offset = Some node /\ P.machine_node_op node = template.
Proof.
  intros entries base template nodes roots offset Hcompile Hbound.
  destruct (existing_pair_compilation_preserves_each_entry_and_root _ _ _ _ _ Hcompile) as [Hlength [_ Hentries]].
  destruct (bounded_positions_select_existing_nodes _ nodes offset ltac:(lia)) as [node Hnode].
  exists node. split; [exact Hnode|].
  apply collection_pair_rosters_retain_the_selected_template in Hentries.
  rewrite Forall_forall in Hentries. apply Hentries. now apply nth_error_In in Hnode.
Qed.

Lemma an_existing_pathmap_pair_position_retains_its_template : forall entries base template nodes roots offset,
  P.compile_pathmap_pair_entries base template entries = Some (nodes, roots) -> offset < length entries ->
  exists node, nth_error nodes offset = Some node /\ P.machine_node_op node = template.
Proof.
  intros entries base template nodes roots offset Hcompile Hbound.
  destruct (existing_pathmap_pair_compilation_preserves_each_entry_and_root _ _ _ _ _ Hcompile) as [Hlength [_ Hentries]].
  destruct (bounded_positions_select_existing_nodes _ nodes offset ltac:(lia)) as [node Hnode].
  exists node. split; [exact Hnode|].
  apply pathmap_pair_rosters_retain_the_selected_template in Hentries.
  rewrite Forall_forall in Hentries. apply Hentries. now apply nth_error_In in Hnode.
Qed.

Theorem every_source_role_selects_an_existing_template : forall projection field offset slot tokens segments,
  FieldRole projection field offset slot tokens segments ->
  exists template, nth_error (Q.projection_templates projection) slot = Some template.
Proof. intros projection field offset slot tokens segments Hrole. inversion Hrole; subst; simpl; eauto. Qed.

Theorem every_source_role_identifies_its_actual_compiled_node : forall projection field offset slot tokens segments,
  FieldRole projection field offset slot tokens segments ->
  forall base compiled template,
  P.compile_field base projection field = Some compiled ->
  nth_error (Q.projection_templates projection) slot = Some template ->
  exists node, nth_error (P.compiled_field_nodes compiled) offset = Some node /\
    P.machine_node_op node = P.instantiate template tokens.
Proof.
  intros projection field offset slot tokens segments Hrole.
  induction Hrole; intros base compiled selected Hcompile Htemplate;
    cbn [Q.projection_templates nth_error] in Htemplate; inversion Htemplate; subst selected;
    cbn [P.compile_field] in Hcompile; repeat rewrite Nat.eqb_refl in Hcompile;
    try (inversion Hcompile; subst; eexists; split; [reflexivity|cbn; try rewrite a_static_template_needs_no_abstract_dynamic_tokens; reflexivity]).
  - destruct (P.value_references entries) as [references|] eqn:Hreferences; [|discriminate].
    inversion Hcompile; subst. eexists. split; [reflexivity|cbn; now rewrite a_static_template_needs_no_abstract_dynamic_tokens].
  - destruct (P.compile_pair_entries base pair entries) as [[nodes roots]|] eqn:Hpairs; [|discriminate].
    inversion Hcompile; subst. cbn [P.compiled_field_nodes].
    destruct (an_existing_collection_pair_position_retains_its_template _ _ _ _ _ _ Hpairs H) as [node [Hnode Hop]].
    exists node. split.
    + rewrite nth_error_app1; [exact Hnode|]. apply nth_error_Some. rewrite Hnode. discriminate.
    + now rewrite a_static_template_needs_no_abstract_dynamic_tokens.
  - destruct (P.compile_pair_entries base pair entries) as [[nodes roots]|] eqn:Hpairs; [|discriminate].
    inversion Hcompile; subst. cbn [P.compiled_field_nodes].
    destruct (existing_pair_compilation_preserves_each_entry_and_root _ _ _ _ _ Hpairs) as [Hlength _].
    eexists. split.
    + rewrite nth_error_app2 by lia. rewrite <- Hlength, Nat.sub_diag. reflexivity.
    + cbn. now rewrite a_static_template_needs_no_abstract_dynamic_tokens.
  - destruct (P.compile_pair_entries base pair entries) as [[nodes roots]|] eqn:Hpairs; [|discriminate].
    inversion Hcompile; subst. cbn [P.compiled_field_nodes].
    rewrite a_static_template_needs_no_abstract_dynamic_tokens.
    eapply an_existing_collection_pair_position_retains_its_template; eauto.
  - destruct (P.pathmap_set_references entries) as [references|] eqn:Hreferences; [|discriminate].
    inversion Hcompile; subst. eexists. split; [reflexivity|cbn; now rewrite a_static_template_needs_no_abstract_dynamic_tokens].
  - destruct (P.compile_pathmap_pair_entries (S base) pair entries) as [[nodes roots]|] eqn:Hpairs; [|discriminate].
    inversion Hcompile; subst. eexists. split; [reflexivity|cbn; now rewrite a_static_template_needs_no_abstract_dynamic_tokens].
  - destruct (P.compile_pathmap_pair_entries (S base) pair entries) as [[nodes roots]|] eqn:Hpairs; [|discriminate].
    inversion Hcompile; subst. cbn [P.compiled_field_nodes nth_error].
    rewrite a_static_template_needs_no_abstract_dynamic_tokens.
    eapply an_existing_pathmap_pair_position_retains_its_template; eauto.
Qed.

Theorem every_compiled_auxiliary_has_a_source_role : forall base projection field compiled,
  P.compile_field base projection field = Some compiled ->
  forall offset, offset < length (P.compiled_field_nodes compiled) ->
  exists slot tokens segments, FieldRole projection field offset slot tokens segments.
Proof.
  intros base projection field compiled Hcompile offset Hbound.
  destruct projection; destruct field; cbn [P.compile_field] in Hcompile; try discriminate;
    try (inversion Hcompile; subst; cbn [P.compiled_field_nodes length] in Hbound;
      try lia; assert (offset = 0) by lia; subst offset; do 3 eexists; constructor).
  - destruct (Nat.eqb n n0) eqn:Hkind; [apply Nat.eqb_eq in Hkind; subst n0|discriminate].
    destruct (P.value_references l) as [references|] eqn:Hrefs; [|discriminate].
    inversion Hcompile; subst. cbn [P.compiled_field_nodes length] in Hbound.
    assert (offset = 0) by lia. subst. do 3 eexists. constructor.
  - destruct (Nat.eqb n n0) eqn:Hkind; [apply Nat.eqb_eq in Hkind; subst n0|discriminate].
    destruct (P.compile_pair_entries base m0 l) as [[nodes roots]|] eqn:Hpairs; [|discriminate].
    inversion Hcompile; subst. cbn [P.compiled_field_nodes] in Hbound.
    destruct (existing_pair_compilation_preserves_each_entry_and_root _ _ _ _ _ Hpairs) as [Hlength _].
    rewrite length_app in Hbound. cbn [length] in Hbound.
    destruct (Nat.lt_ge_cases offset (length l)) as [Hentry|Hspine].
    + do 3 eexists. apply PairCollectionEntryRole. exact Hentry.
    + assert (offset = length l) by lia. subst. do 3 eexists. apply PairCollectionSpineRole.
  - destruct (Nat.eqb n n0); [|discriminate].
    destruct (P.value_references l) as [references|]; [|discriminate].
    inversion Hcompile; subst. cbn [P.compiled_field_nodes length] in Hbound. lia.
  - destruct (Nat.eqb n n0) eqn:Hkind; [apply Nat.eqb_eq in Hkind; subst n0|discriminate].
    destruct (P.compile_pair_entries base m l) as [[nodes roots]|] eqn:Hpairs; [|discriminate].
    inversion Hcompile; subst. cbn [P.compiled_field_nodes] in Hbound.
    destruct (existing_pair_compilation_preserves_each_entry_and_root _ _ _ _ _ Hpairs) as [Hlength _].
    do 3 eexists. apply InlinePairEntryRole. lia.
  - destruct p.
    + destruct l; [|discriminate]. inversion Hcompile; subst. cbn [P.compiled_field_nodes length] in Hbound.
      assert (offset = 0) by lia. subst. do 3 eexists. constructor.
    + destruct (P.pathmap_set_references l) as [references|]; [|discriminate].
      inversion Hcompile; subst. cbn [P.compiled_field_nodes length] in Hbound.
      assert (offset = 0) by lia. subst. do 3 eexists. constructor.
    + destruct (P.compile_pathmap_pair_entries (S base) m2 l) as [[nodes roots]|] eqn:Hpairs; [|discriminate].
      inversion Hcompile; subst. cbn [P.compiled_field_nodes length] in Hbound.
      destruct offset as [|offset].
      * do 3 eexists. apply PathMapMapRole.
      * destruct (existing_pathmap_pair_compilation_preserves_each_entry_and_root _ _ _ _ _ Hpairs) as [Hlength _].
        do 3 eexists. apply PathMapPairRole. lia.
  - destruct o; inversion Hcompile; subst; cbn [P.compiled_field_nodes length] in Hbound; [lia|].
    assert (offset = 0) by lia. subst. do 3 eexists. constructor.
  - destruct o; inversion Hcompile; subst; cbn [P.compiled_field_nodes length] in Hbound;
    assert (offset = 0) by lia; subst; do 3 eexists; constructor.
  - destruct o; inversion Hcompile; subst; cbn [P.compiled_field_nodes length] in Hbound;
    assert (offset = 0) by lia; subst; do 3 eexists; constructor.
  - destruct (Nat.eqb n n0) eqn:Hdomain; [apply Nat.eqb_eq in Hdomain; subst n0|discriminate].
    inversion Hcompile; subst. cbn [P.compiled_field_nodes length] in Hbound.
    assert (offset = 0) by lia. subst. do 3 eexists. constructor.
  - destruct (Nat.eqb n n0) eqn:Hcodec; [apply Nat.eqb_eq in Hcodec; subst n0|discriminate].
    inversion Hcompile; subst. cbn [P.compiled_field_nodes length] in Hbound.
    assert (offset = 0) by lia. subst. do 3 eexists. constructor.
Qed.

Theorem a_checked_source_origin_materializes_the_actual_compiled_node :
  forall position width schema observation field offset template tokens segments base compiled,
  Q.FieldCompatible position width schema observation ->
  FieldOrigin schema observation field offset template tokens segments ->
  P.compile_field base (Q.observed_projection observation) field = Some compiled ->
  exists node concrete,
    nth_error (P.compiled_field_nodes compiled) offset = Some node /\
    NodeMaterializes template tokens segments node concrete.
Proof.
  intros position width schema observation field offset template tokens segments base compiled
    [_ [Htemplates _]] [_ [slot [Hrole Htemplate]]] Hcompile.
  destruct (every_source_role_identifies_its_actual_compiled_node _ _ _ _ _ _ Hrole base compiled
    (Q.abstract_template template) Hcompile) as [node [Hnode Hop]].
  - rewrite Htemplates, nth_error_map, Htemplate. reflexivity.
  - destruct (matching_abstract_operator_has_a_materialization _ _ segments _ Hop) as [concrete Hconcrete].
    exists node, concrete. auto.
Qed.

Theorem every_actual_compiled_node_has_a_checked_source_origin :
  forall position width schema observation field base compiled,
  Q.FieldCompatible position width schema observation -> FieldPayloadFits schema field ->
  P.compile_field base (Q.observed_projection observation) field = Some compiled ->
  forall offset node, nth_error (P.compiled_field_nodes compiled) offset = Some node ->
  exists template tokens segments concrete,
    FieldOrigin schema observation field offset template tokens segments /\
    NodeMaterializes template tokens segments node concrete.
Proof.
  intros position width schema observation field base compiled Hchecked Hfits Hcompile offset node Hnode.
  assert (Hbound : offset < length (P.compiled_field_nodes compiled)).
  { apply nth_error_Some. rewrite Hnode. discriminate. }
  destruct (every_compiled_auxiliary_has_a_source_role _ _ _ _ Hcompile _ Hbound) as [slot [tokens [segments Hrole]]].
  destruct (every_source_role_selects_an_existing_template _ _ _ _ _ _ Hrole) as [abstract Habstract].
  destruct Hchecked as [Htemplate_fits [Htemplates Hrest]].
  rewrite Htemplates, nth_error_map in Habstract.
  destruct (nth_error (Q.observed_templates observation) slot) as [template|] eqn:Htemplate; [|discriminate].
  assert (Horigin : FieldOrigin schema observation field offset template tokens segments).
  { split; [exact Hfits|]. exists slot. auto. }
  destruct (a_checked_source_origin_materializes_the_actual_compiled_node position width schema observation field offset template tokens segments base compiled)
    as [actual [concrete [Hactual Hconcrete]]]; [split; [exact Htemplate_fits|split; assumption]|exact Horigin|exact Hcompile|].
  rewrite Hnode in Hactual. inversion Hactual; subst actual.
  exists template, tokens, segments, concrete. auto.
Qed.

Definition IndexedNodeMaterializes schema observation field
    (indexed : nat * P.MachineNode) (concrete : NodeObservation) :=
  exists template tokens segments,
    FieldOrigin schema observation field (fst indexed) template tokens segments /\
    NodeMaterializes template tokens segments (snd indexed) concrete.

Definition FieldMaterialization schema observation field compiled concrete :=
  Forall2 (IndexedNodeMaterializes schema observation field)
    (combine (seq 0 (length (P.compiled_field_nodes compiled))) (P.compiled_field_nodes compiled)) concrete.

Lemma indexed_node_membership_retains_the_exact_source_position : forall (A : Type) (nodes : list A) start offset node,
  In (offset, node) (combine (seq start (length nodes)) nodes) ->
  exists position, offset = start + position /\ nth_error nodes position = Some node.
Proof.
  intros A nodes. induction nodes as [|first rest IH]; intros start offset node H; cbn in H; [contradiction|].
  destruct H as [Hfirst|Hrest].
  - inversion Hfirst; subst. exists 0. split; [lia|reflexivity].
  - destruct (IH _ _ _ Hrest) as [position [Hoffset Hnode]]. exists (S position). split; [lia|exact Hnode].
Qed.

Lemma pointwise_constructive_observations_give_an_ordered_roster : forall (A B : Type) (relation : A -> B -> Prop) sources,
  (forall source, In source sources -> exists target, relation source target) ->
  exists targets, Forall2 relation sources targets.
Proof.
  intros A B relation sources. induction sources as [|first rest IH]; intros H.
  - exists []. constructor.
  - destruct (H first (or_introl eq_refl)) as [target Htarget].
    destruct IH as [targets Htargets]; [intros source Hsource; apply H; now right|].
    exists (target :: targets). constructor; assumption.
Qed.

Theorem successful_field_projection_has_an_exact_concrete_observation_roster :
  forall position width schema observation field base compiled,
  Q.FieldCompatible position width schema observation -> FieldPayloadFits schema field ->
  P.compile_field base (Q.observed_projection observation) field = Some compiled ->
  exists concrete, FieldMaterialization schema observation field compiled concrete.
Proof.
  intros position width schema observation field base compiled Hchecked Hfits Hcompile.
  unfold FieldMaterialization. apply pointwise_constructive_observations_give_an_ordered_roster.
  intros [offset node] Hmember.
  destruct (indexed_node_membership_retains_the_exact_source_position _ _ _ _ _ Hmember) as [index [Hoffset Hnode]].
  cbn in Hoffset. subst offset.
  destruct (every_actual_compiled_node_has_a_checked_source_origin position width schema observation field base compiled
    Hchecked Hfits Hcompile index node Hnode) as [template [tokens [segments [concrete [Horigin Hmaterializes]]]]].
  exists concrete. exists template, tokens, segments. auto.
Qed.

Lemma ordered_related_rosters_have_equal_lengths : forall (A B : Type) (relation : A -> B -> Prop) left right,
  Forall2 relation left right -> length left = length right.
Proof. intros A B relation left right H. induction H; cbn; congruence. Qed.

Theorem field_materialization_has_exactly_one_observation_per_existing_node :
  forall schema observation field compiled concrete,
  FieldMaterialization schema observation field compiled concrete ->
  length concrete = length (P.compiled_field_nodes compiled).
Proof.
  intros schema observation field compiled concrete H.
  apply ordered_related_rosters_have_equal_lengths in H.
  rewrite length_combine, length_seq, Nat.min_id in H. symmetry. exact H.
Qed.

Theorem one_indexed_source_node_has_one_concrete_observation : forall schema observation field indexed left right,
  IndexedNodeMaterializes schema observation field indexed left ->
  IndexedNodeMaterializes schema observation field indexed right -> left = right.
Proof.
  intros schema observation field indexed left right
    [left_template [left_tokens [left_segments [Hleft_origin Hleft]]]]
    [right_template [right_tokens [right_segments [Hright_origin Hright]]]].
  destruct (every_source_origin_retains_one_exact_template_and_payload _ _ _ _ _ _ _ _ _ _ Hleft_origin Hright_origin)
    as [Htemplate [Htokens Hsegments]]. subst.
  eapply one_existing_node_has_one_observation_for_fixed_payloads; eauto.
Qed.

Theorem successful_field_materialization_is_determined : forall schema observation field compiled left right,
  FieldMaterialization schema observation field compiled left ->
  FieldMaterialization schema observation field compiled right -> left = right.
Proof.
  intros schema observation field compiled left right Hleft Hright.
  eapply R.ordered_relation_is_functional; [|exact Hleft|exact Hright].
  intros. eapply one_indexed_source_node_has_one_concrete_observation; eauto.
Qed.

Theorem zero_auxiliary_fields_have_an_empty_observation_roster : forall schema observation field compiled concrete,
  P.compiled_field_nodes compiled = [] ->
  FieldMaterialization schema observation field compiled concrete -> concrete = [].
Proof. intros schema observation field compiled concrete Hnodes H. unfold FieldMaterialization in H. rewrite Hnodes in H. inversion H. reflexivity. Qed.

Example ordinary_direct_references_remain_parent_children : forall base reference,
  P.compile_field base P.ProjectChild (C.ChildRef reference) = Some (P.compiled_field [] [reference]).
Proof. reflexivity. Qed.

Example ordered_map_pairs_precede_their_spine_and_retain_repeated_values : forall spine pair,
  P.compile_field 9 (P.ProjectPairCollection 3 spine pair false)
    (C.CollectionRefs 3 [C.CollectionKeyValue 0 2; C.CollectionKeyValue 1 2]) =
  Some (P.compiled_field
    [P.machine_node pair [0; 2] false; P.machine_node pair [1; 2] false; P.machine_node spine [9; 10] false] [11]).
Proof. reflexivity. Qed.

Example pathmap_mode_precedes_its_ordered_pairs : forall empty set map pair,
  P.compile_field 9 (P.ProjectInlinePathMap empty set map pair)
    (C.PathMapRefs C.PathMapMapMode [C.PathMapKeyValue 0 2; C.PathMapKeyValue 1 2]) =
  Some (P.compiled_field
    [P.leaf map; P.machine_node pair [0; 2] false; P.machine_node pair [1; 2] false] [9; 10; 11]).
Proof. reflexivity. Qed.

Example empty_bytes_have_one_empty_concrete_dynamic_segment :
  NodeMaterializes (7%N, []) [] [[]]
    (P.leaf (P.instantiate (Q.abstract_template (7%N, [])) [])) ((7%N, [[]]), [], false).
Proof. split; reflexivity. Qed.

Theorem empty_dynamic_payload_presence_survives_fixed_segments : forall discriminant fixed,
  B.materialize_segments discriminant fixed [] <> B.materialize_segments discriminant fixed [[]].
Proof.
  intros discriminant fixed Hequal.
  apply B.a_known_fixed_segment_prefix_determines_dynamic_segments in Hequal. discriminate.
Qed.

Theorem a_selected_atom_schema_refuses_a_different_payload_schema : forall expected actual bytes,
  expected <> actual -> ~ FieldPayloadFits (Q.SchemaAtom expected) (C.ScalarField (C.scalar actual bytes)).
Proof. intros expected actual bytes Hdifferent [Hschema _]. injection Hschema as Hschema. contradiction. Qed.

Theorem concrete_payload_identity_recovers_abstract_tokens_at_the_selected_schema :
  forall schema projection left right offset left_slot right_slot left_tokens right_tokens segments,
  FieldPayloadFits schema left -> FieldPayloadFits schema right ->
  FieldRole projection left offset left_slot left_tokens segments ->
  FieldRole projection right offset right_slot right_tokens segments -> left_tokens = right_tokens.
Proof.
  intros schema projection left right offset left_slot right_slot left_tokens right_tokens segments Hleft_fits Hright_fits Hleft Hright.
  inversion Hleft; subst; inversion Hright; subst; try reflexivity; try discriminate;
    cbn [FieldPayloadFits] in Hleft_fits, Hright_fits.
  - eapply B.admitted_octet_encoding_is_injective; eauto.
  - f_equal. eapply B.bounded_scope_encoding_retains_exact_arity; [exact Hleft_fits|exact Hright_fits|].
    unfold B.scope_bytes. cbn. congruence.
  - f_equal. eapply B.admitted_variable_payload_determines_its_exact_coordinates_or_identity; eauto.
  - destruct value as [tag bytes], value0 as [other_tag other_bytes].
    cbn in Hleft_fits, Hright_fits. destruct Hleft_fits as [Htag Hbytes]. destruct Hright_fits as [Hother_tag Hother_bytes].
    assert (tag = other_tag) by congruence.
    assert (bytes = other_bytes) by (eapply B.admitted_octet_encoding_is_injective; eauto).
    now subst.
  - eapply B.admitted_octet_encoding_is_injective; eauto.
  - destruct Hleft_fits as [_ Hleft_bytes], Hright_fits as [_ Hright_bytes].
    eapply B.admitted_octet_encoding_is_injective; eauto.
  - eapply B.admitted_octet_encoding_is_injective; eauto.
Qed.

Theorem selected_source_origins_recover_the_same_abstract_payload_from_concrete_segments :
  forall schema observation left right offset left_template right_template left_tokens right_tokens segments,
  FieldOrigin schema observation left offset left_template left_tokens segments ->
  FieldOrigin schema observation right offset right_template right_tokens segments -> left_tokens = right_tokens.
Proof.
  intros schema observation left right offset left_template right_template left_tokens right_tokens segments
    [Hleft_fits [left_slot [Hleft _]]] [Hright_fits [right_slot [Hright _]]].
  exact (concrete_payload_identity_recovers_abstract_tokens_at_the_selected_schema
    schema (Q.observed_projection observation) left right offset left_slot right_slot left_tokens right_tokens segments
    Hleft_fits Hright_fits Hleft Hright).
Qed.

Theorem equal_concrete_nodes_recover_the_selected_abstract_payload :
  forall schema observation left right offset template left_tokens right_tokens left_segments right_segments left_node right_node concrete,
  FieldOrigin schema observation left offset template left_tokens left_segments ->
  FieldOrigin schema observation right offset template right_tokens right_segments ->
  NodeMaterializes template left_tokens left_segments left_node concrete ->
  NodeMaterializes template right_tokens right_segments right_node concrete -> left_tokens = right_tokens.
Proof.
  intros schema observation left right offset template left_tokens right_tokens left_segments right_segments left_node right_node concrete
    Hleft_origin Hright_origin [_ Hleft] [_ Hright].
  rewrite Hleft in Hright.
  apply (f_equal (fun node : NodeObservation => fst (fst node))) in Hright. cbn in Hright.
  apply B.a_known_fixed_segment_prefix_determines_dynamic_segments in Hright. subst right_segments.
  eapply selected_source_origins_recover_the_same_abstract_payload_from_concrete_segments; eauto.
Qed.

End RewriteProjectionEmission.
