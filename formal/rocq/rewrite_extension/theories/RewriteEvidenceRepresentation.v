From Stdlib Require Import List Bool PeanoNat Lia Arith.Wf_nat.
From IntegratedRewrite Require Import RewriteEvidence.
From RuntimeGrammar Require Import GeneratedSemanticAdapter.
Import ListNotations.
Module E := RewriteEvidence.RewriteEvidence.
Module S := RewriteEvidence.S.
Module K := S.K.
Module I := S.Intr.
Module C := S.Canon.
Module A := GeneratedSemanticAdapter.GeneratedSemanticAdapter.

Module RewriteEvidenceRepresentation.

Inductive Tag :=
| NaturalTag
| BytesTag
| OwnerTag
| SlotTag
| LogicVariableTag
| LogicApplicationTag
| EnvironmentEntryTag
| EnvironmentTag
| RewriteReferenceTag
| EquationReferenceTag (orientation : S.Orientation)
| JudgmentAtomTag
| InvocationTag (opcode : I.IntrinsicOpcode)
| RuleTag
| FreshnessTag
| TransitionTag
| JudgmentTag
| ForAllTag
| IntrinsicTag
| GuardTag
| OrderedNilTag
| OrderedConsTag
| ElementsNilTag
| ElementsConsTag
| HornTag
| GoalsNilTag
| GoalsConsTag.

Definition expected_fields tag :=
  match tag with
  | NaturalTag | ElementsNilTag | GoalsNilTag => []
  | BytesTag => [A.LayoutBytes]
  | OwnerTag => [A.LayoutChild; A.LayoutChild; A.LayoutChild; A.LayoutOptional]
  | SlotTag | EnvironmentEntryTag | FreshnessTag | ForAllTag | GuardTag =>
      [A.LayoutChild; A.LayoutChild]
  | LogicVariableTag | RewriteReferenceTag | EquationReferenceTag _ |
      TransitionTag | OrderedNilTag => [A.LayoutChild]
  | LogicApplicationTag | JudgmentAtomTag => [A.LayoutChild; A.LayoutSequence]
  | EnvironmentTag => [A.LayoutSequence]
  | InvocationTag _ => [A.LayoutSequence; A.LayoutSequence]
  | RuleTag => [A.LayoutChild; A.LayoutChild; A.LayoutChild; A.LayoutChild;
      A.LayoutChild; A.LayoutChild; A.LayoutChild; A.LayoutOptional; A.LayoutChild]
  | JudgmentTag => [A.LayoutSequence; A.LayoutChild]
  | IntrinsicTag => [A.LayoutChild; A.LayoutSequence; A.LayoutSequence]
  | OrderedConsTag => [A.LayoutChild; A.LayoutChild; A.LayoutChild; A.LayoutChild; A.LayoutChild]
  | ElementsConsTag => [A.LayoutChild; A.LayoutChild; A.LayoutChild; A.LayoutChild]
  | HornTag => [A.LayoutChild; A.LayoutChild; A.LayoutChild; A.LayoutChild; A.LayoutSequence; A.LayoutChild]
  | GoalsConsTag => [A.LayoutChild; A.LayoutSequence; A.LayoutChild; A.LayoutChild]
  end.

Definition LayoutAssignment := Tag -> A.SemanticAdapterLayout.
Definition tag_discriminant (layouts : LayoutAssignment) tag :=
  A.layout_discriminant (A.adapter_operator (layouts tag)).

Definition CheckedLayouts ordinary_discriminants (layouts : LayoutAssignment) :=
  (forall left right, tag_discriminant layouts left = tag_discriminant layouts right -> left = right) /\
  (forall tag, ~ In (tag_discriminant layouts tag) ordinary_discriminants) /\
  (forall tag, A.adapter_fields (layouts tag) = expected_fields tag) /\
  (exists natural_codec,
    A.layout_coefficient_codec (A.adapter_operator (layouts NaturalTag)) = Some natural_codec /\
    forall tag, tag <> NaturalTag ->
      A.layout_coefficient_codec (A.adapter_operator (layouts tag)) = None).

Definition typed_operator layout coefficient :=
  A.typed_op (A.layout_category (A.adapter_operator layout))
    (A.layout_constructor (A.adapter_operator layout))
    (A.layout_discriminant (A.adapter_operator layout)) coefficient.

Definition NodeAt codecs arena root layout typed :=
  exists canonical,
    nth_error arena root = Some canonical /\
    A.decode_typed_node codecs layout canonical = Some typed.

Definition QuoteNodeAt codecs (layouts : LayoutAssignment) arena root tag coefficient fields :=
  NodeAt codecs arena root (layouts tag)
    (A.typed_node (typed_operator (layouts tag) coefficient) fields).

Lemma successful_node_decoding_retains_the_layout_discriminant :
  forall codecs layout canonical typed,
  A.decode_typed_node codecs layout canonical = Some typed ->
  C.core_discriminant (C.node_op canonical) =
    A.layout_discriminant (A.adapter_operator layout).
Proof.
  intros codecs layout canonical typed Hdecode.
  apply A.canonical_node_round_trip in Hdecode.
  unfold A.encode_typed_node, A.adapt_typed_node in Hdecode.
  destruct (A.adapt_typed_op codecs (A.adapter_operator layout) (A.typed_node_op typed))
    as [op|] eqn:Hop; [|discriminate].
  destruct (A.encode_typed_fields codecs (A.adapter_fields layout) (A.typed_node_fields typed))
    as [fields|] eqn:Hfields; [|discriminate].
  inversion Hdecode; subst canonical. simpl.
  unfold A.adapt_typed_op in Hop.
  destruct (A.operator_ids_match (A.adapter_operator layout) (A.typed_node_op typed))
    eqn:Hids; [|discriminate].
  destruct (A.encode_coefficient codecs (A.layout_coefficient_codec (A.adapter_operator layout))
    (A.typed_coefficient (A.typed_node_op typed))) as [payload|]; [|discriminate].
  inversion Hop; subst op. simpl.
  apply A.operator_ids_match_equalities in Hids as [_ [_ H]]. symmetry. exact H.
Qed.

Lemma node_readback_at_one_layout_is_unique : forall codecs arena root layout left right,
  NodeAt codecs arena root layout left -> NodeAt codecs arena root layout right -> left = right.
Proof.
  intros codecs arena root layout left right [a [Ha Hleft]] [b [Hb Hright]].
  rewrite Ha in Hb. inversion Hb; subst b. congruence.
Qed.

Theorem checked_node_readback_determines_the_exact_tag_and_fields :
  forall codecs layouts ordinary arena root left right left_coefficient right_coefficient left_fields right_fields,
  CheckedLayouts ordinary layouts ->
  QuoteNodeAt codecs layouts arena root left left_coefficient left_fields ->
  QuoteNodeAt codecs layouts arena root right right_coefficient right_fields ->
  left = right /\ left_coefficient = right_coefficient /\ left_fields = right_fields.
Proof.
  intros codecs layouts ordinary arena root left right left_coefficient right_coefficient left_fields right_fields
    [Htags Hrest] Hleft Hright.
  destruct Hleft as [a [Ha Hdecode_left]]. destruct Hright as [b [Hb Hdecode_right]].
  rewrite Ha in Hb. inversion Hb; subst b.
  pose proof (successful_node_decoding_retains_the_layout_discriminant _ _ _ _ Hdecode_left) as Hleft_tag.
  pose proof (successful_node_decoding_retains_the_layout_discriminant _ _ _ _ Hdecode_right) as Hright_tag.
  assert (Htag : left = right).
  { apply Htags. unfold tag_discriminant. congruence. }
  subst right. rewrite Hdecode_left in Hdecode_right. inversion Hdecode_right.
  repeat split; assumption || reflexivity.
Qed.

Lemma node_readback_preserves_an_existing_arena_prefix : forall codecs arena suffix root layout typed,
  NodeAt codecs arena root layout typed -> NodeAt codecs (arena ++ suffix) root layout typed.
Proof.
  intros codecs arena suffix root layout typed [canonical [Hnode Hdecode]].
  exists canonical. split; [|exact Hdecode].
  rewrite nth_error_app1; [exact Hnode|].
  apply nth_error_Some. now rewrite Hnode.
Qed.

Definition NaturalAt codecs layouts arena root value :=
  QuoteNodeAt codecs layouts arena root NaturalTag (Some value) [].

Definition BytesAt codecs layouts arena root bytes :=
  QuoteNodeAt codecs layouts arena root BytesTag None [A.TypedBytes bytes].

Inductive SlotAt codecs layouts arena : nat -> K.ScopedVariable -> Prop :=
| slot_at : forall root activation_root local_root activation local,
    QuoteNodeAt codecs layouts arena root SlotTag None
      [A.TypedChild activation_root; A.TypedChild local_root] ->
    NaturalAt codecs layouts arena activation_root activation ->
    NaturalAt codecs layouts arena local_root local ->
    SlotAt codecs layouts arena root
      {| K.scoped_activation := activation; K.scoped_local := local |}.

Inductive LogicAt codecs layouts arena : nat -> K.LogicTerm -> Prop :=
| logic_variable_at : forall root slot_root slot,
    QuoteNodeAt codecs layouts arena root LogicVariableTag None [A.TypedChild slot_root] ->
    SlotAt codecs layouts arena slot_root slot ->
    LogicAt codecs layouts arena root (K.LogicVariable slot)
| logic_application_at : forall root operator_root operator roots arguments,
    QuoteNodeAt codecs layouts arena root LogicApplicationTag None
      [A.TypedChild operator_root; A.TypedSequence roots] ->
    NaturalAt codecs layouts arena operator_root operator ->
    Forall2 (LogicAt codecs layouts arena) roots arguments ->
    LogicAt codecs layouts arena root (K.LogicApplication operator arguments).

Inductive EnvironmentEntryAt codecs layouts arena : nat -> (K.ScopedVariable * S.Value) -> Prop :=
| environment_entry_at : forall root slot_root value_root slot value,
    QuoteNodeAt codecs layouts arena root EnvironmentEntryTag None
      [A.TypedChild slot_root; A.TypedChild value_root] ->
    SlotAt codecs layouts arena slot_root slot ->
    LogicAt codecs layouts arena value_root value ->
    EnvironmentEntryAt codecs layouts arena root (slot, value).

Inductive EnvironmentAt codecs layouts arena : nat -> S.Environment -> Prop :=
| environment_at : forall root roots environment,
    QuoteNodeAt codecs layouts arena root EnvironmentTag None [A.TypedSequence roots] ->
    Forall2 (EnvironmentEntryAt codecs layouts arena) roots environment ->
    EnvironmentAt codecs layouts arena root environment.

Theorem natural_metadata_readback_is_exact : forall codecs layouts ordinary arena root left right,
  CheckedLayouts ordinary layouts ->
  NaturalAt codecs layouts arena root left -> NaturalAt codecs layouts arena root right -> left = right.
Proof.
  intros codecs layouts ordinary arena root left right Hlayouts Hleft Hright.
  destruct (checked_node_readback_determines_the_exact_tag_and_fields _ _ _ _ _ _ _ _ _ _ _
    Hlayouts Hleft Hright) as [_ [H _]]. congruence.
Qed.

Theorem byte_metadata_readback_is_exact : forall codecs layouts ordinary arena root left right,
  CheckedLayouts ordinary layouts ->
  BytesAt codecs layouts arena root left -> BytesAt codecs layouts arena root right -> left = right.
Proof.
  intros codecs layouts ordinary arena root left right Hlayouts Hleft Hright.
  destruct (checked_node_readback_determines_the_exact_tag_and_fields _ _ _ _ _ _ _ _ _ _ _
    Hlayouts Hleft Hright) as [_ [_ H]]. congruence.
Qed.

Theorem source_slot_readback_preserves_both_identity_components :
  forall codecs layouts ordinary arena root left right,
  CheckedLayouts ordinary layouts ->
  SlotAt codecs layouts arena root left -> SlotAt codecs layouts arena root right -> left = right.
Proof.
  intros codecs layouts ordinary arena root left right Hlayouts Hleft Hright.
  inversion Hleft; inversion Hright; subst.
  match goal with Hfirst : QuoteNodeAt _ _ _ _ _ _ _, Hsecond : QuoteNodeAt _ _ _ _ _ _ _ |- _ =>
    destruct (checked_node_readback_determines_the_exact_tag_and_fields _ _ _ _ _ _ _ _ _ _ _
      Hlayouts Hfirst Hsecond) as [_ [_ Hfields]]; inversion Hfields; subst end.
  f_equal; eapply natural_metadata_readback_is_exact; eauto.
Qed.

Inductive TypedReference (reference : nat) : A.TypedField -> Prop :=
| reference_child : TypedReference reference (A.TypedChild reference)
| reference_sequence : forall references,
    In reference references -> TypedReference reference (A.TypedSequence references)
| reference_optional : TypedReference reference (A.TypedOptional (Some reference)).

Lemma typed_reference_survives_the_existing_field_adapter :
  forall codecs layout typed canonical reference,
  A.encode_typed_field codecs layout typed = Some canonical ->
  TypedReference reference typed -> In reference (C.field_refs canonical).
Proof.
  intros codecs layout typed canonical reference Hencode Hreference.
  destruct Hreference; destruct layout; simpl in Hencode; try discriminate;
    inversion Hencode; subst canonical; simpl; auto.
Qed.

Lemma ordered_field_adaptation_retains_every_witness_reference :
  forall codecs layouts typed canonical,
  A.encode_typed_fields codecs layouts typed = Some canonical ->
  forall field reference,
  In field typed -> TypedReference reference field -> In reference (C.fields_refs canonical).
Proof.
  intros codecs layouts. induction layouts as [|layout layouts IH];
    intros typed canonical Hencode field reference Hin Href.
  - destruct typed; simpl in Hencode; [contradiction|discriminate].
  - destruct typed as [|head tail]; [discriminate|]. simpl in Hencode.
    destruct (A.encode_typed_field codecs layout head) as [current|] eqn:Hhead; [|discriminate].
    destruct (A.encode_typed_fields codecs layouts tail) as [rest|] eqn:Htail; [|discriminate].
    inversion Hencode; subst canonical. simpl in Hin.
    change (In reference (C.field_refs current ++ C.fields_refs rest)).
    apply in_app_iff. destruct Hin as [<-|Hin].
    + left. eapply typed_reference_survives_the_existing_field_adapter; eauto.
    + right. eapply IH; eauto.
Qed.

Lemma node_readback_exposes_the_exact_encoded_fields :
  forall codecs layout canonical typed,
  A.decode_typed_node codecs layout canonical = Some typed ->
  A.encode_typed_fields codecs (A.adapter_fields layout) (A.typed_node_fields typed) =
    Some (C.node_fields canonical).
Proof.
  intros codecs layout canonical typed Hdecode.
  apply A.canonical_node_round_trip in Hdecode.
  unfold A.encode_typed_node, A.adapt_typed_node in Hdecode.
  destruct (A.adapt_typed_op codecs (A.adapter_operator layout) (A.typed_node_op typed))
    as [op|]; [|discriminate].
  destruct (A.encode_typed_fields codecs (A.adapter_fields layout) (A.typed_node_fields typed))
    as [fields|] eqn:Hfields; [|discriminate].
  inversion Hdecode; subst canonical. reflexivity.
Qed.

Theorem a_checked_node_reference_points_to_an_earlier_node :
  forall codecs layouts arena root tag coefficient fields field reference,
  C.well_formed_arena arena ->
  QuoteNodeAt codecs layouts arena root tag coefficient fields ->
  In field fields -> TypedReference reference field -> reference < root.
Proof.
  intros codecs layouts arena root tag coefficient fields field reference Hshape
    [canonical [Hlookup Hdecode]] Hin Hreference.
  pose proof (node_readback_exposes_the_exact_encoded_fields _ _ _ _ Hdecode) as Hfields.
  simpl in Hfields.
  assert (Hrefs : In reference (C.fields_refs (C.node_fields canonical))).
  { eapply ordered_field_adaptation_retains_every_witness_reference; eauto. }
  unfold C.well_formed_arena, C.well_formed_shape, C.arena_shape in Hshape.
  specialize (Hshape root (C.node_fields canonical)).
  rewrite nth_error_map, Hlookup in Hshape. simpl in Hshape.
  specialize (Hshape eq_refl). rewrite Forall_forall in Hshape. now apply Hshape.
Qed.

Lemma ordered_readback_is_unique : forall (X Y : Type) (relation : X -> Y -> Prop) roots left right,
  Forall2 relation roots left -> Forall2 relation roots right ->
  (forall root, In root roots -> forall a b, relation root a -> relation root b -> a = b) ->
  left = right.
Proof.
  intros X Y relation roots left right Hleft. revert right.
  induction Hleft; intros right Hright Hunique; inversion Hright; subst; [reflexivity|].
  f_equal.
  - eapply Hunique; [now left|eassumption|eassumption].
  - apply IHHleft; [eassumption|]. intros root Hin a b Ha Hb.
    eapply Hunique with (root := root); [now right|exact Ha|exact Hb].
Qed.

Theorem quoted_source_value_readback_is_unique :
  forall codecs layouts ordinary arena,
  CheckedLayouts ordinary layouts -> C.well_formed_arena arena ->
  forall root left right,
  LogicAt codecs layouts arena root left -> LogicAt codecs layouts arena root right -> left = right.
Proof.
  intros codecs layouts ordinary arena Hlayouts Hshape root.
  induction root using lt_wf_ind. intros left right Hleft Hright.
  inversion Hleft; inversion Hright; subst;
    match goal with Hfirst : QuoteNodeAt _ _ _ _ _ _ _, Hsecond : QuoteNodeAt _ _ _ _ _ _ _ |- _ =>
      destruct (checked_node_readback_determines_the_exact_tag_and_fields _ _ _ _ _ _ _ _ _ _ _
        Hlayouts Hfirst Hsecond) as [Htag [_ Hfields]]; try discriminate;
      inversion Hfields; subst end.
  - f_equal. eapply source_slot_readback_preserves_both_identity_components; eauto.
  - f_equal.
    + eapply natural_metadata_readback_is_exact; eauto.
    + eapply ordered_readback_is_unique; [eassumption|eassumption|].
      intros child Hchild a b Ha Hb. apply (H child); [|exact Ha|exact Hb].
      eapply a_checked_node_reference_points_to_an_earlier_node; [exact Hshape|eassumption| |].
      * simpl. now right; left.
      * now constructor.
Qed.

Theorem environment_entry_readback_preserves_slot_and_value :
  forall codecs layouts ordinary arena root left right,
  CheckedLayouts ordinary layouts -> C.well_formed_arena arena ->
  EnvironmentEntryAt codecs layouts arena root left ->
  EnvironmentEntryAt codecs layouts arena root right -> left = right.
Proof.
  intros codecs layouts ordinary arena root left right Hlayouts Hshape Hleft Hright.
  inversion Hleft; inversion Hright; subst.
  match goal with Hfirst : QuoteNodeAt _ _ _ _ _ _ _, Hsecond : QuoteNodeAt _ _ _ _ _ _ _ |- _ =>
    destruct (checked_node_readback_determines_the_exact_tag_and_fields _ _ _ _ _ _ _ _ _ _ _
      Hlayouts Hfirst Hsecond) as [_ [_ Hfields]]; inversion Hfields; subst end.
  f_equal.
  - eapply source_slot_readback_preserves_both_identity_components; eauto.
  - eapply quoted_source_value_readback_is_unique; eauto.
Qed.

Theorem environment_readback_retains_exact_order_and_duplicate_entries :
  forall codecs layouts ordinary arena root left right,
  CheckedLayouts ordinary layouts -> C.well_formed_arena arena ->
  EnvironmentAt codecs layouts arena root left -> EnvironmentAt codecs layouts arena root right -> left = right.
Proof.
  intros codecs layouts ordinary arena root left right Hlayouts Hshape Hleft Hright.
  inversion Hleft; inversion Hright; subst.
  match goal with Hfirst : QuoteNodeAt _ _ _ _ _ _ _, Hsecond : QuoteNodeAt _ _ _ _ _ _ _ |- _ =>
    destruct (checked_node_readback_determines_the_exact_tag_and_fields _ _ _ _ _ _ _ _ _ _ _
      Hlayouts Hfirst Hsecond) as [_ [_ Hfields]]; inversion Hfields; subst end.
  eapply ordered_readback_is_unique; [eassumption|eassumption|].
  intros. eapply environment_entry_readback_preserves_slot_and_value; eauto.
Qed.

Definition OptionalAt {T : Type} (relation : nat -> T -> Prop) root value :=
  match root, value with
  | None, None => True
  | Some reference, Some item => relation reference item
  | _, _ => False
  end.

Inductive OwnerAt codecs layouts arena : nat -> S.SourceOwner -> Prop :=
| owner_at : forall root language_root theory_root semantic_root cost_root language theory semantic cost,
    QuoteNodeAt codecs layouts arena root OwnerTag None
      [A.TypedChild language_root; A.TypedChild theory_root; A.TypedChild semantic_root; A.TypedOptional cost_root] ->
    BytesAt codecs layouts arena language_root language ->
    BytesAt codecs layouts arena theory_root theory ->
    BytesAt codecs layouts arena semantic_root semantic ->
    OptionalAt (BytesAt codecs layouts arena) cost_root cost ->
    OwnerAt codecs layouts arena root
      {| S.owner_language := language; S.owner_theory := theory;
         S.owner_semantic_image := semantic; S.owner_cost_image := cost |}.

Inductive ReferenceAt codecs layouts arena : nat -> S.RuleReference -> Prop :=
| rewrite_reference_at : forall root index_root index,
    QuoteNodeAt codecs layouts arena root RewriteReferenceTag None [A.TypedChild index_root] ->
    NaturalAt codecs layouts arena index_root index ->
    ReferenceAt codecs layouts arena root (S.RewriteRef index)
| equation_reference_at : forall root index_root index orientation,
    QuoteNodeAt codecs layouts arena root (EquationReferenceTag orientation) None [A.TypedChild index_root] ->
    NaturalAt codecs layouts arena index_root index ->
    ReferenceAt codecs layouts arena root (S.EquationRef index orientation).

Inductive JudgmentAtomAt codecs layouts arena : nat -> S.JudgmentAtom -> Prop :=
| judgment_atom_at : forall root judgment_root terms_roots judgment terms,
    QuoteNodeAt codecs layouts arena root JudgmentAtomTag None
      [A.TypedChild judgment_root; A.TypedSequence terms_roots] ->
    NaturalAt codecs layouts arena judgment_root judgment ->
    Forall2 (NaturalAt codecs layouts arena) terms_roots terms ->
    JudgmentAtomAt codecs layouts arena root
      {| S.judgment_id := judgment; S.judgment_terms := terms |}.

Inductive InvocationAt codecs layouts arena : nat -> I.IntrinsicInvocation -> Prop :=
| invocation_at : forall root opcode input_roots output_roots inputs outputs,
    QuoteNodeAt codecs layouts arena root (InvocationTag opcode) None
      [A.TypedSequence input_roots; A.TypedSequence output_roots] ->
    Forall2 (NaturalAt codecs layouts arena) input_roots inputs ->
    Forall2 (NaturalAt codecs layouts arena) output_roots outputs ->
    InvocationAt codecs layouts arena root
      {| I.invocation_opcode := opcode; I.invocation_inputs := inputs; I.invocation_outputs := outputs |}.

Lemma optional_readback_preserves_presence_and_contents :
  forall (T : Type) (relation : nat -> T -> Prop) root left right,
  OptionalAt relation root left -> OptionalAt relation root right ->
  (forall reference a b, relation reference a -> relation reference b -> a = b) -> left = right.
Proof.
  intros T relation root left right Hleft Hright Hunique.
  destruct root, left, right; simpl in *; try contradiction; [|reflexivity].
  f_equal. eapply Hunique; eauto.
Qed.

Theorem owner_metadata_readback_is_exact : forall codecs layouts ordinary arena root left right,
  CheckedLayouts ordinary layouts ->
  OwnerAt codecs layouts arena root left -> OwnerAt codecs layouts arena root right -> left = right.
Proof.
  intros codecs layouts ordinary arena root left right Hlayouts Hleft Hright.
  inversion Hleft; inversion Hright; subst.
  match goal with Hfirst : QuoteNodeAt _ _ _ _ _ _ _, Hsecond : QuoteNodeAt _ _ _ _ _ _ _ |- _ =>
    destruct (checked_node_readback_determines_the_exact_tag_and_fields _ _ _ _ _ _ _ _ _ _ _
      Hlayouts Hfirst Hsecond) as [_ [_ Hfields]]; inversion Hfields; subst end.
  f_equal; try (eapply byte_metadata_readback_is_exact; eauto).
  eapply optional_readback_preserves_presence_and_contents; [eassumption|eassumption|].
  intros. eapply byte_metadata_readback_is_exact; eauto.
Qed.

Theorem source_reference_readback_preserves_variant_orientation_and_index :
  forall codecs layouts ordinary arena root left right,
  CheckedLayouts ordinary layouts ->
  ReferenceAt codecs layouts arena root left -> ReferenceAt codecs layouts arena root right -> left = right.
Proof.
  intros codecs layouts ordinary arena root left right Hlayouts Hleft Hright.
  inversion Hleft; inversion Hright; subst;
    match goal with Hfirst : QuoteNodeAt _ _ _ _ _ _ _, Hsecond : QuoteNodeAt _ _ _ _ _ _ _ |- _ =>
      destruct (checked_node_readback_determines_the_exact_tag_and_fields _ _ _ _ _ _ _ _ _ _ _
        Hlayouts Hfirst Hsecond) as [Htag [_ Hfields]]; try discriminate;
      inversion Htag; inversion Hfields; subst end;
    f_equal; eapply natural_metadata_readback_is_exact; eauto.
Qed.

Theorem judgment_atom_readback_preserves_identity_and_ordered_terms :
  forall codecs layouts ordinary arena root left right,
  CheckedLayouts ordinary layouts ->
  JudgmentAtomAt codecs layouts arena root left -> JudgmentAtomAt codecs layouts arena root right -> left = right.
Proof.
  intros codecs layouts ordinary arena root left right Hlayouts Hleft Hright.
  inversion Hleft; inversion Hright; subst.
  match goal with Hfirst : QuoteNodeAt _ _ _ _ _ _ _, Hsecond : QuoteNodeAt _ _ _ _ _ _ _ |- _ =>
    destruct (checked_node_readback_determines_the_exact_tag_and_fields _ _ _ _ _ _ _ _ _ _ _
      Hlayouts Hfirst Hsecond) as [_ [_ Hfields]]; inversion Hfields; subst end.
  f_equal.
  - eapply natural_metadata_readback_is_exact; eauto.
  - eapply ordered_readback_is_unique; [eassumption|eassumption|].
    intros. eapply natural_metadata_readback_is_exact; eauto.
Qed.

Theorem intrinsic_invocation_readback_preserves_opcode_and_ordered_slots :
  forall codecs layouts ordinary arena root left right,
  CheckedLayouts ordinary layouts ->
  InvocationAt codecs layouts arena root left -> InvocationAt codecs layouts arena root right -> left = right.
Proof.
  intros codecs layouts ordinary arena root left right Hlayouts Hleft Hright.
  inversion Hleft; inversion Hright; subst.
  match goal with Hfirst : QuoteNodeAt _ _ _ _ _ _ _, Hsecond : QuoteNodeAt _ _ _ _ _ _ _ |- _ =>
    destruct (checked_node_readback_determines_the_exact_tag_and_fields _ _ _ _ _ _ _ _ _ _ _
      Hlayouts Hfirst Hsecond) as [Htag [_ Hfields]]; inversion Htag; inversion Hfields; subst end.
  f_equal; eapply ordered_readback_is_unique; try eassumption;
    intros; eapply natural_metadata_readback_is_exact; eauto.
Qed.

Inductive RuleAt codecs layouts arena : nat -> E.RuleWitness -> Prop :=
| rule_at : forall root owner_root reference_root activation_root input_root initial_root final_root
    output_root grade_root children_root owner reference activation input initial final output grade children,
    QuoteNodeAt codecs layouts arena root RuleTag None
      [A.TypedChild owner_root; A.TypedChild reference_root; A.TypedChild activation_root;
       A.TypedChild input_root; A.TypedChild initial_root; A.TypedChild final_root;
       A.TypedChild output_root; A.TypedOptional grade_root; A.TypedChild children_root] ->
    OwnerAt codecs layouts arena owner_root owner ->
    ReferenceAt codecs layouts arena reference_root reference ->
    NaturalAt codecs layouts arena activation_root activation ->
    LogicAt codecs layouts arena input_root input ->
    EnvironmentAt codecs layouts arena initial_root initial ->
    EnvironmentAt codecs layouts arena final_root final ->
    LogicAt codecs layouts arena output_root output ->
    OptionalAt (LogicAt codecs layouts arena) grade_root grade ->
    OrderedAt codecs layouts arena children_root children ->
    RuleAt codecs layouts arena root
      (E.rule_witness owner reference activation input initial final output grade children)
with PremiseAt codecs layouts arena : nat -> E.PremiseWitness -> Prop :=
| freshness_at : forall root variable_root target_root variable target,
    QuoteNodeAt codecs layouts arena root FreshnessTag None
      [A.TypedChild variable_root; A.TypedChild target_root] ->
    LogicAt codecs layouts arena variable_root variable ->
    LogicAt codecs layouts arena target_root target ->
    PremiseAt codecs layouts arena root (E.freshness_witness variable target)
| transition_at : forall root child_root child,
    QuoteNodeAt codecs layouts arena root TransitionTag None [A.TypedChild child_root] ->
    RuleAt codecs layouts arena child_root child ->
    PremiseAt codecs layouts arena root (E.transition_witness child)
| judgment_at : forall root argument_roots child_root arguments child,
    QuoteNodeAt codecs layouts arena root JudgmentTag None [A.TypedSequence argument_roots; A.TypedChild child_root] ->
    Forall2 (LogicAt codecs layouts arena) argument_roots arguments ->
    HornAt codecs layouts arena child_root child ->
    PremiseAt codecs layouts arena root (E.judgment_witness arguments child)
| forall_at : forall root collection_root children_root collection children,
    QuoteNodeAt codecs layouts arena root ForAllTag None [A.TypedChild collection_root; A.TypedChild children_root] ->
    LogicAt codecs layouts arena collection_root collection ->
    ElementsAt codecs layouts arena children_root children ->
    PremiseAt codecs layouts arena root (E.forall_witness collection children)
| intrinsic_at : forall root invocation_root input_roots output_roots invocation inputs outputs,
    QuoteNodeAt codecs layouts arena root IntrinsicTag None
      [A.TypedChild invocation_root; A.TypedSequence input_roots; A.TypedSequence output_roots] ->
    InvocationAt codecs layouts arena invocation_root invocation ->
    Forall2 (LogicAt codecs layouts arena) input_roots inputs ->
    Forall2 (LogicAt codecs layouts arena) output_roots outputs ->
    PremiseAt codecs layouts arena root (E.intrinsic_witness invocation inputs outputs)
| guard_at : forall root payload_root commitment_root payload commitment,
    QuoteNodeAt codecs layouts arena root GuardTag None [A.TypedChild payload_root; A.TypedChild commitment_root] ->
    BytesAt codecs layouts arena payload_root payload ->
    BytesAt codecs layouts arena commitment_root commitment ->
    PremiseAt codecs layouts arena root (E.guard_witness payload commitment)
with OrderedAt codecs layouts arena : nat -> E.OrderedWitness -> Prop :=
| ordered_nil_at : forall root environment_root environment,
    QuoteNodeAt codecs layouts arena root OrderedNilTag None [A.TypedChild environment_root] ->
    EnvironmentAt codecs layouts arena environment_root environment ->
    OrderedAt codecs layouts arena root (E.ordered_nil environment)
| ordered_cons_at : forall root premise_root initial_root middle_root child_root rest_root
    premise initial middle child rest,
    QuoteNodeAt codecs layouts arena root OrderedConsTag None
      [A.TypedChild premise_root; A.TypedChild initial_root; A.TypedChild middle_root;
       A.TypedChild child_root; A.TypedChild rest_root] ->
    NaturalAt codecs layouts arena premise_root premise ->
    EnvironmentAt codecs layouts arena initial_root initial ->
    EnvironmentAt codecs layouts arena middle_root middle ->
    PremiseAt codecs layouts arena child_root child ->
    OrderedAt codecs layouts arena rest_root rest ->
    OrderedAt codecs layouts arena root (E.ordered_cons premise initial middle child rest)
with ElementsAt codecs layouts arena : nat -> E.ElementsWitness -> Prop :=
| elements_nil_at : forall root,
    QuoteNodeAt codecs layouts arena root ElementsNilTag None [] ->
    ElementsAt codecs layouts arena root E.elements_nil
| elements_cons_at : forall root element_root private_root child_root rest_root element private child rest,
    QuoteNodeAt codecs layouts arena root ElementsConsTag None
      [A.TypedChild element_root; A.TypedChild private_root; A.TypedChild child_root; A.TypedChild rest_root] ->
    LogicAt codecs layouts arena element_root element ->
    EnvironmentAt codecs layouts arena private_root private ->
    PremiseAt codecs layouts arena child_root child ->
    ElementsAt codecs layouts arena rest_root rest ->
    ElementsAt codecs layouts arena root (E.elements_cons element private child rest)
with HornAt codecs layouts arena : nat -> E.HornWitness -> Prop :=
| horn_at : forall root owner_root index_root activation_root environment_root argument_roots children_root
    owner index activation environment arguments children,
    QuoteNodeAt codecs layouts arena root HornTag None
      [A.TypedChild owner_root; A.TypedChild index_root; A.TypedChild activation_root;
       A.TypedChild environment_root; A.TypedSequence argument_roots; A.TypedChild children_root] ->
    OwnerAt codecs layouts arena owner_root owner ->
    NaturalAt codecs layouts arena index_root index ->
    NaturalAt codecs layouts arena activation_root activation ->
    EnvironmentAt codecs layouts arena environment_root environment ->
    Forall2 (LogicAt codecs layouts arena) argument_roots arguments ->
    GoalsAt codecs layouts arena children_root children ->
    HornAt codecs layouts arena root (E.horn_witness owner index activation environment arguments children)
with GoalsAt codecs layouts arena : nat -> E.GoalsWitness -> Prop :=
| goals_nil_at : forall root,
    QuoteNodeAt codecs layouts arena root GoalsNilTag None [] ->
    GoalsAt codecs layouts arena root E.goals_nil
| goals_cons_at : forall root atom_root argument_roots child_root rest_root atom arguments child rest,
    QuoteNodeAt codecs layouts arena root GoalsConsTag None
      [A.TypedChild atom_root; A.TypedSequence argument_roots; A.TypedChild child_root; A.TypedChild rest_root] ->
    JudgmentAtomAt codecs layouts arena atom_root atom ->
    Forall2 (LogicAt codecs layouts arena) argument_roots arguments ->
    HornAt codecs layouts arena child_root child ->
    GoalsAt codecs layouts arena rest_root rest ->
    GoalsAt codecs layouts arena root (E.goals_cons atom arguments child rest).

Scheme RuleAt_mut := Induction for RuleAt Sort Prop
with PremiseAt_mut := Induction for PremiseAt Sort Prop
with OrderedAt_mut := Induction for OrderedAt Sort Prop
with ElementsAt_mut := Induction for ElementsAt Sort Prop
with HornAt_mut := Induction for HornAt Sort Prop
with GoalsAt_mut := Induction for GoalsAt Sort Prop.
Combined Scheme WitnessReadback_mutual from RuleAt_mut, PremiseAt_mut,
  OrderedAt_mut, ElementsAt_mut, HornAt_mut, GoalsAt_mut.

Theorem complete_witness_readback_is_unique : forall codecs layouts ordinary arena,
  CheckedLayouts ordinary layouts -> C.well_formed_arena arena ->
  (forall root left, RuleAt codecs layouts arena root left ->
    forall right, RuleAt codecs layouts arena root right -> left = right) /\
  (forall root left, PremiseAt codecs layouts arena root left ->
    forall right, PremiseAt codecs layouts arena root right -> left = right) /\
  (forall root left, OrderedAt codecs layouts arena root left ->
    forall right, OrderedAt codecs layouts arena root right -> left = right) /\
  (forall root left, ElementsAt codecs layouts arena root left ->
    forall right, ElementsAt codecs layouts arena root right -> left = right) /\
  (forall root left, HornAt codecs layouts arena root left ->
    forall right, HornAt codecs layouts arena root right -> left = right) /\
  (forall root left, GoalsAt codecs layouts arena root left ->
    forall right, GoalsAt codecs layouts arena root right -> left = right).
Proof.
  intros codecs layouts ordinary arena Hlayouts Hshape.
  apply WitnessReadback_mutual; intros;
    match goal with
    | Hother : RuleAt _ _ _ _ ?right |- _ = ?right => inversion Hother; subst
    | Hother : PremiseAt _ _ _ _ ?right |- _ = ?right => inversion Hother; subst
    | Hother : OrderedAt _ _ _ _ ?right |- _ = ?right => inversion Hother; subst
    | Hother : ElementsAt _ _ _ _ ?right |- _ = ?right => inversion Hother; subst
    | Hother : HornAt _ _ _ _ ?right |- _ = ?right => inversion Hother; subst
    | Hother : GoalsAt _ _ _ _ ?right |- _ = ?right => inversion Hother; subst
    end;
    match goal with Hfirst : QuoteNodeAt _ _ _ _ _ _ _, Hsecond : QuoteNodeAt _ _ _ _ _ _ _ |- _ =>
      destruct (checked_node_readback_determines_the_exact_tag_and_fields _ _ _ _ _ _ _ _ _ _ _
        Hlayouts Hfirst Hsecond) as [Htag [_ Hfields]]; try discriminate;
      inversion Hfields; subst end;
    f_equal; try reflexivity;
    try solve [eauto using owner_metadata_readback_is_exact,
      source_reference_readback_preserves_variant_orientation_and_index,
      natural_metadata_readback_is_exact, quoted_source_value_readback_is_unique,
      environment_readback_retains_exact_order_and_duplicate_entries,
      byte_metadata_readback_is_exact, judgment_atom_readback_preserves_identity_and_ordered_terms,
      intrinsic_invocation_readback_preserves_opcode_and_ordered_slots];
    try solve [eapply optional_readback_preserves_presence_and_contents; [eassumption|eassumption|];
      intros; eapply quoted_source_value_readback_is_unique; eauto];
    try solve [eapply ordered_readback_is_unique; [eassumption|eassumption|];
      intros; eapply quoted_source_value_readback_is_unique; eauto].
Qed.

Theorem a_recovered_rule_witness_preserves_every_value_occurrence :
  forall codecs layouts ordinary arena root left right,
  CheckedLayouts ordinary layouts -> C.well_formed_arena arena ->
  RuleAt codecs layouts arena root left -> RuleAt codecs layouts arena root right ->
  E.rule_values left = E.rule_values right /\
  forall value, E.ValueOccurrence value (E.RuleView left) <-> E.ValueOccurrence value (E.RuleView right).
Proof.
  intros codecs layouts ordinary arena root left right Hlayouts Hshape Hleft Hright.
  pose proof (proj1 (complete_witness_readback_is_unique _ _ _ _ Hlayouts Hshape)
    _ _ Hleft _ Hright) as Heq. now subst right.
Qed.

Inductive WitnessField : A.TypedField -> Prop :=
| witness_child : forall reference, WitnessField (A.TypedChild reference)
| witness_sequence : forall references, WitnessField (A.TypedSequence references)
| witness_optional : forall reference, WitnessField (A.TypedOptional reference)
| witness_bytes : forall bytes, WitnessField (A.TypedBytes bytes).

Definition FieldsFit base fields :=
  Forall (fun field => WitnessField field /\ forall reference,
    TypedReference reference field -> reference < base) fields.

Lemma encoded_witness_fields_have_no_unlisted_references :
  forall codecs layout typed canonical,
  A.encode_typed_field codecs layout typed = Some canonical -> WitnessField typed ->
  forall reference, In reference (C.field_refs canonical) -> TypedReference reference typed.
Proof.
  intros codecs layout typed canonical Hencode Hfield reference Hreference.
  destruct Hfield; destruct layout; simpl in Hencode; try discriminate;
    inversion Hencode; subst canonical; simpl in Hreference; try contradiction.
  - destruct Hreference as [<-|[]]. constructor.
  - now constructor.
  - destruct reference0; simpl in Hreference; [|contradiction].
    destruct Hreference as [<-|[]]. constructor.
Qed.

Lemma encoded_field_list_preserves_backward_reference_bounds :
  forall codecs layouts typed canonical base,
  A.encode_typed_fields codecs layouts typed = Some canonical -> FieldsFit base typed ->
  Forall (fun reference => reference < base) (C.fields_refs canonical).
Proof.
  intros codecs layouts. induction layouts as [|layout layouts IH];
    intros typed canonical base Hencode Hfit.
  - destruct typed; simpl in Hencode; [|discriminate]. inversion Hencode; subst. constructor.
  - destruct typed as [|field rest]; [discriminate|]. simpl in Hencode.
    destruct (A.encode_typed_field codecs layout field) as [head|] eqn:Hfield; [|discriminate].
    destruct (A.encode_typed_fields codecs layouts rest) as [tail|] eqn:Hrest; [|discriminate].
    inversion Hencode; subst canonical. inversion Hfit; subst.
    change (Forall (fun reference => reference < base) (C.field_refs head ++ C.fields_refs tail)).
    apply Forall_app. split.
    + apply Forall_forall. intros reference Hin.
      match goal with Hhead : WitnessField field /\ _ |- _ => destruct Hhead as [Hkind Hbound] end.
      apply Hbound. eapply encoded_witness_fields_have_no_unlisted_references; eauto.
    + eapply IH; eauto.
Qed.

Lemma appending_one_backward_node_preserves_arena_validity : forall (arena : C.CoreArena) node,
  C.well_formed_arena arena ->
  Forall (fun reference => reference < length arena) (C.fields_refs (C.node_fields node)) ->
  C.well_formed_arena (arena ++ [node]).
Proof.
  intros arena node Hprefix Hnode.
  unfold C.well_formed_arena, C.well_formed_shape, C.arena_shape in *.
  intros index fields Hlookup. rewrite map_app in Hlookup. simpl in Hlookup.
  destruct (Nat.lt_ge_cases index (length arena)) as [Hbefore|Hafter].
  - rewrite nth_error_app1 in Hlookup; [now apply Hprefix|now rewrite length_map].
  - rewrite nth_error_app2 in Hlookup; [|rewrite length_map; lia].
    rewrite length_map in Hlookup.
    destruct (index - length arena) eqn:Hoffset.
    + simpl in Hlookup. inversion Hlookup; subst fields.
      assert (index = length arena) by lia. now subst index.
    + destruct n; discriminate.
Qed.

Definition append_node codecs (layouts : LayoutAssignment) arena tag coefficient fields :=
  match A.encode_typed_node codecs (layouts tag)
    (A.typed_node (typed_operator (layouts tag) coefficient) fields) with
  | None => None
  | Some canonical => Some (arena ++ [canonical], length arena)
  end.

Theorem successful_node_construction_preserves_the_prefix_and_exact_readback :
  forall codecs layouts arena tag coefficient fields output root,
  append_node codecs layouts arena tag coefficient fields = Some (output, root) ->
  exists canonical,
    output = arena ++ [canonical] /\ root = length arena /\
    QuoteNodeAt codecs layouts output root tag coefficient fields.
Proof.
  intros codecs layouts arena tag coefficient fields output root Happend.
  unfold append_node in Happend.
  destruct (A.encode_typed_node codecs (layouts tag)
    (A.typed_node (typed_operator (layouts tag) coefficient) fields)) as [canonical|] eqn:Hencode;
    [|discriminate].
  inversion Happend; subst output root. exists canonical. split; [reflexivity|].
  split; [reflexivity|]. exists canonical. split.
  - rewrite nth_error_app2; [|lia]. rewrite Nat.sub_diag. reflexivity.
  - now apply A.typed_node_round_trip.
Qed.

Theorem successful_node_construction_preserves_backward_references :
  forall codecs layouts arena tag coefficient fields output root,
  C.well_formed_arena arena -> FieldsFit (length arena) fields ->
  append_node codecs layouts arena tag coefficient fields = Some (output, root) ->
  C.well_formed_arena output.
Proof.
  intros codecs layouts arena tag coefficient fields output root Hshape Hfit Happend.
  destruct (successful_node_construction_preserves_the_prefix_and_exact_readback
    _ _ _ _ _ _ _ _ Happend) as [canonical [Houtput [Hroot Hreadback]]].
  subst output root. apply appending_one_backward_node_preserves_arena_validity; [exact Hshape|].
  destruct Hreadback as [found [Hfound Hdecode]].
  rewrite nth_error_app2 in Hfound; [|lia]. rewrite Nat.sub_diag in Hfound.
  simpl in Hfound. inversion Hfound; subst found.
  pose proof (node_readback_exposes_the_exact_encoded_fields _ _ _ _ Hdecode) as Hfields.
  simpl in Hfields. eapply encoded_field_list_preserves_backward_reference_bounds; eauto.
Qed.

Theorem failed_node_encoding_publishes_no_partial_node :
  forall codecs layouts arena tag coefficient fields,
  A.encode_typed_node codecs (layouts tag)
    (A.typed_node (typed_operator (layouts tag) coefficient) fields) = None ->
  append_node codecs layouts arena tag coefficient fields = None.
Proof.
  intros. unfold append_node. now rewrite H.
Qed.

Definition PrefixStable {T : Type} (relation : C.CoreArena -> nat -> T -> Prop) :=
  forall arena suffix root value,
    relation arena root value -> relation (arena ++ suffix) root value.

Lemma quoted_node_readback_is_prefix_stable : forall codecs layouts arena suffix root tag coefficient fields,
  QuoteNodeAt codecs layouts arena root tag coefficient fields ->
  QuoteNodeAt codecs layouts (arena ++ suffix) root tag coefficient fields.
Proof.
  intros. eapply node_readback_preserves_an_existing_arena_prefix; eassumption.
Qed.

Lemma natural_readback_is_prefix_stable : forall codecs layouts,
  forall arena suffix root value,
    NaturalAt codecs layouts arena root value ->
    NaturalAt codecs layouts (arena ++ suffix) root value.
Proof.
  intros codecs layouts arena suffix root value Hread.
  eapply node_readback_preserves_an_existing_arena_prefix; eassumption.
Qed.

Lemma bytes_readback_is_prefix_stable : forall codecs layouts,
  forall arena suffix root value,
    BytesAt codecs layouts arena root value ->
    BytesAt codecs layouts (arena ++ suffix) root value.
Proof.
  intros codecs layouts arena suffix root value Hread.
  eapply node_readback_preserves_an_existing_arena_prefix; eassumption.
Qed.

Lemma slot_readback_is_prefix_stable : forall codecs layouts,
  forall arena suffix root value,
    SlotAt codecs layouts arena root value ->
    SlotAt codecs layouts (arena ++ suffix) root value.
Proof.
  intros codecs layouts arena suffix root value Hread. inversion Hread; subst.
  econstructor; eauto using quoted_node_readback_is_prefix_stable,
    natural_readback_is_prefix_stable.
Qed.

Lemma source_value_deep_induction : forall (predicate : K.LogicTerm -> Prop),
  (forall slot, predicate (K.LogicVariable slot)) ->
  (forall operator arguments, Forall predicate arguments ->
    predicate (K.LogicApplication operator arguments)) ->
  forall value, predicate value.
Proof.
  intros predicate Hvariable Happlication. fix IH 1. intros [slot|operator arguments].
  - apply Hvariable.
  - apply Happlication. induction arguments as [|head tail IHtail]; constructor; auto.
Qed.

Lemma ordered_readback_transfers_by_value : forall (T : Type)
  (before after : nat -> T -> Prop) values roots,
  Forall (fun value => forall root, before root value -> after root value) values ->
  Forall2 before roots values -> Forall2 after roots values.
Proof.
  intros T before after values roots Htransfer Hread.
  induction Hread; inversion Htransfer; subst; constructor; auto.
Qed.

Lemma source_value_readback_is_prefix_stable : forall codecs layouts,
  forall arena suffix root value,
    LogicAt codecs layouts arena root value ->
    LogicAt codecs layouts (arena ++ suffix) root value.
Proof.
  intros codecs layouts arena suffix root value. revert root.
  induction value using source_value_deep_induction; intros root Hread; inversion Hread; subst.
  - econstructor; eauto using quoted_node_readback_is_prefix_stable,
      slot_readback_is_prefix_stable.
  - econstructor; eauto using quoted_node_readback_is_prefix_stable,
      natural_readback_is_prefix_stable, ordered_readback_transfers_by_value.
Qed.

Lemma environment_entry_readback_is_prefix_stable : forall codecs layouts,
  forall arena suffix root value,
    EnvironmentEntryAt codecs layouts arena root value ->
    EnvironmentEntryAt codecs layouts (arena ++ suffix) root value.
Proof.
  intros codecs layouts arena suffix root value Hread. inversion Hread; subst.
  econstructor; eauto using quoted_node_readback_is_prefix_stable,
    slot_readback_is_prefix_stable, source_value_readback_is_prefix_stable.
Qed.

Lemma environment_readback_is_prefix_stable : forall codecs layouts,
  forall arena suffix root value,
    EnvironmentAt codecs layouts arena root value ->
    EnvironmentAt codecs layouts (arena ++ suffix) root value.
Proof.
  intros codecs layouts arena suffix root value Hread. inversion Hread; subst.
  econstructor; [eapply node_readback_preserves_an_existing_arena_prefix; eassumption|].
  eapply Forall2_impl; [|eassumption]. intros.
  eapply environment_entry_readback_is_prefix_stable; eassumption.
Qed.

Lemma optional_readback_transfers : forall (T : Type) (before after : nat -> T -> Prop) root value,
  (forall root value, before root value -> after root value) ->
  OptionalAt before root value -> OptionalAt after root value.
Proof.
  intros T before after root value Htransfer Hread.
  destruct root, value; simpl in *; auto.
Qed.

Lemma owner_readback_is_prefix_stable : forall codecs layouts,
  forall arena suffix root value,
    OwnerAt codecs layouts arena root value ->
    OwnerAt codecs layouts (arena ++ suffix) root value.
Proof.
  intros codecs layouts arena suffix root value Hread. inversion Hread; subst.
  econstructor; eauto using quoted_node_readback_is_prefix_stable,
    bytes_readback_is_prefix_stable.
  eapply optional_readback_transfers; [|eassumption]. intros.
  eapply bytes_readback_is_prefix_stable; eassumption.
Qed.

Lemma reference_readback_is_prefix_stable : forall codecs layouts,
  forall arena suffix root value,
    ReferenceAt codecs layouts arena root value ->
    ReferenceAt codecs layouts (arena ++ suffix) root value.
Proof.
  intros codecs layouts arena suffix root value Hread. inversion Hread; subst;
    econstructor; eauto using quoted_node_readback_is_prefix_stable,
      natural_readback_is_prefix_stable.
Qed.

Lemma judgment_atom_readback_is_prefix_stable : forall codecs layouts,
  forall arena suffix root value,
    JudgmentAtomAt codecs layouts arena root value ->
    JudgmentAtomAt codecs layouts (arena ++ suffix) root value.
Proof.
  intros codecs layouts arena suffix root value Hread. inversion Hread; subst.
  econstructor; eauto using quoted_node_readback_is_prefix_stable,
    natural_readback_is_prefix_stable.
  eapply Forall2_impl; [|eassumption]. intros. eapply natural_readback_is_prefix_stable; eassumption.
Qed.

Lemma invocation_readback_is_prefix_stable : forall codecs layouts,
  forall arena suffix root value,
    InvocationAt codecs layouts arena root value ->
    InvocationAt codecs layouts (arena ++ suffix) root value.
Proof.
  intros codecs layouts arena suffix root value Hread. inversion Hread; subst.
  econstructor; [eapply node_readback_preserves_an_existing_arena_prefix; eassumption| |];
    eapply Forall2_impl; [|eassumption| |eassumption]; intros;
    eapply natural_readback_is_prefix_stable; eassumption.
Qed.

Theorem complete_witness_readback_is_prefix_stable : forall codecs layouts,
  PrefixStable (RuleAt codecs layouts) /\
  PrefixStable (PremiseAt codecs layouts) /\
  PrefixStable (OrderedAt codecs layouts) /\
  PrefixStable (ElementsAt codecs layouts) /\
  PrefixStable (HornAt codecs layouts) /\
  forall arena suffix root value,
    GoalsAt codecs layouts arena root value ->
    GoalsAt codecs layouts (arena ++ suffix) root value.
Proof.
  intros codecs layouts.
  assert (Hmutual : forall arena,
    (forall root value, RuleAt codecs layouts arena root value ->
      forall suffix, RuleAt codecs layouts (arena ++ suffix) root value) /\
    (forall root value, PremiseAt codecs layouts arena root value ->
      forall suffix, PremiseAt codecs layouts (arena ++ suffix) root value) /\
    (forall root value, OrderedAt codecs layouts arena root value ->
      forall suffix, OrderedAt codecs layouts (arena ++ suffix) root value) /\
    (forall root value, ElementsAt codecs layouts arena root value ->
      forall suffix, ElementsAt codecs layouts (arena ++ suffix) root value) /\
    (forall root value, HornAt codecs layouts arena root value ->
      forall suffix, HornAt codecs layouts (arena ++ suffix) root value) /\
    (forall root value, GoalsAt codecs layouts arena root value ->
      forall suffix, GoalsAt codecs layouts (arena ++ suffix) root value)).
  { intro arena. apply WitnessReadback_mutual; intros; econstructor;
      try solve [eauto using quoted_node_readback_is_prefix_stable,
        natural_readback_is_prefix_stable, bytes_readback_is_prefix_stable,
        source_value_readback_is_prefix_stable, environment_readback_is_prefix_stable,
        owner_readback_is_prefix_stable, reference_readback_is_prefix_stable,
        judgment_atom_readback_is_prefix_stable, invocation_readback_is_prefix_stable];
      try solve [eapply optional_readback_transfers; [|eassumption]; intros;
        eapply source_value_readback_is_prefix_stable; eassumption];
      try solve [eapply Forall2_impl; [|eassumption]; intros;
        eapply source_value_readback_is_prefix_stable; eassumption]. }
  unfold PrefixStable. repeat split; intros; destruct (Hmutual arena) as [? [? [? [? [? ?]]]]]; eauto.
Qed.

Definition ArenaExtension (prefix output : C.CoreArena) :=
  exists suffix, output = prefix ++ suffix.

Lemma arena_extension_preserves_length : forall prefix output,
  ArenaExtension prefix output -> length prefix <= length output.
Proof.
  intros prefix output [suffix ->]. rewrite length_app. lia.
Qed.

Lemma arena_extension_is_reflexive : forall arena, ArenaExtension arena arena.
Proof.
  intro arena. exists []. now rewrite app_nil_r.
Qed.

Lemma arena_extension_is_transitive : forall initial middle final,
  ArenaExtension initial middle -> ArenaExtension middle final -> ArenaExtension initial final.
Proof.
  intros initial middle final [left ->] [right ->]. exists (left ++ right).
  now rewrite app_assoc.
Qed.

Lemma prefix_stability_preserves_readback_under_extension : forall (T : Type)
  (relation : C.CoreArena -> nat -> T -> Prop) prefix output root value,
  PrefixStable relation -> ArenaExtension prefix output ->
  relation prefix root value -> relation output root value.
Proof.
  intros T relation prefix output root value Hstable [suffix ->] Hread.
  now apply Hstable.
Qed.

Lemma existing_adapter_materialization_preserves_item_concatenation : forall codecs left right,
  A.materialize_adapter_items codecs (left ++ right) =
    match A.materialize_adapter_items codecs left with
    | None => None
    | Some prefix => option_map (fun suffix => prefix ++ suffix)
        (A.materialize_adapter_items codecs right)
    end.
Proof.
  intros codecs left. induction left as [|[layout typed] rest IH]; intro right; cbn.
  - destruct (A.materialize_adapter_items codecs right); reflexivity.
  - rewrite IH. destruct (A.encode_typed_node codecs layout typed);
      destruct (A.materialize_adapter_items codecs rest);
      destruct (A.materialize_adapter_items codecs right); reflexivity.
Qed.

Definition AdapterExtension codecs (prefix output : C.CoreArena) :=
  exists suffix items, output = prefix ++ suffix /\
    A.materialize_adapter_items codecs items = Some suffix.

Lemma adapter_extension_preserves_the_arena_prefix : forall codecs prefix output,
  AdapterExtension codecs prefix output -> ArenaExtension prefix output.
Proof.
  intros codecs prefix output [suffix [items [Hprefix Hmaterialize]]]. now exists suffix.
Qed.

Lemma adapter_extension_preserves_length : forall codecs prefix output,
  AdapterExtension codecs prefix output -> length prefix <= length output.
Proof.
  intros. eapply arena_extension_preserves_length.
  eapply adapter_extension_preserves_the_arena_prefix; eassumption.
Qed.

Lemma adapter_extension_is_reflexive : forall codecs arena, AdapterExtension codecs arena arena.
Proof.
  intros codecs arena. exists [], []. split; [now rewrite app_nil_r|reflexivity].
Qed.

Lemma adapter_extension_is_transitive : forall codecs initial middle final,
  AdapterExtension codecs initial middle -> AdapterExtension codecs middle final ->
  AdapterExtension codecs initial final.
Proof.
  intros codecs initial middle final [left [left_items [Hleft Hleft_items]]]
    [right [right_items [Hright Hright_items]]]. subst middle final.
  exists (left ++ right), (left_items ++ right_items). split; [now rewrite app_assoc|].
  rewrite existing_adapter_materialization_preserves_item_concatenation,
    Hleft_items, Hright_items. reflexivity.
Qed.

Lemma adapter_extension_preserves_readback : forall (T : Type)
  (relation : C.CoreArena -> nat -> T -> Prop) codecs prefix output root value,
  PrefixStable relation -> AdapterExtension codecs prefix output ->
  relation prefix root value -> relation output root value.
Proof.
  intros T relation codecs prefix output root value Hstable Hextension Hread.
  eapply prefix_stability_preserves_readback_under_extension; [exact Hstable| |exact Hread].
  eapply adapter_extension_preserves_the_arena_prefix; eassumption.
Qed.

Definition Constructible (codecs : A.CodecEnvironment) {T : Type} (relation : C.CoreArena -> nat -> T -> Prop) value :=
  forall arena, C.well_formed_arena arena ->
  exists output root,
    AdapterExtension codecs arena output /\ C.well_formed_arena output /\
    length arena <= root /\ root < length output /\ relation output root value.

Definition RosterConstructible (codecs : A.CodecEnvironment) {T : Type} (relation : C.CoreArena -> nat -> T -> Prop) values :=
  forall arena, C.well_formed_arena arena ->
  exists output roots,
    AdapterExtension codecs arena output /\ C.well_formed_arena output /\
    Forall (fun root => length arena <= root /\ root < length output) roots /\
    Forall2 (relation output) roots values.

Definition OptionalConstructible (codecs : A.CodecEnvironment) {T : Type} (relation : C.CoreArena -> nat -> T -> Prop) value :=
  forall arena, C.well_formed_arena arena ->
  exists output root,
    AdapterExtension codecs arena output /\ C.well_formed_arena output /\
    (forall reference, root = Some reference -> length arena <= reference /\ reference < length output) /\
    OptionalAt (relation output) root value.

Theorem every_constructed_root_belongs_to_a_nonempty_suffix : forall (codecs : A.CodecEnvironment) (T : Type)
  (relation : C.CoreArena -> nat -> T -> Prop) value,
  Constructible codecs relation value -> forall arena, C.well_formed_arena arena ->
  exists suffix root,
    suffix <> [] /\ length arena <= root /\ root < length (arena ++ suffix) /\
    C.well_formed_arena (arena ++ suffix) /\ relation (arena ++ suffix) root value.
Proof.
  intros codecs T relation value Hconstruct arena Hshape.
  destruct (Hconstruct arena Hshape) as [output [root [[suffix [items [Heq Hitems]]] [Hvalid [Hlower [Hupper Hread]]]]]].
  subst output. exists suffix, root. split.
  - intro Heq. subst suffix. rewrite app_nil_r in Hupper. lia.
  - auto.
Qed.

Theorem ordered_construction_preserves_each_root_and_duplicate_position :
  forall (codecs : A.CodecEnvironment) (T : Type) (relation : C.CoreArena -> nat -> T -> Prop) values,
  PrefixStable relation -> Forall (Constructible codecs relation) values -> RosterConstructible codecs relation values.
Proof.
  intros codecs T relation values Hstable Hconstruct. induction Hconstruct as [|value values Hhead Htail IH].
  - intros arena Hshape. exists arena, []. repeat split; auto using adapter_extension_is_reflexive; constructor.
  - intros arena Hshape.
    destruct (Hhead arena Hshape) as [middle [root [Hfirst [Hmiddle [Hlower [Hupper Hread]]]]]].
    destruct (IH middle Hmiddle) as [output [roots [Hrest [Houtput [Hbounds Hreads]]]]].
    exists output, (root :: roots). split.
    + eapply adapter_extension_is_transitive; eauto.
    + split; [exact Houtput|]. split.
      * constructor.
        -- pose proof (adapter_extension_preserves_length _ _ _ Hrest). lia.
        -- eapply Forall_impl; [|exact Hbounds]. intros reference [Hlo Hhi].
           pose proof (adapter_extension_preserves_length _ _ _ Hfirst). lia.
      * constructor; [|exact Hreads].
        eapply adapter_extension_preserves_readback; eauto.
Qed.

Theorem optional_construction_preserves_absence_without_allocation :
  forall (codecs : A.CodecEnvironment) (T : Type) (relation : C.CoreArena -> nat -> T -> Prop) value,
  (forall item, value = Some item -> Constructible codecs relation item) ->
  OptionalConstructible codecs relation value.
Proof.
  intros codecs T relation [value|] Hconstruct arena Hshape.
  - destruct (Hconstruct value eq_refl arena Hshape)
      as [output [root [Hprefix [Houtput [Hlower [Hupper Hread]]]]]].
    exists output, (Some root). split; [exact Hprefix|]. split; [exact Houtput|]. split.
    + intros reference Heq. inversion Heq; subst. auto.
    + exact Hread.
  - exists arena, None. split; [apply adapter_extension_is_reflexive|]. split; [exact Hshape|]. split.
    + intros reference Heq. discriminate.
    + exact I.
Qed.

Definition NaturalAdmitted codecs (layouts : LayoutAssignment) value :=
  exists payload, A.encode_coefficient codecs
    (A.layout_coefficient_codec (A.adapter_operator (layouts NaturalTag)))
    (Some value) = Some payload.

Lemma exact_layout_encoding_constructs_one_node : forall codecs layouts ordinary arena tag coefficient fields,
  CheckedLayouts ordinary layouts -> C.well_formed_arena arena -> FieldsFit (length arena) fields ->
  (exists payload, A.encode_coefficient codecs
    (A.layout_coefficient_codec (A.adapter_operator (layouts tag))) coefficient = Some payload) ->
  (exists canonical_fields, A.encode_typed_fields codecs (expected_fields tag) fields = Some canonical_fields) ->
  exists output root,
    AdapterExtension codecs arena output /\ C.well_formed_arena output /\
    length arena <= root /\ root < length output /\
    QuoteNodeAt codecs layouts output root tag coefficient fields.
Proof.
  intros codecs layouts ordinary arena tag coefficient fields
    [_ [_ [Hlayouts Hcoefficients]]] Hshape Hfit [payload Hcoefficient] [canonical_fields Hfields].
  assert (Hencoded : exists canonical,
    A.encode_typed_node codecs (layouts tag)
      (A.typed_node (typed_operator (layouts tag) coefficient) fields) = Some canonical).
  { unfold A.encode_typed_node, A.adapt_typed_node, A.adapt_typed_op.
    cbn [A.typed_node_op A.typed_node_fields].
    unfold A.operator_ids_match, typed_operator. cbn.
    rewrite !Nat.eqb_refl. cbn. rewrite Hcoefficient, Hlayouts, Hfields. eexists. reflexivity. }
  destruct Hencoded as [canonical Hencoded].
  assert (Happend : append_node codecs layouts arena tag coefficient fields =
    Some (arena ++ [canonical], length arena)).
  { unfold append_node. now rewrite Hencoded. }
  exists (arena ++ [canonical]), (length arena). split.
  - exists [canonical], [(layouts tag, A.typed_node (typed_operator (layouts tag) coefficient) fields)].
    split; [reflexivity|]. cbn [A.materialize_adapter_items]. rewrite Hencoded. reflexivity.
  - split.
    + eapply successful_node_construction_preserves_backward_references; eauto.
    + split; [lia|]. split; [rewrite length_app; simpl; lia|].
      exists canonical. split.
      * rewrite nth_error_app2; [|lia]. rewrite Nat.sub_diag. reflexivity.
      * now apply A.typed_node_round_trip.
Qed.

Theorem each_admitted_natural_has_an_exact_new_node : forall codecs layouts ordinary value,
  CheckedLayouts ordinary layouts -> NaturalAdmitted codecs layouts value ->
  Constructible codecs (NaturalAt codecs layouts) value.
Proof.
  intros codecs layouts ordinary value Hlayouts Hadmitted arena Hshape.
  eapply exact_layout_encoding_constructs_one_node; eauto.
  - constructor.
  - exists []. reflexivity.
Qed.

Lemma every_non_natural_layout_accepts_its_absent_coefficient : forall codecs layouts ordinary tag,
  CheckedLayouts ordinary layouts -> tag <> NaturalTag ->
  exists payload, A.encode_coefficient codecs
    (A.layout_coefficient_codec (A.adapter_operator (layouts tag))) None = Some payload.
Proof.
  intros codecs layouts ordinary tag [_ [_ [_ [natural_codec [_ Hnone]]]]] Htag.
  rewrite Hnone; [exists None; reflexivity|exact Htag].
Qed.

Theorem arbitrary_byte_metadata_has_an_exact_new_node : forall codecs layouts ordinary bytes,
  CheckedLayouts ordinary layouts -> Constructible codecs (BytesAt codecs layouts) bytes.
Proof.
  intros codecs layouts ordinary bytes Hlayouts arena Hshape.
  eapply exact_layout_encoding_constructs_one_node; eauto.
  - repeat constructor. intros reference Href. inversion Href.
  - eapply every_non_natural_layout_accepts_its_absent_coefficient; [exact Hlayouts|discriminate].
  - eexists. reflexivity.
Qed.

Lemma child_field_fits : forall base root rest,
  root < base -> FieldsFit base rest -> FieldsFit base (A.TypedChild root :: rest).
Proof.
  intros base root rest Hbound Hrest. constructor; [|exact Hrest]. split; [constructor|].
  intros reference Hreference. inversion Hreference; subst. exact Hbound.
Qed.

Lemma sequence_field_fits : forall base roots rest,
  (forall root, In root roots -> root < base) ->
  FieldsFit base rest -> FieldsFit base (A.TypedSequence roots :: rest).
Proof.
  intros base roots rest Hbound Hrest. constructor; [|exact Hrest]. split; [constructor|].
  intros reference Hreference. inversion Hreference; subst. now apply Hbound.
Qed.

Lemma optional_field_fits : forall base root rest,
  (forall reference, root = Some reference -> reference < base) ->
  FieldsFit base rest -> FieldsFit base (A.TypedOptional root :: rest).
Proof.
  intros base root rest Hbound Hrest. constructor; [|exact Hrest]. split; [constructor|].
  intros reference Hreference. inversion Hreference; subst. now apply Hbound.
Qed.

Theorem admitted_source_slot_is_constructible : forall codecs layouts ordinary slot,
  CheckedLayouts ordinary layouts ->
  NaturalAdmitted codecs layouts (K.scoped_activation slot) ->
  NaturalAdmitted codecs layouts (K.scoped_local slot) ->
  Constructible codecs (SlotAt codecs layouts) slot.
Proof.
  intros codecs layouts ordinary [activation local] Hlayouts Hactivation Hlocal arena Hshape.
  cbn in Hactivation, Hlocal.
  destruct (each_admitted_natural_has_an_exact_new_node _ _ _ _ Hlayouts Hactivation arena Hshape)
    as [first [activation_root [Hfirst [Hfirst_shape [Hactivation_lower [Hactivation_upper Hactivation_read]]]]]].
  destruct (each_admitted_natural_has_an_exact_new_node _ _ _ _ Hlayouts Hlocal first Hfirst_shape)
    as [middle [local_root [Hmiddle [Hmiddle_shape [Hlocal_lower [Hlocal_upper Hlocal_read]]]]]].
  pose proof (adapter_extension_preserves_length _ _ _ Hfirst) as Hlength_first.
  pose proof (adapter_extension_preserves_length _ _ _ Hmiddle) as Hlength_middle.
  assert (Hfit : FieldsFit (length middle) [A.TypedChild activation_root; A.TypedChild local_root]).
  { apply child_field_fits; [lia|]. apply child_field_fits; [exact Hlocal_upper|constructor]. }
  destruct (exact_layout_encoding_constructs_one_node codecs layouts ordinary middle SlotTag None
    [A.TypedChild activation_root; A.TypedChild local_root] Hlayouts Hmiddle_shape Hfit)
    as [output [root [Houtput [Houtput_shape [Hlower [Hupper Hnode]]]]]].
  - eapply every_non_natural_layout_accepts_its_absent_coefficient; [exact Hlayouts|discriminate].
  - eexists. reflexivity.
  - exists output, root. split.
    + eapply adapter_extension_is_transitive; [exact Hfirst|].
      eapply adapter_extension_is_transitive; eauto.
    + split; [exact Houtput_shape|]. split; [lia|]. split; [exact Hupper|].
      econstructor; [exact Hnode| |].
      * eapply adapter_extension_preserves_readback with (prefix := first).
        -- exact (natural_readback_is_prefix_stable codecs layouts).
        -- eapply adapter_extension_is_transitive; [exact Hmiddle|exact Houtput].
        -- exact Hactivation_read.
      * eapply adapter_extension_preserves_readback;
          [exact (natural_readback_is_prefix_stable codecs layouts)|exact Houtput|exact Hlocal_read].
Qed.

Definition slot_naturals slot := [K.scoped_activation slot; K.scoped_local slot].

Fixpoint value_naturals value :=
  match value with
  | K.LogicVariable slot => slot_naturals slot
  | K.LogicApplication operator arguments => operator :: flat_map value_naturals arguments
  end.

Lemma admission_of_flattened_values_covers_every_argument : forall predicate values,
  Forall predicate (flat_map value_naturals values) ->
  Forall (fun value => Forall predicate (value_naturals value)) values.
Proof.
  intros predicate values. induction values as [|value rest IH]; simpl; intros Hadmitted; constructor.
  - apply Forall_app in Hadmitted as [Hvalue Hrest]. exact Hvalue.
  - apply Forall_app in Hadmitted as [Hvalue Hrest]. now apply IH.
Qed.

Theorem all_concretely_admitted_source_values_are_constructible : forall codecs layouts ordinary,
  CheckedLayouts ordinary layouts -> forall value,
  Forall (NaturalAdmitted codecs layouts) (value_naturals value) ->
  Constructible codecs (LogicAt codecs layouts) value.
Proof.
  intros codecs layouts ordinary Hlayouts value. induction value using source_value_deep_induction.
  - intros Hadmitted arena Hshape. cbn [value_naturals slot_naturals] in Hadmitted.
    inversion Hadmitted as [|activation rest Hactivation Hrest]; subst.
    inversion Hrest as [|local empty Hlocal Hempty]; subst.
    destruct (admitted_source_slot_is_constructible _ _ _ _ Hlayouts Hactivation Hlocal arena Hshape)
      as [middle [slot_root [Hmiddle [Hmiddle_shape [Hslot_lower [Hslot_upper Hslot_read]]]]]].
    assert (Hfit : FieldsFit (length middle) [A.TypedChild slot_root]).
    { apply child_field_fits; [exact Hslot_upper|constructor]. }
    destruct (exact_layout_encoding_constructs_one_node codecs layouts ordinary middle LogicVariableTag None
      [A.TypedChild slot_root] Hlayouts Hmiddle_shape Hfit)
      as [output [root [Houtput [Houtput_shape [Hlower [Hupper Hnode]]]]]].
    + eapply every_non_natural_layout_accepts_its_absent_coefficient; [exact Hlayouts|discriminate].
    + eexists. reflexivity.
    + exists output, root. split; [eapply adapter_extension_is_transitive; eauto|].
      split; [exact Houtput_shape|]. split.
      * pose proof (adapter_extension_preserves_length _ _ _ Hmiddle). lia.
      * split; [exact Hupper|]. econstructor; [exact Hnode|].
        eapply adapter_extension_preserves_readback;
          [exact (slot_readback_is_prefix_stable codecs layouts)|exact Houtput|exact Hslot_read].
  - intros Hadmitted arena Hshape. cbn [value_naturals] in Hadmitted.
    inversion Hadmitted as [|operator_value rest Hoperator Harguments]; subst.
    pose proof (admission_of_flattened_values_covers_every_argument _ _ Harguments) as Hargument_admission.
    assert (Hconstruct_arguments : Forall (Constructible codecs (LogicAt codecs layouts)) arguments).
    { clear Hadmitted Harguments. induction H; inversion Hargument_admission; subst; constructor; auto. }
    destruct (each_admitted_natural_has_an_exact_new_node _ _ _ _ Hlayouts Hoperator arena Hshape)
      as [first [operator_root [Hfirst [Hfirst_shape [Hoperator_lower [Hoperator_upper Hoperator_read]]]]]].
    destruct (ordered_construction_preserves_each_root_and_duplicate_position _ _ _ arguments
      (source_value_readback_is_prefix_stable codecs layouts) Hconstruct_arguments first Hfirst_shape)
      as [middle [roots [Hmiddle [Hmiddle_shape [Hroots_bounds Hroots_read]]]]].
    pose proof (adapter_extension_preserves_length _ _ _ Hfirst) as Hlength_first.
    pose proof (adapter_extension_preserves_length _ _ _ Hmiddle) as Hlength_middle.
    assert (Hfit : FieldsFit (length middle) [A.TypedChild operator_root; A.TypedSequence roots]).
    { apply child_field_fits; [lia|]. apply sequence_field_fits; [|constructor].
      intros child Hin. rewrite Forall_forall in Hroots_bounds. apply Hroots_bounds in Hin. lia. }
    destruct (exact_layout_encoding_constructs_one_node codecs layouts ordinary middle LogicApplicationTag None
      [A.TypedChild operator_root; A.TypedSequence roots] Hlayouts Hmiddle_shape Hfit)
      as [output [root [Houtput [Houtput_shape [Hlower [Hupper Hnode]]]]]].
    + eapply every_non_natural_layout_accepts_its_absent_coefficient; [exact Hlayouts|discriminate].
    + eexists. reflexivity.
    + exists output, root. split.
      * eapply adapter_extension_is_transitive; [exact Hfirst|].
        eapply adapter_extension_is_transitive; eauto.
      * split; [exact Houtput_shape|]. split; [lia|]. split; [exact Hupper|].
        econstructor; [exact Hnode| |].
        -- eapply adapter_extension_preserves_readback with (prefix := first).
           ++ exact (natural_readback_is_prefix_stable codecs layouts).
           ++ eapply adapter_extension_is_transitive; [exact Hmiddle|exact Houtput].
           ++ exact Hoperator_read.
        -- eapply Forall2_impl; [|exact Hroots_read]. intros child argument Hread.
           eapply adapter_extension_preserves_readback;
             [exact (source_value_readback_is_prefix_stable codecs layouts)|exact Houtput|exact Hread].
Qed.

Theorem a_late_adapter_failure_discards_the_private_accumulator : forall codecs items,
  A.materialize_adapter_items codecs items = None -> forall private_accumulator,
  A.adapter_run (length items) codecs items private_accumulator = A.AdapterFailed.
Proof.
  intros codecs items. induction items as [|[layout typed] rest IH]; intros Hfailed private_accumulator.
  - discriminate.
  - cbn in Hfailed. cbn. destruct (A.encode_typed_node codecs layout typed) as [node|] eqn:Hnode;
      [|reflexivity].
    destruct (A.materialize_adapter_items codecs rest) as [suffix|] eqn:Hrest; [discriminate|].
    now apply IH.
Qed.

Definition completed_adapter_output result :=
  match result with
  | A.AdapterDone output => Some output
  | A.AdapterFailed | A.AdapterPending _ _ => None
  end.

Theorem failed_or_incomplete_adaptation_publishes_no_output :
  completed_adapter_output A.AdapterFailed = None /\
  forall items private_accumulator,
    completed_adapter_output (A.AdapterPending items private_accumulator) = None.
Proof.
  split; reflexivity.
Qed.

Theorem complete_adaptation_exposes_exactly_the_materialized_result : forall codecs items private_accumulator,
  completed_adapter_output (A.adapter_run (length items) codecs items private_accumulator) =
    option_map (fun suffix => rev private_accumulator ++ suffix)
      (A.materialize_adapter_items codecs items).
Proof.
  intros codecs items private_accumulator.
  destruct (A.materialize_adapter_items codecs items) as [suffix|] eqn:Hmaterialize.
  - rewrite (@A.adapter_run_materialized_accumulator _ _ _ _ Hmaterialize). reflexivity.
  - rewrite (a_late_adapter_failure_discards_the_private_accumulator _ _ Hmaterialize).
    reflexivity.
Qed.

Theorem failure_after_a_successful_prefix_publishes_no_prefix :
  forall codecs prefix_items prefix_nodes later_items private_accumulator,
  A.materialize_adapter_items codecs prefix_items = Some prefix_nodes ->
  A.materialize_adapter_items codecs later_items = None ->
  completed_adapter_output
    (A.adapter_run (length (prefix_items ++ later_items)) codecs
      (prefix_items ++ later_items) private_accumulator) = None.
Proof.
  intros codecs prefix_items prefix_nodes later_items private_accumulator Hprefix Hfailed.
  rewrite complete_adaptation_exposes_exactly_the_materialized_result.
  rewrite existing_adapter_materialization_preserves_item_concatenation, Hprefix, Hfailed.
  reflexivity.
Qed.

Theorem construction_has_an_exact_existing_adapter_execution : forall codecs (T : Type)
  (relation : C.CoreArena -> nat -> T -> Prop) value,
  Constructible codecs relation value -> forall arena, C.well_formed_arena arena ->
  exists items output root,
    A.adapter_run (length items) codecs items (rev arena) = A.AdapterDone output /\
    completed_adapter_output (A.adapter_run (length items) codecs items (rev arena)) = Some output /\
    ArenaExtension arena output /\ C.well_formed_arena output /\
    length arena <= root /\ root < length output /\ relation output root value.
Proof.
  intros codecs T relation value Hconstruct arena Hshape.
  destruct (Hconstruct arena Hshape)
    as [output [root [[suffix [items [Hprefix Hmaterialize]]] [Houtput [Hlower [Hupper Hread]]]]]].
  subst output. exists items, (arena ++ suffix), root.
  assert (Hrun : A.adapter_run (length items) codecs items (rev arena) = A.AdapterDone (arena ++ suffix)).
  { rewrite (@A.adapter_run_materialized_accumulator _ _ _ _ Hmaterialize), rev_involutive.
    reflexivity. }
  split; [exact Hrun|]. split; [now rewrite Hrun|].
  split; [now exists suffix|]. auto.
Qed.

Definition FieldsStable (meaning : C.CoreArena -> list A.TypedField -> Prop) :=
  forall prefix output fields, ArenaExtension prefix output ->
    meaning prefix fields -> meaning output fields.

Definition FieldsConstructible codecs layouts (meaning : C.CoreArena -> list A.TypedField -> Prop) :=
  forall arena, C.well_formed_arena arena -> exists output fields,
    AdapterExtension codecs arena output /\ C.well_formed_arena output /\
    FieldsFit (length output) fields /\
    (exists encoded, A.encode_typed_fields codecs layouts fields = Some encoded) /\
    meaning output fields.

Definition ChildMeaning {T : Type} (relation : C.CoreArena -> nat -> T -> Prop) value arena fields :=
  exists root, fields = [A.TypedChild root] /\ relation arena root value.

Definition SequenceMeaning {T : Type} (relation : C.CoreArena -> nat -> T -> Prop) values arena fields :=
  exists roots, fields = [A.TypedSequence roots] /\ Forall2 (relation arena) roots values.

Definition OptionalMeaning {T : Type} (relation : C.CoreArena -> nat -> T -> Prop) value arena fields :=
  exists root, fields = [A.TypedOptional root] /\ OptionalAt (relation arena) root value.

Definition AppendMeaning (left right : C.CoreArena -> list A.TypedField -> Prop) arena fields :=
  exists first rest, fields = first ++ rest /\ left arena first /\ right arena rest.

Lemma child_field_meaning_is_stable : forall (T : Type)
  (relation : C.CoreArena -> nat -> T -> Prop) value,
  PrefixStable relation -> FieldsStable (ChildMeaning relation value).
Proof.
  intros T relation value Hstable prefix output fields Hextension [root [-> Hread]].
  exists root. split; [reflexivity|].
  eapply prefix_stability_preserves_readback_under_extension; eauto.
Qed.

Lemma sequence_field_meaning_is_stable : forall (T : Type)
  (relation : C.CoreArena -> nat -> T -> Prop) values,
  PrefixStable relation -> FieldsStable (SequenceMeaning relation values).
Proof.
  intros T relation values Hstable prefix output fields Hextension [roots [-> Hreads]].
  exists roots. split; [reflexivity|]. eapply Forall2_impl; [|exact Hreads]. intros.
  eapply prefix_stability_preserves_readback_under_extension; eauto.
Qed.

Lemma optional_field_meaning_is_stable : forall (T : Type)
  (relation : C.CoreArena -> nat -> T -> Prop) value,
  PrefixStable relation -> FieldsStable (OptionalMeaning relation value).
Proof.
  intros T relation value Hstable prefix output fields Hextension [root [-> Hread]].
  exists root. split; [reflexivity|]. eapply optional_readback_transfers; [|exact Hread]. intros.
  eapply prefix_stability_preserves_readback_under_extension; eauto.
Qed.

Lemma appended_field_meanings_are_stable : forall left right,
  FieldsStable left -> FieldsStable right -> FieldsStable (AppendMeaning left right).
Proof.
  intros left right Hleft Hright prefix output fields Hextension [first [rest [-> [Hfirst Hrest]]]].
  exists first, rest. split; [reflexivity|]. split; [eapply Hleft|eapply Hright]; eauto.
Qed.

Lemma constructed_child_gives_an_exact_field : forall codecs (T : Type)
  (relation : C.CoreArena -> nat -> T -> Prop) value,
  Constructible codecs relation value ->
  FieldsConstructible codecs [A.LayoutChild] (ChildMeaning relation value).
Proof.
  intros codecs T relation value Hconstruct arena Hshape.
  destruct (Hconstruct arena Hshape) as [output [root [Hextension [Houtput [Hlower [Hupper Hread]]]]]].
  exists output, [A.TypedChild root]. split; [exact Hextension|]. split; [exact Houtput|]. split.
  - apply child_field_fits; [exact Hupper|constructor].
  - split; [eexists; reflexivity|]. exists root. auto.
Qed.

Lemma constructed_roster_gives_one_ordered_sequence_field : forall codecs (T : Type)
  (relation : C.CoreArena -> nat -> T -> Prop) values,
  RosterConstructible codecs relation values ->
  FieldsConstructible codecs [A.LayoutSequence] (SequenceMeaning relation values).
Proof.
  intros codecs T relation values Hconstruct arena Hshape.
  destruct (Hconstruct arena Hshape) as [output [roots [Hextension [Houtput [Hbounds Hread]]]]].
  exists output, [A.TypedSequence roots]. split; [exact Hextension|]. split; [exact Houtput|]. split.
  - apply sequence_field_fits; [|constructor]. intros root Hin.
    rewrite Forall_forall in Hbounds. apply Hbounds in Hin. tauto.
  - split; [eexists; reflexivity|]. exists roots. auto.
Qed.

Lemma constructed_option_retains_one_field_even_when_absent : forall codecs (T : Type)
  (relation : C.CoreArena -> nat -> T -> Prop) value,
  OptionalConstructible codecs relation value ->
  FieldsConstructible codecs [A.LayoutOptional] (OptionalMeaning relation value).
Proof.
  intros codecs T relation value Hconstruct arena Hshape.
  destruct (Hconstruct arena Hshape) as [output [root [Hextension [Houtput [Hbounds Hread]]]]].
  exists output, [A.TypedOptional root]. split; [exact Hextension|]. split; [exact Houtput|]. split.
  - apply optional_field_fits; [|constructor]. intros reference Heq. now apply Hbounds.
  - split; [eexists; reflexivity|]. exists root. auto.
Qed.

Lemma field_reference_bounds_are_monotone : forall before after fields,
  before <= after -> FieldsFit before fields -> FieldsFit after fields.
Proof.
  intros before after fields Hbound Hfit. eapply Forall_impl; [|exact Hfit].
  intros field [Hkind Hrefs]. split; [exact Hkind|]. intros reference Hreference.
  specialize (Hrefs reference Hreference). lia.
Qed.

Lemma existing_field_encoder_preserves_concatenation : forall codecs left_layouts left_fields left_encoded
  right_layouts right_fields right_encoded,
  A.encode_typed_fields codecs left_layouts left_fields = Some left_encoded ->
  A.encode_typed_fields codecs right_layouts right_fields = Some right_encoded ->
  A.encode_typed_fields codecs (left_layouts ++ right_layouts) (left_fields ++ right_fields) =
    Some (left_encoded ++ right_encoded).
Proof.
  intros codecs left_layouts. induction left_layouts as [|layout layouts IH];
    intros left_fields left_encoded right_layouts right_fields right_encoded Hleft Hright.
  - destruct left_fields; [|discriminate]. inversion Hleft; subst. exact Hright.
  - destruct left_fields as [|field fields]; [discriminate|]. cbn in Hleft.
    destruct (A.encode_typed_field codecs layout field) as [encoded|] eqn:Hhead; [|discriminate].
    destruct (A.encode_typed_fields codecs layouts fields) as [rest|] eqn:Hrest; [|discriminate].
    inversion Hleft; subst. cbn. rewrite Hhead, (IH _ _ _ _ _ Hrest Hright). reflexivity.
Qed.

Theorem field_construction_composes_in_exact_order : forall codecs left_layouts right_layouts left right,
  FieldsStable left -> FieldsConstructible codecs left_layouts left ->
  FieldsConstructible codecs right_layouts right ->
  FieldsConstructible codecs (left_layouts ++ right_layouts) (AppendMeaning left right).
Proof.
  intros codecs left_layouts right_layouts left right Hstable Hleft Hright arena Hshape.
  destruct (Hleft arena Hshape) as [middle [first [Hfirst [Hmiddle [Hfirst_fit [[first_encoded Hfirst_encoded] Hfirst_meaning]]]]]].
  destruct (Hright middle Hmiddle) as [output [rest [Hrest [Houtput [Hrest_fit [[rest_encoded Hrest_encoded] Hrest_meaning]]]]]].
  exists output, (first ++ rest). split; [eapply adapter_extension_is_transitive; eauto|].
  split; [exact Houtput|]. split.
  - apply Forall_app. split; [|exact Hrest_fit].
    eapply field_reference_bounds_are_monotone; [|exact Hfirst_fit].
    eapply adapter_extension_preserves_length; eauto.
  - split.
    + exists (first_encoded ++ rest_encoded). eapply existing_field_encoder_preserves_concatenation; eauto.
    + exists first, rest. split; [reflexivity|]. split; [|exact Hrest_meaning].
      eapply Hstable; [|exact Hfirst_meaning].
      eapply adapter_extension_preserves_the_arena_prefix; eauto.
Qed.

Theorem prepared_fields_construct_their_exact_parent : forall codecs layouts ordinary tag coefficient
  (T : Type) (relation : C.CoreArena -> nat -> T -> Prop) value meaning,
  CheckedLayouts ordinary layouts -> FieldsStable meaning ->
  FieldsConstructible codecs (expected_fields tag) meaning ->
  (exists payload, A.encode_coefficient codecs
    (A.layout_coefficient_codec (A.adapter_operator (layouts tag))) coefficient = Some payload) ->
  (forall arena root fields,
    QuoteNodeAt codecs layouts arena root tag coefficient fields ->
    meaning arena fields -> relation arena root value) ->
  Constructible codecs relation value.
Proof.
  intros codecs layouts ordinary tag coefficient T relation value meaning Hlayouts Hstable
    Hfields Hcoefficient Hparent arena Hshape.
  destruct (Hfields arena Hshape) as [middle [fields [Hmiddle [Hmiddle_shape [Hfit [Hencoded Hmeaning]]]]]].
  destruct (exact_layout_encoding_constructs_one_node _ _ _ _ _ _ _ Hlayouts Hmiddle_shape Hfit
    Hcoefficient Hencoded) as [output [root [Houtput [Houtput_shape [Hlower [Hupper Hnode]]]]]].
  exists output, root. split; [eapply adapter_extension_is_transitive; eauto|].
  split; [exact Houtput_shape|]. split.
  - pose proof (adapter_extension_preserves_length _ _ _ Hmiddle). lia.
  - split; [exact Hupper|]. eapply Hparent; [exact Hnode|].
    eapply Hstable; [|exact Hmeaning].
    eapply adapter_extension_preserves_the_arena_prefix; eauto.
Qed.

Ltac solve_field_stability :=
  first [assumption
  | apply appended_field_meanings_are_stable; solve_field_stability
  | apply child_field_meaning_is_stable; solve_readback_stability
  | apply sequence_field_meaning_is_stable; solve_readback_stability
  | apply optional_field_meaning_is_stable; solve_readback_stability
  | unfold FieldsStable; intros; assumption]
with solve_readback_stability :=
  first [assumption | unfold PrefixStable; intros;
    eauto using natural_readback_is_prefix_stable, bytes_readback_is_prefix_stable,
      slot_readback_is_prefix_stable, source_value_readback_is_prefix_stable,
      environment_entry_readback_is_prefix_stable, environment_readback_is_prefix_stable,
      owner_readback_is_prefix_stable, reference_readback_is_prefix_stable,
      judgment_atom_readback_is_prefix_stable, invocation_readback_is_prefix_stable].

Ltac concatenate_constructed_fields left right result :=
  lazymatch type of left with
  | FieldsConstructible ?codecs ?left_layouts ?left_meaning =>
    lazymatch type of right with
    | FieldsConstructible codecs ?right_layouts ?right_meaning =>
      assert (result : FieldsConstructible codecs (left_layouts ++ right_layouts)
        (AppendMeaning left_meaning right_meaning)) by
        (eapply field_construction_composes_in_exact_order;
          [solve_field_stability|exact left|exact right])
    end
  end.

Ltac finish_constructed_parent node_tag fields :=
  lazymatch type of fields with
  | FieldsConstructible ?codecs ?field_layouts ?field_meaning =>
    eapply prepared_fields_construct_their_exact_parent with
      (tag := node_tag) (coefficient := None) (meaning := field_meaning);
      [eassumption|solve_field_stability|exact fields|
        eapply every_non_natural_layout_accepts_its_absent_coefficient; [eassumption|discriminate]|];
    intros encoded_arena encoded_root typed_fields Hnode Hmeaning;
    repeat match goal with
    | H : AppendMeaning _ _ _ _ |- _ =>
        let first := fresh "first_fields" in let rest := fresh "remaining_fields" in
        destruct H as [first [rest [H [? ?]]]]; subst
    | H : ChildMeaning _ _ _ _ |- _ =>
        let child := fresh "child" in destruct H as [child [H ?]]; subst
    | H : SequenceMeaning _ _ _ _ |- _ =>
        let children := fresh "children" in destruct H as [children [H ?]]; subst
    | H : OptionalMeaning _ _ _ _ |- _ =>
        let child := fresh "optional_child" in destruct H as [child [H ?]]; subst
    end;
    cbn in Hnode; econstructor; eauto
  end.

Lemma every_admitted_slot_can_be_constructed : forall codecs layouts ordinary slot,
  CheckedLayouts ordinary layouts ->
  Forall (NaturalAdmitted codecs layouts) (slot_naturals slot) ->
  Constructible codecs (SlotAt codecs layouts) slot.
Proof.
  intros codecs layouts ordinary slot Hlayouts Hadmitted.
  unfold slot_naturals in Hadmitted. inversion Hadmitted; subst.
  match goal with H : Forall _ [_] |- _ => inversion H; subst end.
  eapply admitted_source_slot_is_constructible; eauto.
Qed.

Lemma flattened_admission_covers_each_element : forall (T : Type) (numbers : T -> list nat) predicate values,
  Forall predicate (flat_map numbers values) ->
  Forall (fun value => Forall predicate (numbers value)) values.
Proof.
  intros T numbers predicate values. induction values as [|value rest IH]; simpl; intro Hadmitted; constructor.
  - apply Forall_app in Hadmitted as [Hvalue Hrest]. exact Hvalue.
  - apply Forall_app in Hadmitted as [Hvalue Hrest]. now apply IH.
Qed.

Definition entry_naturals (entry : K.ScopedVariable * S.Value) :=
  slot_naturals (fst entry) ++ value_naturals (snd entry).
Definition environment_naturals environment := flat_map entry_naturals environment.
Definition reference_naturals reference :=
  match reference with S.RewriteRef index | S.EquationRef index _ => [index] end.
Definition judgment_atom_naturals atom := S.judgment_id atom :: S.judgment_terms atom.
Definition invocation_naturals invocation := I.invocation_inputs invocation ++ I.invocation_outputs invocation.

Theorem admitted_environment_entry_is_constructible : forall codecs layouts ordinary entry,
  CheckedLayouts ordinary layouts ->
  Forall (NaturalAdmitted codecs layouts) (entry_naturals entry) ->
  Constructible codecs (EnvironmentEntryAt codecs layouts) entry.
Proof.
  intros codecs layouts ordinary [slot value] Hlayouts Hadmitted.
  change (Forall (NaturalAdmitted codecs layouts)
    (slot_naturals slot ++ value_naturals value)) in Hadmitted.
  apply Forall_app in Hadmitted as [Hslot Hvalue].
  pose proof (every_admitted_slot_can_be_constructed _ _ _ _ Hlayouts Hslot) as Hslot_construct.
  pose proof (all_concretely_admitted_source_values_are_constructible _ _ _ Hlayouts _ Hvalue) as Hvalue_construct.
  pose proof (constructed_child_gives_an_exact_field _ _ _ _ Hslot_construct) as Hslot_field.
  pose proof (constructed_child_gives_an_exact_field _ _ _ _ Hvalue_construct) as Hvalue_field.
  concatenate_constructed_fields Hslot_field Hvalue_field Hfields.
  finish_constructed_parent EnvironmentEntryTag Hfields.
Qed.

Theorem admitted_environment_preserves_every_ordered_row : forall codecs layouts ordinary environment,
  CheckedLayouts ordinary layouts ->
  Forall (NaturalAdmitted codecs layouts) (environment_naturals environment) ->
  Constructible codecs (EnvironmentAt codecs layouts) environment.
Proof.
  intros codecs layouts ordinary environment Hlayouts Hadmitted.
  apply flattened_admission_covers_each_element in Hadmitted.
  assert (Hentries : Forall (Constructible codecs (EnvironmentEntryAt codecs layouts)) environment).
  { eapply Forall_impl; [|exact Hadmitted]. intros entry Hentry.
    eapply admitted_environment_entry_is_constructible; eauto. }
  pose proof (ordered_construction_preserves_each_root_and_duplicate_position _ _ _ _
    (environment_entry_readback_is_prefix_stable codecs layouts) Hentries) as Hroster.
  pose proof (constructed_roster_gives_one_ordered_sequence_field _ _ _ _ Hroster) as Hfields.
  finish_constructed_parent EnvironmentTag Hfields.
Qed.

Theorem arbitrary_owner_metadata_is_constructible : forall codecs layouts ordinary owner,
  CheckedLayouts ordinary layouts -> Constructible codecs (OwnerAt codecs layouts) owner.
Proof.
  intros codecs layouts ordinary [language theory semantic cost] Hlayouts.
  pose proof (arbitrary_byte_metadata_has_an_exact_new_node codecs _ _ language Hlayouts) as Hlanguage.
  pose proof (arbitrary_byte_metadata_has_an_exact_new_node codecs _ _ theory Hlayouts) as Htheory.
  pose proof (arbitrary_byte_metadata_has_an_exact_new_node codecs _ _ semantic Hlayouts) as Hsemantic.
  assert (Hcost : OptionalConstructible codecs (BytesAt codecs layouts) cost).
  { apply optional_construction_preserves_absence_without_allocation. intros item Heq.
    eapply arbitrary_byte_metadata_has_an_exact_new_node; eauto. }
  pose proof (constructed_child_gives_an_exact_field _ _ _ _ Hlanguage) as Hlanguage_field.
  pose proof (constructed_child_gives_an_exact_field _ _ _ _ Htheory) as Htheory_field.
  pose proof (constructed_child_gives_an_exact_field _ _ _ _ Hsemantic) as Hsemantic_field.
  pose proof (constructed_option_retains_one_field_even_when_absent _ _ _ _ Hcost) as Hcost_field.
  concatenate_constructed_fields Hsemantic_field Hcost_field Htail.
  concatenate_constructed_fields Htheory_field Htail Hmiddle.
  concatenate_constructed_fields Hlanguage_field Hmiddle Hfields.
  finish_constructed_parent OwnerTag Hfields.
Qed.

Theorem admitted_source_reference_is_constructible : forall codecs layouts ordinary reference,
  CheckedLayouts ordinary layouts ->
  Forall (NaturalAdmitted codecs layouts) (reference_naturals reference) ->
  Constructible codecs (ReferenceAt codecs layouts) reference.
Proof.
  intros codecs layouts ordinary reference Hlayouts Hadmitted.
  destruct reference as [index orientation|index]; cbn [reference_naturals] in Hadmitted;
    inversion Hadmitted as [|head tail Hindex Hnil]; subst;
    pose proof (each_admitted_natural_has_an_exact_new_node _ _ _ _ Hlayouts Hindex) as Hconstruct;
    pose proof (constructed_child_gives_an_exact_field _ _ _ _ Hconstruct) as Hfields.
  - finish_constructed_parent (EquationReferenceTag orientation) Hfields.
  - finish_constructed_parent RewriteReferenceTag Hfields.
Qed.

Lemma admitted_natural_roster_is_constructible : forall codecs layouts ordinary values,
  CheckedLayouts ordinary layouts -> Forall (NaturalAdmitted codecs layouts) values ->
  RosterConstructible codecs (NaturalAt codecs layouts) values.
Proof.
  intros codecs layouts ordinary values Hlayouts Hadmitted.
  apply ordered_construction_preserves_each_root_and_duplicate_position.
  - exact (natural_readback_is_prefix_stable codecs layouts).
  - eapply Forall_impl; [|exact Hadmitted]. intros value Hvalue.
    eapply each_admitted_natural_has_an_exact_new_node; eauto.
Qed.

Theorem admitted_judgment_atom_is_constructible : forall codecs layouts ordinary atom,
  CheckedLayouts ordinary layouts ->
  Forall (NaturalAdmitted codecs layouts) (judgment_atom_naturals atom) ->
  Constructible codecs (JudgmentAtomAt codecs layouts) atom.
Proof.
  intros codecs layouts ordinary [judgment terms] Hlayouts Hadmitted.
  cbn [judgment_atom_naturals] in Hadmitted. inversion Hadmitted as [|head tail Hjudgment Hterms]; subst.
  pose proof (each_admitted_natural_has_an_exact_new_node _ _ _ _ Hlayouts Hjudgment) as Hjudgment_construct.
  pose proof (admitted_natural_roster_is_constructible _ _ _ _ Hlayouts Hterms) as Hterms_construct.
  pose proof (constructed_child_gives_an_exact_field _ _ _ _ Hjudgment_construct) as Hjudgment_field.
  pose proof (constructed_roster_gives_one_ordered_sequence_field _ _ _ _ Hterms_construct) as Hterms_field.
  concatenate_constructed_fields Hjudgment_field Hterms_field Hfields.
  finish_constructed_parent JudgmentAtomTag Hfields.
Qed.

Theorem admitted_intrinsic_invocation_is_constructible : forall codecs layouts ordinary invocation,
  CheckedLayouts ordinary layouts ->
  Forall (NaturalAdmitted codecs layouts) (invocation_naturals invocation) ->
  Constructible codecs (InvocationAt codecs layouts) invocation.
Proof.
  intros codecs layouts ordinary [opcode inputs outputs] Hlayouts Hadmitted.
  cbn [invocation_naturals] in Hadmitted. apply Forall_app in Hadmitted as [Hinputs Houtputs].
  pose proof (admitted_natural_roster_is_constructible _ _ _ _ Hlayouts Hinputs) as Hinputs_construct.
  pose proof (admitted_natural_roster_is_constructible _ _ _ _ Hlayouts Houtputs) as Houtputs_construct.
  pose proof (constructed_roster_gives_one_ordered_sequence_field _ _ _ _ Hinputs_construct) as Hinputs_field.
  pose proof (constructed_roster_gives_one_ordered_sequence_field _ _ _ _ Houtputs_construct) as Houtputs_field.
  concatenate_constructed_fields Hinputs_field Houtputs_field Hfields.
  finish_constructed_parent (InvocationTag opcode) Hfields.
Qed.

Definition values_naturals values := flat_map value_naturals values.
Definition optional_value_naturals value :=
  match value with None => [] | Some item => value_naturals item end.

Lemma admitted_source_value_roster_is_constructible : forall codecs layouts ordinary values,
  CheckedLayouts ordinary layouts ->
  Forall (NaturalAdmitted codecs layouts) (values_naturals values) ->
  RosterConstructible codecs (LogicAt codecs layouts) values.
Proof.
  intros codecs layouts ordinary values Hlayouts Hadmitted.
  apply flattened_admission_covers_each_element in Hadmitted.
  apply ordered_construction_preserves_each_root_and_duplicate_position.
  - exact (source_value_readback_is_prefix_stable codecs layouts).
  - eapply Forall_impl; [|exact Hadmitted]. intros value Hvalue.
    eapply all_concretely_admitted_source_values_are_constructible; eauto.
Qed.

Lemma admitted_optional_source_value_is_constructible : forall codecs layouts ordinary value,
  CheckedLayouts ordinary layouts ->
  Forall (NaturalAdmitted codecs layouts) (optional_value_naturals value) ->
  OptionalConstructible codecs (LogicAt codecs layouts) value.
Proof.
  intros codecs layouts ordinary value Hlayouts Hadmitted.
  apply optional_construction_preserves_absence_without_allocation. intros item Heq.
  subst value. cbn [optional_value_naturals] in Hadmitted.
  eapply all_concretely_admitted_source_values_are_constructible; eauto.
Qed.

Lemma empty_fields_require_no_allocation : forall codecs,
  FieldsConstructible codecs [] (fun _ fields => fields = []).
Proof.
  intros codecs arena Hshape. exists arena, []. split; [apply adapter_extension_is_reflexive|].
  split; [exact Hshape|]. split; [constructor|]. split; [exists []; reflexivity|reflexivity].
Qed.

Fixpoint horn_metadata_naturals (witness : E.HornWitness) : list nat :=
  match witness with
  | E.horn_witness _ index activation environment arguments children =>
      index :: activation :: (environment_naturals environment ++ values_naturals arguments ++
        goals_metadata_naturals children)
  end
with goals_metadata_naturals (witness : E.GoalsWitness) : list nat :=
  match witness with
  | E.goals_nil => []
  | E.goals_cons atom arguments child rest => judgment_atom_naturals atom ++ values_naturals arguments ++
      horn_metadata_naturals child ++ goals_metadata_naturals rest
  end.

Fixpoint rule_metadata_naturals (witness : E.RuleWitness) : list nat :=
  match witness with
  | E.rule_witness _ reference activation input initial final output grade children =>
      reference_naturals reference ++ activation :: (value_naturals input ++
        environment_naturals initial ++ environment_naturals final ++ value_naturals output ++
        optional_value_naturals grade ++ ordered_metadata_naturals children)
  end
with premise_metadata_naturals (witness : E.PremiseWitness) : list nat :=
  match witness with
  | E.freshness_witness variable target => value_naturals variable ++ value_naturals target
  | E.transition_witness child => rule_metadata_naturals child
  | E.judgment_witness arguments child => values_naturals arguments ++ horn_metadata_naturals child
  | E.forall_witness collection children => value_naturals collection ++ elements_metadata_naturals children
  | E.intrinsic_witness invocation inputs outputs => invocation_naturals invocation ++
      values_naturals inputs ++ values_naturals outputs
  | E.guard_witness _ _ => []
  end
with ordered_metadata_naturals (witness : E.OrderedWitness) : list nat :=
  match witness with
  | E.ordered_nil environment => environment_naturals environment
  | E.ordered_cons premise initial middle child rest => premise :: (environment_naturals initial ++
      environment_naturals middle ++ premise_metadata_naturals child ++ ordered_metadata_naturals rest)
  end
with elements_metadata_naturals (witness : E.ElementsWitness) : list nat :=
  match witness with
  | E.elements_nil => []
  | E.elements_cons element private child rest => value_naturals element ++ environment_naturals private ++
      premise_metadata_naturals child ++ elements_metadata_naturals rest
  end.

Ltac split_concrete_admission admission :=
  cbn [rule_metadata_naturals premise_metadata_naturals ordered_metadata_naturals
    elements_metadata_naturals horn_metadata_naturals goals_metadata_naturals] in admission;
  repeat match goal with
  | H : Forall _ (_ ++ _) |- _ => apply Forall_app in H as [? ?]
  | H : Forall _ (_ :: _) |- _ => inversion H; subst; clear H
  end.

Ltac construct_witness_child_field relation value result :=
  lazymatch goal with
  | |- Constructible ?codecs _ _ =>
    let Hconstruct := fresh "Hconstruct" in
    assert (Hconstruct : Constructible codecs relation value) by
      (eauto 7 using arbitrary_owner_metadata_is_constructible,
        admitted_source_reference_is_constructible, each_admitted_natural_has_an_exact_new_node,
        all_concretely_admitted_source_values_are_constructible,
        admitted_environment_preserves_every_ordered_row, admitted_intrinsic_invocation_is_constructible,
        arbitrary_byte_metadata_has_an_exact_new_node, admitted_judgment_atom_is_constructible);
    pose proof (constructed_child_gives_an_exact_field _ _ _ _ Hconstruct) as result
  end.

Ltac construct_witness_sequence_field relation values result :=
  lazymatch goal with
  | |- Constructible ?codecs _ _ =>
    let Hconstruct := fresh "Hconstruct" in
    assert (Hconstruct : RosterConstructible codecs relation values) by
      (eauto using admitted_source_value_roster_is_constructible);
    pose proof (constructed_roster_gives_one_ordered_sequence_field _ _ _ _ Hconstruct) as result
  end.

Ltac construct_witness_optional_field relation value result :=
  lazymatch goal with
  | |- Constructible ?codecs _ _ =>
    let Hconstruct := fresh "Hconstruct" in
    assert (Hconstruct : OptionalConstructible codecs relation value) by
      (eauto using admitted_optional_source_value_is_constructible);
    pose proof (constructed_option_retains_one_field_even_when_absent _ _ _ _ Hconstruct) as result
  end.

Theorem every_finite_witness_with_admitted_metadata_is_constructible : forall codecs layouts ordinary,
  CheckedLayouts ordinary layouts ->
  (forall witness, Forall (NaturalAdmitted codecs layouts) (rule_metadata_naturals witness) ->
    Constructible codecs (RuleAt codecs layouts) witness) /\
  (forall witness, Forall (NaturalAdmitted codecs layouts) (premise_metadata_naturals witness) ->
    Constructible codecs (PremiseAt codecs layouts) witness) /\
  (forall witness, Forall (NaturalAdmitted codecs layouts) (ordered_metadata_naturals witness) ->
    Constructible codecs (OrderedAt codecs layouts) witness) /\
  (forall witness, Forall (NaturalAdmitted codecs layouts) (elements_metadata_naturals witness) ->
    Constructible codecs (ElementsAt codecs layouts) witness) /\
  (forall witness, Forall (NaturalAdmitted codecs layouts) (horn_metadata_naturals witness) ->
    Constructible codecs (HornAt codecs layouts) witness) /\
  (forall witness, Forall (NaturalAdmitted codecs layouts) (goals_metadata_naturals witness) ->
    Constructible codecs (GoalsAt codecs layouts) witness).
Proof.
  intros codecs layouts ordinary Hlayouts.
  destruct (complete_witness_readback_is_prefix_stable codecs layouts)
    as [Hrule_stable [Hpremise_stable [Hordered_stable [Helements_stable [Hhorn_stable Hgoals_stable]]]]].
  apply E.WitnessData_mutual.
  - intros owner reference activation input initial final output grade children IH Hadmitted.
    split_concrete_admission Hadmitted.
    construct_witness_child_field (OwnerAt codecs layouts) owner Howner.
    construct_witness_child_field (ReferenceAt codecs layouts) reference Hreference.
    construct_witness_child_field (NaturalAt codecs layouts) activation Hactivation.
    construct_witness_child_field (LogicAt codecs layouts) input Hinput.
    construct_witness_child_field (EnvironmentAt codecs layouts) initial Hinitial.
    construct_witness_child_field (EnvironmentAt codecs layouts) final Hfinal.
    construct_witness_child_field (LogicAt codecs layouts) output Houtput.
    construct_witness_optional_field (LogicAt codecs layouts) grade Hgrade.
    construct_witness_child_field (OrderedAt codecs layouts) children Hchildren.
    concatenate_constructed_fields Hgrade Hchildren Htail1.
    concatenate_constructed_fields Houtput Htail1 Htail2.
    concatenate_constructed_fields Hfinal Htail2 Htail3.
    concatenate_constructed_fields Hinitial Htail3 Htail4.
    concatenate_constructed_fields Hinput Htail4 Htail5.
    concatenate_constructed_fields Hactivation Htail5 Htail6.
    concatenate_constructed_fields Hreference Htail6 Htail7.
    concatenate_constructed_fields Howner Htail7 Hfields.
    finish_constructed_parent RuleTag Hfields.
  - intros variable target Hadmitted. split_concrete_admission Hadmitted.
    construct_witness_child_field (LogicAt codecs layouts) variable Hvariable.
    construct_witness_child_field (LogicAt codecs layouts) target Htarget.
    concatenate_constructed_fields Hvariable Htarget Hfields.
    finish_constructed_parent FreshnessTag Hfields.
  - intros child IH Hadmitted. split_concrete_admission Hadmitted.
    construct_witness_child_field (RuleAt codecs layouts) child Hfields.
    finish_constructed_parent TransitionTag Hfields.
  - intros arguments child IH Hadmitted. split_concrete_admission Hadmitted.
    construct_witness_sequence_field (LogicAt codecs layouts) arguments Harguments.
    construct_witness_child_field (HornAt codecs layouts) child Hchild.
    concatenate_constructed_fields Harguments Hchild Hfields.
    finish_constructed_parent JudgmentTag Hfields.
  - intros collection children IH Hadmitted. split_concrete_admission Hadmitted.
    construct_witness_child_field (LogicAt codecs layouts) collection Hcollection.
    construct_witness_child_field (ElementsAt codecs layouts) children Hchildren.
    concatenate_constructed_fields Hcollection Hchildren Hfields.
    finish_constructed_parent ForAllTag Hfields.
  - intros invocation inputs outputs Hadmitted. split_concrete_admission Hadmitted.
    construct_witness_child_field (InvocationAt codecs layouts) invocation Hinvocation.
    construct_witness_sequence_field (LogicAt codecs layouts) inputs Hinputs.
    construct_witness_sequence_field (LogicAt codecs layouts) outputs Houtputs.
    concatenate_constructed_fields Hinputs Houtputs Htail.
    concatenate_constructed_fields Hinvocation Htail Hfields.
    finish_constructed_parent IntrinsicTag Hfields.
  - intros payload commitment Hadmitted.
    construct_witness_child_field (BytesAt codecs layouts) payload Hpayload.
    construct_witness_child_field (BytesAt codecs layouts) commitment Hcommitment.
    concatenate_constructed_fields Hpayload Hcommitment Hfields.
    finish_constructed_parent GuardTag Hfields.
  - intros environment Hadmitted. split_concrete_admission Hadmitted.
    construct_witness_child_field (EnvironmentAt codecs layouts) environment Hfields.
    finish_constructed_parent OrderedNilTag Hfields.
  - intros premise initial middle child IHchild rest IHrest Hadmitted. split_concrete_admission Hadmitted.
    construct_witness_child_field (NaturalAt codecs layouts) premise Hpremise.
    construct_witness_child_field (EnvironmentAt codecs layouts) initial Hinitial.
    construct_witness_child_field (EnvironmentAt codecs layouts) middle Hmiddle.
    construct_witness_child_field (PremiseAt codecs layouts) child Hchild.
    construct_witness_child_field (OrderedAt codecs layouts) rest Hrest.
    concatenate_constructed_fields Hchild Hrest Htail1.
    concatenate_constructed_fields Hmiddle Htail1 Htail2.
    concatenate_constructed_fields Hinitial Htail2 Htail3.
    concatenate_constructed_fields Hpremise Htail3 Hfields.
    finish_constructed_parent OrderedConsTag Hfields.
  - intro Hadmitted. pose proof (empty_fields_require_no_allocation codecs) as Hfields.
    eapply prepared_fields_construct_their_exact_parent with (tag := ElementsNilTag) (coefficient := None)
      (meaning := fun _ fields => fields = []);
      [exact Hlayouts|unfold FieldsStable; auto|exact Hfields|
       eapply every_non_natural_layout_accepts_its_absent_coefficient; [exact Hlayouts|discriminate]|].
    intros arena root fields Hnode ->. now constructor.
  - intros element private child IHchild rest IHrest Hadmitted. split_concrete_admission Hadmitted.
    construct_witness_child_field (LogicAt codecs layouts) element Helement.
    construct_witness_child_field (EnvironmentAt codecs layouts) private Hprivate.
    construct_witness_child_field (PremiseAt codecs layouts) child Hchild.
    construct_witness_child_field (ElementsAt codecs layouts) rest Hrest.
    concatenate_constructed_fields Hchild Hrest Htail1.
    concatenate_constructed_fields Hprivate Htail1 Htail2.
    concatenate_constructed_fields Helement Htail2 Hfields.
    finish_constructed_parent ElementsConsTag Hfields.
  - intros owner index activation environment arguments children IH Hadmitted. split_concrete_admission Hadmitted.
    construct_witness_child_field (OwnerAt codecs layouts) owner Howner.
    construct_witness_child_field (NaturalAt codecs layouts) index Hindex.
    construct_witness_child_field (NaturalAt codecs layouts) activation Hactivation.
    construct_witness_child_field (EnvironmentAt codecs layouts) environment Henvironment.
    construct_witness_sequence_field (LogicAt codecs layouts) arguments Harguments.
    construct_witness_child_field (GoalsAt codecs layouts) children Hchildren.
    concatenate_constructed_fields Harguments Hchildren Htail1.
    concatenate_constructed_fields Henvironment Htail1 Htail2.
    concatenate_constructed_fields Hactivation Htail2 Htail3.
    concatenate_constructed_fields Hindex Htail3 Htail4.
    concatenate_constructed_fields Howner Htail4 Hfields.
    finish_constructed_parent HornTag Hfields.
  - intro Hadmitted. pose proof (empty_fields_require_no_allocation codecs) as Hfields.
    eapply prepared_fields_construct_their_exact_parent with (tag := GoalsNilTag) (coefficient := None)
      (meaning := fun _ fields => fields = []);
      [exact Hlayouts|unfold FieldsStable; auto|exact Hfields|
       eapply every_non_natural_layout_accepts_its_absent_coefficient; [exact Hlayouts|discriminate]|].
    intros arena root fields Hnode ->. now constructor.
  - intros atom arguments child IHchild rest IHrest Hadmitted. split_concrete_admission Hadmitted.
    construct_witness_child_field (JudgmentAtomAt codecs layouts) atom Hatom.
    construct_witness_sequence_field (LogicAt codecs layouts) arguments Harguments.
    construct_witness_child_field (HornAt codecs layouts) child Hchild.
    construct_witness_child_field (GoalsAt codecs layouts) rest Hrest.
    concatenate_constructed_fields Hchild Hrest Htail1.
    concatenate_constructed_fields Harguments Htail1 Htail2.
    concatenate_constructed_fields Hatom Htail2 Hfields.
    finish_constructed_parent GoalsConsTag Hfields.
Qed.

Theorem complete_rule_witness_round_trip_uses_the_existing_adapter :
  forall codecs layouts ordinary witness prefix,
  CheckedLayouts ordinary layouts -> C.well_formed_arena prefix ->
  Forall (NaturalAdmitted codecs layouts) (rule_metadata_naturals witness) ->
  exists items suffix root,
    suffix <> [] /\ A.materialize_adapter_items codecs items = Some suffix /\
    A.adapter_run (length items) codecs items (rev prefix) = A.AdapterDone (prefix ++ suffix) /\
    C.well_formed_arena (prefix ++ suffix) /\
    length prefix <= root /\ root < length (prefix ++ suffix) /\
    RuleAt codecs layouts (prefix ++ suffix) root witness /\
    forall recovered, RuleAt codecs layouts (prefix ++ suffix) root recovered -> recovered = witness.
Proof.
  intros codecs layouts ordinary witness prefix Hlayouts Hprefix Hadmitted.
  pose proof (proj1 (every_finite_witness_with_admitted_metadata_is_constructible
    codecs layouts ordinary Hlayouts) witness Hadmitted) as Hconstruct.
  destruct (Hconstruct prefix Hprefix)
    as [output [root [[suffix [items [Houtput Hmaterialize]]] [Hshape [Hlower [Hupper Hread]]]]]].
  subst output. exists items, suffix, root. split.
  - intro Heq. subst suffix. rewrite app_nil_r in Hupper. lia.
  - split; [exact Hmaterialize|]. split.
    + rewrite (@A.adapter_run_materialized_accumulator _ _ _ _ Hmaterialize), rev_involutive.
      reflexivity.
    + split; [exact Hshape|]. split; [exact Hlower|]. split; [exact Hupper|].
      split; [exact Hread|]. intros recovered Hrecovered.
      exact (proj1 (complete_witness_readback_is_unique codecs layouts ordinary
        (prefix ++ suffix) Hlayouts Hshape) root recovered Hrecovered witness Hread).
Qed.

End RewriteEvidenceRepresentation.
