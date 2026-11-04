From Stdlib Require Import List Bool PeanoNat Lia.
From IntegratedRewrite Require Import RewriteEvidenceRepresentation RewriteFieldOccurrences.
From RuntimeGrammar Require Import SourceEquationCarrierDomain.
Import ListNotations.
Module E := RewriteEvidence.RewriteEvidence.
Module R := RewriteEvidenceRepresentation.RewriteEvidenceRepresentation.
Module S := RewriteEvidence.S.
Module G := RewriteEvidence.G.
Module D := SourceEquationCarrierDomain.SourceEquationCarrierDomain.
Module C := S.Canon.
Module A := RewriteEvidenceRepresentation.A.
Module Fields := RewriteFieldOccurrences.RewriteFieldOccurrences.

Module RewriteEvidenceTyping.

Definition EndpointTypingAt shapes variable_sorts theory witness :=
  exists rule left right,
    S.lookup_rule theory (E.witness_reference witness) = Some rule /\
    nth_error (S.terms (S.rule_arena rule)) (S.rule_left rule) = Some left /\
    nth_error (S.terms (S.rule_arena rule)) (S.rule_right rule) = Some right /\
    D.ShapeTyped shapes variable_sorts (D.ValueType (S.node_sort left))
      (fst (E.witness_endpoints witness)) /\
    D.ShapeTyped shapes variable_sorts (D.ValueType (S.node_sort right))
      (snd (E.witness_endpoints witness)).

Section EvidenceBoundary.
Variable meaning : S.PrimitiveMeaning.
Variable theory : S.SourceTheory.
Variable headers : E.HeaderAssignments.
Variable ordinary : list nat.
Variable graphs : list G.Declaration.
Variable ordinary_constructors : list nat.
Variable rows : list E.Registration.
Variable codecs : A.CodecEnvironment.
Variable layouts : R.LayoutAssignment.
Variable ordinary_discriminants : list nat.
Variable arena : C.CoreArena.
Variable shapes : nat -> option D.Shape.
Variable variable_sorts : S.K.ScopedVariable -> S.Core.SortId.

Definition EndpointCheckedEvidenceAt root graph constructor witness :=
  E.RegisteredEvidence meaning theory headers ordinary graphs ordinary_constructors rows
    graph constructor witness /\
  R.RuleAt codecs layouts arena root witness /\
  EndpointTypingAt shapes variable_sorts theory witness /\
  R.CheckedLayouts ordinary_discriminants layouts /\ C.well_formed_arena arena.

Theorem registered_source_nodes_and_actual_values_determine_the_endpoint_type :
  forall graph constructor witness,
  E.RegisteredEvidence meaning theory headers ordinary graphs ordinary_constructors rows
    graph constructor witness ->
  EndpointTypingAt shapes variable_sorts theory witness ->
  exists declaration,
    G.lookup graph graphs = Some declaration /\
    D.ShapeTyped shapes variable_sorts (D.ValueType (G.endpoint_name declaration))
      (fst (E.witness_endpoints witness)) /\
    D.ShapeTyped shapes variable_sorts (D.ValueType (G.endpoint_name declaration))
      (snd (E.witness_endpoints witness)).
Proof.
  intros graph constructor witness Hregistered Htyped.
  inversion Hregistered as [row activation input initial final output grade observed Htable Hin Hvalid]; subst.
  destruct Htable as [_ [_ [_ Hrows]]].
  apply Forall_forall with (x := row) in Hrows; [|exact Hin].
  destruct Hrows as [Hrow _].
  pose proof (E.valid_rule_retains_exact_owner_reference_endpoints_and_grade
    _ _ _ _ _ _ _ _ _ _ Hvalid) as [_ [Hreference _]].
  destruct Htyped as [program [left [right [Hlookup [Hleft [Hright [Hinput Houtput]]]]]]].
  rewrite Hreference in Hlookup.
  pose proof (E.registered_rule_retains_the_exact_source_program _ _ _ _ Hrow) as Hprogram.
  rewrite Hprogram in Hlookup. inversion Hlookup; subst program.
  destruct (E.registered_graph_preserves_both_declared_endpoint_sorts _ _ _ _ Hrow)
    as [declaration [source_left [source_right [Hgraph [Hsource_left [Hsource_right [Hleft_sort Hright_sort]]]]]]].
  rewrite Hleft in Hsource_left. inversion Hsource_left; subst source_left.
  rewrite Hright in Hsource_right. inversion Hsource_right; subst source_right.
  exists declaration. split; [exact Hgraph|].
  rewrite Hleft_sort in Hinput. rewrite Hright_sort in Houtput. auto.
Qed.

Theorem one_checked_root_preserves_registration_readback_and_typed_endpoints :
  forall root graph constructor witness,
  EndpointCheckedEvidenceAt root graph constructor witness ->
  R.RuleAt codecs layouts arena root witness /\
  E.witness_owner witness = S.source_owner theory /\
  exists declaration,
    G.lookup graph graphs = Some declaration /\
    D.ShapeTyped shapes variable_sorts (D.ValueType (G.endpoint_name declaration))
      (fst (E.witness_endpoints witness)) /\
    D.ShapeTyped shapes variable_sorts (D.ValueType (G.endpoint_name declaration))
      (snd (E.witness_endpoints witness)).
Proof.
  intros root graph constructor witness [Hregistered [Hreadback [Htyped _]]].
  split; [exact Hreadback|]. split.
  - destruct (E.registered_evidence_requires_the_exact_registered_source_rule
      _ _ _ _ _ _ _ _ _ _ Hregistered)
      as [row [activation [input [initial [final [output [grade Hfacts]]]]]]].
    tauto.
  - eapply registered_source_nodes_and_actual_values_determine_the_endpoint_type; eauto.
Qed.

Theorem a_second_readback_cannot_replace_the_checked_witness :
  forall root graph constructor witness recovered,
  EndpointCheckedEvidenceAt root graph constructor witness ->
  R.RuleAt codecs layouts arena root recovered -> recovered = witness.
Proof.
  intros root graph constructor witness recovered [_ [Hreadback [_ [Hlayouts Hshape]]]] Hrecovered.
  exact (proj1 (R.complete_witness_readback_is_unique _ _ _ _ Hlayouts Hshape)
    _ _ Hrecovered _ Hreadback).
Qed.

Theorem an_ordinary_constructor_cannot_pass_the_evidence_boundary :
  forall root graph constructor witness,
  In constructor ordinary_constructors ->
  ~ EndpointCheckedEvidenceAt root graph constructor witness.
Proof.
  intros root graph constructor witness Hin [Hregistered _].
  destruct (E.registered_evidence_requires_the_exact_registered_source_rule
    _ _ _ _ _ _ _ _ _ _ Hregistered)
    as [row [activation [input [initial [final [output [grade
      [_ [_ [Hconstructor [Hsource _]]]]]]]]]]].
  apply (E.registered_constructor_is_separate_from_ordinary_constructors _ _ _ _ Hsource).
  now rewrite Hconstructor.
Qed.
End EvidenceBoundary.



Definition control_shapes label :=
  if Nat.eqb label 37 then Some (D.FixedShape 10 []) else None.
Definition control_variables (_ : S.K.ScopedVariable) := 10.
Definition control_value : S.Value := S.K.LogicApplication 37 [].

Example a_general_source_table_needs_no_fixed_equation_operators :
  D.ShapeTyped control_shapes control_variables (D.ValueType 10) control_value /\
  Forall (fun label => control_shapes label = None) [0; 1; 2; 3; 4].
Proof.
  split.
  - econstructor; [apply D.signature_fixed; reflexivity|constructor].
  - repeat constructor.
Qed.

Example a_forged_endpoint_sort_fails_the_same_general_source_table :
  ~ D.ShapeTyped control_shapes control_variables (D.ValueType 11) control_value.
Proof.
  intros Htyped. inversion Htyped; subst.
  match goal with Hsignature : D.HasShapeSignature _ _ _ _ |- _ =>
    inversion Hsignature; subst; simpl in *; discriminate end.
Qed.

Definition control_owner : S.SourceOwner := {|
  S.owner_language := [1]; S.owner_theory := [2];
  S.owner_semantic_image := [3]; S.owner_cost_image := None |}.
Definition control_node : S.TermNode := {|
  S.node_sort := 10; S.node_form := S.SourceConstructor 37 [] |}.
Definition control_arena (guarded : bool) : S.Arena := {|
  S.variables := []; S.terms := [control_node];
  S.premises := if guarded then [S.Guard [7] [8]] else [];
  S.premise_roots := if guarded then [0; 0] else [] |}.
Definition control_rule (guarded : bool) : S.SourceRule := {|
  S.rule_arena := control_arena guarded;
  S.rule_left := 0; S.rule_right := 0; S.rule_grade := None |}.
Definition control_theory : S.SourceTheory := {|
  S.source_owner := control_owner; S.source_equations := [];
  S.source_rewrites := [control_rule false; control_rule true];
  S.source_judgment_clauses := [] |}.
Definition control_source_term arena root value (environment : S.Environment) :=
  nth_error (S.terms arena) root = Some control_node /\
  value = control_value /\ environment = [].
Definition control_meaning : S.PrimitiveMeaning := {|
  S.term_matches := fun _ arena _ root value environment => control_source_term arena root value environment;
  S.term_instantiates := fun _ arena _ root environment value => control_source_term arena root value environment;
  S.freshness_true := fun _ _ _ => False;
  S.collection_has_elements := fun _ _ => False;
  S.intrinsic_computes := fun _ _ _ => False;
  S.guard_true := fun _ _ _ payload commitment environment =>
    payload = [7] /\ commitment = [8] /\ environment = [] |}.
Definition control_children (guarded : bool) :=
  if guarded then E.ordered_cons 0 [] [] (E.guard_witness [7] [8])
    (E.ordered_cons 0 [] [] (E.guard_witness [7] [8]) (E.ordered_nil []))
  else E.ordered_nil [].
Definition control_witness (guarded : bool) :=
  E.rule_witness control_owner (S.RewriteRef (if guarded then 1 else 0)) 0
    control_value [] [] control_value None (control_children guarded).
Definition control_headers := E.header_assignments control_owner [(0, 20); (1, 20)].
Definition control_graphs := [G.declaration 20 10].
Definition control_row (guarded : bool) := E.registration (if guarded then 71 else 70)
  control_owner 20 (if guarded then 1 else 0) (control_rule guarded) [].
Definition control_rows := [control_row false; control_row true].

Example the_base_and_premise_bearing_source_witnesses_are_valid : forall (guarded : bool),
  E.ValidRule control_meaning control_theory (S.RewriteRef (if guarded then 1 else 0)) 0
    control_value [] [] control_value None (control_witness guarded).
Proof.
  intros guarded. destruct guarded; unfold control_witness.
  - eapply E.valid_rule with (rule := control_rule true).
    + reflexivity.
    + repeat split.
    + simpl. econstructor.
      * eapply E.valid_guard; [reflexivity|repeat split].
      * econstructor.
        -- eapply E.valid_guard; [reflexivity|repeat split].
        -- constructor.
    + repeat split.
    + constructor.
  - eapply E.valid_rule with (rule := control_rule false).
    + reflexivity.
    + repeat split.
    + constructor.
    + repeat split.
    + constructor.
Qed.

Example both_witnesses_have_independently_checked_endpoint_types : forall (guarded : bool),
  EndpointTypingAt control_shapes control_variables control_theory (control_witness guarded).
Proof.
  intros guarded. exists (control_rule guarded), control_node, control_node.
  destruct guarded; repeat split;
    apply (proj1 a_general_source_table_needs_no_fixed_equation_operators).
Qed.

Example omitting_a_repeated_premise_does_not_supply_valid_evidence :
  ~ E.ValidRule control_meaning control_theory (S.RewriteRef 1) 0
    control_value [] [] control_value None
    (E.rule_witness control_owner (S.RewriteRef 1) 0 control_value [] [] control_value None
      (E.ordered_cons 0 [] [] (E.guard_witness [7] [8]) (E.ordered_nil []))).
Proof.
  intros Hvalid. inversion Hvalid; subst.
  match goal with Hrule : S.lookup_rule _ _ = Some _ |- _ =>
    cbn in Hrule; inversion Hrule; subst end.
  match goal with Hordered : E.ValidOrdered _ _ _ _ _ _ _ _ _ |- _ =>
    pose proof (E.ordered_witness_retains_premise_order_and_multiplicity _ _ _ _ _ _ _ _ _ Hordered) as Hroots;
    discriminate Hroots end.
Qed.

Example equal_endpoints_do_not_identify_the_two_valid_rule_witnesses :
  E.witness_endpoints (control_witness false) = E.witness_endpoints (control_witness true) /\
  control_witness false <> control_witness true.
Proof.
  split; [reflexivity|].
  eapply E.distinct_source_rules_remain_distinct_evidence;
    [apply the_base_and_premise_bearing_source_witnesses_are_valid|
     apply the_base_and_premise_bearing_source_witnesses_are_valid|discriminate].
Qed.

Example both_source_rules_have_exact_registration :
  E.RegistrationTableMatchesSource control_theory control_headers [10]
    control_graphs [37] control_rows.
Proof.
  split.
  - split; [reflexivity|]. split.
    + repeat constructor; simpl; intuition discriminate.
    + constructor.
      * exists (control_rule false), (G.declaration 20 10), control_node, control_node.
        repeat split.
      * constructor; [|constructor].
        exists (control_rule true), (G.declaration 20 10), control_node, control_node.
        repeat split.
  - split; [exists (Some 10); reflexivity|]. split.
    + repeat constructor; simpl; intuition discriminate.
    + constructor.
      * split.
        -- unfold E.RegistrationMatchesSource. repeat split; try (simpl; intuition discriminate).
           exists (G.declaration 20 10), control_node, control_node. repeat split.
        -- now left.
      * constructor; [|constructor]. split.
        -- unfold E.RegistrationMatchesSource. repeat split; try (simpl; intuition discriminate).
           exists (G.declaration 20 10), control_node, control_node. repeat split.
        -- right. now left.
Qed.

Example both_valid_witnesses_are_registered : forall (guarded : bool),
  E.RegisteredEvidence control_meaning control_theory control_headers [10]
    control_graphs [37] control_rows 20 (if guarded then 71 else 70) (control_witness guarded).
Proof.
  intros guarded.
  change (E.RegisteredEvidence control_meaning control_theory control_headers [10]
    control_graphs [37] control_rows (E.registration_graph (control_row guarded))
    (E.registration_constructor (control_row guarded)) (control_witness guarded)).
  eapply E.registered_evidence.
  - exact both_source_rules_have_exact_registration.
  - destruct guarded; [right; left|left]; reflexivity.
  - apply the_base_and_premise_bearing_source_witnesses_are_valid.
Qed.

Definition control_tag_ordinal tag :=
  match tag with
  | R.NaturalTag => 0 | R.BytesTag => 1 | R.OwnerTag => 2 | R.SlotTag => 3
  | R.LogicVariableTag => 4 | R.LogicApplicationTag => 5
  | R.EnvironmentEntryTag => 6 | R.EnvironmentTag => 7 | R.RewriteReferenceTag => 8
  | R.EquationReferenceTag S.Forward => 9 | R.EquationReferenceTag S.Reverse => 10
  | R.JudgmentAtomTag => 11
  | R.InvocationTag S.Intr.ExactTermEq => 12 | R.InvocationTag S.Intr.Utf8AtEnd => 13
  | R.InvocationTag S.Intr.Utf8ScalarAt => 14 | R.InvocationTag S.Intr.Utf8Slice => 15
  | R.InvocationTag S.Intr.CheckedNatAdd => 16 | R.InvocationTag S.Intr.TextPlanMaterialize => 17
  | R.RuleTag => 18 | R.FreshnessTag => 19 | R.TransitionTag => 20 | R.JudgmentTag => 21
  | R.ForAllTag => 22 | R.IntrinsicTag => 23 | R.GuardTag => 24
  | R.OrderedNilTag => 25 | R.OrderedConsTag => 26
  | R.ElementsNilTag => 27 | R.ElementsConsTag => 28 | R.HornTag => 29
  | R.GoalsNilTag => 30 | R.GoalsConsTag => 31
  end.

Definition control_layouts tag :=
  A.semantic_adapter_layout
    (A.operator_layout 0 (control_tag_ordinal tag) (100 + control_tag_ordinal tag)
      (match tag with R.NaturalTag => Some 19 | _ => None end))
    (R.expected_fields tag).
Definition control_codecs codec :=
  if Nat.eqb codec 19 then Some Fields.fixture_codec else None.

Lemma control_tag_ordinals_are_distinct : forall left right,
  control_tag_ordinal left = control_tag_ordinal right -> left = right.
Proof.
  intros left right. destruct left; destruct right;
    repeat match goal with
    | orientation : S.Orientation |- _ => destruct orientation
    | opcode : S.Intr.IntrinsicOpcode |- _ => destruct opcode
    end; cbn; congruence.
Qed.

Example control_layouts_are_checked : R.CheckedLayouts [50] control_layouts.
Proof.
  split.
  - intros left right Hsame. apply control_tag_ordinals_are_distinct.
    apply Nat.add_cancel_l with (p := 100). exact Hsame.
  - split.
    + intros tag Hordinary.
      change (50 = 100 + control_tag_ordinal tag \/ False) in Hordinary. lia.
    + split; [intros; reflexivity|]. exists 19. split; [reflexivity|].
      intros tag Hnot. destruct tag; [contradiction|..]; reflexivity.
Qed.

Example both_registered_witnesses_inhabit_the_complete_endpoint_boundary :
  forall (guarded : bool), exists items arena root,
    arena <> [] /\
    A.materialize_adapter_items control_codecs items = Some arena /\
    A.adapter_run (length items) control_codecs items [] = A.AdapterDone arena /\
    EndpointCheckedEvidenceAt control_meaning control_theory control_headers [10]
      control_graphs [37] control_rows control_codecs control_layouts [50]
      arena control_shapes control_variables root 20 (if guarded then 71 else 70)
      (control_witness guarded) /\
    forall recovered, R.RuleAt control_codecs control_layouts arena root recovered ->
      recovered = control_witness guarded.
Proof.
  intros guarded.
  assert (Hadmitted : Forall (R.NaturalAdmitted control_codecs control_layouts)
    (R.rule_metadata_naturals (control_witness guarded))).
  { apply Forall_forall. intros value _. exists (Some (C.scalar 19 [value])). reflexivity. }
  assert (Hempty : C.well_formed_arena ([] : C.CoreArena)).
  { intros [|index] fields Hnth; discriminate. }
  destruct (R.complete_rule_witness_round_trip_uses_the_existing_adapter
    control_codecs control_layouts [50] (control_witness guarded) []
    control_layouts_are_checked Hempty Hadmitted)
    as [items [arena [root [Hnonempty [Hmaterialize [Hrun [Hshape [_ [_ [Hread Hunique]]]]]]]]]].
  exists items, arena, root. split; [exact Hnonempty|].
  split; [exact Hmaterialize|]. split; [exact Hrun|]. split; [|exact Hunique].
  split; [apply both_valid_witnesses_are_registered|]. split; [exact Hread|].
  split; [apply both_witnesses_have_independently_checked_endpoint_types|].
  split; [exact control_layouts_are_checked|exact Hshape].
Qed.

End RewriteEvidenceTyping.
