From Stdlib Require Import List PeanoNat Lia.
From IntegratedRewrite Require Import RewriteEvidenceEquationUse.
Import ListNotations.
Module Q := RewriteEvidenceEquationUse.RewriteEvidenceEquationUse.
Module E := RewriteEvidenceEquationUse.E.
Module ET := RewriteEvidenceEquationUse.ET.
Module G := RewriteEvidenceEquationUse.G.
Module S := RewriteEvidenceEquationUse.S.
Module R := RewriteEvidenceEquationUse.R.
Module D := RewriteEvidenceEquationUse.D.
Module A := RewriteEvidenceEquationUse.A.
Module C := RewriteEvidenceEquationUse.C.
Module View := RewriteEvidenceEquationUse.View.

Module RewriteGraphLevelClosure.

Section LevelBoundary.
Context {Retained : Type}.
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
Variable shapes : nat -> option D.Shape.
Variable variable_sorts : S.K.ScopedVariable -> S.Core.SortId.
Variable value_context : View.SourceContext.
Variable symbolic : Retained -> option S.Value.
Variable evidence : Retained -> option (C.CoreArena * nat * nat * nat * E.RuleWitness).
Variable endpoint_handles : Retained -> option (Retained * Retained).

Definition OperandAt := Q.OperandAt meaning theory headers ordinary graphs ordinary_constructors rows
  codecs layouts ordinary_discriminants shapes variable_sorts value_context symbolic evidence.

Definition EndpointOperandsAt (parent left right : @Q.Operand Retained) :=
  endpoint_handles (Q.operand_handle parent) = Some (Q.operand_handle left, Q.operand_handle right) /\
  Q.operand_symbolic left = fst (E.witness_endpoints (Q.operand_witness parent)) /\
  Q.operand_symbolic right = snd (E.witness_endpoints (Q.operand_witness parent)).

Inductive LevelEvidenceAt : nat -> @Q.Operand Retained -> Prop :=
| level_base : forall parent declaration,
    OperandAt parent ->
    G.lookup (Q.operand_graph parent) graphs = Some declaration ->
    In (G.endpoint_name declaration) ordinary ->
    LevelEvidenceAt 1 parent
| level_higher : forall level parent declaration left right,
    OperandAt parent ->
    G.lookup (Q.operand_graph parent) graphs = Some declaration ->
    EndpointOperandsAt parent left right ->
    Q.operand_graph left = G.endpoint_name declaration ->
    Q.operand_graph right = G.endpoint_name declaration ->
    LevelEvidenceAt level left -> LevelEvidenceAt level right ->
    LevelEvidenceAt (S level) parent.

Lemma a_level_certificate_retains_the_existing_operand_admission : forall level value,
  LevelEvidenceAt level value -> OperandAt value.
Proof. intros level value Hlevel. inversion Hlevel; assumption. Qed.

Lemma an_admitted_operand_retains_the_checked_registry : forall value,
  OperandAt value -> exists selected, G.admit_registry ordinary graphs = Some selected.
Proof.
  intros value [_ [_ [[Hregistered _] _]]]. inversion Hregistered; subst.
  match goal with Htable : E.RegistrationTableMatchesSource _ _ _ _ _ _ |- _ =>
    exact (proj1 (proj2 Htable)) end.
Qed.

Theorem finite_evidence_levels_have_the_existing_declared_root_rank : forall level value,
  LevelEvidenceAt level value ->
  exists root, 0 < level /\ G.Rooted ordinary graphs (Q.operand_graph value) root level.
Proof.
  intros level value Hlevel. induction Hlevel as
    [parent declaration Hoperand Hlookup Hordinary|
     level parent declaration left right Hoperand Hlookup Hhandles Hleft Hright
       Hleft_level IHleft Hright_level IHright].
  - destruct (an_admitted_operand_retains_the_checked_registry _ Hoperand) as [selected Hadmit].
    apply G.registry_admission_is_exact in Hadmit. destruct Hadmit as [_ [_ [Hdisjoint _]]].
    apply G.lookup_has_exact_declaration in Hlookup. destruct Hlookup as [Hin Hname].
    exists (G.endpoint_name declaration). split; [lia|]. rewrite <- Hname.
    econstructor; [apply Hdisjoint; exact Hin|exact Hin|constructor; exact Hordinary].
  - destruct (an_admitted_operand_retains_the_checked_registry _ Hoperand) as [selected Hadmit].
    apply G.registry_admission_is_exact in Hadmit. destruct Hadmit as [_ [_ [Hdisjoint _]]].
    apply G.lookup_has_exact_declaration in Hlookup. destruct Hlookup as [Hin Hname].
    destruct IHleft as [root [Hpositive Hroot]].
    exists root. split; [lia|]. rewrite <- Hname.
    econstructor; [apply Hdisjoint; exact Hin|exact Hin|]. now rewrite <- Hleft.
Qed.

Theorem a_level_certificate_uses_the_existing_finite_resolver : forall level value,
  LevelEvidenceAt level value ->
  exists root, G.resolve_root ordinary graphs (Q.operand_graph value) = Some (root, level) /\
    In root ordinary /\ level <= length graphs.
Proof.
  intros level value Hlevel.
  destruct (finite_evidence_levels_have_the_existing_declared_root_rank _ _ Hlevel) as [root [_ Hroot]].
  pose proof (a_level_certificate_retains_the_existing_operand_admission _ _ Hlevel) as Hoperand.
  destruct (an_admitted_operand_retains_the_checked_registry _ Hoperand) as [selected Hadmit].
  apply G.registry_admission_is_exact in Hadmit. destruct Hadmit as [_ [Hdistinct _]].
  exists root. split.
  - now apply G.bounded_resolution_is_exact.
  - split; [eapply G.rooted_endpoint_is_ordinary; exact Hroot|].
    eapply G.every_rooted_chain_fits_the_declaration_roster; eauto.
Qed.

Theorem an_admitted_graph_cannot_change_its_evidence_level : forall first second left right,
  LevelEvidenceAt first left -> LevelEvidenceAt second right ->
  Q.operand_graph left = Q.operand_graph right -> first = second.
Proof.
  intros first second left right Hleft Hright Hsame.
  destruct (a_level_certificate_uses_the_existing_finite_resolver _ _ Hleft) as [left_root [Hfirst _]].
  destruct (a_level_certificate_uses_the_existing_finite_resolver _ _ Hright) as [right_root [Hsecond _]].
  rewrite Hsame in Hfirst. rewrite Hfirst in Hsecond. now inversion Hsecond.
Qed.

Theorem every_higher_node_retains_both_exact_lower_evidence_operands : forall level parent,
  LevelEvidenceAt (S (S level)) parent ->
  exists declaration left right,
    OperandAt parent /\
    G.lookup (Q.operand_graph parent) graphs = Some declaration /\
    EndpointOperandsAt parent left right /\
    Q.operand_graph left = G.endpoint_name declaration /\
    Q.operand_graph right = G.endpoint_name declaration /\
    LevelEvidenceAt (S level) left /\ LevelEvidenceAt (S level) right /\
    OperandAt left /\ OperandAt right.
Proof.
  intros level parent Hlevel. inversion Hlevel; subst.
  assert (Hleft : OperandAt left) by
    (eapply a_level_certificate_retains_the_existing_operand_admission; eassumption).
  assert (Hright : OperandAt right) by
    (eapply a_level_certificate_retains_the_existing_operand_admission; eassumption).
  exists declaration, left, right. tauto.
Qed.

Theorem every_level_retains_its_exact_registered_source_execution : forall level value,
  LevelEvidenceAt level value ->
  exists row activation input initial final output grade,
    In row rows /\ E.registration_graph row = Q.operand_graph value /\
    E.registration_constructor row = Q.operand_constructor value /\
    S.lookup_rule theory (S.RewriteRef (E.registration_rule row)) = Some (E.registration_program row) /\
    S.RuleDerivation meaning theory (S.RewriteRef (E.registration_rule row)) activation
      input initial final output grade /\
    E.witness_owner (Q.operand_witness value) = S.source_owner theory /\
    E.witness_endpoints (Q.operand_witness value) = (input, output) /\
    E.witness_grade (Q.operand_witness value) = grade.
Proof.
  intros level value Hlevel.
  pose proof (a_level_certificate_retains_the_existing_operand_admission _ _ Hlevel) as Hoperand.
  destruct Hoperand as [_ [_ [[Hregistered _] _]]].
  destruct (E.registered_evidence_requires_the_exact_registered_source_rule
    _ _ _ _ _ _ _ _ _ _ Hregistered)
    as [row [activation [input [initial [final [output [grade Hfacts]]]]]]].
  destruct Hfacts as [Hin [Hgraph [Hconstructor [_ [Hlookup [Hstep [Howner [Hendpoints Hgrade]]]]]]]].
  exists row, activation, input, initial, final, output, grade. tauto.
Qed.

Theorem equal_endpoint_sorts_cannot_transfer_a_rule_between_graphs :
  forall level value rule expected,
  LevelEvidenceAt level value ->
  E.witness_reference (Q.operand_witness value) = S.RewriteRef rule ->
  In (rule, expected) (E.header_rule_graphs headers) -> Q.operand_graph value = expected.
Proof.
  intros level value rule expected Hlevel Hreference Hassigned.
  pose proof (a_level_certificate_retains_the_existing_operand_admission _ _ Hlevel) as Hoperand.
  destruct Hoperand as [_ [_ [[Hregistered _] _]]].
  eapply E.a_rule_cannot_move_to_another_graph_with_the_same_endpoint; eauto.
Qed.
End LevelBoundary.

Inductive ControlRule := First | Second | Prefer | Back | Higher.
Definition control_tags := [First; Second; Prefer; Back; Higher].
Definition control_index tag :=
  match tag with First => 0 | Second => 1 | Prefer => 2 | Back => 3 | Higher => 4 end.
Definition control_constructor tag := 70 + control_index tag.
Definition control_graph tag :=
  match tag with First | Second => 20 | Prefer | Back => 21 | Higher => 22 end.
Definition control_sort tag :=
  match tag with First | Second => 10 | Prefer | Back => 20 | Higher => 21 end.
Definition control_left (parallel : bool) tag :=
  match tag with First => 37 | Second => if parallel then 37 else 38
  | Prefer => 70 | Back => 71 | Higher => 72 end.
Definition control_right (parallel : bool) tag :=
  match tag with First => 38 | Second => if parallel then 38 else 39
  | Prefer => 71 | Back => 70 | Higher => 73 end.
Definition control_value constructor : S.Value := S.K.LogicApplication (constructor + 20) [].
Definition control_node sort constructor : S.TermNode :=
  {| S.node_sort := sort; S.node_form := S.SourceConstructor constructor [] |}.
Definition control_program sort left right : S.SourceRule := {|
  S.rule_arena := {| S.variables := []; S.terms := [control_node sort left; control_node sort right];
    S.premises := []; S.premise_roots := [] |};
  S.rule_left := 0; S.rule_right := 1; S.rule_grade := None |}.
Definition control_rule parallel tag :=
  control_program (control_sort tag) (control_left parallel tag) (control_right parallel tag).
Definition control_theory parallel : S.SourceTheory := {|
  S.source_owner := ET.control_owner;
  S.source_equations := [control_program 20 70 71];
  S.source_rewrites := map (control_rule parallel) control_tags;
  S.source_judgment_clauses := [] |}.
Definition control_term arena root value (environment : S.Environment) :=
  exists sort constructor,
    nth_error (S.terms arena) root = Some (control_node sort constructor) /\
    value = control_value constructor /\ environment = [].
Definition control_meaning : S.PrimitiveMeaning := {|
  S.term_matches := fun _ arena _ root value environment => control_term arena root value environment;
  S.term_instantiates := fun _ arena _ root environment value => control_term arena root value environment;
  S.freshness_true := fun _ _ _ => False;
  S.collection_has_elements := fun _ _ => False;
  S.intrinsic_computes := fun _ _ _ => False;
  S.guard_true := fun _ _ _ _ _ _ => False |}.
Definition control_witness parallel tag :=
  E.rule_witness ET.control_owner (S.RewriteRef (control_index tag)) 0
    (control_value (control_left parallel tag)) [] []
    (control_value (control_right parallel tag)) None (E.ordered_nil []).
Definition control_graphs := [G.declaration 20 10; G.declaration 21 20;
  G.declaration 22 21; G.declaration 23 10].
Definition control_headers := E.header_assignments ET.control_owner
  [(0, 20); (1, 20); (2, 21); (3, 21); (4, 22)].
Definition control_row parallel tag := E.registration (control_constructor tag)
  ET.control_owner (control_graph tag) (control_index tag) (control_rule parallel tag) [].
Definition control_rows parallel := map (control_row parallel) control_tags.
Definition control_shapes operator :=
  match operator with
  | 57 | 58 | 59 => Some (D.FixedShape 10 [])
  | 90 | 91 => Some (D.FixedShape 20 [])
  | 92 | 93 => Some (D.FixedShape 21 [])
  | 94 => Some (D.FixedShape 22 [])
  | _ => None end.
Definition control_context : View.SourceContext := {|
  View.context_owner := ET.control_owner;
  View.context_sorts := []; View.context_constructors := [];
  View.context_operators := fun operator => match operator with
    | 90 => Some (RewriteEvidenceEquationUse.Op.ConstructorOperator 70)
    | 91 => Some (RewriteEvidenceEquationUse.Op.ConstructorOperator 71)
    | 92 => Some (RewriteEvidenceEquationUse.Op.ConstructorOperator 72)
    | 93 => Some (RewriteEvidenceEquationUse.Op.ConstructorOperator 73)
    | 94 => Some (RewriteEvidenceEquationUse.Op.ConstructorOperator 74)
    | _ => None end;
  View.context_literal_admitted := fun _ _ => False |}.

Lemma control_witnesses_are_actual_source_derivations : forall parallel tag,
  E.ValidRule control_meaning (control_theory parallel) (S.RewriteRef (control_index tag)) 0
    (control_value (control_left parallel tag)) [] []
    (control_value (control_right parallel tag)) None (control_witness parallel tag).
Proof.
  intros parallel tag. unfold control_witness.
  eapply E.valid_rule with (rule := control_rule parallel tag).
  - destruct tag; reflexivity.
  - exists (control_sort tag), (control_left parallel tag). repeat split.
  - constructor.
  - exists (control_sort tag), (control_right parallel tag). repeat split.
  - constructor.
Qed.

Lemma control_registration_matches_the_complete_source : forall parallel,
  E.RegistrationTableMatchesSource (control_theory parallel) control_headers [10]
    control_graphs [37; 38; 39] (control_rows parallel).
Proof.
  intros parallel. split.
  - split; [reflexivity|]. split.
    + repeat constructor; simpl; intuition discriminate.
    + repeat constructor; eexists; eexists; eexists; eexists; repeat split; destruct parallel; reflexivity.
  - split; [exists (Some 10); reflexivity|]. split.
    + repeat constructor; simpl; intuition discriminate.
    + apply Forall_forall. intros row Hin. unfold control_rows in Hin.
      apply in_map_iff in Hin. destruct Hin as [tag [<- _]]. split.
      * unfold E.RegistrationMatchesSource. split; [reflexivity|]. split.
        -- destruct tag; simpl; intuition discriminate.
        -- split; [destruct tag; reflexivity|]. split; [reflexivity|].
           exists (G.declaration (control_graph tag) (control_sort tag)),
             (control_node (control_sort tag) (control_left parallel tag)),
             (control_node (control_sort tag) (control_right parallel tag)).
           destruct tag; repeat split.
      * destruct tag; simpl; tauto.
Qed.

Lemma control_witnesses_are_registered_at_their_exact_graphs : forall parallel tag,
  E.RegisteredEvidence control_meaning (control_theory parallel) control_headers [10]
    control_graphs [37; 38; 39] (control_rows parallel) (control_graph tag)
    (control_constructor tag) (control_witness parallel tag).
Proof.
  intros parallel tag.
  change (E.RegisteredEvidence control_meaning (control_theory parallel) control_headers [10]
    control_graphs [37; 38; 39] (control_rows parallel) (E.registration_graph (control_row parallel tag))
    (E.registration_constructor (control_row parallel tag)) (control_witness parallel tag)).
  eapply E.registered_evidence.
  - apply control_registration_matches_the_complete_source.
  - unfold control_rows. apply in_map. destruct tag; simpl; tauto.
  - apply control_witnesses_are_actual_source_derivations.
Qed.

Lemma control_endpoints_have_their_actual_source_sorts : forall parallel tag,
  ET.EndpointTypingAt control_shapes ET.control_variables (control_theory parallel)
    (control_witness parallel tag).
Proof.
  intros parallel tag.
  exists (control_rule parallel tag),
    (control_node (control_sort tag) (control_left parallel tag)),
    (control_node (control_sort tag) (control_right parallel tag)).
  split; [destruct tag; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  destruct parallel, tag; split.
  all: econstructor; [apply D.signature_fixed; reflexivity|constructor].
Qed.

Definition EncodedControlAt parallel tag (encoded : C.CoreArena * nat) :=
  exists items,
    A.materialize_adapter_items ET.control_codecs items = Some (fst encoded) /\
    C.well_formed_arena (fst encoded) /\
    R.RuleAt ET.control_codecs ET.control_layouts (fst encoded) (snd encoded) (control_witness parallel tag).

Lemma every_control_witness_uses_the_existing_codec : forall parallel tag,
  exists encoded, EncodedControlAt parallel tag encoded.
Proof.
  intros parallel tag.
  assert (Hadmitted : Forall (R.NaturalAdmitted ET.control_codecs ET.control_layouts)
    (R.rule_metadata_naturals (control_witness parallel tag))).
  { apply Forall_forall. intros value _. exists (Some (C.scalar 19 [value])). reflexivity. }
  assert (Hempty : C.well_formed_arena ([] : C.CoreArena)).
  { intros [|index] fields Hnth; discriminate. }
  destruct (R.complete_rule_witness_round_trip_uses_the_existing_adapter
    ET.control_codecs ET.control_layouts [50] (control_witness parallel tag) []
    ET.control_layouts_are_checked Hempty Hadmitted)
    as [items [arena [root [_ [Hmaterialize [_ [Hshape [_ [_ [Hread _]]]]]]]]]].
  exists (arena, root), items. auto.
Qed.

Lemma the_finite_control_roster_has_actual_encoded_witnesses : forall parallel,
  exists encoded, forall tag, EncodedControlAt parallel tag (encoded tag).
Proof.
  intros parallel.
  destruct (every_control_witness_uses_the_existing_codec parallel First) as [first Hfirst].
  destruct (every_control_witness_uses_the_existing_codec parallel Second) as [second Hsecond].
  destruct (every_control_witness_uses_the_existing_codec parallel Prefer) as [prefer Hprefer].
  destruct (every_control_witness_uses_the_existing_codec parallel Back) as [back Hback].
  destruct (every_control_witness_uses_the_existing_codec parallel Higher) as [higher Hhigher].
  exists (fun tag => match tag with First => first | Second => second | Prefer => prefer
    | Back => back | Higher => higher end). intros []; assumption.
Qed.

Definition control_observations : S.PrimitiveObservations := {|
  S.match_observed := S.term_matches control_meaning;
  S.instantiation_observed := S.term_instantiates control_meaning;
  S.freshness_observed := S.freshness_true control_meaning;
  S.elements_observed := S.collection_has_elements control_meaning;
  S.intrinsic_observed := S.intrinsic_computes control_meaning;
  S.guard_observed := S.guard_true control_meaning |}.

Lemma control_observations_preserve_the_existing_source_meaning :
  S.LocalRefinement control_meaning control_observations.
Proof. constructor; intros; assumption. Qed.

Definition control_equation_left direction := match direction with
  | S.Forward => First | S.Reverse => Second end.
Definition control_equation_right direction := match direction with
  | S.Forward => Second | S.Reverse => First end.
Definition control_equation_completion parallel (direction : S.Orientation) :
  S.CompletionObservation control_observations (control_theory parallel)
    (S.orient_equation (control_program 20 70 71) direction) 0 [].
Proof.
  refine {| S.completed_output := control_value (control_constructor (control_equation_right direction));
    S.completed_grade := None |}.
  - destruct direction; [exists 20, 71|exists 20, 70]; repeat split.
  - exact I.
Defined.

Definition control_equation_frame parallel (direction : S.Orientation) :
  RewriteEvidenceEquationUse.P.CompletedSourceFrame control_meaning control_observations (control_theory parallel).
Proof.
  refine {| RewriteEvidenceEquationUse.P.completed_reference := S.EquationRef 0 direction;
    RewriteEvidenceEquationUse.P.completed_rule := S.orient_equation (control_program 20 70 71) direction;
    RewriteEvidenceEquationUse.P.completed_activation := 0;
    RewriteEvidenceEquationUse.P.completed_input := control_value (control_constructor (control_equation_left direction));
    RewriteEvidenceEquationUse.P.completed_initial := [];
    RewriteEvidenceEquationUse.P.completed_final := S.initial_frame
      (S.orient_equation (control_program 20 70 71) direction) [];
    RewriteEvidenceEquationUse.P.completed_construction := control_equation_completion parallel direction |}.
  - reflexivity.
  - destruct direction; [exists 20, 70|exists 20, 71]; repeat split.
  - constructor.
  - reflexivity.
Defined.

Definition control_comparison parallel (_ : unit) endpoint :=
  let value := match endpoint with Q.SourceEndpoint => control_value 37 | Q.TargetEndpoint => control_value 38 end in
  Some (Q.comparison_request (control_theory parallel) 10 value value, true).

Lemma control_comparisons_retain_exact_identity_inputs : forall parallel call endpoint request,
  control_comparison parallel call endpoint = Some (request, true) ->
  Q.comparison_left request = Q.comparison_right request.
Proof. intros parallel call [] request Hcall; inversion Hcall; reflexivity. Qed.

Section ControlRoster.
Variable parallel : bool.
Variable encoded : ControlRule -> C.CoreArena * nat.
Hypothesis Hencoded : forall tag, EncodedControlAt parallel tag (encoded tag).

Definition control_operand tag := Q.operand tag (control_value (control_constructor tag))
  (fst (encoded tag)) (snd (encoded tag)) (control_graph tag) (control_constructor tag)
  (control_witness parallel tag).
Definition control_symbolic tag := Some (control_value (control_constructor tag)).
Definition control_evidence tag := Some (fst (encoded tag), snd (encoded tag),
  control_graph tag, control_constructor tag, control_witness parallel tag).
Definition control_endpoint_handles tag := match tag with
  | First | Second => None | Prefer => Some (First, Second)
  | Back => Some (Second, First) | Higher => Some (Prefer, Back) end.
Definition control_operand_at := OperandAt control_meaning (control_theory parallel) control_headers [10]
  control_graphs [37; 38; 39] (control_rows parallel) ET.control_codecs ET.control_layouts [50]
  control_shapes ET.control_variables control_context control_symbolic control_evidence.
Definition control_level := LevelEvidenceAt control_meaning (control_theory parallel) control_headers [10]
  control_graphs [37; 38; 39] (control_rows parallel) ET.control_codecs ET.control_layouts [50]
  control_shapes ET.control_variables control_context control_symbolic control_evidence control_endpoint_handles.

Lemma every_encoded_control_operand_has_complete_endpoint_admission : forall tag,
  control_operand_at (control_operand tag).
Proof.
  intros tag. destruct (Hencoded tag) as [items [_ [Hshape Hread]]].
  split; [reflexivity|]. split; [reflexivity|]. split.
  - split; [apply control_witnesses_are_registered_at_their_exact_graphs|]. split; [exact Hread|].
    split; [apply control_endpoints_have_their_actual_source_sorts|].
    split; [exact ET.control_layouts_are_checked|exact Hshape].
  - split.
    + destruct tag.
      all: econstructor; [apply D.signature_fixed; reflexivity|constructor].
    + split; [reflexivity|]. exists (control_constructor tag + 20), []. split; [reflexivity|].
      destruct tag; reflexivity.
Qed.

Example the_two_base_witnesses_have_level_one :
  control_level 1 (control_operand First) /\ control_level 1 (control_operand Second).
Proof.
  split.
  all: eapply level_base with (declaration := G.declaration 20 10);
    [apply every_encoded_control_operand_has_complete_endpoint_admission|reflexivity|now left].
Qed.

Example both_nonparallel_directions_have_level_two :
  control_level 2 (control_operand Prefer) /\ control_level 2 (control_operand Back).
Proof.
  destruct the_two_base_witnesses_have_level_one as [Hfirst Hsecond]. split.
  - eapply level_higher with (declaration := G.declaration 21 20)
      (left := control_operand First) (right := control_operand Second).
    + apply every_encoded_control_operand_has_complete_endpoint_admission.
    + reflexivity.
    + repeat split.
    + reflexivity.
    + reflexivity.
    + exact Hfirst.
    + exact Hsecond.
  - eapply level_higher with (declaration := G.declaration 21 20)
      (left := control_operand Second) (right := control_operand First).
    + apply every_encoded_control_operand_has_complete_endpoint_admission.
    + reflexivity.
    + repeat split.
    + reflexivity.
    + reflexivity.
    + exact Hsecond.
    + exact Hfirst.
Qed.

Example an_edge_between_two_distinct_higher_witnesses_has_level_three :
  control_level 3 (control_operand Higher).
Proof.
  destruct both_nonparallel_directions_have_level_two as [Hprefer Hback].
  eapply level_higher with (declaration := G.declaration 22 21)
    (left := control_operand Prefer) (right := control_operand Back).
  - apply every_encoded_control_operand_has_complete_endpoint_admission.
  - reflexivity.
  - repeat split.
  - reflexivity.
  - reflexivity.
  - exact Hprefer.
  - exact Hback.
Qed.

Example a_level_three_witness_cannot_be_reclassified_at_level_two :
  ~ control_level 2 (control_operand Higher).
Proof.
  intros Hwrong.
  assert (Hequal : 3 = 2).
  { eapply an_admitted_graph_cannot_change_its_evidence_level;
      [exact an_edge_between_two_distinct_higher_witnesses_has_level_three|exact Hwrong|reflexivity]. }
  discriminate Hequal.
Qed.

Example an_unrelated_lower_handle_cannot_replace_a_higher_endpoint :
  ~ EndpointOperandsAt control_endpoint_handles (control_operand Prefer)
    (control_operand Second) (control_operand First).
Proof. intros [Hhandles _]. discriminate Hhandles. Qed.

Definition control_equation_use direction := Q.EquationUseAt control_meaning control_observations
  (control_theory parallel) control_headers [10] control_graphs [37; 38; 39] (control_rows parallel)
  ET.control_codecs ET.control_layouts [50] control_shapes ET.control_variables control_context
  control_symbolic control_evidence
  (fun _ : unit => Some (control_equation_frame parallel direction,
    control_equation_left direction, control_equation_right direction)) (control_comparison parallel).

Example distinct_source_sides_support_the_evidence_equation_in_both_directions :
  parallel = true -> forall direction,
  control_equation_use direction tt (control_equation_frame parallel direction) 0 direction
    (control_operand (control_equation_left direction)) (control_operand (control_equation_right direction)).
Proof.
  intros Hparallel direction. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [apply every_encoded_control_operand_has_complete_endpoint_admission|].
  split; [apply every_encoded_control_operand_has_complete_endpoint_admission|].
  split; [destruct direction; reflexivity|].
  exists (control_node 20 (control_constructor (control_equation_left direction))),
    (control_node 20 (control_constructor (control_equation_right direction))), (G.declaration 20 10).
  destruct direction; cbn; rewrite ?Hparallel; repeat split.
Qed.
End ControlRoster.

Example actual_encoded_witnesses_inhabit_all_three_declared_levels : forall parallel,
  exists encoded,
    (forall tag, EncodedControlAt parallel tag (encoded tag)) /\
    control_level parallel encoded 1 (control_operand parallel encoded First) /\
    control_level parallel encoded 2 (control_operand parallel encoded Prefer) /\
    control_level parallel encoded 3 (control_operand parallel encoded Higher).
Proof.
  intros parallel. destruct (the_finite_control_roster_has_actual_encoded_witnesses parallel)
    as [encoded Hencoded]. exists encoded. split; [exact Hencoded|].
  split; [exact (proj1 (the_two_base_witnesses_have_level_one parallel encoded Hencoded))|].
  split; [exact (proj1 (both_nonparallel_directions_have_level_two parallel encoded Hencoded))|].
  exact (an_edge_between_two_distinct_higher_witnesses_has_level_three parallel encoded Hencoded).
Qed.

Example the_nonparallel_control_does_not_impose_endpoint_equality :
  E.witness_endpoints (control_witness false First) <> E.witness_endpoints (control_witness false Second).
Proof. discriminate. Qed.

Example actual_distinct_lower_witnesses_inhabit_the_declared_equation_use :
  exists encoded,
    (forall tag, EncodedControlAt true tag (encoded tag)) /\
    forall direction, control_equation_use true encoded direction tt (control_equation_frame true direction) 0 direction
      (control_operand true encoded (control_equation_left direction))
      (control_operand true encoded (control_equation_right direction)).
Proof.
  destruct (the_finite_control_roster_has_actual_encoded_witnesses true) as [encoded Hencoded].
  exists encoded. split; [exact Hencoded|].
  exact (distinct_source_sides_support_the_evidence_equation_in_both_directions true encoded Hencoded eq_refl).
Qed.

Example the_fixture_source_rules_have_distinct_constructor_sides : forall parallel tag,
  control_node (control_sort tag) (control_left parallel tag) <>
    control_node (control_sort tag) (control_right parallel tag).
Proof. intros [] []; discriminate. Qed.

Example equal_endpoint_sorts_do_not_create_an_implicit_graph_alias :
  G.resolve_alias 10 control_graphs = None /\ G.resolve_alias 20 control_graphs = Some 21.
Proof. split; reflexivity. Qed.

Example a_parent_cycle_does_not_acquire_level_evidence_admission :
  G.admit_registry [10] [G.declaration 20 21; G.declaration 21 20] = None.
Proof. reflexivity. Qed.

End RewriteGraphLevelClosure.
