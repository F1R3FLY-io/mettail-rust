From Stdlib Require Import List Bool PeanoNat Lia.
From RuntimeGrammar Require Import AuthoredSourcePublication.
From IntegratedRewrite Require Import RewriteEvidenceTyping RewriteSourceValueView.
Import ListNotations.
Module E := RewriteEvidence.RewriteEvidence.
Module ET := RewriteEvidenceTyping.RewriteEvidenceTyping.
Module R := RewriteEvidenceRepresentation.RewriteEvidenceRepresentation.
Module S := RewriteEvidence.S.
Module G := RewriteEvidence.G.
Module D := RewriteEvidenceTyping.D.
Module P := AuthoredSourcePublication.AuthoredSourcePublication.
Module A := RewriteEvidenceRepresentation.A.
Module C := S.Canon.
Module View := RewriteSourceValueView.RewriteSourceValueView.
Module Op := RewriteSourceValueView.P.

Module RewriteEvidenceEquationUse.

Inductive Endpoint := SourceEndpoint | TargetEndpoint.

Record ComparisonRequest := comparison_request {
  comparison_theory : S.SourceTheory;
  comparison_sort : nat;
  comparison_left : S.Value;
  comparison_right : S.Value
}.

Section OperandData.
Context {Retained : Type}.

Record Operand := operand {
  operand_handle : Retained;
  operand_symbolic : S.Value;
  operand_arena : C.CoreArena;
  operand_root : nat;
  operand_graph : nat;
  operand_constructor : nat;
  operand_witness : E.RuleWitness
}.
End OperandData.

Section EquationBoundary.
Context {Call Retained : Type}.
Variable meaning : S.PrimitiveMeaning.
Variable observations : S.PrimitiveObservations.
Variable refinement : S.LocalRefinement meaning observations.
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
Variable selected_call : Call ->
  option (P.CompletedSourceFrame meaning observations theory * Retained * Retained).
Variable process_equal : S.SourceTheory -> nat -> S.Value -> S.Value -> Prop.
Variable comparison_call : Call -> Endpoint -> option (ComparisonRequest * bool).
Hypothesis comparison_refines : forall call endpoint request,
  comparison_call call endpoint = Some (request, true) ->
  process_equal (comparison_theory request) (comparison_sort request)
    (comparison_left request) (comparison_right request).

Definition OperandAt (value : @Operand Retained) :=
  symbolic (operand_handle value) = Some (operand_symbolic value) /\
  evidence (operand_handle value) =
    Some (operand_arena value, operand_root value, operand_graph value,
      operand_constructor value, operand_witness value) /\
  ET.EndpointCheckedEvidenceAt meaning theory headers ordinary graphs ordinary_constructors rows
    codecs layouts ordinary_discriminants (operand_arena value) shapes variable_sorts
    (operand_root value) (operand_graph value) (operand_constructor value) (operand_witness value) /\
  D.ShapeTyped shapes variable_sorts (D.ValueType (operand_graph value)) (operand_symbolic value) /\
  View.context_owner value_context = S.source_owner theory /\
  exists operator arguments,
    operand_symbolic value = S.K.LogicApplication operator arguments /\
    View.context_operators value_context operator =
      Some (Op.ConstructorOperator (operand_constructor value)).

Definition EndpointRequestsAt call sort left right :=
  comparison_call call SourceEndpoint = Some (comparison_request theory sort
    (fst (E.witness_endpoints left)) (fst (E.witness_endpoints right)), true) /\
  comparison_call call TargetEndpoint = Some (comparison_request theory sort
    (snd (E.witness_endpoints left)) (snd (E.witness_endpoints right)), true).

Definition EquationUseAt call frame index direction left right :=
  selected_call call = Some (frame, operand_handle left, operand_handle right) /\
  P.completed_reference _ _ _ frame = S.EquationRef index direction /\
  P.completed_input _ _ _ frame = operand_symbolic left /\
  P.frame_output _ _ _ frame = operand_symbolic right /\
  OperandAt left /\ OperandAt right /\
  operand_graph left = operand_graph right /\
  exists source_left source_right declaration,
    nth_error (S.terms (S.rule_arena (P.completed_rule _ _ _ frame)))
      (S.rule_left (P.completed_rule _ _ _ frame)) = Some source_left /\
    nth_error (S.terms (S.rule_arena (P.completed_rule _ _ _ frame)))
      (S.rule_right (P.completed_rule _ _ _ frame)) = Some source_right /\
    S.node_sort source_left = operand_graph left /\
    S.node_sort source_right = operand_graph right /\
    G.lookup (operand_graph left) graphs = Some declaration /\
    EndpointRequestsAt call (G.endpoint_name declaration) (operand_witness left) (operand_witness right).

Theorem one_selected_handle_retains_the_exact_evidence_occurrence : forall left right,
  OperandAt left -> OperandAt right -> operand_handle left = operand_handle right ->
  operand_symbolic left = operand_symbolic right /\
  operand_arena left = operand_arena right /\ operand_root left = operand_root right /\
  operand_graph left = operand_graph right /\ operand_constructor left = operand_constructor right /\
  operand_witness left = operand_witness right.
Proof.
  intros left right [Hleft_symbolic [Hleft_evidence _]] [Hright_symbolic [Hright_evidence _]] Hsame.
  rewrite Hsame in Hleft_symbolic, Hleft_evidence.
  rewrite Hleft_symbolic in Hright_symbolic. inversion Hright_symbolic.
  rewrite Hleft_evidence in Hright_evidence. inversion Hright_evidence. repeat split; congruence.
Qed.

Theorem equation_use_retains_the_exact_frame_and_both_operands :
  forall call frame index direction left right,
  EquationUseAt call frame index direction left right ->
  selected_call call = Some (frame, operand_handle left, operand_handle right) /\
  OperandAt left /\ OperandAt right /\
  P.completed_input _ _ _ frame = operand_symbolic left /\
  P.frame_output _ _ _ frame = operand_symbolic right.
Proof. intros call frame index direction left right [Hcall [_ [Hinput [Houtput [Hleft [Hright _]]]]]]. auto. Qed.

Theorem declared_equation_use_derives_the_existing_source_step_and_endpoint_comparisons :
  forall call frame index direction left right,
  EquationUseAt call frame index direction left right ->
  S.RuleDerivation meaning theory (S.EquationRef index direction)
    (P.completed_activation _ _ _ frame) (operand_symbolic left) (P.completed_initial _ _ _ frame)
    (S.frame_environment (P.completed_final _ _ _ frame)) (operand_symbolic right) (P.frame_grade _ _ _ frame) /\
  P.frame_grade _ _ _ frame = None /\
  R.RuleAt codecs layouts (operand_arena left) (operand_root left) (operand_witness left) /\
  R.RuleAt codecs layouts (operand_arena right) (operand_root right) (operand_witness right) /\
  E.witness_owner (operand_witness left) = S.source_owner theory /\
  E.witness_owner (operand_witness right) = S.source_owner theory /\
  exists declaration,
    G.lookup (operand_graph left) graphs = Some declaration /\
    G.lookup (operand_graph right) graphs = Some declaration /\
    D.ShapeTyped shapes variable_sorts (D.ValueType (G.endpoint_name declaration))
      (fst (E.witness_endpoints (operand_witness left))) /\
    D.ShapeTyped shapes variable_sorts (D.ValueType (G.endpoint_name declaration))
      (snd (E.witness_endpoints (operand_witness left))) /\
    D.ShapeTyped shapes variable_sorts (D.ValueType (G.endpoint_name declaration))
      (fst (E.witness_endpoints (operand_witness right))) /\
    D.ShapeTyped shapes variable_sorts (D.ValueType (G.endpoint_name declaration))
      (snd (E.witness_endpoints (operand_witness right))) /\
    process_equal theory (G.endpoint_name declaration)
      (fst (E.witness_endpoints (operand_witness left))) (fst (E.witness_endpoints (operand_witness right))) /\
    process_equal theory (G.endpoint_name declaration)
      (snd (E.witness_endpoints (operand_witness left))) (snd (E.witness_endpoints (operand_witness right))).
Proof.
  intros call frame index direction left right
    [_ [Hreference [Hinput [Houtput [Hleft [Hright [Hgraph
      [source_left [source_right [declaration [_ [_ [_ [_ [Hdeclaration Hrequests]]]]]]]]]]]]]]].
  pose proof (P.completed_frame_establishes_source_derivation meaning observations refinement theory frame) as Hstep.
  rewrite Hreference, Hinput, Houtput in Hstep.
  pose proof (S.equation_derivation_is_cost_free _ _ _ _ _ _ _ _ _ _ Hstep) as Hgrade.
  destruct Hleft as [_ [_ [Hleft _]]]. destruct Hright as [_ [_ [Hright _]]].
  pose proof (ET.one_checked_root_preserves_registration_readback_and_typed_endpoints
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hleft) as
      [Hleft_read [Hleft_owner [left_declaration [Hleft_declaration [Hleft_source Hleft_target]]]]].
  pose proof (ET.one_checked_root_preserves_registration_readback_and_typed_endpoints
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hright) as
      [Hright_read [Hright_owner [right_declaration [Hright_declaration [Hright_source Hright_target]]]]].
  rewrite Hdeclaration in Hleft_declaration. inversion Hleft_declaration; subst left_declaration.
  rewrite <- Hgraph, Hdeclaration in Hright_declaration. inversion Hright_declaration; subst right_declaration.
  destruct Hrequests as [Hsource Htarget].
  apply comparison_refines in Hsource. apply comparison_refines in Htarget.
  split; [exact Hstep|]. split; [exact Hgrade|].
  split; [exact Hleft_read|]. split; [exact Hright_read|].
  split; [exact Hleft_owner|]. split; [exact Hright_owner|].
  exists declaration. repeat split; try assumption. now rewrite <- Hgraph.
Qed.

Theorem an_invalid_operand_cannot_enter_an_equation_use : forall call frame index direction left right,
  (~ OperandAt left \/ ~ OperandAt right) -> ~ EquationUseAt call frame index direction left right.
Proof. intros call frame index direction left right [Hleft|Hright] [_ [_ [_ [_ [H1 [H2 _]]]]]]; contradiction. Qed.

Theorem a_missing_selected_call_cannot_supply_an_equation_use : forall call frame index direction left right,
  selected_call call = None -> ~ EquationUseAt call frame index direction left right.
Proof. intros call frame index direction left right Hmissing [Hcall _]. congruence. Qed.

Theorem a_rewrite_frame_cannot_supply_a_declared_equation_use :
  forall call frame index direction rewrite left right,
  P.completed_reference _ _ _ frame = S.RewriteRef rewrite ->
  ~ EquationUseAt call frame index direction left right.
Proof. intros call frame index direction rewrite left right Hrewrite [_ [Hequation _]]. congruence. Qed.

Theorem an_undeclared_equation_cannot_supply_an_equation_use : forall call frame index direction left right,
  nth_error (S.source_equations theory) index = None ->
  ~ EquationUseAt call frame index direction left right.
Proof.
  intros call frame index direction left right Hmissing [_ [Hreference _]].
  pose proof (P.completed_lookup _ _ _ frame) as Hlookup. rewrite Hreference in Hlookup.
  unfold S.lookup_rule in Hlookup. rewrite Hmissing in Hlookup. discriminate.
Qed.

Theorem an_unaccepted_endpoint_comparison_cannot_supply_an_equation_use :
  forall call frame index direction left right endpoint,
  (comparison_call call endpoint = None \/
    exists request, comparison_call call endpoint = Some (request, false)) ->
  ~ EquationUseAt call frame index direction left right.
Proof.
  intros call frame index direction left right endpoint Hrefused
    [_ [_ [_ [_ [_ [_ [_ [source_left [source_right [declaration [_ [_ [_ [_ [_ [Hsource Htarget]]]]]]]]]]]]]]]].
  destruct endpoint; destruct Hrefused as [Hnone|[request Hfalse]]; congruence.
Qed.
End EquationBoundary.

Definition control_node : S.TermNode := {|
  S.node_sort := 20; S.node_form := S.SourceConstructor 70 [] |}.
Definition control_value : S.Value := S.K.LogicApplication 90 [].
Definition control_rule : S.SourceRule := {|
  S.rule_arena := {| S.variables := []; S.terms := [control_node];
    S.premises := []; S.premise_roots := [] |};
  S.rule_left := 0; S.rule_right := 0; S.rule_grade := None |}.
Definition control_theory : S.SourceTheory := {|
  S.source_owner := ET.control_owner; S.source_equations := [control_rule];
  S.source_rewrites := S.source_rewrites ET.control_theory;
  S.source_judgment_clauses := [] |}.
Definition control_term arena root value (environment : S.Environment) :=
  ET.control_source_term arena root value environment \/
  (nth_error (S.terms arena) root = Some control_node /\
    value = control_value /\ environment = []).
Definition control_meaning : S.PrimitiveMeaning := {|
  S.term_matches := fun _ arena _ root value environment => control_term arena root value environment;
  S.term_instantiates := fun _ arena _ root environment value => control_term arena root value environment;
  S.freshness_true := S.freshness_true ET.control_meaning;
  S.collection_has_elements := S.collection_has_elements ET.control_meaning;
  S.intrinsic_computes := S.intrinsic_computes ET.control_meaning;
  S.guard_true := S.guard_true ET.control_meaning |}.
Definition control_observations : S.PrimitiveObservations := {|
  S.match_observed := S.term_matches control_meaning;
  S.instantiation_observed := S.term_instantiates control_meaning;
  S.freshness_observed := S.freshness_true control_meaning;
  S.elements_observed := S.collection_has_elements control_meaning;
  S.intrinsic_observed := S.intrinsic_computes control_meaning;
  S.guard_observed := S.guard_true control_meaning |}.

Lemma control_observations_refine_their_exact_meaning :
  S.LocalRefinement control_meaning control_observations.
Proof. constructor; intros; assumption. Qed.

Definition control_shapes label :=
  if Nat.eqb label 90 then Some (D.FixedShape 20 []) else ET.control_shapes label.
Definition control_context : View.SourceContext := {|
  View.context_owner := ET.control_owner;
  View.context_sorts := []; View.context_constructors := [];
  View.context_operators := fun operator =>
    if Nat.eqb operator 90 then Some (Op.ConstructorOperator 70) else None;
  View.context_literal_admitted := fun _ _ => False |}.

Example the_evidence_operator_and_constructor_use_distinct_coordinates :
  View.context_operators control_context 90 = Some (Op.ConstructorOperator 70) /\
  90 <> 70 /\
  D.ShapeTyped control_shapes ET.control_variables (D.ValueType 20) control_value /\
  D.ShapeTyped control_shapes ET.control_variables (D.ValueType 10) ET.control_value.
Proof.
  split; [reflexivity|]. split; [discriminate|]. split.
  - econstructor; [apply D.signature_fixed; reflexivity|constructor].
  - econstructor; [apply D.signature_fixed; reflexivity|constructor].
Qed.

Lemma control_base_evidence_remains_registered :
  E.RegisteredEvidence control_meaning control_theory ET.control_headers [10]
    ET.control_graphs [37] ET.control_rows 20 70 (ET.control_witness false).
Proof.
  change (E.RegisteredEvidence control_meaning control_theory ET.control_headers [10]
    ET.control_graphs [37] ET.control_rows (E.registration_graph (ET.control_row false))
    (E.registration_constructor (ET.control_row false)) (ET.control_witness false)).
  eapply E.registered_evidence.
  - exact ET.both_source_rules_have_exact_registration.
  - now left.
  - unfold ET.control_witness. eapply E.valid_rule with (rule := ET.control_rule false).
    + reflexivity.
    + left. repeat split.
    + constructor.
    + left. repeat split.
    + constructor.
Qed.

Lemma control_base_evidence_has_typed_endpoints :
  ET.EndpointTypingAt control_shapes ET.control_variables control_theory (ET.control_witness false).
Proof.
  exists (ET.control_rule false), ET.control_node, ET.control_node.
  repeat split; apply (proj2 (proj2 (proj2 the_evidence_operator_and_constructor_use_distinct_coordinates))).
Qed.

Definition control_completion (direction : S.Orientation) : S.CompletionObservation control_observations control_theory
    (S.orient_equation control_rule direction) 0 [] .
Proof.
  refine {| S.completed_output := control_value; S.completed_grade := None |}.
  - destruct direction; right; repeat split.
  - exact I.
Defined.

Definition control_frame (direction : S.Orientation) : P.CompletedSourceFrame control_meaning control_observations control_theory.
Proof.
  refine {| P.completed_reference := S.EquationRef 0 direction;
    P.completed_rule := S.orient_equation control_rule direction;
    P.completed_activation := 0; P.completed_input := control_value; P.completed_initial := [];
    P.completed_final := S.initial_frame (S.orient_equation control_rule direction) [];
    P.completed_construction := control_completion direction |}.
  - reflexivity.
  - destruct direction; right; repeat split.
  - constructor.
  - reflexivity.
Defined.

Definition control_comparisons (_ : unit) (_ : Endpoint) :=
  Some (comparison_request control_theory 10 ET.control_value ET.control_value, true).
Definition control_equality (_ : S.SourceTheory) (_ : nat) (left right : S.Value) := left = right.

Lemma control_comparisons_refine_identity : forall call endpoint request,
  control_comparisons call endpoint = Some (request, true) ->
  control_equality (comparison_theory request) (comparison_sort request)
    (comparison_left request) (comparison_right request).
Proof. intros call endpoint request Hcall. inversion Hcall. reflexivity. Qed.

Section MaterializedControl.
Variable arena : C.CoreArena.
Variable root : nat.
Variable Hboundary : ET.EndpointCheckedEvidenceAt ET.control_meaning ET.control_theory
  ET.control_headers [10] ET.control_graphs [37] ET.control_rows
  ET.control_codecs ET.control_layouts [50] arena ET.control_shapes ET.control_variables
  root 20 70 (ET.control_witness false).

Definition control_operand (handle : bool) :=
  operand handle control_value arena root 20 70 (ET.control_witness false).
Definition control_symbolic (_ : bool) := Some control_value.
Definition control_evidence (_ : bool) := Some (arena, root, 20, 70, ET.control_witness false).
Definition control_selected direction (_ : unit) := Some (control_frame direction, false, true).
Definition control_operand_at := OperandAt control_meaning control_theory ET.control_headers [10]
  ET.control_graphs [37] ET.control_rows ET.control_codecs ET.control_layouts [50]
  control_shapes ET.control_variables control_context control_symbolic control_evidence.
Definition control_use_with_comparisons direction comparisons := EquationUseAt control_meaning control_observations
  control_theory ET.control_headers [10] ET.control_graphs [37] ET.control_rows
  ET.control_codecs ET.control_layouts [50] control_shapes ET.control_variables
  control_context control_symbolic control_evidence (control_selected direction) comparisons.
Definition control_equation_use direction := control_use_with_comparisons direction control_comparisons.

Lemma materialized_control_operands_are_independently_admitted : forall handle,
  control_operand_at (control_operand handle).
Proof.
  intros handle. destruct Hboundary as [_ [Hread [_ [Hlayouts Hshape]]]].
  split; [reflexivity|]. split; [reflexivity|]. split.
  - split; [apply control_base_evidence_remains_registered|]. split; [exact Hread|].
    split; [apply control_base_evidence_has_typed_endpoints|]. auto.
  - split; [exact (proj1 (proj2 (proj2 the_evidence_operator_and_constructor_use_distinct_coordinates)))|].
    split; [reflexivity|]. exists 90, []. split; reflexivity.
Qed.

Example both_orientations_retain_the_actual_declared_operation : forall direction,
  control_equation_use direction tt (control_frame direction) 0 direction
    (control_operand false) (control_operand true).
Proof.
  intros direction. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [apply materialized_control_operands_are_independently_admitted|].
  split; [apply materialized_control_operands_are_independently_admitted|]. split; [reflexivity|].
  exists control_node, control_node, (G.declaration 20 10).
  destruct direction; repeat split.
Qed.

Example the_actual_equation_frame_yields_the_required_source_step : forall direction,
  S.RuleDerivation control_meaning control_theory (S.EquationRef 0 direction) 0
    control_value [] [] control_value None.
Proof.
  intros direction.
  exact (P.completed_frame_establishes_source_derivation control_meaning control_observations
    control_observations_refine_their_exact_meaning control_theory (control_frame direction)).
Qed.

Example a_swapped_selected_handle_cannot_replace_the_actual_operand :
  ~ control_equation_use S.Forward tt (control_frame S.Forward) 0 S.Forward
    (control_operand true) (control_operand false).
Proof. intros [Hcall _]. discriminate Hcall. Qed.

Example an_unrelated_equation_index_cannot_replace_the_actual_frame :
  ~ control_equation_use S.Forward tt (control_frame S.Forward) 1 S.Forward
    (control_operand false) (control_operand true).
Proof. intros [_ [Hreference _]]. discriminate Hreference. Qed.

Example an_opposite_orientation_cannot_replace_the_actual_frame :
  ~ control_equation_use S.Forward tt (control_frame S.Forward) 0 S.Reverse
    (control_operand false) (control_operand true).
Proof. intros [_ [Hreference _]]. discriminate Hreference. Qed.

Example an_unrelated_root_cannot_replace_the_retained_evidence :
  ~ control_operand_at (operand false control_value arena (S root) 20 70 (ET.control_witness false)).
Proof.
  intros [_ [Hread _]]. inversion Hread. lia.
Qed.

Example a_wrong_registered_constructor_cannot_match_the_resolved_head :
  ~ OperandAt control_meaning control_theory ET.control_headers [10] ET.control_graphs [37]
    ET.control_rows ET.control_codecs ET.control_layouts [50] control_shapes ET.control_variables
    control_context (fun _ : bool => Some control_value)
    (fun _ => Some (arena, root, 20, 71, ET.control_witness true))
    (operand false control_value arena root 20 71 (ET.control_witness true)).
Proof.
  intros [_ [_ [_ [_ [_ [operator [arguments [Hvalue Hoperator]]]]]]]].
  inversion Hvalue; subst. discriminate Hoperator.
Qed.

Example a_refused_comparison_cannot_admit_the_declared_equation :
  ~ control_use_with_comparisons S.Forward
    (fun _ _ => Some (comparison_request control_theory 10 ET.control_value ET.control_value, false))
    tt (control_frame S.Forward) 0 S.Forward (control_operand false) (control_operand true).
Proof.
  intros [_ [_ [_ [_ [_ [_ [_ [left [right [declaration [_ [_ [_ [_ [_ [Hsource _]]]]]]]]]]]]]]]].
  discriminate Hsource.
Qed.

Example a_replaced_endpoint_request_cannot_admit_the_declared_equation : forall endpoint,
  ~ control_use_with_comparisons S.Forward
    (fun _ selected => match endpoint, selected with
      | SourceEndpoint, SourceEndpoint | TargetEndpoint, TargetEndpoint =>
          Some (comparison_request control_theory 10 control_value ET.control_value, true)
      | _, _ => control_comparisons tt selected end)
    tt (control_frame S.Forward) 0 S.Forward (control_operand false) (control_operand true).
Proof.
  intros endpoint [_ [_ [_ [_ [_ [_ [_ [left [right [declaration [_ [_ [_ [_ [_ [Hsource Htarget]]]]]]]]]]]]]]]].
  destruct endpoint; [discriminate Hsource|discriminate Htarget].
Qed.
End MaterializedControl.

Example an_actual_encoded_witness_inhabits_the_equation_use_boundary :
  exists items arena root,
    A.materialize_adapter_items ET.control_codecs items = Some arena /\
    forall direction, control_equation_use arena root direction tt (control_frame direction) 0 direction
      (control_operand arena root false) (control_operand arena root true).
Proof.
  destruct (ET.both_registered_witnesses_inhabit_the_complete_endpoint_boundary false)
    as [items [arena [root [_ [Hmaterialize [_ [Hboundary _]]]]]]].
  exists items, arena, root. split; [exact Hmaterialize|].
  apply both_orientations_retain_the_actual_declared_operation. exact Hboundary.
Qed.

Example a_process_value_does_not_inhabit_the_evidence_graph_sort :
  ~ D.ShapeTyped control_shapes ET.control_variables (D.ValueType 20) ET.control_value.
Proof.
  intros Htyped. inversion Htyped; subst.
  match goal with Hsignature : D.HasShapeSignature _ _ _ _ |- _ =>
    inversion Hsignature; subst; simpl in *; discriminate end.
Qed.

Example equal_endpoints_without_a_declared_equation_do_not_supply_equation_use :
  E.witness_endpoints (ET.control_witness false) = E.witness_endpoints (ET.control_witness true) /\
  ET.control_witness false <> ET.control_witness true /\
  forall index direction, S.lookup_rule ET.control_theory (S.EquationRef index direction) = None.
Proof.
  destruct ET.equal_endpoints_do_not_identify_the_two_valid_rule_witnesses as [Hsame Hdistinct].
  split; [exact Hsame|]. split; [exact Hdistinct|]. intros [|index] direction; reflexivity.
Qed.

End RewriteEvidenceEquationUse.
