From Stdlib Require Import List Bool PeanoNat.
From IntegratedRewrite Require Import RewriteScopedFamilyEvidence RewriteFunctionFieldControls
  RewriteRosterInstantiation RewriteEvidenceEquationUse.
Import ListNotations.
Module ES := RewriteEvidenceSupport.RewriteEvidenceSupport.
Module E := RewriteEvidence.RewriteEvidence.
Module S := RewriteEvidence.S.
Module F := RewriteFamilyNormalization.RewriteFamilyNormalization.
Module T := TypedRewriteContext.TypedRewriteContext.
Module Args := RewriteConstructorArguments.RewriteConstructorArguments.
Module Params := RewriteConstructorArguments.Params.
Module O := RewriteConstructorArguments.O.
Module D := RewriteConstructorArguments.D.
Module Roster := RewriteRosterInstantiation.RewriteRosterInstantiation.
Module Eq := RewriteEvidenceEquationUse.RewriteEvidenceEquationUse.
Module ET := RewriteEvidenceTyping.RewriteEvidenceTyping.
Module P12 := RewriteScopedFamilyEvidence.RewriteScopedFamilyEvidence.
Module EvidenceShape := RewriteEvidenceEquationUse.D.
Module EvidenceCodec := RewriteEvidenceEquationUse.A.
Module EvidenceRep := RewriteEvidenceEquationUse.R.
Module ValueContext := RewriteEvidenceEquationUse.View.
Module Graphs := RewriteEvidence.G.
Module Boundary := RewriteScopedFamilyEvidence.Boundary.
Module Prem := RewriteScopedFamilyEvidence.Prem.
Module Extract := RewriteScopedFamilyEvidence.Extract.

Module RewriteStoredFunctionSafety.

Section GuardConnection.
Variable meaning : S.PrimitiveMeaning.
Variable theory : S.SourceTheory.

Theorem a_returned_witness_retains_each_guards_actual_environment :
  forall witness path reference rule activation premise initial final payload commitment,
  ES.ValidLocated meaning theory (ES.rule_context witness) (E.RuleView witness) ->
  ES.LocatedPath theory (ES.rule_context witness) (E.RuleView witness) path
    (ES.PremiseContext reference rule activation premise initial final)
    (E.PremiseView (E.guard_witness payload commitment)) ->
  initial = final /\
  nth_error (S.premises (S.rule_arena rule)) premise = Some (S.Guard payload commitment) /\
  S.guard_true meaning theory (S.rule_arena rule) activation payload commitment initial.
Proof.
  intros witness path reference rule activation premise initial final payload commitment Hvalid Hpath.
  pose proof (ES.a_located_path_derives_validity_from_the_same_root
    _ _ _ _ _ _ _ Hpath Hvalid) as Hguard.
  exact (E.a_guard_receipt_requires_truth_in_its_exact_environment
    _ _ _ _ _ _ _ _ _ _ Hguard).
Qed.

Theorem a_false_located_guard_refuses_the_complete_returned_witness :
  forall witness path reference rule activation premise initial final payload commitment,
  ES.LocatedPath theory (ES.rule_context witness) (E.RuleView witness) path
    (ES.PremiseContext reference rule activation premise initial final)
    (E.PremiseView (E.guard_witness payload commitment)) ->
  ~ S.guard_true meaning theory (S.rule_arena rule) activation payload commitment initial ->
  ~ ES.ValidLocated meaning theory (ES.rule_context witness) (E.RuleView witness).
Proof.
  intros witness path reference rule activation premise initial final payload commitment Hpath Hfalse Hvalid.
  exact (Hfalse (proj2 (proj2 (a_returned_witness_retains_each_guards_actual_environment
    _ _ _ _ _ _ _ _ _ _ Hvalid Hpath)))).
Qed.

End GuardConnection.

Definition context_witness theory reference activation premise input initial final output grade child :=
  E.rule_witness (S.source_owner theory) reference activation input initial final output grade
    (E.ordered_cons premise initial final (E.transition_witness child) (E.ordered_nil final)).

Theorem the_constructed_parent_validates_its_actual_selected_transition :
  forall meaning theory reference rule activation premise input initial final output grade child,
  S.lookup_rule theory reference = Some rule ->
  S.premise_roots (S.rule_arena rule) = [premise] ->
  S.term_matches meaning theory (S.rule_arena rule) activation (S.rule_left rule) input initial ->
  E.ValidPremise meaning theory reference rule activation premise initial final (E.transition_witness child) ->
  S.term_instantiates meaning theory (S.rule_arena rule) activation (S.rule_right rule) final output ->
  S.GradeInstantiation meaning theory (S.rule_arena rule) activation final (S.rule_grade rule) grade ->
  let parent := context_witness theory reference activation premise input initial final output grade child in
  E.ValidRule meaning theory reference activation input initial final output grade parent /\
  P12.SelectedTransitionAt meaning theory parent [8; 3] reference rule activation premise initial final child /\
  ES.LocatedPath theory (ES.rule_context parent) (E.RuleView parent) [8; 3; 0]
    (ES.rule_context child) (E.RuleView child).
Proof.
  intros meaning theory reference rule activation premise input initial final output grade child
    Hlookup Hroots Hmatch Htransition Houtput Hgrade parent.
  assert (Hselected : P12.SelectedTransitionAt meaning theory parent [8; 3]
    reference rule activation premise initial final child).
  { split; [|exact Htransition].
    eapply ES.located_child.
    - cbn [parent context_witness ES.rule_context ES.project_child]. now rewrite Hlookup, Hroots.
    - eapply ES.located_child; [reflexivity|constructor]. }
  split.
  - unfold parent, context_witness. eapply E.valid_rule with (rule := rule); try eassumption.
    rewrite Hroots. constructor; [exact Htransition|constructor].
  - split; [exact Hselected|].
    exact (P12.an_actual_selected_transition_retains_the_exact_child_path
      _ _ _ _ _ _ _ _ _ _ _ Hselected).
Qed.

Section ContextControl.
Context {Source Retained : Type}.
Variable original_rule normalized_rule : Source -> Boundary.Rule.
Variable generated_requests : Source -> list Prem.Request.
Variable family_context_indices : Source -> list nat.
Variable declared_graph : Source -> nat -> option nat.
Variable normalized_names : Source -> list (nat * nat).
Variable compiler_names : Source -> list nat.
Variable compiled_rule : Source -> S.SourceRule.
Variable graphs : list Graphs.Declaration.
Variable meaning : S.PrimitiveMeaning.
Variable theory : S.SourceTheory.
Variable headers : E.HeaderAssignments.
Variable ordinary ordinary_constructors : list nat.
Variable registrations : list E.Registration.

Definition CompiledRows := @P12.CompiledFamilyRowsAt Source original_rule normalized_rule
  generated_requests family_context_indices declared_graph normalized_names compiler_names compiled_rule graphs
  Retained meaning theory headers ordinary ordinary_constructors registrations.

Theorem fst_and_scope_results_retain_the_actual_child_and_both_endpoints :
  forall source kind reference activation premise initial final grade child
    (parent_input parent_output child_input child_output : @ES.ValueReadback Retained)
    categories ambient ordinal context_index graph request premise_ordinal source_slot target_slot constructor,
  kind = P12.Controls.Fst \/ kind = P12.Controls.Scope ->
  Extract.extract_pair (Boundary.rule_left (original_rule source)) (Boundary.rule_right (original_rule source)) =
    Some (P12.Controls.shape kind) ->
  S.premise_roots (S.rule_arena (compiled_rule source)) = [premise] ->
  S.term_matches meaning theory (S.rule_arena (compiled_rule source)) activation (S.rule_left (compiled_rule source))
    (ES.value_source parent_input) initial ->
  S.term_instantiates meaning theory (S.rule_arena (compiled_rule source)) activation (S.rule_right (compiled_rule source))
    final (ES.value_source parent_output) ->
  S.GradeInstantiation meaning theory (S.rule_arena (compiled_rule source)) activation final
    (S.rule_grade (compiled_rule source)) grade ->
  let parent := context_witness theory reference activation premise
    (ES.value_source parent_input) initial final (ES.value_source parent_output) grade child in
  CompiledRows source categories ambient ordinal context_index graph request
    (P12.Controls.occurrence kind) (P12.Controls.descriptor kind)
    premise_ordinal premise source_slot target_slot parent [8; 3] reference activation initial final
    child constructor child_input child_output ->
  P12.ChildEndpointRowsAt parent [parent_input; parent_output] parent_input parent_output ->
  ES.value_observed parent_input = F.plug (P12.Controls.context kind) (ES.value_observed child_input) ->
  ES.value_observed parent_output = F.plug (P12.Controls.context kind) (ES.value_observed child_output) ->
  ES.value_observed child_input = P12.Controls.endpoint kind ->
  ES.value_observed child_output = P12.Controls.target_endpoint kind ->
  E.ValidRule meaning theory reference activation (ES.value_source parent_input) initial final
    (ES.value_source parent_output) grade parent /\
  P12.SelectedTransitionAt meaning theory parent [8; 3] reference (compiled_rule source)
    activation premise initial final child /\
  E.RegisteredEvidence meaning theory headers ordinary graphs ordinary_constructors registrations graph constructor child /\
  ES.value_source child_input = fst (E.witness_endpoints child) /\
  ES.value_source child_output = snd (E.witness_endpoints child) /\
  ES.value_observed parent_input = F.plug (P12.Controls.context kind) (P12.Controls.endpoint kind) /\
  ES.value_observed parent_output = F.plug (P12.Controls.context kind) (P12.Controls.target_endpoint kind).
Proof.
  intros source kind reference activation premise initial final grade child
    parent_input parent_output child_input child_output categories ambient ordinal context_index graph request
    premise_ordinal source_slot target_slot constructor Hkind Hshape Hroots Hmatch Houtput Hgrade parent
    Hcompiled Hparent_rows Hinput_shape Houtput_shape Hinput Houtput_value.
  destruct Hcompiled as [Hrequest [Hlookup [[Hselected_path Htransition] [Hregistered Hrows]]]].
  destruct (the_constructed_parent_validates_its_actual_selected_transition
    _ _ _ _ _ _ _ _ _ _ _ _ Hlookup Hroots Hmatch Htransition Houtput Hgrade)
    as [Hvalid [Hselected Hpath]].
  pose proof (P12.selected_endpoint_rows_keep_one_child_occurrence
    _ _ _ _ _ _ _ _ Hrows) as [_ [_ [_ [Hsource Htarget]]]].
  split; [exact Hvalid|]. split; [exact Hselected|].
  split; [exact Hregistered|].
  split; [exact Hsource|]. split; [exact Htarget|]. split; congruence.
Qed.

End ContextControl.

Example changed_private_environments_can_both_pass_their_actual_guard_checks :
  S.guard_true ES.scope_meaning ES.scope_theory (S.rule_arena ES.scope_rule) 4 [7] [8]
    (ES.scope_private 61) /\
  S.guard_true ES.scope_meaning ES.scope_theory (S.rule_arena ES.scope_rule) 4 [7] [8]
    (ES.scope_private 62) /\
  ES.scope_private 61 <> ES.scope_private 62.
Proof. split; [split; reflexivity|]. split; [split; reflexivity|discriminate]. Qed.

Example unchanged_guard_context_keeps_its_receipt_but_a_false_changed_context_refuses :
  E.ValidPremise ET.control_meaning ET.control_theory (S.RewriteRef 1) (ET.control_rule true)
    0 0 [] [] (E.guard_witness [7] [8]) /\
  ~ E.ValidPremise ET.control_meaning ET.control_theory (S.RewriteRef 1) (ET.control_rule true)
    0 0 ES.scope_outer ES.scope_outer (E.guard_witness [7] [8]).
Proof.
  split.
  - apply E.valid_guard; [reflexivity|repeat split].
  - intros Hfalse.
    destruct (E.a_guard_receipt_requires_truth_in_its_exact_environment
      _ _ _ _ _ _ _ _ _ _ Hfalse) as [_ [_ Htruth]].
    cbn [ET.control_meaning S.guard_true] in Htruth. destruct Htruth as [_ [_ Hempty]].
    discriminate Hempty.
Qed.

Section StoredCall.
Context {Source Call Retained : Type}.
Variable source : Source.
Variable source_owner : Source -> S.SourceOwner.
Variable source_sorts : Source -> D.Sorts.
Variable parameter_roster : Source -> nat -> list Params.Leaf.
Variable storage_roster : Source -> nat -> list Args.Slot.
Variable semantic_values : Source -> nat -> list F.Value.
Variable stored_values : Source -> nat -> list (option F.Value).
Variable semantic_domains : Source -> nat -> list nat.
Variable physical_child : Source -> nat -> nat -> option nat.
Variable incoming_frames : Source -> nat -> list O.Frame.
Variable call_source : Call -> Source.
Variable call_parent call_argument call_position : Call -> nat.
Variable call_extracted : Call -> option Retained.
Variable call_arguments : Call -> list Retained.
Variable call_returned : Call -> option Retained.
Variable call_multiple : Call -> bool.
Variable call_scope : Call -> option (nat * bool * list F.Binding * F.Value).

Record StoredCallAt call parent argument position
    (function_row : @ES.ValueReadback Retained) (arguments : list (@ES.ValueReadback Retained))
    (result_row : @ES.ValueReadback Retained) roster body function_sort domain codomain : Prop := {
  stored_call_source : call_source call = source;
  stored_call_parent : call_parent call = parent;
  stored_call_argument : call_argument call = argument;
  stored_call_position : call_position call = position;
  stored_call_consistency : Args.ConsistentArgumentValues
    (parameter_roster source parent) (storage_roster source parent)
    (semantic_values source parent) (stored_values source parent);
  stored_call_association : Args.ArgumentAssociation
    (parameter_roster source parent) (storage_roster source parent) argument position;
  stored_call_parameter_value : nth_error (semantic_values source parent) argument =
    Some (ES.value_observed function_row);
  stored_call_parameter_sort : nth_error (semantic_domains source parent) argument = Some function_sort;
  stored_call_physical_child : physical_child source parent position = Some (ES.value_object_root function_row);
  stored_call_function_owner : ES.value_owner function_row = source_owner source;
  stored_call_function_frames : ES.value_object_frames function_row = incoming_frames source parent;
  stored_call_function_sort : ES.value_expected_sort function_row = function_sort;
  stored_call_extracted : call_extracted call = Some (ES.value_retained function_row);
  stored_call_scope : call_scope call = Some (ES.value_object_root function_row, call_multiple call, roster, body);
  stored_call_function_value : ES.value_observed function_row = F.Bind roster body;
  stored_call_function_view : D.lookup function_sort (source_sorts source) =
    Some (D.Function domain codomain (call_multiple call));
  stored_call_unary_roster : call_multiple call = false -> length roster = 1;
  stored_call_domain_roster : map F.binder_category roster = repeat domain (length roster);
  stored_call_arguments : call_arguments call = map ES.value_retained arguments;
  stored_call_argument_rows : Forall (fun row =>
    ES.value_owner row = source_owner source /\ ES.value_expected_sort row = domain /\
    ES.value_object_frames row = incoming_frames source parent) arguments;
  stored_call_arity : Roster.exact_arity roster (map ES.value_observed arguments) = true;
  stored_call_returned : call_returned call = Some (ES.value_retained result_row);
  stored_call_result_owner : ES.value_owner result_row = source_owner source;
  stored_call_result_sort : ES.value_expected_sort result_row = codomain;
  stored_call_result_frames : ES.value_object_frames result_row = incoming_frames source parent;
  stored_call_instantiation : Roster.RosterInstantiation
    (map O.frame_roster (incoming_frames source parent)) roster (map ES.value_observed arguments)
    [] body (ES.value_observed result_row)
}.

Theorem the_extracted_scope_is_the_actual_stored_semantic_argument :
  forall call parent argument position function_row arguments result_row roster body function_sort domain codomain,
  StoredCallAt call parent argument position function_row arguments result_row roster body function_sort domain codomain ->
  nth_error (stored_values source parent) position = Some (Some (F.Bind roster body)) /\
  call_extracted call = Some (ES.value_retained function_row) /\
  call_scope call = Some (ES.value_object_root function_row, call_multiple call, roster, body) /\
  ES.value_object_frames function_row = incoming_frames source parent /\
  nth_error (semantic_domains source parent) argument = Some function_sort.
Proof.
  intros call parent argument position function_row arguments result_row roster body function_sort domain codomain Hcall.
  destruct Hcall. split.
  - rewrite <- stored_call_function_value0.
    eapply Args.every_associated_storage_occurrence_has_the_declared_argument_value; eassumption.
  - auto.
Qed.

Theorem a_stored_call_retains_the_complete_argument_order_and_result_occurrence :
  forall call parent argument position function_row arguments result_row roster body function_sort domain codomain,
  StoredCallAt call parent argument position function_row arguments result_row roster body function_sort domain codomain ->
  call_arguments call = map ES.value_retained arguments /\
  length roster = length arguments /\
  call_returned call = Some (ES.value_retained result_row) /\
  ES.value_expected_sort result_row = codomain /\
  ES.value_object_frames result_row = incoming_frames source parent.
Proof.
  intros call parent argument position function_row arguments result_row roster body function_sort domain codomain Hcall.
  destruct Hcall. apply Roster.admitted_application_checks_the_complete_roster in stored_call_arity0.
  rewrite length_map in stored_call_arity0. auto.
Qed.

Theorem a_wrapper_value_does_not_select_its_stored_function_automatically :
  forall call parent argument position function_row arguments result_row roster body function_sort domain codomain
    label children,
  ES.value_observed function_row = F.Node label children ->
  ~ StoredCallAt call parent argument position function_row arguments result_row roster body function_sort domain codomain.
Proof.
  intros call parent argument position function_row arguments result_row roster body function_sort domain codomain
    label children Hwrapper Hcall.
  destruct Hcall. congruence.
Qed.

Theorem a_refused_scope_call_has_no_successful_stored_return :
  forall call parent argument position function_row arguments result_row roster body function_sort domain codomain,
  call_returned call = None ->
  ~ StoredCallAt call parent argument position function_row arguments result_row roster body function_sort domain codomain.
Proof.
  intros call parent argument position function_row arguments result_row roster body function_sort domain codomain Hrefused Hcall.
  destruct Hcall. congruence.
Qed.

Theorem a_different_parameter_sort_cannot_supply_the_selected_function :
  forall call parent argument position function_row arguments result_row roster body function_sort domain codomain other,
  nth_error (semantic_domains source parent) argument = Some other -> other <> function_sort ->
  ~ StoredCallAt call parent argument position function_row arguments result_row roster body function_sort domain codomain.
Proof.
  intros call parent argument position function_row arguments result_row roster body function_sort domain codomain
    other Hactual Hwrong Hcall. destruct Hcall. congruence.
Qed.

Theorem mismatched_scope_and_application_modes_cannot_supply_a_stored_call :
  forall call parent argument position function_row arguments result_row roster body function_sort domain codomain other,
  call_scope call = Some (ES.value_object_root function_row, other, roster, body) ->
  other <> call_multiple call ->
  ~ StoredCallAt call parent argument position function_row arguments result_row roster body function_sort domain codomain.
Proof.
  intros call parent argument position function_row arguments result_row roster body function_sort domain codomain
    other Hactual Hwrong Hcall. destruct Hcall. congruence.
Qed.

Theorem the_actual_stored_result_is_the_existing_roster_replacement :
  forall call parent argument position function_row arguments result_row roster body function_sort domain codomain observe,
  StoredCallAt call parent argument position function_row arguments result_row roster body function_sort domain codomain ->
  NoDup (Roster.names roster) ->
  Roster.ArgumentsFresh observe roster (map ES.value_observed arguments) ->
  Roster.BodyCaptureSafe observe roster (map ES.value_observed arguments) body ->
  ES.value_observed result_row = Roster.roster_replace roster (map ES.value_observed arguments) body.
Proof.
  intros call parent argument position function_row arguments result_row roster body function_sort domain codomain
    observe Hcall Hunique Hfresh Hcapture.
  destruct Hcall.
  eapply Roster.every_admitted_result_equals_the_existing_fold with
    (inner := []) (outer := map O.frame_roster (incoming_frames source parent)).
  - now apply Roster.admitted_application_checks_the_complete_roster.
  - exact Hunique.
  - unfold Roster.frames_avoid. simpl. tauto.
  - exact Hfresh.
  - exact Hcapture.
  - exact stored_call_instantiation0.
Qed.

Theorem the_actual_unary_return_preserves_the_function_codomain_and_captured_scope :
  forall call parent argument position function_row argument_row result_row selected body function_sort domain codomain
    observe contract literals ambient,
  StoredCallAt call parent argument position function_row [argument_row] result_row [selected] body
    function_sort domain codomain ->
  call_multiple call = false ->
  Roster.ArgumentsFresh observe [selected] [ES.value_observed argument_row] ->
  Roster.BodyCaptureSafe observe [selected] [ES.value_observed argument_row] body ->
  T.RegisteredTyped (source_sorts source) contract literals (O.lexical_scope (incoming_frames source parent) ambient)
    (ES.value_observed function_row) function_sort ->
  T.RegisteredTyped (source_sorts source) contract literals (O.lexical_scope (incoming_frames source parent) ambient)
    (ES.value_observed argument_row) domain ->
  T.ReplacementRostersFit (ES.value_observed argument_row)
    (O.lexical_scope (incoming_frames source parent) ambient) body ->
  T.RegisteredTyped (source_sorts source) contract literals (O.lexical_scope (incoming_frames source parent) ambient)
    (ES.value_observed result_row) codomain.
Proof.
  intros call parent argument position function_row argument_row result_row selected body function_sort domain codomain
    observe contract literals ambient Hcall Hunary Hfresh Hcapture Hfunction Hargument Hfits.
  assert (Hunique : NoDup (Roster.names [selected])).
  { repeat constructor. simpl. tauto. }
  pose proof (the_actual_stored_result_is_the_existing_roster_replacement
    _ _ _ _ _ _ _ _ _ _ _ _ _ Hcall Hunique Hfresh Hcapture) as Hresult.
  destruct Hcall. rewrite stored_call_function_value0 in Hfunction.
  assert (Hview : D.unary_view (source_sorts source) function_sort 1 = Some (domain, codomain)).
  { unfold D.unary_view. rewrite stored_call_function_view0, Hunary. reflexivity. }
  rewrite Hresult. change (T.RegisteredTyped (source_sorts source) contract literals
    (O.lexical_scope (incoming_frames source parent) ambient)
    (T.replace_lexical selected (ES.value_observed argument_row) body) codomain).
  eapply T.registered_nominal_beta_preserves_the_declared_codomain; eassumption.
Qed.

Section ReturnedEvidence.
Variable meaning : S.PrimitiveMeaning.
Variable theory : S.SourceTheory.
Variable headers : E.HeaderAssignments.
Variable ordinary : list nat.
Variable graphs : list Graphs.Declaration.
Variable ordinary_constructors : list nat.
Variable registrations : list E.Registration.
Variable codecs : EvidenceCodec.CodecEnvironment.
Variable layouts : EvidenceRep.LayoutAssignment.
Variable ordinary_discriminants : list nat.
Variable shapes : nat -> option EvidenceShape.Shape.
Variable variable_sorts : S.K.ScopedVariable -> S.Core.SortId.
Variable value_context : ValueContext.SourceContext.
Variable symbolic : Retained -> option S.Value.
Variable evidence : Retained -> option (S.Canon.CoreArena * nat * nat * nat * E.RuleWitness).
Variable atom_observer : T.AtomDependencies.

Definition OperandAt := Eq.OperandAt meaning theory headers ordinary graphs ordinary_constructors registrations
  codecs layouts ordinary_discriminants shapes variable_sorts value_context symbolic evidence.

Definition ReturnedEvidenceFacts call (row : @ES.ValueReadback Retained) (operand : @Eq.Operand Retained)
    (values : list (@ES.ValueReadback Retained)) guards names :=
  call_returned call = Some (Eq.operand_handle operand) /\
  ES.value_retained row = Eq.operand_handle operand /\
  ES.value_source row = Eq.operand_symbolic operand /\
  ES.value_owner row = S.source_owner theory /\
  ES.value_expected_sort row = Eq.operand_graph operand /\
  OperandAt operand /\
  P12.ChildSupportFacts atom_observer (Eq.operand_witness operand) values guards names /\
  source_sorts source = ValueContext.context_sorts value_context.

Theorem the_identity_call_returns_the_same_admitted_argument_evidence :
  forall call parent argument position function_row argument_row result_row selected function_sort
    operand values guards names,
  StoredCallAt call parent argument position function_row [argument_row] result_row [selected] (F.Bound selected)
    function_sort (Eq.operand_graph operand) (Eq.operand_graph operand) ->
  call_returned call = Some (ES.value_retained argument_row) ->
  ES.value_retained argument_row = Eq.operand_handle operand ->
  ES.value_source argument_row = Eq.operand_symbolic operand ->
  source_owner source = S.source_owner theory ->
  OperandAt operand ->
  P12.ChildSupportFacts atom_observer (Eq.operand_witness operand) values guards names ->
  source_sorts source = ValueContext.context_sorts value_context ->
  ES.value_observed result_row = ES.value_observed argument_row /\
  ES.value_retained result_row = ES.value_retained argument_row /\
  ReturnedEvidenceFacts call argument_row operand values guards names.
Proof.
  intros call parent argument position function_row argument_row result_row selected function_sort
    operand values guards names Hcall Hreturn Hhandle Hsymbolic Howner Hoperand Hsupport Hsorts.
  destruct Hcall.
  assert (Hidentity : Roster.RosterInstantiation
    (map O.frame_roster (incoming_frames source parent)) [selected] [ES.value_observed argument_row]
    [] (F.Bound selected) (ES.value_observed argument_row)).
  { eapply Roster.InstantiateInsert with (scope := 0) (slot := 0) (selected_binding := selected).
    - apply Roster.selected_slot_has_exact_coordinates.
      + repeat constructor. simpl. tauto.
      + unfold Roster.frames_avoid. simpl. tauto.
      + reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  split.
  - eapply Roster.roster_instantiation_has_a_unique_result; eassumption.
  - split; [congruence|].
    inversion stored_call_argument_rows0 as [|? ? Hrow _]; subst.
    destruct Hrow as [Hrow_owner [Hrow_sort _]].
    unfold ReturnedEvidenceFacts. split; [congruence|].
    split; [exact Hhandle|]. split; [exact Hsymbolic|]. split; [congruence|].
    split; [exact Hrow_sort|]. split; [exact Hoperand|]. auto.
Qed.

Theorem returned_context_evidence_is_the_same_assembled_parent :
  forall call row operand values guards names reference activation premise input initial final output grade child,
  ReturnedEvidenceFacts call row operand values guards names ->
  Eq.operand_witness operand = context_witness theory reference activation premise input initial final output grade child ->
  EvidenceRep.RuleAt codecs layouts (Eq.operand_arena operand) (Eq.operand_root operand)
    (context_witness theory reference activation premise input initial final output grade child) /\
  E.witness_endpoints (Eq.operand_witness operand) = (input, output).
Proof.
  intros call row operand values guards names reference activation premise input initial final output grade child
    [_ [_ [_ [_ [_ [[_ [_ [[_ [Hreadback _]] _]]] _]]]]]] Hsame.
  split; [now rewrite <- Hsame|now rewrite Hsame].
Qed.

Theorem the_actual_returned_handle_retains_its_named_evidence_and_valid_witness :
  forall call parent argument position function_row arguments result_row roster body function_sort domain codomain
    operand values guards names,
  StoredCallAt call parent argument position function_row arguments result_row roster body function_sort domain codomain ->
  ReturnedEvidenceFacts call result_row operand values guards names ->
  codomain = Eq.operand_graph operand /\
  source_owner source = S.source_owner theory /\
  call_returned call = Some (ES.value_retained result_row) /\
  ES.ValidLocated meaning theory (ES.rule_context (Eq.operand_witness operand))
    (E.RuleView (Eq.operand_witness operand)) /\
  EvidenceRep.RuleAt codecs layouts (Eq.operand_arena operand) (Eq.operand_root operand)
    (Eq.operand_witness operand) /\
  P12.ChildSupportFacts atom_observer (Eq.operand_witness operand) values guards names.
Proof.
  intros call parent argument position function_row arguments result_row roster body function_sort domain codomain
    operand values guards names Hcall Hfacts.
  destruct Hcall.
  destruct Hfacts as [Hreturn [Hhandle [Hsymbolic [Howner [Hsort [Hoperand [Hsupport Hsource_sorts]]]]]]].
  destruct Hoperand as [_ [_ [[Hregistered [Hreadback _]] _]]].
  split; [congruence|]. split; [congruence|]. split; [exact stored_call_returned0|].
  split.
  - inversion Hregistered; subst.
    eapply ES.valid_rule_exposes_its_existing_context; eassumption.
  - auto.
Qed.

Theorem false_result_guards_cannot_pass_the_returned_evidence_facts :
  forall call row operand values guards names path reference rule activation premise initial final payload commitment,
  ES.LocatedPath theory (ES.rule_context (Eq.operand_witness operand))
    (E.RuleView (Eq.operand_witness operand)) path
    (ES.PremiseContext reference rule activation premise initial final)
    (E.PremiseView (E.guard_witness payload commitment)) ->
  ~ S.guard_true meaning theory (S.rule_arena rule) activation payload commitment initial ->
  ~ ReturnedEvidenceFacts call row operand values guards names.
Proof.
  intros call row operand values guards names path reference rule activation premise initial final payload commitment
    Hpath Hfalse [_ [_ [_ [_ [_ [[_ [_ [[Hregistered _] _]]] _]]]]]].
  eapply a_false_located_guard_refuses_the_complete_returned_witness; [exact Hpath|exact Hfalse|].
  inversion Hregistered; subst. eapply ES.valid_rule_exposes_its_existing_context; eassumption.
Qed.

End ReturnedEvidence.

End StoredCall.

End RewriteStoredFunctionSafety.
