From Stdlib Require Import List Bool PeanoNat Lia.
From IntegratedRewrite Require Import TypedRewriteContext RewriteExpectedScopeTyping.
From RuntimeGrammar Require Import AuthoredSourceExecution.
Import ListNotations.
Module T := TypedRewriteContext.TypedRewriteContext.
Module F := TypedRewriteContext.F.
Module X := RewriteExpectedScopeTyping.RewriteExpectedScopeTyping.
Module O := RewriteExpectedScopeTyping.O.
Module S := AuthoredSourceExecution.AuthoredSourceExecution.
Module Core := S.Core.

Module RewriteRuleContextBoundary.

Record DependencyRow := dependency_row {
  row_position : nat;
  row_slot : Core.VariableId;
  row_variable : Core.VariableDecl;
  row_context : T.ContextEntry
}.

Section SourceDeclarations.
Context {Source Declaration ObjectDeclaration : Type}.
Variable declarations : Source -> list Declaration.
Variable declaration_name : Declaration -> nat.
Variable declaration_identity : Declaration -> nat.
Variable declaration_sort : Source -> Declaration -> Core.SortId.
Variable declaration_role : Source -> Declaration -> T.BindingRole.
Variable declaration_variable_role : Source -> Declaration -> Core.VariableRole.
Variable lexical_declarations : Source -> list ObjectDeclaration.
Variable object_binding : Source -> ObjectDeclaration -> F.Binding.
Variable physical_category : Source -> ObjectDeclaration -> nat.
Variable declaration_frames : Source -> Declaration -> list O.Frame.

Definition source_ambient_bindings source := map (object_binding source) (lexical_declarations source).

Definition source_bindings source declaration :=
  O.lexical_scope (declaration_frames source declaration) (source_ambient_bindings source).

Definition source_carriers source : X.AmbientCarriers :=
  map (fun object => (physical_category source object, object_binding source object))
    (lexical_declarations source).

Definition declaration_context source declaration :=
  T.context_entry (declaration_name declaration) (declaration_identity declaration)
    (declaration_sort source declaration) (declaration_role source declaration)
    (map F.binder_identity (source_bindings source declaration)).

Definition declaration_variable source declaration : Core.VariableDecl :=
  {| Core.variable_sort := declaration_sort source declaration;
     Core.variable_role := declaration_variable_role source declaration |}.

Record CompiledDeclarationAt source (arena : S.Arena) position declaration row : Prop := {
  declaration_source_position : nth_error (declarations source) position = Some declaration;
  declaration_row_position : row_position row = position;
  declaration_row_slot : row_slot row = position;
  declaration_row_variable : row_variable row = declaration_variable source declaration;
  declaration_row_context : row_context row = declaration_context source declaration;
  declaration_compiled_slot : nth_error (S.variables arena) (row_slot row) = Some (row_variable row)
}.

Definition ProgramContextAt source arena rows :=
  length rows = length (declarations source) /\
  forall position declaration,
    nth_error (declarations source) position = Some declaration ->
    exists row, nth_error rows position = Some row /\
      CompiledDeclarationAt source arena position declaration row.

Theorem source_carriers_project_to_the_same_actual_lexical_bindings : forall source,
  X.ambient_bindings (source_carriers source) = source_ambient_bindings source.
Proof. intros. unfold X.ambient_bindings, source_carriers, source_ambient_bindings. now rewrite map_map. Qed.

Theorem source_rows_retain_the_declaration_and_the_exact_compiled_slot :
  forall source arena rows position declaration,
  ProgramContextAt source arena rows ->
  nth_error (declarations source) position = Some declaration ->
  exists row,
    nth_error rows position = Some row /\ row_slot row = position /\
    nth_error (S.variables arena) position = Some (declaration_variable source declaration) /\
    T.entry_spelling (row_context row) = declaration_name declaration /\
    T.entry_sort (row_context row) = declaration_sort source declaration /\
    T.entry_role (row_context row) = declaration_role source declaration /\
    T.permitted_dependencies (row_context row) =
      map F.binder_identity (O.lexical_scope (declaration_frames source declaration)
        (X.ambient_bindings (source_carriers source))).
Proof.
  intros source arena rows position declaration [_ Hrows] Hsource.
  destruct (Hrows _ _ Hsource) as [row [Hrow Hcompiled]].
  destruct Hcompiled as [Hposition Hindex Hslot Hvariable Hcontext Hlookup].
  rewrite Hslot, Hvariable in Hlookup.
  exists row. rewrite Hcontext, source_carriers_project_to_the_same_actual_lexical_bindings.
  unfold declaration_context, source_bindings. cbn. repeat split; assumption.
Qed.

Theorem later_lexical_extensions_do_not_enlarge_an_earlier_row :
  forall source arena position declaration row reference extension,
  CompiledDeclarationAt source arena position declaration row ->
  ~ In (F.binder_identity reference) (map F.binder_identity (source_bindings source declaration)) ->
  In reference extension ->
  ~ In (F.binder_identity reference) (T.permitted_dependencies (row_context row)).
Proof.
  intros source arena position declaration row reference extension Hcompiled Hfresh Hin.
  rewrite (declaration_row_context _ _ _ _ _ Hcompiled). exact Hfresh.
Qed.

Theorem checked_source_assignments_derive_the_existing_dependency_contract :
  forall source arena position declaration row observe value,
  CompiledDeclarationAt source arena position declaration row ->
  T.check_dependency_bound observe (row_context row) value = true ->
  T.DependenciesAllowed observe (declaration_context source declaration) value.
Proof.
  intros source arena position declaration row observe value Hcompiled Hcheck.
  rewrite (declaration_row_context _ _ _ _ _ Hcompiled) in Hcheck.
  now apply T.dependency_allowance_check_is_exact.
Qed.

Theorem allocated_reconstruction_cannot_capture_a_checked_source_assignment :
  forall source arena position declaration row observe value capacity reserved next sort reference after,
  CompiledDeclarationAt source arena position declaration row ->
  T.check_dependency_bound observe (row_context row) value = true ->
  incl (map F.binder_identity (source_bindings source declaration)) reserved ->
  T.allocate_rhs_binding capacity reserved next sort = Some (reference, after) ->
  F.binder_category reference = sort /\
  T.check_fresh observe (F.binder_identity reference) value = true /\
  F.binder_identity reference < capacity /\ next < after /\ after <= capacity.
Proof.
  intros source arena position declaration row observe value capacity reserved next sort reference after
    Hcompiled Hcheck Hreserved Hallocate.
  pose proof (T.allocated_rhs_binding_has_requested_sort_freshness_and_bound
    _ _ _ _ _ _ Hallocate) as [Hsort [Hfresh [Hbound [Hnext Hafter]]]].
  assert (Habsent : ~ In (F.binder_identity reference) (T.permitted_dependencies (row_context row))).
  { rewrite (declaration_row_context _ _ _ _ _ Hcompiled). cbn.
    intros Hin. apply Hfresh, Hreserved, Hin. }
  split; [exact Hsort|]. split.
  - eapply T.new_binders_cannot_capture_an_existing_allowance; eauto.
  - auto.
Qed.

Theorem a_reverse_candidate_with_a_new_dependency_fails_the_original_row :
  forall source arena position declaration row observe value reference,
  CompiledDeclarationAt source arena position declaration row ->
  ~ In (F.binder_identity reference) (map F.binder_identity (source_bindings source declaration)) ->
  T.FreeDependency observe (F.binder_identity reference) value ->
  T.check_dependency_bound observe (row_context row) value = false.
Proof.
  intros source arena position declaration row observe value reference Hcompiled Hfresh Hdependency.
  eapply T.reverse_capture_refuses_the_dependency_assignment; [|exact Hdependency].
  rewrite (declaration_row_context _ _ _ _ _ Hcompiled). exact Hfresh.
Qed.

Theorem equation_orientation_preserves_the_source_context_contract :
  forall source rule direction rows,
  ProgramContextAt source (S.rule_arena rule) rows ->
  ProgramContextAt source (S.rule_arena (S.orient_equation rule direction)) rows.
Proof. intros. exact H. Qed.

Theorem both_equation_directions_keep_the_same_checked_allowance :
  forall source theory index rule direction rows,
  nth_error (S.source_equations theory) index = Some rule ->
  ProgramContextAt source (S.rule_arena rule) rows ->
  exists selected,
    S.lookup_rule theory (S.EquationRef index direction) = Some selected /\
    ProgramContextAt source (S.rule_arena selected) rows.
Proof.
  intros source theory index rule direction rows Hlookup Hcontext.
  exists (S.orient_equation rule direction). split.
  - unfold S.lookup_rule. now rewrite Hlookup.
  - now apply equation_orientation_preserves_the_source_context_contract.
Qed.

Theorem directed_rules_use_the_same_source_context_contract :
  forall source theory index rule rows,
  nth_error (S.source_rewrites theory) index = Some rule ->
  ProgramContextAt source (S.rule_arena rule) rows ->
  exists selected, S.lookup_rule theory (S.RewriteRef index) = Some selected /\
    ProgramContextAt source (S.rule_arena selected) rows.
Proof. intros. exists rule. auto. Qed.

End SourceDeclarations.

Definition ImageContextAt (arena : S.Arena) (rows image_rows : list DependencyRow)
    (image_variables : list Core.VariableDecl) :=
  rows = image_rows /\
  Forall (fun row =>
    nth_error (S.variables arena) (row_slot row) = Some (row_variable row) /\
    nth_error image_variables (row_slot row) = Some (row_variable row)) rows.

Theorem checked_image_projection_retains_the_exact_slot_and_context :
  forall arena rows image_rows image_variables position row,
  ImageContextAt arena rows image_rows image_variables -> nth_error rows position = Some row ->
  nth_error image_rows position = Some row /\
  nth_error image_variables (row_slot row) = Some (row_variable row).
Proof.
  intros arena rows image_rows image_variables position row [Hsame Hrows] Hrow.
  subst image_rows. split; [exact Hrow|]. apply nth_error_In in Hrow.
  exact (proj2 (proj1 (Forall_forall _ _) Hrows row Hrow)).
Qed.

Theorem a_changed_allowance_cannot_pass_checked_image_projection :
  forall arena rows image_rows image_variables position before after,
  ImageContextAt arena rows image_rows image_variables ->
  nth_error rows position = Some before -> nth_error image_rows position = Some after ->
  T.permitted_dependencies (row_context before) = T.permitted_dependencies (row_context after).
Proof. intros arena rows image_rows image_variables position before after [-> _] Hbefore Hafter. congruence. Qed.

Record RuleAssignmentAt (expected_owner observed_owner : S.SourceOwner)
    theory reference rule row (lookup : Core.VariableId -> option nat) assigned : Prop := {
  assignment_owner : observed_owner = expected_owner;
  assignment_theory_owner : S.source_owner theory = expected_owner;
  assignment_rule : S.lookup_rule theory reference = Some rule;
  assignment_variable : nth_error (S.variables (S.rule_arena rule)) (row_slot row) = Some (row_variable row);
  assignment_sort : Core.variable_sort (row_variable row) = T.entry_sort (row_context row);
  assignment_lookup : lookup (row_slot row) = Some assigned
}.

Record MatchReadbackInvocation (Graph : Type) := match_readback_invocation {
  invocation_owner : S.SourceOwner;
  invocation_reference : S.RuleReference;
  invocation_graph : Graph;
  invocation_lookup : Core.VariableId -> option nat;
  invocation_selected_occurrence : Core.VariableId -> option nat
}.

Theorem an_exact_assignment_cannot_change_its_class :
  forall expected_owner observed_owner theory reference rule row lookup first second,
  RuleAssignmentAt expected_owner observed_owner theory reference rule row lookup first ->
  RuleAssignmentAt expected_owner observed_owner theory reference rule row lookup second ->
  first = second.
Proof. intros. destruct H. destruct H0. congruence. Qed.

Theorem a_foreign_rule_owner_cannot_supply_an_assignment :
  forall expected_owner observed_owner theory reference rule row lookup assigned,
  observed_owner <> expected_owner ->
  ~ RuleAssignmentAt expected_owner observed_owner theory reference rule row lookup assigned.
Proof. intros expected_owner observed_owner theory reference rule row lookup assigned Hforeign Hassignment.
  destruct Hassignment. contradiction.
Qed.

Record BodyReconstructionAt observe (assignments : list (DependencyRow * F.Value))
    active capacity reserved next sort reference after body_scope : Prop := {
  reconstruction_checks : Forall (fun assignment =>
    T.check_dependency_bound observe (row_context (fst assignment)) (snd assignment) = true) assignments;
  reconstruction_active_reserved : incl (map F.binder_identity active) reserved;
  reconstruction_values_reserved : Forall (fun assignment => exists names,
    T.dependencies observe (snd assignment) = Some names /\ incl names reserved) assignments;
  reconstruction_allocation : T.allocate_rhs_binding capacity reserved next sort = Some (reference, after);
  reconstruction_body_scope : body_scope = active ++ [reference]
}.

Theorem checked_reconstruction_preserves_every_actual_matched_value :
  forall observe assignments active capacity reserved next sort reference after body_scope,
  BodyReconstructionAt observe assignments active capacity reserved next sort reference after body_scope ->
  F.binder_category reference = sort /\
  ~ In (F.binder_identity reference) (map F.binder_identity active) /\
  body_scope = active ++ [reference] /\
  Forall (fun assignment =>
    T.DependenciesAllowed observe (row_context (fst assignment)) (snd assignment) /\
    T.check_fresh observe (F.binder_identity reference) (snd assignment) = true) assignments.
Proof.
  intros observe assignments active capacity reserved next sort reference after body_scope
    [Hchecks Hactive Hvalues Hallocate Hbody].
  pose proof (T.allocated_rhs_binding_has_requested_sort_freshness_and_bound
    _ _ _ _ _ _ Hallocate) as [Hsort [Hfresh Hbounds]].
  split; [exact Hsort|]. split.
  - intros Hin. apply Hfresh, Hactive, Hin.
  - split; [exact Hbody|]. apply Forall_forall. intros assignment Hin.
    split.
    + apply T.dependency_allowance_check_is_exact.
      exact (proj1 (Forall_forall _ _) Hchecks assignment Hin).
    + destruct (proj1 (Forall_forall _ _) Hvalues assignment Hin) as [names [Hnames Hreserved]].
      eapply T.rhs_allocation_preserves_observed_ambient_values; eauto.
Qed.

Theorem an_unknown_assignment_cannot_reconstruct_a_binder :
  forall observe assignments active capacity reserved next sort reference after body_scope row value,
  In (row, value) assignments -> ~ T.FullyObserved observe value ->
  ~ BodyReconstructionAt observe assignments active capacity reserved next sort reference after body_scope.
Proof.
  intros observe assignments active capacity reserved next sort reference after body_scope row value Hin Hunknown Hready.
  destruct Hready as [Hchecks].
  pose proof (proj1 (Forall_forall _ _) Hchecks (row, value) Hin) as Hcheck. cbn in Hcheck.
  apply T.dependency_allowance_check_is_exact in Hcheck. exact (Hunknown (proj1 Hcheck)).
Qed.

Theorem a_captured_new_dependency_cannot_reconstruct_a_binder :
  forall observe assignments active capacity reserved next sort reference after body_scope row value identity,
  In (row, value) assignments ->
  ~ In identity (T.permitted_dependencies (row_context row)) -> T.FreeDependency observe identity value ->
  ~ BodyReconstructionAt observe assignments active capacity reserved next sort reference after body_scope.
Proof.
  intros observe assignments active capacity reserved next sort reference after body_scope row value identity
    Hin Hnot Hdependency Hready.
  destruct Hready as [Hchecks].
  pose proof (proj1 (Forall_forall _ _) Hchecks (row, value) Hin) as Hcheck. cbn in Hcheck.
  pose proof (T.reverse_capture_refuses_the_dependency_assignment _ _ _ _ Hnot Hdependency). congruence.
Qed.

Theorem exhausted_allocation_cannot_reconstruct_a_binder :
  forall observe assignments active capacity reserved next sort reference after body_scope,
  capacity <= next ->
  ~ BodyReconstructionAt observe assignments active capacity reserved next sort reference after body_scope.
Proof.
  intros observe assignments active capacity reserved next sort reference after body_scope Hexhausted Hready.
  destruct Hready as [_ _ _ Hallocate _].
  rewrite (T.exhausted_rhs_allocation_returns_no_binding _ _ _ _ Hexhausted) in Hallocate. discriminate.
Qed.

Definition control_y := F.binding 30 11.
Definition control_x := F.binding 31 11.
Definition control_local := F.binding 40 11.
Definition control_declarations (_ : unit) := [0; 1].
Definition control_sort (_ : unit) declaration := if Nat.eqb declaration 0 then 10 else 20.
Definition control_role (_ : unit) (_ : nat) := T.OrdinaryValue.
Definition control_variable_role (_ : unit) (_ : nat) := Core.InputVariable.
Definition control_lexical (_ : unit) := [control_y].
Definition control_binding (_ : unit) (reference : F.Binding) := reference.
Definition control_category (_ : unit) (_ : F.Binding) := 7.
Definition control_frames (_ : unit) (_ : nat) : list O.Frame := [].
Definition control_identity declaration := 100 + declaration.
Definition control_context := @declaration_context unit nat F.Binding
  (fun name => name) control_identity control_sort control_role control_lexical control_binding control_frames.
Definition control_variable := @declaration_variable unit nat control_sort control_variable_role.
Definition control_row declaration := dependency_row declaration declaration (control_variable tt declaration)
  (control_context tt declaration).
Definition control_rows := [control_row 0; control_row 1].
Definition control_arena : S.Arena := {|
  S.variables := [control_variable tt 0; control_variable tt 1;
    {| Core.variable_sort := 11; Core.variable_role := Core.BoundVariable |}];
  S.terms := [
    {| S.node_sort := 10; S.node_form := S.SourceVariable 0 |};
    {| S.node_sort := 20; S.node_form := S.SourceVariable 1 |};
    {| S.node_sort := 10; S.node_form := S.SourceConstructor 1 [1] |};
    {| S.node_sort := 10; S.node_form := S.SourceConstructor 2 [0; 2] |};
    {| S.node_sort := 11; S.node_form := S.SourceVariable 2 |};
    {| S.node_sort := 10; S.node_form := S.SourceSubstitution 1 4 |};
    {| S.node_sort := 10; S.node_form := S.SourceConstructor 2 [0; 5] |};
    {| S.node_sort := 20; S.node_form := S.SourceAbstraction 2 6 |};
    {| S.node_sort := 10; S.node_form := S.SourceConstructor 1 [7] |}];
  S.premises := []; S.premise_roots := [] |}.
Definition ControlContextAt := @ProgramContextAt unit nat F.Binding control_declarations
  (fun name => name) control_identity control_sort control_role control_variable_role
  control_lexical control_binding control_frames.

Example the_scope_equation_has_an_inhabited_exact_source_context :
  ControlContextAt tt control_arena control_rows.
Proof.
  split; [reflexivity|]. intros [|[|position]] declaration Hsource; cbn in Hsource; try discriminate.
  - injection Hsource as <-. exists (control_row 0). split; [reflexivity|]. constructor; reflexivity.
  - injection Hsource as <-. exists (control_row 1). split; [reflexivity|]. constructor; reflexivity.
  - destruct position; discriminate.
Qed.

Example the_source_and_image_context_controls_are_inhabited :
  ImageContextAt control_arena control_rows control_rows (S.variables control_arena).
Proof. split; [reflexivity|]. repeat constructor. Qed.

Example rule_slots_are_distinct_from_the_observed_object_identity :
  row_slot (control_row 0) = 0 /\ T.entry_identity (row_context (control_row 0)) = 100 /\
  T.permitted_dependencies (row_context (control_row 0)) = [30].
Proof. repeat split; reflexivity. Qed.

Definition control_observe (_ : nat) : option (list nat) := Some [].
Definition control_p := F.Node 5 [F.Bound control_y].
Definition control_q := F.Bind [control_local] (F.Node 6 [F.Bound control_y; F.Bound control_local]).

Example the_ambient_value_and_captured_function_pass_the_original_allowance :
  T.check_dependency_bound control_observe (row_context (control_row 0)) control_p = true /\
  T.check_dependency_bound control_observe (row_context (control_row 1)) control_q = true.
Proof. split; reflexivity. Qed.

Example a_later_binder_is_not_added_to_the_original_allowance :
  T.check_dependency_bound control_observe (row_context (control_row 0))
    (F.Node 5 [F.Bound control_x]) = false.
Proof. reflexivity. Qed.

Example a_captured_function_dependency_is_not_hidden_by_its_binder :
  T.check_dependency_bound control_observe (row_context (control_row 1))
    (F.Bind [control_local] (F.Node 6 [F.Bound control_x; F.Bound control_local])) = false.
Proof. reflexivity. Qed.

Example unknown_support_inside_a_retained_child_refuses_admission :
  T.check_dependency_bound (fun _ => None) (row_context (control_row 0))
    (F.Node 5 [F.Bound control_y; F.Atom 9]) = false.
Proof. reflexivity. Qed.

Example fresh_body_reconstruction_preserves_both_checked_values :
  BodyReconstructionAt control_observe [(control_row 0, control_p); (control_row 1, control_q)]
    [control_y] 32 [30] 31 11 control_x 32 [control_y; control_x].
Proof.
  constructor.
  - repeat constructor.
  - intros name Hin. exact Hin.
  - constructor.
    + exists [30]. split; [reflexivity|]. intros name Hin. exact Hin.
    + constructor.
      * exists [30]. split; [reflexivity|]. intros name Hin. exact Hin.
      * constructor.
  - reflexivity.
  - reflexivity.
Qed.

Example fresh_allocation_exhaustion_has_no_body_reconstruction :
  forall reference after body_scope,
  ~ BodyReconstructionAt control_observe [(control_row 0, control_p)]
    [control_y] 31 [30] 31 11 reference after body_scope.
Proof. intros. apply exhausted_allocation_cannot_reconstruct_a_binder. lia. Qed.

Definition control_owner : S.SourceOwner := {|
  S.owner_language := [1]; S.owner_theory := [2];
  S.owner_semantic_image := [3]; S.owner_cost_image := None |}.
Definition control_rule : S.SourceRule := {|
  S.rule_arena := control_arena; S.rule_left := 3; S.rule_right := 8; S.rule_grade := None |}.
Definition control_theory : S.SourceTheory := {|
  S.source_owner := control_owner; S.source_equations := [control_rule];
  S.source_rewrites := [control_rule]; S.source_judgment_clauses := [] |}.
Definition control_lookup variable := match variable with 0 => Some 1000 | 1 => Some 2000 | _ => None end.

Example both_source_equation_directions_retain_the_same_context : forall direction,
  exists selected,
    S.lookup_rule control_theory (S.EquationRef 0 direction) = Some selected /\
    ControlContextAt tt (S.rule_arena selected) control_rows.
Proof.
  intros direction. exists (S.orient_equation control_rule direction). split; [reflexivity|].
  exact the_scope_equation_has_an_inhabited_exact_source_context.
Qed.

Example the_directed_rule_retains_the_same_context :
  S.lookup_rule control_theory (S.RewriteRef 0) = Some control_rule /\
  ControlContextAt tt (S.rule_arena control_rule) control_rows.
Proof. split; [reflexivity|exact the_scope_equation_has_an_inhabited_exact_source_context]. Qed.

Example both_equation_directions_select_the_exact_runtime_assignment : forall direction,
  RuleAssignmentAt control_owner control_owner control_theory (S.EquationRef 0 direction)
    (S.orient_equation control_rule direction) (control_row 0) control_lookup 1000.
Proof. intros. constructor; reflexivity. Qed.

Example a_shadowed_spelling_selects_the_nearest_complete_context_entry :
  T.resolve_context_entry 5
    [T.context_entry 5 701 11 T.OrdinaryValue [31];
     T.context_entry 5 700 11 T.OrdinaryValue [30]] =
    Some (T.context_entry 5 701 11 T.OrdinaryValue [31]).
Proof. exact (T.context_lookup_selects_the_nearest_complete_entry
  (T.context_entry 5 701 11 T.OrdinaryValue [31])
  [T.context_entry 5 700 11 T.OrdinaryValue [30]]). Qed.

Example endpoint_only_support_cannot_replace_a_retained_private_value :
  T.check_dependency_bound control_observe (row_context (control_row 0))
    (F.Node 7 [F.Atom 0; F.Atom 0; F.Node 8 [F.Bound control_x]]) = false.
Proof. reflexivity. Qed.

Definition control_nested_frames (_ : unit) declaration :=
  if Nat.eqb declaration 0 then [] else [O.frame 7 [control_x]].

Example declaration_specific_frames_do_not_modify_an_earlier_allowance :
  let earlier := @declaration_context unit nat F.Binding (fun name => name) control_identity
    control_sort control_role control_lexical control_binding control_nested_frames tt 0 in
  let later := @declaration_context unit nat F.Binding (fun name => name) control_identity
    control_sort control_role control_lexical control_binding control_nested_frames tt 1 in
  T.permitted_dependencies earlier = [30] /\
  T.permitted_dependencies later = [30; 31].
Proof. split; reflexivity. Qed.

End RewriteRuleContextBoundary.
