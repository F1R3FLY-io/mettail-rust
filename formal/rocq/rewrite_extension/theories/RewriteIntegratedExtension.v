From Stdlib Require Import List Bool PeanoNat Lia Strings.String NArith.
From IntegratedRewrite Require Import RewriteMacroExtensionTransport RewriteModuleExtensionTransport
  RewriteStoredFunctionSafety RewriteGraphLevelClosure RewriteRuleContextBoundary.
Import ListNotations.
Module P16 := RewriteCanonicalExtensionTransport.RewriteCanonicalExtensionTransport.
Module Macro := RewriteMacroExtensionTransport.RewriteMacroExtensionTransport.
Module Modules := RewriteModuleExtensionTransport.RewriteModuleExtensionTransport.
Module Lower := RewriteDdlLoweringTransport.RewriteDdlLoweringTransport.
Module P14 := RewriteStoredFunctionSafety.RewriteStoredFunctionSafety.
Module P13 := RewriteGraphLevelClosure.RewriteGraphLevelClosure.
Module P12 := RewriteScopedFamilyEvidence.RewriteScopedFamilyEvidence.
Module P10 := RewriteRuleContextBoundary.RewriteRuleContextBoundary.
Module Support := RewriteEvidenceSupport.RewriteEvidenceSupport.
Module E := RewriteStoredFunctionSafety.E.
Module S := RewriteStoredFunctionSafety.S.
Module F := RewriteStoredFunctionSafety.F.
Module T := RewriteStoredFunctionSafety.T.
Module D := RewriteStoredFunctionSafety.D.
Module G := RewriteGraphLevelClosure.G.
Module O := RewriteStoredFunctionSafety.O.
Module Q := RewriteGraphLevelClosure.Q.
Module ET := RewriteGraphLevelClosure.ET.
Module Rep := RewriteGraphLevelClosure.R.
Module Codec := RewriteGraphLevelClosure.A.
Module Canon := RewriteGraphLevelClosure.C.
Module View := RewriteGraphLevelClosure.View.
Module OT := RewriteOperatorValueTyping.RewriteOperatorValueTyping.
Module Op := RewriteOperatorValueTyping.P.
Module Shape := RewriteGraphLevelClosure.D.
Module Object := RewriteSourceBoundTyping.C.
Module Projection := RewriteSourceBoundTyping.Q.

Module RewriteIntegratedExtension.

Definition ordinary := [10; 11; 30].
Definition graphs := [G.declaration 20 10; G.declaration 21 20; G.declaration 22 21].
Definition sorts : D.Sorts :=
  [(10, D.Syntax); (11, D.Syntax); (20, D.Syntax); (21, D.Syntax); (22, D.Syntax);
   (30, D.Syntax); (40, D.Function 20 20 false); (41, D.Function 11 20 false);
   (42, D.Function 11 10 false); (43, D.Function 10 10 false)].
Definition constructors : D.Constructors :=
  [(0, ([10; 10], 10)); (1, ([43], 10)); (2, ([42], 10)); (3, ([11], 10));
   (4, ([10; 10], 10)); (5, ([11], 10));
   (37, ([], 10)); (38, ([], 10)); (39, ([], 10));
   (70, ([], 20)); (71, ([], 20)); (72, ([], 21)); (73, ([], 21)); (74, ([], 22));
   (75, ([11], 20)); (76, ([20; 10], 20)); (77, ([41], 20)); (99, ([40], 30))].
Definition operators operator : option Op.Operator :=
  if Nat.eqb operator 200 then Some (Op.AbstractionOperator 42)
  else if Nat.eqb operator 201 then Some (Op.AbstractionOperator 40)
  else if Nat.eqb operator 202 then Some (Op.AbstractionOperator 41)
  else if (20 <=? operator) && existsb (Nat.eqb (operator - 20)) (map fst constructors)
  then Some (Op.ConstructorOperator (operator - 20)) else None.
Definition value_context : View.SourceContext := {|
  View.context_owner := ET.control_owner; View.context_sorts := sorts;
  View.context_constructors := constructors; View.context_operators := operators;
  View.context_literal_admitted := fun _ _ => False |}.
Definition node_contract := OT.OperatorNodeContract value_context.
Definition literals (_ : nat) : option nat := None.
Definition observe_atom (_ : nat) : option (list nat) := None.
Definition typed := T.RegisteredTyped sorts node_contract literals.

Lemma common_sorts_are_registered : forall sort,
  In sort [10; 11; 20; 21; 22; 30; 40; 41; 42; 43] -> T.RegisteredSort sorts sort.
Proof.
  intros sort [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]];
    eexists; reflexivity.
Qed.

Example the_common_registry_retains_the_declared_graph_levels :
  G.admit_registry ordinary graphs = Some (Some 10) /\
  G.resolve_root ordinary graphs 20 = Some (10, 1) /\
  G.resolve_root ordinary graphs 21 = Some (10, 2) /\
  G.resolve_root ordinary graphs 22 = Some (10, 3).
Proof. repeat split; reflexivity. Qed.

Example the_common_nested_alias_names_the_same_declared_higher_graph :
  G.normalize_registered_value_type ordinary graphs
    (G.GraphAlias (G.GraphAlias (G.NamedType 10))) = Some (G.NamedType 21).
Proof. reflexivity. Qed.

Definition evidence_parameter := F.binding 50 20.
Definition name_y := F.binding 30 11.
Definition name_x := F.binding 31 11.
Definition local_name := F.binding 40 11.
Definition identity := F.Bind [evidence_parameter] (F.Bound evidence_parameter).
Definition wrapper := F.Node 119 [identity].
Definition open_process label := F.Node (label + 20) [F.Bound name_x].
Definition open_evidence := F.Node 95 [F.Bound name_x].
Definition scope_family := F.Bind [name_x] open_evidence.
Definition new_process label := F.Node 22 [F.Bind [name_x] (open_process label)].
Definition ambient_process := F.Node 23 [F.Bound name_y].
Definition captured_body :=
  F.Node 24 [F.Node 23 [F.Bound name_y]; F.Node 23 [F.Bound local_name]].
Definition captured_function := F.Bind [local_name] captured_body.

Lemma the_shared_identity_has_the_registered_rewrite_function_sort :
  typed [] identity 40.
Proof.
  unfold typed, identity. eapply T.RegisteredBind with (domain := 20) (codomain := 20).
  - repeat constructor; cbn; tauto.
  - eexists; reflexivity.
  - eexists; reflexivity.
  - eexists; reflexivity.
  - reflexivity.
  - reflexivity.
  - apply T.RegisteredBound.
    + repeat constructor; cbn; tauto.
    + eexists; reflexivity.
    + now left.
Qed.

Lemma the_shared_wrapper_stores_that_exact_typed_identity :
  typed [] wrapper 30.
Proof.
  unfold typed, wrapper. eapply T.RegisteredNode with (arguments := [40]).
  - constructor.
  - eexists; reflexivity.
  - constructor; [eexists; reflexivity|constructor].
  - eapply OT.operator_constructor with (constructor := 99); reflexivity.
  - constructor; [exact the_shared_identity_has_the_registered_rewrite_function_sort|constructor].
Qed.

Lemma the_open_child_uses_the_actual_name_binding : forall label,
  label = 3 \/ label = 5 -> typed [name_x] (open_process label) 10.
Proof.
  intros label Hlabel. unfold typed, open_process.
  eapply T.RegisteredNode with (arguments := [11]).
  - repeat constructor; cbn; tauto.
  - eexists; reflexivity.
  - constructor; [eexists; reflexivity|constructor].
  - destruct Hlabel as [Hlabel|Hlabel]; subst label;
      eapply OT.operator_constructor; reflexivity.
  - constructor; [|constructor]. apply T.RegisteredBound.
    + repeat constructor; cbn; tauto.
    + eexists; reflexivity.
    + now left.
Qed.

Lemma the_name_dependent_family_has_the_same_registered_arrow :
  typed [] scope_family 41.
Proof.
  unfold typed, scope_family. eapply T.RegisteredBind with (domain := 11) (codomain := 20).
  - repeat constructor; cbn; tauto.
  - eexists; reflexivity.
  - eexists; reflexivity.
  - eexists; reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold open_evidence. eapply T.RegisteredNode with (arguments := [11]).
    + repeat constructor; cbn; tauto.
    + eexists; reflexivity.
    + constructor; [eexists; reflexivity|constructor].
    + eapply OT.operator_constructor with (constructor := 75); reflexivity.
    + constructor; [|constructor]. apply T.RegisteredBound.
      * repeat constructor; cbn; tauto.
      * eexists; reflexivity.
      * now left.
Qed.

Lemma the_new_endpoints_close_the_same_name_scope : forall label,
  label = 3 \/ label = 5 -> typed [] (new_process label) 10.
Proof.
  intros label Hlabel. unfold typed, new_process.
  eapply T.RegisteredNode with (arguments := [42]).
  - constructor.
  - eexists; reflexivity.
  - constructor; [eexists; reflexivity|constructor].
  - eapply OT.operator_constructor with (constructor := 2); reflexivity.
  - constructor; [|constructor]. eapply T.RegisteredBind with (domain := 11) (codomain := 10).
    + repeat constructor; cbn; tauto.
    + eexists; reflexivity.
    + eexists; reflexivity.
    + eexists; reflexivity.
    + reflexivity.
    + reflexivity.
    + now apply the_open_child_uses_the_actual_name_binding.
Qed.

Example the_scope_control_is_open_before_the_enclosing_binder :
  T.dependencies observe_atom (open_process 3) = Some [31] /\
  T.dependencies observe_atom open_evidence = Some [31] /\
  T.dependencies observe_atom scope_family = Some [] /\
  T.dependencies observe_atom (new_process 3) = Some [].
Proof. repeat split; reflexivity. Qed.

Definition declarations (_ : unit) := [0; 1].
Definition declaration_sort (_ : unit) declaration := if Nat.eqb declaration 0 then 10 else 42.
Definition declaration_role (_ : unit) (_ : nat) := T.OrdinaryValue.
Definition declaration_variable_role (_ : unit) (_ : nat) := S.Core.InputVariable.
Definition lexical_declarations (_ : unit) := [name_y].
Definition object_binding (_ : unit) (reference : F.Binding) := reference.
Definition declaration_frames (_ : unit) (_ : nat) : list O.Frame := [].
Definition declaration_identity declaration := 100 + declaration.
Definition declaration_context := @P10.declaration_context unit nat F.Binding
  (fun name => name) declaration_identity declaration_sort declaration_role
  lexical_declarations object_binding declaration_frames.
Definition declaration_variable := @P10.declaration_variable unit nat
  declaration_sort declaration_variable_role.
Definition context_row declaration := P10.dependency_row declaration declaration
  (declaration_variable tt declaration) (declaration_context tt declaration).
Definition context_rows := [context_row 0; context_row 1].
Definition freshness_arena : S.Arena := {|
  S.variables := [declaration_variable tt 0; declaration_variable tt 1;
    {| S.Core.variable_sort := 11; S.Core.variable_role := S.Core.BoundVariable |}];
  S.terms := [
    {| S.node_sort := 10; S.node_form := S.SourceVariable 0 |};
    {| S.node_sort := 42; S.node_form := S.SourceVariable 1 |};
    {| S.node_sort := 10; S.node_form := S.SourceConstructor 2 [1] |};
    {| S.node_sort := 10; S.node_form := S.SourceConstructor 4 [0; 2] |};
    {| S.node_sort := 11; S.node_form := S.SourceVariable 2 |};
    {| S.node_sort := 10; S.node_form := S.SourceSubstitution 1 4 |};
    {| S.node_sort := 10; S.node_form := S.SourceConstructor 4 [0; 5] |};
    {| S.node_sort := 42; S.node_form := S.SourceAbstraction 2 6 |};
    {| S.node_sort := 10; S.node_form := S.SourceConstructor 2 [7] |}];
  S.premises := []; S.premise_roots := [] |}.
Definition FreshnessContextAt := @P10.ProgramContextAt unit nat F.Binding declarations
  (fun name => name) declaration_identity declaration_sort declaration_role declaration_variable_role
  lexical_declarations object_binding declaration_frames.

Example the_shared_freshness_context_retains_the_actual_function_sort :
  FreshnessContextAt tt freshness_arena context_rows.
Proof.
  split; [reflexivity|]. intros [|[|position]] declaration Hsource; cbn in Hsource; try discriminate.
  - injection Hsource as <-. exists (context_row 0). split; [reflexivity|]. constructor; reflexivity.
  - injection Hsource as <-. exists (context_row 1). split; [reflexivity|]. constructor; reflexivity.
  - destruct position; discriminate.
Qed.

Example the_same_context_retains_captured_ambient_names_and_refuses_capture :
  T.check_dependency_bound observe_atom (P10.row_context (context_row 0)) ambient_process = true /\
  T.check_dependency_bound observe_atom (P10.row_context (context_row 1)) captured_function = true /\
  T.check_dependency_bound observe_atom (P10.row_context (context_row 0)) (open_process 3) = false.
Proof. repeat split; reflexivity. Qed.

Definition source_node sort form : S.TermNode :=
  {| S.node_sort := sort; S.node_form := form |}.
Definition source_variable sort role : S.Core.VariableDecl :=
  {| S.Core.variable_sort := sort; S.Core.variable_role := role |}.
Definition name_rule : S.SourceRule := {|
  S.rule_arena := {|
    S.variables := [source_variable 11 S.Core.InputVariable];
    S.terms := [source_node 11 (S.SourceVariable 0);
      source_node 10 (S.SourceConstructor 3 [0]);
      source_node 10 (S.SourceConstructor 5 [0])];
    S.premises := []; S.premise_roots := [] |};
  S.rule_left := 1; S.rule_right := 2; S.rule_grade := None |}.
Definition fst_rule : S.SourceRule := {|
  S.rule_arena := {|
    S.variables := [source_variable 10 S.Core.InputVariable;
      source_variable 10 S.Core.DerivedVariable; source_variable 10 S.Core.InputVariable];
    S.terms := [source_node 10 (S.SourceVariable 0); source_node 10 (S.SourceVariable 1);
      source_node 10 (S.SourceVariable 2); source_node 10 (S.SourceConstructor 0 [0; 2]);
      source_node 10 (S.SourceConstructor 0 [1; 2])];
    S.premises := [S.Transition 0 1]; S.premise_roots := [0] |};
  S.rule_left := 3; S.rule_right := 4; S.rule_grade := None |}.
Definition scope_rule : S.SourceRule := {|
  S.rule_arena := {|
    S.variables := [source_variable 10 S.Core.InputVariable;
      source_variable 10 S.Core.DerivedVariable; source_variable 11 S.Core.BoundVariable];
    S.terms := [source_node 10 (S.SourceVariable 0); source_node 10 (S.SourceVariable 1);
      source_node 42 (S.SourceAbstraction 2 0); source_node 42 (S.SourceAbstraction 2 1);
      source_node 10 (S.SourceConstructor 2 [2]); source_node 10 (S.SourceConstructor 2 [3])];
    S.premises := [S.Transition 0 1]; S.premise_roots := [0] |};
  S.rule_left := 4; S.rule_right := 5; S.rule_grade := None |}.
Definition freshness_rule : S.SourceRule := {|
  S.rule_arena := freshness_arena; S.rule_left := 3; S.rule_right := 8;
  S.rule_grade := None |}.
Inductive RuleCase := Existing (tag : P13.ControlRule) | NameStep | FstStep | ScopeStep.
Definition cases := map Existing P13.control_tags ++ [NameStep; FstStep; ScopeStep].
Definition source_cases := [Existing P13.First; Existing P13.Second; NameStep; FstStep; ScopeStep;
  Existing P13.Prefer; Existing P13.Back; Existing P13.Higher].
Definition existing_source_index tag := match tag with
  | P13.First => 0 | P13.Second => 1 | P13.Prefer => 5 | P13.Back => 6 | P13.Higher => 7 end.
Definition rule_index tag := match tag with
  | Existing tag => existing_source_index tag | NameStep => 2 | FstStep => 3 | ScopeStep => 4 end.
Definition evidence_handle tag := match tag with
  | Existing tag => P13.control_index tag | NameStep => 5 | FstStep => 6 | ScopeStep => 7 end.
Definition rule_program tag := match tag with
  | Existing tag => P13.control_rule false tag
  | NameStep => name_rule | FstStep => fst_rule | ScopeStep => scope_rule end.
Definition theory : S.SourceTheory := {|
  S.source_owner := ET.control_owner;
  S.source_equations := [P13.control_program 20 70 71; freshness_rule];
  S.source_rewrites := map rule_program source_cases;
  S.source_judgment_clauses := [] |}.

Definition name_value := S.K.LogicVariable (S.slot 30 2).
Definition named_process constructor := S.K.LogicApplication (constructor + 20) [name_value].
Definition name_environment := [(S.slot 10 0, name_value)].
Definition sibling := P13.control_value 39.
Definition app_value left right := S.K.LogicApplication 20 [left; right].
Definition new_value body := S.K.LogicApplication 22 [S.K.LogicApplication 200 [name_value; body]].
Definition fst_initial := [(S.slot 20 0, P13.control_value 37); (S.slot 20 2, sibling)].
Definition fst_final := S.K.resume_nested_transition (S.return_frame 20 1 fst_initial)
  (P13.control_value 38) [].
Definition scope_initial := [(S.slot 30 0, named_process 3); (S.slot 30 2, name_value)].
Definition scope_final := S.K.resume_nested_transition (S.return_frame 30 1 scope_initial)
  (named_process 5) name_environment.

Definition match_calls : list (S.Arena * S.Activation * nat * S.Value * S.Environment) :=
  map (fun tag => (S.rule_arena (P13.control_rule false tag), 0, 0,
    P13.control_value (P13.control_left false tag), [])) P13.control_tags ++
  [(S.rule_arena name_rule, 10, 1, named_process 3, name_environment);
   (S.rule_arena fst_rule, 20, 3, app_value (P13.control_value 37) sibling, fst_initial);
   (S.rule_arena scope_rule, 30, 4, new_value (named_process 3), scope_initial)].
Definition instantiation_calls : list (S.Arena * S.Activation * nat * S.Value * S.Environment) :=
  map (fun tag => (S.rule_arena (P13.control_rule false tag), 0, 1,
    P13.control_value (P13.control_right false tag), [])) P13.control_tags ++
  [(S.rule_arena name_rule, 10, 2, named_process 5, name_environment);
   (S.rule_arena fst_rule, 20, 4, app_value (P13.control_value 38) sibling, fst_final);
   (S.rule_arena scope_rule, 30, 5, new_value (named_process 5), scope_final)].
Definition meaning : S.PrimitiveMeaning := {|
  S.term_matches := fun selected arena activation root value environment =>
    selected = theory /\ In (arena, activation, root, value, environment) match_calls;
  S.term_instantiates := fun selected arena activation root environment value =>
    selected = theory /\ In (arena, activation, root, value, environment) instantiation_calls;
  S.freshness_true := fun _ _ _ => False;
  S.collection_has_elements := fun _ _ => False;
  S.intrinsic_computes := fun _ _ _ => False;
  S.guard_true := fun _ _ _ _ _ _ => False |}.
Definition observations : S.PrimitiveObservations := {|
  S.match_observed := S.term_matches meaning;
  S.instantiation_observed := S.term_instantiates meaning;
  S.freshness_observed := S.freshness_true meaning;
  S.elements_observed := S.collection_has_elements meaning;
  S.intrinsic_observed := S.intrinsic_computes meaning;
  S.guard_observed := S.guard_true meaning |}.

Lemma the_shared_observations_use_one_primitive_meaning :
  S.LocalRefinement meaning observations.
Proof. constructor; intros; assumption. Qed.

Definition existing_witness tag := E.rule_witness (S.source_owner theory)
  (S.RewriteRef (existing_source_index tag)) 0
  (P13.control_value (P13.control_left false tag)) [] []
  (P13.control_value (P13.control_right false tag)) None (E.ordered_nil []).

Lemma the_existing_base_and_higher_rules_keep_their_source_indices : forall tag,
  S.lookup_rule theory (S.RewriteRef (existing_source_index tag)) = Some (P13.control_rule false tag).
Proof. intros []; reflexivity. Qed.

Lemma the_existing_witnesses_execute_in_the_shared_theory : forall tag,
  E.ValidRule meaning theory (S.RewriteRef (existing_source_index tag)) 0
    (P13.control_value (P13.control_left false tag)) [] []
    (P13.control_value (P13.control_right false tag)) None (existing_witness tag).
Proof.
  intro tag. unfold existing_witness.
  eapply E.valid_rule with (rule := P13.control_rule false tag).
  - apply the_existing_base_and_higher_rules_keep_their_source_indices.
  - split; [reflexivity|]. unfold match_calls. apply in_or_app. left.
    apply in_map_iff. exists tag. split; [reflexivity|]. destruct tag; cbn; tauto.
  - constructor.
  - split; [reflexivity|]. unfold instantiation_calls. apply in_or_app. left.
    apply in_map_iff. exists tag. split; [reflexivity|]. destruct tag; cbn; tauto.
  - constructor.
Qed.

Definition name_witness := E.rule_witness (S.source_owner theory) (S.RewriteRef 2) 10
  (named_process 3) name_environment name_environment (named_process 5) None
  (E.ordered_nil name_environment).
Definition fst_witness := P14.context_witness theory (S.RewriteRef 3) 20 0
  (app_value (P13.control_value 37) sibling) fst_initial fst_final
  (app_value (P13.control_value 38) sibling) None (existing_witness P13.First).
Definition scope_witness := P14.context_witness theory (S.RewriteRef 4) 30 0
  (new_value (named_process 3)) scope_initial scope_final
  (new_value (named_process 5)) None name_witness.

Lemma the_open_name_child_is_an_actual_shared_source_derivation :
  E.ValidRule meaning theory (S.RewriteRef 2) 10 (named_process 3)
    name_environment name_environment (named_process 5) None name_witness.
Proof.
  unfold name_witness. eapply E.valid_rule with (rule := name_rule).
  - reflexivity.
  - split; [reflexivity|]. unfold match_calls. apply in_or_app. right. now left.
  - constructor.
  - split; [reflexivity|]. unfold instantiation_calls. apply in_or_app. right. now left.
  - constructor.
Qed.

Lemma the_fst_child_is_the_same_selected_base_witness :
  E.ValidPremise meaning theory (S.RewriteRef 3) fst_rule 20 0 fst_initial fst_final
    (E.transition_witness (existing_witness P13.First)).
Proof.
  unfold fst_final. eapply E.valid_transition with (source := 0) (target := 1)
    (child_rule := 0) (child_activation := 0) (child_initial := []) (child_grade := None).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact (the_existing_witnesses_execute_in_the_shared_theory P13.First).
Qed.

Lemma the_scope_child_retains_its_name_dependent_transition :
  E.ValidPremise meaning theory (S.RewriteRef 4) scope_rule 30 0 scope_initial scope_final
    (E.transition_witness name_witness).
Proof.
  unfold scope_final. eapply E.valid_transition with (source := 0) (target := 1)
    (child_rule := 2) (child_activation := 10) (child_initial := name_environment)
    (child_grade := None).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact the_open_name_child_is_an_actual_shared_source_derivation.
Qed.

Theorem the_shared_fst_parent_preserves_its_exact_child_and_sibling :
  E.ValidRule meaning theory (S.RewriteRef 3) 20
    (app_value (P13.control_value 37) sibling) fst_initial fst_final
    (app_value (P13.control_value 38) sibling) None fst_witness /\
  P12.SelectedTransitionAt meaning theory fst_witness [8; 3] (S.RewriteRef 3) fst_rule 20 0
    fst_initial fst_final (existing_witness P13.First) /\
  Support.LocatedPath theory (Support.rule_context fst_witness) (E.RuleView fst_witness)
    [8; 3; 0] (Support.rule_context (existing_witness P13.First))
    (E.RuleView (existing_witness P13.First)).
Proof.
  apply P14.the_constructed_parent_validates_its_actual_selected_transition with (rule := fst_rule).
  - reflexivity.
  - reflexivity.
  - split; [reflexivity|]. unfold match_calls. apply in_or_app. right. cbn. tauto.
  - exact the_fst_child_is_the_same_selected_base_witness.
  - split; [reflexivity|]. unfold instantiation_calls. apply in_or_app. right. cbn. tauto.
  - constructor.
Qed.

Theorem the_shared_scope_parent_preserves_its_exact_open_child :
  E.ValidRule meaning theory (S.RewriteRef 4) 30
    (new_value (named_process 3)) scope_initial scope_final
    (new_value (named_process 5)) None scope_witness /\
  P12.SelectedTransitionAt meaning theory scope_witness [8; 3] (S.RewriteRef 4) scope_rule 30 0
    scope_initial scope_final name_witness /\
  Support.LocatedPath theory (Support.rule_context scope_witness) (E.RuleView scope_witness)
    [8; 3; 0] (Support.rule_context name_witness) (E.RuleView name_witness).
Proof.
  apply P14.the_constructed_parent_validates_its_actual_selected_transition with (rule := scope_rule).
  - reflexivity.
  - reflexivity.
  - split; [reflexivity|]. unfold match_calls. apply in_or_app. right. cbn. tauto.
  - exact the_scope_child_retains_its_name_dependent_transition.
  - split; [reflexivity|]. unfold instantiation_calls. apply in_or_app. right. cbn. tauto.
  - constructor.
Qed.

Definition rule_graph tag := match tag with Existing tag => P13.control_graph tag | _ => 20 end.
Definition rule_constructor tag := 70 + evidence_handle tag.
Definition witness tag := match tag with
  | Existing tag => existing_witness tag
  | NameStep => name_witness | FstStep => fst_witness | ScopeStep => scope_witness end.
Definition evidence_value tag := match tag with
  | Existing tag => P13.control_value (P13.control_constructor tag)
  | NameStep => S.K.LogicApplication 95 [name_value]
  | FstStep => S.K.LogicApplication 96 [P13.control_value 70; sibling]
  | ScopeStep => S.K.LogicApplication 97
      [S.K.LogicApplication 202 [name_value; S.K.LogicApplication 95 [name_value]]] end.
Definition registration tag := E.registration (rule_constructor tag) (S.source_owner theory)
  (rule_graph tag) (rule_index tag) (rule_program tag) (S.variables (S.rule_arena (rule_program tag))).
Definition registrations := map registration source_cases.
Definition headers := E.header_assignments (S.source_owner theory)
  (map (fun tag => (rule_index tag, rule_graph tag)) source_cases).
Definition ordinary_constructors := [0; 1; 2; 3; 4; 5; 37; 38; 39; 99].

Lemma all_shared_rule_cases_have_their_exact_source_program : forall tag,
  S.lookup_rule theory (S.RewriteRef (rule_index tag)) = Some (rule_program tag).
Proof. intros [[]| | |]; reflexivity. Qed.

Lemma the_common_registration_table_matches_all_source_programs :
  E.RegistrationTableMatchesSource theory headers ordinary graphs ordinary_constructors registrations.
Proof.
  split.
  - split; [reflexivity|]. split.
    + repeat constructor; cbn; intuition discriminate.
    + repeat constructor; do 4 eexists; repeat split; reflexivity.
  - split; [exists (Some 10); reflexivity|]. split.
    + repeat constructor; cbn; intuition discriminate.
    + apply Forall_forall. intros row Hin. apply in_map_iff in Hin.
      destruct Hin as [tag [<- Hin]]. split.
      * unfold E.RegistrationMatchesSource. split; [reflexivity|]. split.
        -- destruct tag as [[]| | |]; cbn; intuition discriminate.
        -- split; [destruct tag as [[]| | |]; reflexivity|]. split; [reflexivity|].
           destruct tag as [[]| | |]; do 3 eexists; repeat split; reflexivity.
      * destruct tag as [[]| | |]; cbn; tauto.
Qed.

Lemma the_shared_witnesses_have_valid_located_evidence : forall tag,
  Support.ValidLocated meaning theory (Support.rule_context (witness tag)) (E.RuleView (witness tag)).
Proof.
  intros [tag| | |]; eapply Support.valid_rule_exposes_its_existing_context.
  - exact (the_existing_witnesses_execute_in_the_shared_theory tag).
  - exact the_open_name_child_is_an_actual_shared_source_derivation.
  - exact (proj1 the_shared_fst_parent_preserves_its_exact_child_and_sibling).
  - exact (proj1 the_shared_scope_parent_preserves_its_exact_open_child).
Qed.

Lemma every_shared_witness_has_its_exact_registration : forall tag,
  E.RegisteredEvidence meaning theory headers ordinary graphs ordinary_constructors registrations
    (rule_graph tag) (rule_constructor tag) (witness tag).
Proof.
  intro tag.
  change (E.RegisteredEvidence meaning theory headers ordinary graphs ordinary_constructors registrations
    (E.registration_graph (registration tag)) (E.registration_constructor (registration tag)) (witness tag)).
  pose proof (the_shared_witnesses_have_valid_located_evidence tag) as Hvalid.
  assert (Hreference : E.witness_reference (witness tag) = S.RewriteRef (rule_index tag)).
  { destruct tag; reflexivity. }
  destruct (witness tag). cbn [Support.ValidLocated Support.rule_context] in Hvalid.
  cbn [E.witness_reference] in Hreference. subst reference.
  eapply E.registered_evidence.
  - exact the_common_registration_table_matches_all_source_programs.
  - apply in_map. destruct tag as [[]| | |]; cbn; tauto.
  - exact Hvalid.
Qed.

Definition shapes operator := match operator with
  | 20 | 24 => Some (Shape.FixedShape 10 [10; 10])
  | 21 => Some (Shape.FixedShape 10 [43])
  | 22 => Some (Shape.FixedShape 10 [42])
  | 23 | 25 => Some (Shape.FixedShape 10 [11])
  | 95 => Some (Shape.FixedShape 20 [11])
  | 96 => Some (Shape.FixedShape 20 [20; 10])
  | 97 => Some (Shape.FixedShape 20 [41])
  | 119 => Some (Shape.FixedShape 30 [40])
  | 200 => Some (Shape.FixedShape 42 [11; 10])
  | 201 => Some (Shape.FixedShape 40 [20; 20])
  | 202 => Some (Shape.FixedShape 41 [11; 20])
  | _ => P13.control_shapes operator end.
Definition variable_sorts (_ : S.K.ScopedVariable) := 11.

Lemma the_symbolic_name_is_typed_in_the_same_signature :
  Shape.ShapeTyped shapes variable_sorts (Shape.ValueType 11) name_value.
Proof. exact (Shape.typed_variable shapes variable_sorts (S.slot 30 2)). Qed.

Lemma the_name_dependent_endpoints_have_the_same_process_sort : forall label,
  label = 3 \/ label = 5 ->
  Shape.ShapeTyped shapes variable_sorts (Shape.ValueType 10) (named_process label).
Proof.
  intros label [Hlabel|Hlabel]; subst label.
  all: eapply Shape.typed_application with (sorts := [Shape.ValueType 11]);
    [apply Shape.signature_fixed with (arguments := [11]); reflexivity|].
  all: constructor; [exact the_symbolic_name_is_typed_in_the_same_signature|constructor].
Qed.

Lemma the_new_source_value_retains_the_binder_before_its_body : forall body,
  Shape.ShapeTyped shapes variable_sorts (Shape.ValueType 10) body ->
  Shape.ShapeTyped shapes variable_sorts (Shape.ValueType 10) (new_value body).
Proof.
  intros body Hbody. eapply Shape.typed_application with (sorts := [Shape.ValueType 42]).
  - apply Shape.signature_fixed with (arguments := [42]). reflexivity.
  - constructor; [|constructor].
    eapply Shape.typed_application with (sorts := [Shape.ValueType 11; Shape.ValueType 10]).
    + apply Shape.signature_fixed with (arguments := [11; 10]). reflexivity.
    + constructor; [exact the_symbolic_name_is_typed_in_the_same_signature|].
      constructor; [exact Hbody|constructor].
Qed.

Lemma the_existing_process_constants_retain_their_source_sort : forall label,
  In label [37; 38; 39] ->
  Shape.ShapeTyped shapes variable_sorts (Shape.ValueType 10) (P13.control_value label).
Proof.
  intros label [<-|[<-|[<-|[]]]].
  all: eapply Shape.typed_application with (sorts := []);
    [apply Shape.signature_fixed with (arguments := []); reflexivity|constructor].
Qed.

Lemma the_app_source_value_retains_both_process_arguments : forall left right,
  Shape.ShapeTyped shapes variable_sorts (Shape.ValueType 10) left ->
  Shape.ShapeTyped shapes variable_sorts (Shape.ValueType 10) right ->
  Shape.ShapeTyped shapes variable_sorts (Shape.ValueType 10) (app_value left right).
Proof.
  intros left right Hleft Hright.
  eapply Shape.typed_application with (sorts := [Shape.ValueType 10; Shape.ValueType 10]).
  - apply Shape.signature_fixed with (arguments := [10; 10]). reflexivity.
  - constructor; [exact Hleft|]. constructor; [exact Hright|constructor].
Qed.

Lemma the_existing_endpoints_keep_their_sorts_in_the_shared_signature : forall tag,
  ET.EndpointTypingAt shapes variable_sorts theory (existing_witness tag).
Proof.
  intro tag. exists (P13.control_rule false tag),
    (P13.control_node (P13.control_sort tag) (P13.control_left false tag)),
    (P13.control_node (P13.control_sort tag) (P13.control_right false tag)).
  split; [apply the_existing_base_and_higher_rules_keep_their_source_indices|].
  split; [reflexivity|]. split; [reflexivity|]. destruct tag; split.
  all: econstructor; [apply Shape.signature_fixed; reflexivity|constructor].
Qed.

Lemma every_shared_rule_retains_its_typed_source_endpoints : forall tag,
  ET.EndpointTypingAt shapes variable_sorts theory (witness tag).
Proof.
  intros [tag| | |].
  - exact (the_existing_endpoints_keep_their_sorts_in_the_shared_signature tag).
  - exists name_rule, (source_node 10 (S.SourceConstructor 3 [0])),
      (source_node 10 (S.SourceConstructor 5 [0])).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; apply the_name_dependent_endpoints_have_the_same_process_sort; tauto.
  - exists fst_rule, (source_node 10 (S.SourceConstructor 0 [0; 2])),
      (source_node 10 (S.SourceConstructor 0 [1; 2])).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; apply the_app_source_value_retains_both_process_arguments;
      apply the_existing_process_constants_retain_their_source_sort; cbn; tauto.
  - exists scope_rule, (source_node 10 (S.SourceConstructor 2 [2])),
      (source_node 10 (S.SourceConstructor 2 [3])).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; apply the_new_source_value_retains_the_binder_before_its_body;
      apply the_name_dependent_endpoints_have_the_same_process_sort; tauto.
Qed.

Definition EncodedAt tag (encoded : Canon.CoreArena * nat) := exists items,
  Codec.materialize_adapter_items ET.control_codecs items = Some (fst encoded) /\
  Canon.well_formed_arena (fst encoded) /\
  Rep.RuleAt ET.control_codecs ET.control_layouts (fst encoded) (snd encoded) (witness tag).

Lemma all_shared_witnesses_use_the_existing_complete_codec : forall tag,
  exists encoded, EncodedAt tag encoded.
Proof.
  intro tag.
  assert (Hadmitted : Forall (Rep.NaturalAdmitted ET.control_codecs ET.control_layouts)
    (Rep.rule_metadata_naturals (witness tag))).
  { apply Forall_forall. intros value _. exists (Some (Canon.scalar 19 [value])). reflexivity. }
  assert (Hempty : Canon.well_formed_arena ([] : Canon.CoreArena)).
  { intros [|index] fields Hnth; discriminate. }
  destruct (Rep.complete_rule_witness_round_trip_uses_the_existing_adapter
    ET.control_codecs ET.control_layouts [50] (witness tag) []
    ET.control_layouts_are_checked Hempty Hadmitted)
    as [items [arena [root [_ [Hmaterialize [_ [Hshape [_ [_ [Hread _]]]]]]]]]].
  exists (arena, root), items. auto.
Qed.

Lemma the_common_witness_roster_has_one_encoded_assignment :
  exists encoded, forall tag, EncodedAt tag (encoded tag).
Proof.
  destruct (all_shared_witnesses_use_the_existing_complete_codec (Existing P13.First)) as [first Hfirst].
  destruct (all_shared_witnesses_use_the_existing_complete_codec (Existing P13.Second)) as [second Hsecond].
  destruct (all_shared_witnesses_use_the_existing_complete_codec (Existing P13.Prefer)) as [prefer Hprefer].
  destruct (all_shared_witnesses_use_the_existing_complete_codec (Existing P13.Back)) as [back Hback].
  destruct (all_shared_witnesses_use_the_existing_complete_codec (Existing P13.Higher)) as [higher Hhigher].
  destruct (all_shared_witnesses_use_the_existing_complete_codec NameStep) as [name Hname].
  destruct (all_shared_witnesses_use_the_existing_complete_codec FstStep) as [fst Hfst].
  destruct (all_shared_witnesses_use_the_existing_complete_codec ScopeStep) as [scope Hscope].
  exists (fun tag => match tag with
    | Existing P13.First => first | Existing P13.Second => second | Existing P13.Prefer => prefer
    | Existing P13.Back => back | Existing P13.Higher => higher
    | NameStep => name | FstStep => fst | ScopeStep => scope end).
  intros [[]| | |]; assumption.
Qed.

Lemma the_evidence_values_keep_their_actual_parameter_types : forall tag,
  Shape.ShapeTyped shapes variable_sorts (Shape.ValueType (rule_graph tag)) (evidence_value tag).
Proof.
  intros [tag| | |].
  - destruct tag.
    all: eapply Shape.typed_application with (sorts := []);
      [apply Shape.signature_fixed with (arguments := []); reflexivity|constructor].
  - eapply Shape.typed_application with (sorts := [Shape.ValueType 11]).
    + apply Shape.signature_fixed with (arguments := [11]). reflexivity.
    + constructor; [exact the_symbolic_name_is_typed_in_the_same_signature|constructor].
  - eapply Shape.typed_application with (sorts := [Shape.ValueType 20; Shape.ValueType 10]).
    + apply Shape.signature_fixed with (arguments := [20; 10]). reflexivity.
    + constructor.
      * eapply Shape.typed_application with (sorts := []);
          [apply Shape.signature_fixed with (arguments := []); reflexivity|constructor].
      * constructor; [|constructor].
        apply the_existing_process_constants_retain_their_source_sort. cbn. tauto.
  - eapply Shape.typed_application with (sorts := [Shape.ValueType 41]).
    + apply Shape.signature_fixed with (arguments := [41]). reflexivity.
    + constructor; [|constructor].
      eapply Shape.typed_application with (sorts := [Shape.ValueType 11; Shape.ValueType 20]).
      * apply Shape.signature_fixed with (arguments := [11; 20]). reflexivity.
      * constructor; [exact the_symbolic_name_is_typed_in_the_same_signature|].
        constructor; [|constructor].
        eapply Shape.typed_application with (sorts := [Shape.ValueType 11]).
        -- apply Shape.signature_fixed with (arguments := [11]). reflexivity.
        -- constructor; [exact the_symbolic_name_is_typed_in_the_same_signature|constructor].
Qed.

Definition identity_variable := S.K.LogicVariable (S.slot 0 50).
Definition identity_symbolic := S.K.LogicApplication 201 [identity_variable; identity_variable].
Definition ambient_symbolic := S.K.LogicVariable (S.slot 0 30).
Definition local_symbolic := S.K.LogicVariable (S.slot 0 40).
Definition captured_symbolic_body := S.K.LogicApplication 24
  [S.K.LogicApplication 23 [ambient_symbolic]; S.K.LogicApplication 23 [local_symbolic]].
Definition shared_symbolic_values := map evidence_value cases ++
  [P13.control_value 37; P13.control_value 38; sibling; name_value;
   named_process 3; named_process 5;
   S.K.LogicApplication 202 [name_value; S.K.LogicApplication 95 [name_value]];
   new_value (named_process 3); new_value (named_process 5);
   app_value (P13.control_value 37) sibling; app_value (P13.control_value 38) sibling;
   identity_variable; identity_symbolic; S.K.LogicApplication 119 [identity_symbolic];
   ambient_symbolic; S.K.LogicApplication 23 [ambient_symbolic]; captured_symbolic_body;
   S.K.LogicApplication 200 [local_symbolic; captured_symbolic_body]].

Section EncodedCommonInstance.
Variable encoded : RuleCase -> Canon.CoreArena * nat.
Hypothesis encoded_exact : forall tag, EncodedAt tag (encoded tag).
Definition operand tag := Q.operand (evidence_handle tag) (evidence_value tag)
  (fst (encoded tag)) (snd (encoded tag)) (rule_graph tag) (rule_constructor tag) (witness tag).
Definition symbolic handle := nth_error shared_symbolic_values handle.
Definition evidence handle := option_map (fun tag =>
  (fst (encoded tag), snd (encoded tag), rule_graph tag, rule_constructor tag, witness tag))
  (nth_error cases handle).
Definition endpoint_handles handle := match handle with
  | 2 => Some (0, 1)
  | 3 => Some (1, 0)
  | 4 => Some (2, 3)
  | _ => None end.
Definition OperandAt := Q.OperandAt meaning theory headers ordinary graphs ordinary_constructors registrations
  ET.control_codecs ET.control_layouts [50] shapes variable_sorts value_context symbolic evidence.
Definition LevelEvidenceAt := P13.LevelEvidenceAt meaning theory headers ordinary graphs ordinary_constructors registrations
  ET.control_codecs ET.control_layouts [50] shapes variable_sorts value_context symbolic evidence endpoint_handles.

Lemma every_shared_operand_has_complete_endpoint_admission : forall tag,
  OperandAt (operand tag).
Proof.
  intro tag. destruct (encoded_exact tag) as [items [_ [Hshape Hread]]].
  split; [destruct tag as [[]| | |]; reflexivity|].
  split; [destruct tag as [[]| | |]; reflexivity|]. split.
  - split; [apply every_shared_witness_has_its_exact_registration|].
    split; [exact Hread|]. split; [apply every_shared_rule_retains_its_typed_source_endpoints|].
    split; [exact ET.control_layouts_are_checked|exact Hshape].
  - split.
    + apply the_evidence_values_keep_their_actual_parameter_types.
    + split; [reflexivity|]. destruct tag as [[]| | |]; do 2 eexists; split; reflexivity.
Qed.

Lemma the_same_base_handles_are_admitted_at_level_one :
  LevelEvidenceAt 1 (operand (Existing P13.First)) /\
  LevelEvidenceAt 1 (operand (Existing P13.Second)).
Proof.
  split.
  all: eapply P13.level_base with (declaration := G.declaration 20 10);
    [apply every_shared_operand_has_complete_endpoint_admission|reflexivity|now left].
Qed.

Theorem the_higher_graph_uses_the_same_admitted_base_handles :
  LevelEvidenceAt 2 (operand (Existing P13.Prefer)) /\
  P13.EndpointOperandsAt endpoint_handles (operand (Existing P13.Prefer))
    (operand (Existing P13.First)) (operand (Existing P13.Second)).
Proof.
  destruct the_same_base_handles_are_admitted_at_level_one as [Hfirst Hsecond].
  split; [|repeat split].
  eapply P13.level_higher with (declaration := G.declaration 21 20)
    (left := operand (Existing P13.First)) (right := operand (Existing P13.Second)).
  - apply every_shared_operand_has_complete_endpoint_admission.
  - reflexivity.
  - repeat split.
  - reflexivity.
  - reflexivity.
  - exact Hfirst.
  - exact Hsecond.
Qed.

End EncodedCommonInstance.

Theorem the_shared_source_and_graph_controls_are_inhabited :
  exists encoded,
    (forall tag, EncodedAt tag (encoded tag)) /\
    (forall tag, OperandAt encoded (operand encoded tag)) /\
    LevelEvidenceAt encoded 2 (operand encoded (Existing P13.Prefer)).
Proof.
  destruct the_common_witness_roster_has_one_encoded_assignment as [encoded Hencoded].
  exists encoded. split; [exact Hencoded|]. split.
  - exact (every_shared_operand_has_complete_endpoint_admission encoded Hencoded).
  - exact (proj1 (the_higher_graph_uses_the_same_admitted_base_handles encoded Hencoded)).
Qed.

Definition category_sorts physical := nth_error [10; 11; 20; 21; 22; 30] physical.

Definition grammar_constructor row := nth row [0; 1; 2; 3; 4; 5; 6; 7; 17; 18; 19; 20; 21; 8; 9; 10; 11; 12; 22; 23; 24; 25; 26; 27; 28; 29; 30; 13; 14; 15; 16] 0.

Definition source_object row category fields : Projection.SourceNode :=
  (row, Object.node (Object.core_op category (grammar_constructor row) row None) fields).
Definition objects : list Projection.SourceNode :=
  [source_object 0 0 []; source_object 1 0 []; source_object 2 0 [];
   source_object 13 2 []; source_object 14 2 []; source_object 27 3 [];
   source_object 28 3 []; source_object 29 4 [];
   source_object 12 1 [Object.VariableField (Object.BoundVariable 0 0)];
   source_object 3 0 [Object.ChildRef 8];
   source_object 4 0 [Object.ChildRef 8];
   source_object 15 2 [Object.ChildRef 8];
   source_object 19 2 [Object.ScopeRef 1 1 11];
   source_object 5 0 [Object.ScopeRef 1 1 9];
   source_object 5 0 [Object.ScopeRef 1 1 10];
   source_object 6 0 [Object.ChildRef 0; Object.ChildRef 2];
   source_object 6 0 [Object.ChildRef 1; Object.ChildRef 2];
   source_object 16 2 [Object.ChildRef 3; Object.ChildRef 2];
   source_object 17 2 [Object.ChildRef 12];
   source_object 18 2 [Object.VariableField (Object.BoundVariable 0 0)];
   source_object 23 2 [Object.ScopeRef 2 1 19];
   source_object 30 5 [Object.ChildRef 20];
   source_object 12 1 [Object.VariableField (Object.FreeVariable [30])];
   source_object 3 0 [Object.ChildRef 22];
   source_object 7 0 [Object.ChildRef 23; Object.ChildRef 9];
   source_object 8 0 [Object.ScopeRef 1 1 24]].

Lemma the_common_object_roster_has_only_backward_references :
  Object.well_formed_arena (map snd objects).
Proof.
  intros index fields Hfields.
  do 26 (destruct index as [|index];
    [cbn in Hfields; injection Hfields as <-; repeat constructor; lia|]).
  destruct index; discriminate.
Qed.

Example the_source_scopes_keep_physical_body_categories_separate_from_functions :
  nth_error objects 12 = Some (source_object 19 2 [Object.ScopeRef 1 1 11]) /\
  nth_error objects 13 = Some (source_object 5 0 [Object.ScopeRef 1 1 9]) /\
  nth_error objects 20 = Some (source_object 23 2 [Object.ScopeRef 2 1 19]) /\
  category_sorts 0 = Some 10 /\ category_sorts 1 = Some 11 /\ category_sorts 2 = Some 20 /\
  D.unary_view sorts 40 1 = Some (20, 20) /\
  D.unary_view sorts 41 1 = Some (11, 20) /\
  D.unary_view sorts 42 1 = Some (11, 10).
Proof. repeat split; reflexivity. Qed.

Module PhysicalSource.
Module B := RewriteProducerBinding.RewriteProducerBinding.
Module Q := Projection.
Module A := RewriteProjectionRows.A.
Module R := RewriteProducerBinding.R.
Module P := RewriteSourceBoundTyping.P.
Module Bytes := RewriteProjectionRows.B.
Module Scope := RewriteProjectionRows.O.
Module Admission := RewriteProjectionAdmission.RewriteProjectionAdmission.
Module Payload := RewriteProjectionAdmission.E.
Module Arena := RewriteProjectionAdmission.A.
Module U := RewriteSourceBoundTyping.RewriteSourceBoundTyping.
Module Visitor := RewriteProducerBinding.V.

Definition category_name category :=
  nth category ["Proc"%string; "Name"%string; "R"%string;
    "R2"%string; "R3"%string; "Wrapper"%string] ""%string.
Definition category row := nth row
  [0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 1;
   2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 3; 3; 4; 5] 0.
Definition ordinal row := nth row
  [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 0;
   0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 0; 1; 0; 0] 0.
Definition roster (_ : unit) cat :=
  nth cat [seq 0 12; [12]; seq 13 14; [27; 28]; [29]; [30]] [].
Definition authored (_ : unit) cat :=
  nth cat [seq 0 8; []; seq 13 5; [27; 28]; [29]; [30]] [].
Definition hol cat := nth cat [seq 8 4; []; seq 19 8; []; []; []] [].
Definition prefix cat := nth cat [seq 0 8; [12]; seq 13 6; [27; 28]; [29]; [30]] [].
Definition label row := nth row
  ["P37"%string; "P38"%string; "P39"%string; "UseName"%string;
   "OtherName"%string; "New"%string; "App"%string; "Par"%string;
   "LamNameProc"%string; "MLamNameProc"%string; "ApplyNameProc"%string; "MApplyNameProc"%string;
   "VarName"%string; "First"%string; "Second"%string; "NameStep"%string;
   "Fst"%string; "Scope"%string; "VarR"%string;
   "LamNameR"%string; "MLamNameR"%string; "ApplyNameR"%string; "MApplyNameR"%string;
   "LamRR"%string; "MLamRR"%string; "ApplyRR"%string; "MApplyRR"%string;
   "Prefer"%string; "Back"%string; "Higher"%string; "MakeXForm"%string] ""%string.
Definition kind row :=
  match row with
  | 0 | 1 | 2 | 13 | 14 | 27 | 28 | 29 => B.Nullary
  | 5 | 8 | 19 | 23 => B.Binder
  | 9 | 20 | 24 => B.MultiBinder
  | 12 | 18 => B.Var
  | _ => B.Regular
  end.
Definition ordinary_rows := [0; 1; 2; 3; 4; 5; 6; 7; 13; 14; 15; 16; 17; 27; 28; 29; 30].
Definition grammar_category (_ : unit) name :=
  find (fun cat => String.eqb (category_name cat) name) (seq 0 6).
Definition production_lookup (_ : unit) name constructor :=
  match find (fun row => String.eqb (category_name (category row)) name &&
    String.eqb (label row) constructor) ordinary_rows with
  | Some row => Some (grammar_constructor row, grammar_constructor row)
  | None => None
  end.
Definition generated_constructor (_ : unit) (_ row : nat) := Some (grammar_constructor row).
Definition qualified (_ : unit) cat row := list_ascii_of_string
  (String.append "Integrated::"%string (String.append (category_name cat)
    (String.append "::"%string (label row)))).
Definition unary domain body := Q.SchemaScope (Scope.scope_schema domain body 1 (Some 1)).
Definition multiple domain body := Q.SchemaScope (Scope.scope_schema domain body 0 None).
Definition fields row :=
  match row with
  | 3 | 4 | 15 => [Q.SchemaChild 1]
  | 5 | 8 => [unary 1 0]
  | 6 | 7 => [Q.SchemaChild 0; Q.SchemaChild 0]
  | 9 => [multiple 1 0]
  | 10 => [Q.SchemaChild 0; Q.SchemaChild 1]
  | 11 => [Q.SchemaChild 0; Q.SchemaSequence 1]
  | 12 => [Q.SchemaVariable 1]
  | 16 => [Q.SchemaChild 2; Q.SchemaChild 0]
  | 17 | 30 => [Q.SchemaChild 2]
  | 18 => [Q.SchemaVariable 2]
  | 19 => [unary 1 2]
  | 20 => [multiple 1 2]
  | 21 => [Q.SchemaChild 2; Q.SchemaChild 1]
  | 22 => [Q.SchemaChild 2; Q.SchemaSequence 1]
  | 23 => [unary 2 2]
  | 24 => [multiple 2 2]
  | 25 => [Q.SchemaChild 2; Q.SchemaChild 2]
  | 26 => [Q.SchemaChild 2; Q.SchemaSequence 2]
  | _ => []
  end.
Definition declaration row := Q.signature_row row
  (A.operator_layout (category row) (grammar_constructor row) row None)
  (qualified tt (category row) row)
  (if existsb (Nat.eqb row) ordinary_rows then inl (grammar_constructor row)
   else inr (list_ascii_of_string (B.family_name (kind row)), ordinal row)) None (fields row).
Definition child := Q.field_observation P.ProjectChild [] false.
Definition scope domain := Q.field_observation
  (P.ProjectScope domain (Q.abstract_template Q.example_scope_template)) [Q.example_scope_template] false.
Definition sequence := Q.field_observation
  (P.ProjectSequence (Q.abstract_template U.fixture_sequence_template)) [U.fixture_sequence_template] false.
Definition variable := Q.field_observation
  (P.ProjectVariable (Q.abstract_template Q.example_variable_template)) [Q.example_variable_template] false.
Definition projections row :=
  match row with
  | 3 | 4 | 15 | 17 | 30 => [child]
  | 5 | 8 | 9 | 19 | 20 => [scope 1]
  | 23 | 24 => [scope 2]
  | 6 | 7 | 10 | 16 | 21 | 25 => [child; child]
  | 11 | 22 | 26 => [child; sequence]
  | 12 | 18 => [variable]
  | _ => []
  end.
Definition projection row := Q.machine_row row (N.of_nat row, [])
  (qualified tt (category row) row) (projections row).
Definition signature := map declaration (seq 0 31).
Definition context : Q.ProjectionContext unit unit :=
  Q.projection_context unit unit tt tt signature (map projection (seq 0 31)).
Definition plan row :=
  match row with
  | 0 | 1 | 2 | 13 | 14 | 27 | 28 | 29 => R.NullaryPlan
  | 12 | 18 => R.DirectLeafPlan
  | 5 | 8 => R.BinderPlan [] 0 R.SingleBinder
  | 9 => R.BinderPlan [] 0 (R.MultiBinder 0)
  | 19 | 23 => R.BinderPlan [] 2 R.SingleBinder
  | 20 | 24 => R.BinderPlan [] 2 (R.MultiBinder 0)
  | 3 | 4 | 15 => R.FixedPlan [R.CategoryField 1 R.Required]
  | 17 | 30 => R.FixedPlan [R.CategoryField 2 R.Required]
  | 6 | 7 => R.FixedPlan [R.CategoryField 0 R.Required; R.CategoryField 0 R.Required]
  | 10 => R.FixedPlan [R.CategoryField 0 R.Required; R.CategoryField 1 R.Required]
  | 11 => R.FixedPlan [R.CategoryField 0 R.Required; R.ProjectedField (R.SequenceProjection 1) R.Required]
  | 16 => R.FixedPlan [R.CategoryField 2 R.Required; R.CategoryField 0 R.Required]
  | 21 => R.FixedPlan [R.CategoryField 2 R.Required; R.CategoryField 1 R.Required]
  | 22 => R.FixedPlan [R.CategoryField 2 R.Required; R.ProjectedField (R.SequenceProjection 1) R.Required]
  | 25 => R.FixedPlan [R.CategoryField 2 R.Required; R.CategoryField 2 R.Required]
  | 26 => R.FixedPlan [R.CategoryField 2 R.Required; R.ProjectedField (R.SequenceProjection 2) R.Required]
  | _ => R.RejectPlan
  end.
Definition descriptor row := R.descriptor (category row) (ordinal row) row (plan row).
Definition descriptors := map (fun row => R.ConstructorSlot (descriptor row)) (seq 0 31).

Definition Bound := @B.BoundRow unit nat nat nat
  (fun _ => seq 0 6) category_name (fun cat => cat) roster roster kind label
  (fun row => row) ordinal (fun row => Some row) grammar_category production_lookup
  generated_constructor qualified (fun _ _ row => Some (fields row)) (fun _ _ _ => Some None)
  (fun _ => signature).
Definition DescriptorBound := @B.BoundDescriptor unit nat nat nat
  (fun _ => seq 0 6) category_name (fun cat => cat) roster roster kind label
  (fun row => row) ordinal (fun row => Some row) grammar_category production_lookup
  generated_constructor qualified (fun _ _ row => Some (fields row)) (fun _ _ _ => Some None)
  (fun _ _ row => Some (plan row)) (fun _ => signature) (fun _ => descriptors).

Lemma every_physical_row_has_its_original_producer_binding : forall row,
  row < 31 -> Bound tt (category row) (ordinal row) row (category row) row row (declaration row).
Proof.
  intros row Hrow.
  do 31 (destruct row as [|row];
    [solve [constructor; cbn; try reflexivity; try discriminate; split; reflexivity]|]).
  lia.
Qed.

Lemma every_physical_descriptor_retains_its_exact_source_row : forall row,
  row < 31 -> DescriptorBound tt (category row) (ordinal row) row
    (category row) row row (declaration row) (descriptor row).
Proof.
  intros row Hrow. constructor; [now apply every_physical_row_has_its_original_producer_binding|..].
  all: do 31 (destruct row as [|row]; [reflexivity|]); lia.
Qed.

Lemma all_physical_projection_rows_are_checked : Q.RowsChecked context.
Proof. repeat constructor; vm_compute; reflexivity. Qed.

Lemma physical_operator_pairs_are_unique : Q.UniqueOperatorPairs signature.
Proof. unfold Q.UniqueOperatorPairs. cbn. repeat constructor; cbn; intuition discriminate. Qed.

Definition raw_pair row :=
  match row with
  | 5 | 8 | 9 => Some (1, 0)
  | 19 | 20 => Some (1, 2)
  | 23 | 24 => Some (2, 2)
  | _ => None
  end.
Definition plain (cat : nat) := (cat, false).
Definition repeated (cat : nat) := (cat, true).
Definition raw_fields row :=
  match row with
  | 3 | 4 | 15 => [plain 1]
  | 6 | 7 => [plain 0; plain 0]
  | 10 => [plain 0; plain 1]
  | 11 => [plain 0; repeated 1]
  | 16 => [plain 2; plain 0]
  | 17 | 30 => [plain 2]
  | 21 => [plain 2; plain 1]
  | 22 => [plain 2; repeated 1]
  | 25 => [plain 2; plain 2]
  | 26 => [plain 2; repeated 2]
  | _ => []
  end.
Definition implicit_callback (_ : unit) cat (state : nat) :=
  (Nat.eqb cat 1 || Nat.eqb cat 2, S state).
Definition variable_callback (_ : unit) cat (state : nat) :=
  (if Nat.eqb cat 1 then 12 else 18, S state).
Definition native_callback (_ : unit) (_ : nat) (_ : list nat) (state : nat) :=
  (@None nat, S state).
Definition hol_callback (_ : unit) cat (state : nat) := (hol cat, S state).
Definition final_state cat := if Nat.eqb cat 1 || Nat.eqb cat 2 then 4 else 3.
Definition admitted_domain (_ : unit) cat domain :=
  match cat with 0 => Nat.eqb domain 1 | 2 => Nat.eqb domain 1 || Nat.eqb domain 2 | _ => false end.

Lemma the_complete_physical_roster_uses_the_existing_callbacks : forall cat,
  cat < 6 ->
  Visitor.original_roster (B.source_is_var kind) (implicit_callback tt cat)
    (variable_callback tt cat) (native_callback tt cat) (hol_callback tt cat)
    (authored tt cat) 0 = (roster tt cat, final_state cat).
Proof.
  intros cat Hcat. do 6 (destruct cat as [|cat]; [reflexivity|]). lia.
Qed.

Lemma the_complete_physical_roster_retains_its_callback_trace : forall cat,
  cat < 6 -> B.RosterTrace kind (implicit_callback tt cat) (variable_callback tt cat)
    (native_callback tt cat) (hol_callback tt cat) (authored tt cat) 0
    (prefix cat) (hol cat) (final_state cat).
Proof.
  intros cat Hcat.
  destruct (B.the_existing_roster_has_its_exact_callback_trace _ _ _ _ _ _ _ _ _
    (the_complete_physical_roster_uses_the_existing_callbacks cat Hcat))
    as [actual_prefix [actual_hol [Hroster Htrace]]].
  destruct Htrace as [after_var [var_state [native [hol_state [Hvar [Hnative [Hprefix Hhol]]]]]]].
  unfold hol_callback in Hhol. injection Hhol as <- Hfinal.
  assert (Hprefix_exact : actual_prefix = prefix cat).
  { assert (Hprefix_roster : roster tt cat = prefix cat ++ hol cat).
    { do 6 (destruct cat as [|cat]; [reflexivity|]). lia. }
    rewrite Hprefix_roster in Hroster. apply app_inv_tail in Hroster.
    symmetry. exact Hroster. }
  rewrite Hprefix_exact in Hprefix. exists after_var, var_state, native, hol_state.
  split; [exact Hvar|]. split; [exact Hnative|]. split; [exact Hprefix|].
  unfold hol_callback. now rewrite Hfinal.
Qed.

Lemma all_declared_function_pairs_retain_complete_hol_blocks : forall cat,
  cat < 6 -> B.HolBlocks kind raw_fields raw_pair plain repeated cat
    (filter (admitted_domain tt cat) [1; 2]) (hol cat).
Proof.
  intros cat Hcat. do 6 (destruct cat as [|cat];
    [solve [repeat constructor; reflexivity]|]). lia.
Qed.

Definition HolBound := @B.BoundHolUnary unit nat nat nat
  (fun _ => seq 0 6) category_name (fun cat => cat) roster roster kind label
  (fun row => row) ordinal (fun row => Some row) grammar_category production_lookup
  generated_constructor qualified (fun _ _ row => Some (fields row)) (fun _ _ _ => Some None)
  (fun _ => signature) nat (nat * bool)%type authored (fun _ _ => 0)
  implicit_callback variable_callback native_callback hol_callback raw_fields raw_pair plain repeated
  (fun _ cat => cat) (fun _ => [1; 2]) admitted_domain.

Lemma each_selected_function_has_its_actual_hol_provenance :
  HolBound tt 0 8 8 0 8 8 (declaration 8) (prefix 0) (hol 0) (final_state 0) 0 1 /\
  HolBound tt 2 6 19 2 19 19 (declaration 19) (prefix 2) (hol 2) (final_state 2) 0 1 /\
  HolBound tt 2 10 23 2 23 23 (declaration 23) (prefix 2) (hol 2) (final_state 2) 1 2.
Proof.
  split; [|split]. all: constructor.
  all: try solve
    [apply every_physical_row_has_its_original_producer_binding; lia
    |apply the_complete_physical_roster_retains_its_callback_trace; lia
    |apply all_declared_function_pairs_retain_complete_hol_blocks; lia
    |reflexivity].
  all: match goal with |- context [declaration ?row] =>
    exact (every_physical_row_has_its_original_producer_binding row ltac:(lia)) end.
Qed.

Ltac physical_reference :=
  split; [lia|]; do 2 eexists; repeat split; reflexivity.
Ltac physical_field :=
  split;
  [split;
    [cbn; repeat split; try reflexivity; try lia;
      first [discriminate | intros maximum Hmaximum; injection Hmaximum as <-; lia]
    |unfold Payload.FieldPayloadFits, Bytes.VariableFits, Bytes.U32Fits, Bytes.WordFits;
      vm_compute; repeat constructor]
  |cbn; repeat (apply Forall2_cons; [physical_reference|]); constructor].

Lemma all_common_source_nodes_have_independent_admission :
  Admission.ArenaAdmission context objects.
Proof.
  intros index source Hsource.
  do 26 (destruct index as [|index];
    [cbn in Hsource; injection Hsource as <-;
     eexists; exists [], [];
     split; [reflexivity|]; split; [reflexivity|];
     split; [repeat split; reflexivity|]; split;
       [cbn; repeat (apply Forall2_cons; [physical_field|]); constructor|constructor]|]).
  destruct index; discriminate.
Qed.

Theorem the_common_source_constructs_the_existing_concrete_arena :
  exists emitted roots chunks concrete,
    Arena.ArenaMaterialization context objects emitted roots chunks concrete.
Proof.
  apply Admission.independent_source_admission_constructs_the_existing_concrete_arena.
  - exact all_physical_projection_rows_are_checked.
  - exact all_common_source_nodes_have_independent_admission.
Qed.

Module H := RewriteProducerBinding.H.
Module Enroll := RewriteProducerBinding.E.
Module Bridge := RewriteBinderFieldBridge.RewriteBinderFieldBridge.
Module Args := RewriteConstructorArguments.RewriteConstructorArguments.
Module Params := RewriteConstructorArguments.Params.
Module Types := RewriteConstructorArguments.Types.

Definition constructor_id row := nth row
  [37; 38; 39; 3; 5; 2; 0; 4; 0; 0; 0; 0; 0;
   70; 71; 75; 76; 77; 0; 0; 0; 0; 0; 0; 0; 0; 0; 72; 73; 74; 99] 0.
Definition domain row :=
  match row with
  | 3 | 4 | 15 => [11]
  | 5 => [42]
  | 6 | 7 => [10; 10]
  | 16 => [20; 10]
  | 17 => [41]
  | 30 => [40]
  | _ => []
  end.
Definition result_sort row := nth (category row) [10; 11; 20; 21; 22; 30] 0.
Definition binding row := H.binding (category row) (grammar_constructor row) (label row)
  (constructor_id row) (result_sort row) (domain row).
Definition bindings := map binding ordinary_rows.
Definition image row := Enroll.signature (constructor_id row) (domain row) (result_sort row)
  (category row) (grammar_constructor row).
Definition installed_signature (_ : unit) constructor :=
  option_map image (find (fun row => Nat.eqb (constructor_id row) constructor) ordinary_rows).
Definition sort_name sort :=
  match sort with
  | 10 => "Proc"%string | 11 => "Name"%string | 20 => "R"%string
  | 21 => "R2"%string | 22 => "R3"%string | 30 => "Wrapper"%string
  | 40 => "[R -> R]"%string | 41 => "[Name -> R]"%string
  | 42 => "[Name -> Proc]"%string | 43 => "[Proc -> Proc]"%string
  | _ => ""%string
  end.
Definition installed_sort (_ : unit) sort :=
  match D.lookup sort sorts with
  | Some D.Syntax => Some (sort_name sort, Enroll.SyntaxShape None)
  | Some _ => Some (sort_name sort, Enroll.NonSyntaxShape)
  | None => None
  end.
Definition recorded_grammar_label (_ : unit) constructor :=
  option_map label (find (fun row => Nat.eqb (grammar_constructor row) constructor) ordinary_rows).
Definition ConstructorBound := @B.BoundConstructor unit nat nat nat
  (fun _ => seq 0 6) category_name (fun cat => cat) roster roster kind label
  (fun row => row) ordinal (fun row => Some row) grammar_category production_lookup
  generated_constructor qualified (fun _ _ row => Some (fields row)) (fun _ _ _ => Some None)
  (fun _ => signature) (fun _ => bindings) (fun _ => constructors)
  installed_signature installed_sort recorded_grammar_label (fun _ => category_sorts).

Lemma every_authored_constructor_has_its_exact_installed_binding : forall row,
  In row ordinary_rows -> ConstructorBound tt (category row) (ordinal row) row
    (category row) row row (declaration row) (binding row).
Proof.
  intros row Hrow. cbn in Hrow.
  repeat (destruct Hrow as [<-|Hrow]); try contradiction.
  all: split; [apply every_physical_row_has_its_original_producer_binding; lia|].
  all: split; [reflexivity|].
  all: match goal with |- context [binding ?row] =>
    exists (image row), (category_name (category row)), (Enroll.SyntaxShape None),
      (Enroll.sort_binding (category row) (result_sort row) None), (grammar_constructor row), (label row) end.
  all: repeat split; try reflexivity; cbn; tauto.
Qed.

Definition raw_scope_names row :=
  option_map (fun pair => (category_name (fst pair), category_name (snd pair))) (raw_pair row).
Definition prefix_fields row := combine (seq 0 (List.length (raw_fields row))) (raw_fields row).
Definition field_action (_ : unit) (_ row position : nat) :=
  match plan row with R.FixedPlan actions | R.BinderPlan actions _ _ => nth_error actions position | _ => None end.
Definition field_schema (_ : unit) (_ row position : nat) := nth_error (fields row) position.
Definition SourceBinder := @Bridge.SourceBinder unit nat nat nat (nat * bool)%type
  (fun _ => seq 0 6) category_name (fun cat => cat) roster roster kind label
  (fun row => row) ordinal (fun row => Some row) grammar_category production_lookup
  generated_constructor qualified (fun _ _ row => Some (fields row)) (fun _ _ _ => Some None)
  (fun _ _ row => Some (plan row)) (fun _ => signature) (fun _ => descriptors)
  raw_scope_names raw_fields prefix_fields field_action field_schema (fun _ => true).

Lemma the_authored_and_generated_scopes_keep_their_exact_binder_fields : forall row,
  In row [5; 8; 19; 23] ->
  exists raw_domain raw_body,
    raw_pair row = Some (raw_domain, raw_body) /\
    SourceBinder tt (category row) (ordinal row) row (category row) row row
      (declaration row) (descriptor row) (category_name raw_domain) (category_name raw_body)
      [] [] raw_body (Scope.scope_schema raw_domain raw_body 1 (Some 1)) R.SingleBinder.
Proof.
  intros row Hrow. cbn in Hrow. repeat (destruct Hrow as [<-|Hrow]); try contradiction.
  all: do 2 eexists; split; [reflexivity|].
  all: constructor; try reflexivity.
  all: try solve [constructor].
  all: match goal with |- context [declaration ?row] =>
    exact (every_physical_descriptor_retains_its_exact_source_row row ltac:(lia)) end.
Qed.

Definition parameter_handles row :=
  match row with
  | 3 => [6] | 4 => [8] | 5 => [10] | 6 => [12; 13] | 7 => [14; 15]
  | 15 => [30] | 16 => [32; 33] | 17 => [34] | 30 => [60] | _ => []
  end.
Definition parameter original :=
  match original with
  | 6 | 8 | 30 => Params.SSimple 202 11
  | 10 => Params.SAbstraction 200 201 42
  | 12 | 14 => Params.SSimple 202 10
  | 13 | 15 | 33 => Params.SSimple 203 10
  | 32 => Params.SSimple 202 20
  | 34 => Params.SSimple 202 41
  | 60 => Params.SSimple 202 40
  | _ => Params.SSimple 202 10
  end.
Definition parameter_store := Params.Build_SourceStore parameter_handles parameter.
Definition simple_leaf original name ty := Params.Build_Leaf (Params.LSimple original name ty) false.
Definition leaves row :=
  match row with
  | 3 => [simple_leaf 6 202 11]
  | 4 => [simple_leaf 8 202 11]
  | 5 => [Params.Build_Leaf (Params.LAbstraction 10 200 201 42) false]
  | 6 => [simple_leaf 12 202 10; simple_leaf 13 203 10]
  | 7 => [simple_leaf 14 202 10; simple_leaf 15 203 10]
  | 15 => [simple_leaf 30 202 11]
  | 16 => [simple_leaf 32 202 20; simple_leaf 33 203 10]
  | 17 => [simple_leaf 34 202 41]
  | 30 => [simple_leaf 60 202 40]
  | _ => []
  end.
Definition slots row :=
  match row with
  | 3 => [Args.slot 202 (Args.ParameterSlot 6) false]
  | 4 => [Args.slot 202 (Args.ParameterSlot 8) false]
  | 5 => [Args.slot 201 (Args.ParameterSlot 10) false]
  | 6 => [Args.slot 202 (Args.ParameterSlot 12) false; Args.slot 203 (Args.ParameterSlot 13) false]
  | 7 => [Args.slot 202 (Args.ParameterSlot 14) false; Args.slot 203 (Args.ParameterSlot 15) false]
  | 15 => [Args.slot 202 (Args.ParameterSlot 30) false]
  | 16 => [Args.slot 202 (Args.ParameterSlot 32) false; Args.slot 203 (Args.ParameterSlot 33) false]
  | 17 => [Args.slot 202 (Args.ParameterSlot 34) false]
  | 30 => [Args.slot 202 (Args.ParameterSlot 60) false]
  | _ => []
  end.
Definition slot_schema (_ : unit) (_ row : nat) field :=
  nth (if Nat.eqb (Args.slot_name field) 203 then 1 else 0) (fields row) Q.SchemaUnit.
Definition source_type (_ : unit) ty :=
  match ty with
  | 40 => Types.Arrow 20 20 | 41 => Types.Arrow 11 20
  | 42 => Types.Arrow 11 10 | 43 => Types.Arrow 10 10
  | _ => Types.Base ty
  end.
Definition source_name (_ : unit) name :=
  match name with
  | 200 => "x"%string | 201 => "body"%string
  | 202 => "left"%string | 203 => "right"%string
  | _ => sort_name name
  end.
Definition resolve_sort (_ : unit) name :=
  find (fun sort => String.eqb (sort_name sort) name) (map fst sorts).
Definition new_binder := Args.theory_binder "New::x.body"%string "New"%string 0
  "Name"%string "Proc"%string "[Name -> Proc]"%string false.
Definition theory_binders := [new_binder].

Lemma every_authored_parameter_roster_uses_the_existing_reader : forall row,
  In row ordinary_rows -> Args.SourceParameters parameter_store row false (leaves row).
Proof.
  intros row Hrow. cbn in Hrow. repeat (destruct Hrow as [<-|Hrow]); try contradiction.
  all: repeat (eapply Args.parameters_yield; [reflexivity|]); constructor; reflexivity.
Qed.

Lemma every_authored_field_keeps_its_original_parameter : forall row,
  In row ordinary_rows -> Args.CompleteAssociations (leaves row) (slots row).
Proof.
  intros row Hrow. cbn in Hrow. repeat (destruct Hrow as [<-|Hrow]); try contradiction.
  all: split.
  all: first
    [intros [|[|argument]] leaf Hleaf; cbn in Hleaf;
      try (destruct argument; discriminate); try discriminate;
      injection Hleaf as <-;
      first [solve [exists 0; do 2 eexists; repeat split; reflexivity]
            |solve [exists 1; do 2 eexists; repeat split; reflexivity]]
    |intros [|[|position]] field original Hfield Hsource; cbn in Hfield;
      try (destruct position; discriminate); try discriminate;
      injection Hfield as <-;
      first [solve [exists 0; do 2 eexists; repeat split; reflexivity]
            |solve [exists 1; do 2 eexists; repeat split; reflexivity]]].
Qed.

Lemma every_authored_field_schema_comes_from_its_complete_slot_roster : forall row,
  In row ordinary_rows ->
  Args.MetadataProjection (slot_schema tt (category row) row) (slots row) (fields row).
Proof.
  intros row Hrow. cbn in Hrow. repeat (destruct Hrow as [<-|Hrow]); try contradiction.
  all: repeat constructor.
Qed.

Lemma every_authored_field_has_its_exact_argument_position : forall row argument position,
  In row ordinary_rows -> Args.ArgumentAssociation (leaves row) (slots row) argument position ->
  argument = position.
Proof.
  intros row argument position Hrow [leaf [field [Hleaf [Hfield [Hsource Hoptional]]]]].
  cbn in Hrow. repeat (destruct Hrow as [<-|Hrow]); try contradiction.
  all: destruct argument as [|[|argument]]; cbn in Hleaf;
    try (destruct argument; discriminate); try discriminate; injection Hleaf as <-.
  all: destruct position as [|[|position]]; cbn in Hfield;
    try (destruct position; discriminate); try discriminate; injection Hfield as <-;
    try discriminate Hsource; reflexivity.
Qed.

Lemma every_authored_argument_roster_has_its_exact_storage_values : forall row arguments,
  In row ordinary_rows -> List.length arguments = List.length (leaves row) ->
  Args.ConsistentArgumentValues (leaves row) (slots row) arguments (map (@Some F.Value) arguments).
Proof.
  intros row arguments Hrow Hlength. split.
  - now apply every_authored_field_keeps_its_original_parameter.
  - split; [exact Hlength|]. split.
    + rewrite map_length, Hlength.
      cbn in Hrow. repeat (destruct Hrow as [<-|Hrow]); try contradiction; reflexivity.
    + intros argument position Hassociation.
      pose proof (Args.a_semantic_argument_uses_its_exact_parameter_at_an_independent_storage_position
        _ _ _ _ Hassociation) as [Hbound _].
      pose proof (every_authored_field_has_its_exact_argument_position row argument position Hrow Hassociation) as ->.
      assert (position < List.length arguments) by lia.
      destruct (nth_error arguments position) as [value|] eqn:Hvalue.
      * exists value. split; [reflexivity|]. now rewrite nth_error_map, Hvalue.
      * apply nth_error_None in Hvalue. lia.
Qed.

Module Recursive := RewriteRecursiveSourceTyping.RewriteRecursiveSourceTyping.
Module Expected := RewriteExpectedSourceTyping.RewriteExpectedSourceTyping.
Module ExpectedScope := RewriteExpectedScopeTyping.RewriteExpectedScopeTyping.
Module Fields := RewriteFieldOccurrences.RewriteFieldOccurrences.
Module Decode := RewriteSourceBoundTyping.G.
Definition codecs : Decode.CodecEnvironment := fun _ => None.
Definition limits := Scope.scope_limits 8 8.
Definition ambient := [name_y].
Definition ambient_carriers := [(1, name_y)].
Definition ambient_lookup identity :=
  if list_eq_dec Nat.eq_dec identity [30] then Some name_y else None.

Lemma the_shared_ambient_lookup_retains_identity : Scope.AmbientIdentityFaithful ambient_lookup.
Proof.
  intros left right left_reference right_reference Hleft Hright Hequal.
  unfold ambient_lookup in Hleft, Hright.
  destruct (list_eq_dec Nat.eq_dec left [30]); try discriminate.
  destruct (list_eq_dec Nat.eq_dec right [30]); try discriminate. congruence.
Qed.

Definition ValueAt := @Recursive.SourceValueAt unit nat nat nat unit unit (nat * bool)%type
  (fun _ => seq 0 6) category_name (fun cat => cat) roster roster kind label
  (fun row => row) ordinal (fun row => Some row) grammar_category production_lookup
  generated_constructor qualified (fun _ _ row => Some (fields row)) (fun _ _ _ => Some None)
  (fun _ => signature) (fun _ => context) (fun _ => objects) (fun _ => codecs) (fun _ => category_sorts)
  (fun _ _ row => Some (plan row)) (fun _ => descriptors)
  raw_scope_names raw_fields prefix_fields field_action field_schema (fun _ => true)
  (fun _ => bindings) installed_signature installed_sort recorded_grammar_label
  (fun _ => parameter_store) (fun _ _ row => row) (fun _ _ row => slots row) slot_schema
  source_type source_name (fun _ => sort_name) resolve_sort (fun _ => theory_binders)
  (fun _ _ => None) (fun _ _ => false) (fun _ _ => None) (fun _ _ => None)
  (fun _ _ => []) (fun _ _ => None) (fun _ _ => None) (fun _ _ _ => None)
  (fun _ => "integrated"%string) (fun _ _ => None) (fun _ => value_context) (fun _ _ => None)
  nat authored (fun _ _ => 0) implicit_callback variable_callback native_callback hol_callback
  raw_pair plain repeated (fun _ cat => cat) (fun _ => [1; 2]) admitted_domain
  limits 8 ambient ambient_lookup (fun _ => ambient_carriers).

Definition VariableAt := @Expected.VariableAt unit nat nat nat unit unit
  (fun _ => seq 0 6) category_name (fun cat => cat) roster roster kind label
  (fun row => row) ordinal (fun row => Some row) grammar_category production_lookup
  generated_constructor qualified (fun _ _ row => Some (fields row)) (fun _ _ _ => Some None)
  (fun _ => signature) (fun _ => context) (fun _ => objects) (fun _ => codecs)
  (fun _ => category_sorts) (fun _ => sorts) (fun _ => ambient_carriers).

Inductive VariableCase := ScopeName | LocalName | EvidenceParameter | AmbientName | CapturedAmbientName.
Definition variable_root tag := match tag with EvidenceParameter => 19 | AmbientName | CapturedAmbientName => 22 | _ => 8 end.
Definition variable_row tag := match tag with EvidenceParameter => 18 | _ => 12 end.
Definition variable_category tag := match tag with EvidenceParameter => 2 | _ => 1 end.
Definition variable_reference tag :=
  match tag with ScopeName => name_x | LocalName => local_name
  | EvidenceParameter => evidence_parameter | AmbientName | CapturedAmbientName => name_y end.
Definition variable_sort tag := F.binder_category (variable_reference tag).
Definition variable_field tag :=
  match tag with AmbientName | CapturedAmbientName => Object.FreeVariable [30] | _ => Object.BoundVariable 0 0 end.
Definition variable_frames tag :=
  match tag with AmbientName => [] | CapturedAmbientName => [Scope.frame 1 [local_name]]
  | _ => [Scope.frame (variable_category tag) [variable_reference tag]] end.
Definition variable_source tag := source_object (variable_row tag) (variable_category tag)
  [Object.VariableField (variable_field tag)].

Ltac select_physical_row :=
  apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection
    _ _ _ _ _ _ all_physical_projection_rows_are_checked)); reflexivity.
Ltac selected_physical_field :=
  constructor; try reflexivity;
  first [select_physical_row | solve [repeat split; reflexivity] | physical_field].
Ltac ordinary_physical_field :=
  constructor;
  [selected_physical_field
  |exact the_common_object_roster_has_only_backward_references
  |exact physical_operator_pairs_are_unique
  |constructor; unfold Fields.NonScope; intros; discriminate].

Lemma every_variable_occurrence_retains_its_actual_binding : forall tag,
  VariableAt tt (variable_category tag) (ordinal (variable_row tag)) (variable_row tag)
    (variable_category tag) (variable_row tag) (variable_row tag)
    (declaration (variable_row tag)) (projection (variable_row tag))
    (variable_root tag) (variable_source tag) (variable_field tag) (variable_reference tag)
    (variable_sort tag) limits 8 (variable_frames tag) ambient ambient_lookup.
Proof.
  intros tag. constructor; try solve [destruct tag; reflexivity].
  - destruct tag; first
      [exact (every_physical_row_has_its_original_producer_binding 12 ltac:(lia))
      |exact (every_physical_row_has_its_original_producer_binding 18 ltac:(lia))].
  - destruct tag; ordinary_physical_field.
  - destruct tag; split.
    all: first
      [solve [eapply ExpectedScope.carrier_bound; try reflexivity; lia]
      |solve [eapply ExpectedScope.carrier_free; [discriminate|reflexivity|now left]]
      |split; [reflexivity|]; split; [exists D.Syntax; reflexivity|];
        split; [exact the_shared_ambient_lookup_retains_identity|];
        cbn; repeat constructor; cbn; intuition discriminate].
Qed.

Theorem the_common_source_variables_have_recursive_readback : forall tag,
  ValueAt tt (variable_frames tag) (variable_root tag)
    (F.Bound (variable_reference tag)) (variable_sort tag).
Proof.
  intros tag. eapply Recursive.source_expected_variable.
  exact (every_variable_occurrence_retains_its_actual_binding tag).
Qed.

Definition UnaryScopeAt := @U.UnaryScopeAt unit nat nat nat unit unit
  (fun _ => seq 0 6) category_name (fun cat => cat) roster roster kind label
  (fun row => row) ordinal (fun row => Some row) grammar_category production_lookup
  generated_constructor qualified (fun _ _ row => Some (fields row)) (fun _ _ _ => Some None)
  (fun _ => signature) (fun _ => context) (fun _ => objects) (fun _ => codecs)
  (fun _ => category_sorts) (fun _ => sorts) (nat * bool)%type
  (fun _ _ row => Some (plan row)) (fun _ => descriptors)
  raw_scope_names raw_fields prefix_fields field_action field_schema (fun _ => true).

Inductive ScopeCase := EvidenceFamily | NewLeft | NewRight | StoredIdentity | FreshFunction.
Definition scope_root tag :=
  match tag with EvidenceFamily => 12 | NewLeft => 13 | NewRight => 14
  | StoredIdentity => 20 | FreshFunction => 25 end.
Definition scope_row tag :=
  match tag with EvidenceFamily => 19 | NewLeft | NewRight => 5
  | StoredIdentity => 23 | FreshFunction => 8 end.
Definition scope_domain tag := match tag with StoredIdentity => 2 | _ => 1 end.
Definition scope_body_category tag :=
  match tag with EvidenceFamily | StoredIdentity => 2 | _ => 0 end.
Definition scope_body tag :=
  match tag with EvidenceFamily => 11 | NewLeft => 9 | NewRight => 10
  | StoredIdentity => 19 | FreshFunction => 24 end.
Definition scope_reference tag :=
  match tag with StoredIdentity => evidence_parameter | FreshFunction => local_name | _ => name_x end.
Definition scope_function tag :=
  match tag with EvidenceFamily => 41 | StoredIdentity => 40 | _ => 42 end.
Definition scope_domain_sort tag := match tag with StoredIdentity => 20 | _ => 11 end.
Definition scope_body_sort tag :=
  match tag with EvidenceFamily | StoredIdentity => 20 | _ => 10 end.
Definition scope_schema tag := Scope.scope_schema (scope_domain tag) (scope_body_category tag) 1 (Some 1).
Definition scope_frames tag := [Scope.frame (scope_domain tag) [scope_reference tag]].
Definition scope_source tag := source_object (scope_row tag) (scope_body_category tag)
  [Object.ScopeRef (scope_domain tag) 1 (scope_body tag)].

Lemma the_common_scopes_keep_the_actual_body_and_lexical_frame : forall tag,
  Scope.ScopeView category_sorts sorts (map snd objects) (scope_schema tag) limits [] ambient
    [scope_reference tag] (Object.ScopeRef (scope_domain tag) 1 (scope_body tag))
    (scope_body tag) (scope_frames tag).
Proof.
  intros tag. destruct tag; econstructor; try reflexivity; try lia.
  all: try solve [exists D.Syntax; reflexivity].
  all: try solve [intros maximum Hmaximum; injection Hmaximum as <-; lia].
  all: try solve [repeat constructor].
  all: cbn; repeat constructor; cbn; intuition discriminate.
Qed.

Lemma every_common_scope_retains_its_original_source_fields : forall tag,
  UnaryScopeAt tt (scope_body_category tag) (ordinal (scope_row tag)) (scope_row tag)
    (scope_body_category tag) (scope_row tag) (scope_row tag)
    (declaration (scope_row tag)) (projection (scope_row tag)) (descriptor (scope_row tag))
    (scope_root tag) (scope_source tag) (category_name (scope_domain tag))
    (category_name (scope_body_category tag)) [] [] (scope_body_category tag) (scope_schema tag)
    [] (scope_domain tag) 1 (scope_body tag) [scope_reference tag]
    (scope_function tag) (scope_domain_sort tag) (scope_body_sort tag) limits [] ambient (scope_frames tag).
Proof.
  intros tag. constructor; try solve [destruct tag; reflexivity].
  - destruct tag; match goal with |- context [declaration (scope_row ?tag)] =>
      let row := eval cbv in (scope_row tag) in
      destruct (the_authored_and_generated_scopes_keep_their_exact_binder_fields row ltac:(cbn; auto))
        as [raw_domain [raw_body [Hpair Hbinder]]];
      cbn in Hpair; injection Hpair as <- <-; exact Hbinder end.
  - split.
    + constructor.
      * destruct tag; selected_physical_field.
      * exact the_common_object_roster_has_only_backward_references.
      * exact physical_operator_pairs_are_unique.
      * constructor. apply the_common_scopes_keep_the_actual_body_and_lexical_frame.
    + split; reflexivity.
  - destruct tag; exists []; eexists; split; reflexivity.
Qed.

Definition ConstructorAt := @Args.ConstructorAt unit nat nat nat unit unit (nat * bool)%type
  (fun _ => seq 0 6) category_name (fun cat => cat) roster roster kind label
  (fun row => row) ordinal (fun row => Some row) grammar_category production_lookup
  generated_constructor qualified (fun _ _ row => Some (fields row)) (fun _ _ _ => Some None)
  (fun _ => signature) (fun _ => context) (fun _ => objects) (fun _ => codecs)
  (fun _ => category_sorts) (fun _ => sorts)
  (fun _ _ row => Some (plan row)) (fun _ => descriptors)
  raw_scope_names raw_fields prefix_fields field_action field_schema (fun _ => true)
  (fun _ => bindings) (fun _ => constructors) installed_signature installed_sort recorded_grammar_label
  (fun _ => parameter_store) (fun _ _ row => row) (fun _ _ row => slots row) slot_schema
  source_type source_name (fun _ => sort_name) resolve_sort (fun _ => theory_binders).

Lemma the_common_constructor_ids_are_unique : NoDup (map fst constructors).
Proof. cbn. repeat constructor; cbn; intuition discriminate. Qed.

Definition constant_row index := nth index [0; 1; 2; 13; 14; 27; 28; 29] 0.

Lemma the_common_constants_have_their_complete_source_constructor : forall index,
  index < 8 ->
  let row := constant_row index in
  ConstructorAt tt (category row) (ordinal row) row (category row) row row
    (declaration row) (projection row) (binding row) index (source_object row (category row) [])
    [] [] [] [] (Decode.typed_op (category row) (grammar_constructor row) row None) []
    limits [] ambient (ValueAt tt).
Proof.
  intros index Hindex. cbn zeta. constructor.
  - apply every_authored_constructor_has_its_exact_installed_binding.
    do 8 (destruct index as [|index]; [solve [cbn; tauto]|]). lia.
  - reflexivity.
  - do 8 (destruct index as [|index]; [reflexivity|]). lia.
  - reflexivity.
  - do 8 (destruct index as [|index]; [select_physical_row|]). lia.
  - do 8 (destruct index as [|index]; [repeat split; reflexivity|]). lia.
  - do 8 (destruct index as [|index]; [constructor; reflexivity|]). lia.
  - do 8 (destruct index as [|index]; [reflexivity|]). lia.
  - do 8 (destruct index as [|index]; [constructor|]). lia.
  - reflexivity.
  - do 8 (destruct index as [|index]; [reflexivity|]). lia.
  - reflexivity.
  - repeat split.
    + intros [|argument] leaf Hleaf; discriminate.
    + intros [|position] field original Hfield Hsource; discriminate.
    + intros [|argument] position [leaf [field [Hleaf Hrest]]]; discriminate.
  - do 8 (destruct index as [|index]; [reflexivity|]). lia.
  - intros [|argument] position value expected Hassociation Hvalue Hexpected; discriminate.
  - do 8 (destruct index as [|index]; [reflexivity|]). lia.
  - exact the_common_constructor_ids_are_unique.
  - repeat constructor; cbn; tauto.
Qed.

Theorem the_common_constants_have_recursive_source_readback : forall index,
  index < 8 ->
  ValueAt tt [] index (F.Node (20 + constructor_id (constant_row index)) [])
    (result_sort (constant_row index)).
Proof.
  intros index Hindex.
  eapply Recursive.source_constructor with (binding := binding (constant_row index)).
  - exact (the_common_constants_have_their_complete_source_constructor index Hindex).
  - do 8 (destruct index as [|index]; [reflexivity|]). lia.
Qed.

Theorem the_stored_identity_has_complete_recursive_source_readback :
  ValueAt tt [] 20 identity 40.
Proof.
  eapply Recursive.source_hol.
  - exact (proj2 (proj2 each_selected_function_has_its_actual_hol_provenance)).
  - exists "R"%string, "R"%string, 2, 2. repeat split; reflexivity.
  - exact (every_common_scope_retains_its_original_source_fields StoredIdentity).
  - exact (the_common_source_variables_have_recursive_readback EvidenceParameter).
Qed.

Inductive UnaryCase := UseScopedName | UseLocalName | OtherScopedName | NameEvidence
  | UseAmbientName | UseCapturedName | ScopeEvidence | MakeTransformer.
Definition unary_root tag :=
  match tag with UseScopedName | UseLocalName => 9 | OtherScopedName => 10 | NameEvidence => 11
  | UseAmbientName | UseCapturedName => 23 | ScopeEvidence => 18 | MakeTransformer => 21 end.
Definition unary_row tag :=
  match tag with OtherScopedName => 4 | NameEvidence => 15 | ScopeEvidence => 17
  | MakeTransformer => 30 | _ => 3 end.
Definition unary_child tag :=
  match tag with UseAmbientName | UseCapturedName => 22 | ScopeEvidence => 12
  | MakeTransformer => 20 | _ => 8 end.
Definition unary_frames tag :=
  match tag with UseScopedName | OtherScopedName | NameEvidence => variable_frames ScopeName
  | UseLocalName | UseCapturedName => variable_frames LocalName | _ => [] end.
Definition unary_value tag :=
  match tag with UseScopedName | OtherScopedName | NameEvidence => F.Bound name_x
  | UseLocalName => F.Bound local_name | UseAmbientName | UseCapturedName => F.Bound name_y
  | ScopeEvidence => scope_family | MakeTransformer => identity end.
Definition unary_sort tag := match tag with ScopeEvidence => 41 | MakeTransformer => 40 | _ => 11 end.
Definition unary_source tag := source_object (unary_row tag) (category (unary_row tag))
  [Object.ChildRef (unary_child tag)].

Lemma the_common_unary_constructors_retain_their_exact_source_child : forall tag,
  ValueAt tt (unary_frames tag) (unary_child tag) (unary_value tag) (unary_sort tag) ->
  let row := unary_row tag in
  ConstructorAt tt (category row) (ordinal row) row (category row) row row
    (declaration row) (projection row) (binding row) (unary_root tag) (unary_source tag)
    (leaves row) (slots row) [unary_value tag] [Some (unary_value tag)]
    (Decode.typed_op (category row) (grammar_constructor row) row None) [Decode.TypedChild (unary_child tag)]
    limits (unary_frames tag) ambient (ValueAt tt).
Proof.
  intros tag Hchild. cbn zeta.
  assert (Hrow : In (unary_row tag) ordinary_rows) by (destruct tag; cbn; tauto).
  constructor.
  - now apply every_authored_constructor_has_its_exact_installed_binding.
  - reflexivity.
  - destruct tag; reflexivity.
  - reflexivity.
  - destruct tag; select_physical_row.
  - destruct tag; repeat split; reflexivity.
  - now apply every_authored_parameter_roster_uses_the_existing_reader.
  - reflexivity.
  - now apply every_authored_field_schema_comes_from_its_complete_slot_roster.
  - destruct tag; reflexivity.
  - destruct tag; reflexivity.
  - destruct tag; reflexivity.
  - change (Args.ConsistentArgumentValues (leaves (unary_row tag)) (slots (unary_row tag))
      [unary_value tag] (map (@Some F.Value) [unary_value tag])).
    apply every_authored_argument_roster_has_its_exact_storage_values; [exact Hrow|destruct tag; reflexivity].
  - destruct tag; reflexivity.
  - intros argument position value expected Hassociation Hvalue Hexpected.
    pose proof (every_authored_field_has_its_exact_argument_position _ _ _ Hrow Hassociation) as <-.
    destruct argument as [|argument]; cbn in Hvalue; [injection Hvalue as <-|destruct argument; discriminate].
    destruct tag; cbn in Hexpected; injection Hexpected as <-.
    all: first
      [solve [eapply Args.required_child_argument with (name := 202) (ty := 11)
          (type_name := 11) (child_category := 1); try reflexivity;
          [exact Hassociation|split; [ordinary_physical_field|split; reflexivity]|exact Hchild]]
      |solve [eapply Args.stored_function_argument with (name := 202) (ty := 41)
          (domain_type := 11) (body_type := 20) (child_category := 2) (domain_sort := 11) (body_sort := 20);
          try reflexivity;
          [exact Hassociation|split; [ordinary_physical_field|split; reflexivity]|exact Hchild]]
      |solve [eapply Args.stored_function_argument with (name := 202) (ty := 40)
          (domain_type := 20) (body_type := 20) (child_category := 2) (domain_sort := 20) (body_sort := 20);
          try reflexivity;
          [exact Hassociation|split; [ordinary_physical_field|split; reflexivity]|exact Hchild]]].
  - destruct tag; reflexivity.
  - exact the_common_constructor_ids_are_unique.
  - destruct tag; cbn; repeat constructor; cbn; intuition discriminate.
Qed.

Lemma the_common_unary_sources_have_recursive_readback : forall tag,
  ValueAt tt (unary_frames tag) (unary_child tag) (unary_value tag) (unary_sort tag) ->
  ValueAt tt (unary_frames tag) (unary_root tag)
    (F.Node (20 + constructor_id (unary_row tag)) [unary_value tag]) (result_sort (unary_row tag)).
Proof.
  intros tag Hchild. eapply Recursive.source_constructor with (binding := binding (unary_row tag)).
  - now apply the_common_unary_constructors_retain_their_exact_source_child.
  - destruct tag; reflexivity.
Qed.

Theorem the_common_name_constructors_have_recursive_source_readback : forall tag,
  In tag [UseScopedName; UseLocalName; OtherScopedName; NameEvidence; UseAmbientName; UseCapturedName] ->
  ValueAt tt (unary_frames tag) (unary_root tag)
    (F.Node (20 + constructor_id (unary_row tag)) [unary_value tag]) (result_sort (unary_row tag)).
Proof.
  intros tag Htag. apply the_common_unary_sources_have_recursive_readback.
  cbn in Htag. repeat (destruct Htag as [<-|Htag]); try contradiction.
  all: first
    [exact (the_common_source_variables_have_recursive_readback ScopeName)
    |exact (the_common_source_variables_have_recursive_readback LocalName)
    |exact (the_common_source_variables_have_recursive_readback AmbientName)
    |exact (the_common_source_variables_have_recursive_readback CapturedAmbientName)].
Qed.

Theorem the_name_dependent_evidence_family_has_recursive_source_readback :
  ValueAt tt [] 12 scope_family 41.
Proof.
  eapply Recursive.source_hol.
  - exact (proj1 (proj2 each_selected_function_has_its_actual_hol_provenance)).
  - exists "Name"%string, "R"%string, 1, 2. repeat split; reflexivity.
  - exact (every_common_scope_retains_its_original_source_fields EvidenceFamily).
  - exact (the_common_name_constructors_have_recursive_source_readback NameEvidence ltac:(cbn; auto)).
Qed.

Theorem the_family_and_identity_are_stored_through_the_existing_function_field_path :
  ValueAt tt [] 18 (F.Node 97 [scope_family]) 20 /\
  ValueAt tt [] 21 wrapper 30.
Proof.
  split.
  - exact (the_common_unary_sources_have_recursive_readback ScopeEvidence
      the_name_dependent_evidence_family_has_recursive_source_readback).
  - exact (the_common_unary_sources_have_recursive_readback MakeTransformer
      the_stored_identity_has_complete_recursive_source_readback).
Qed.

Inductive BinaryCase := AppSource | AppTarget | FstEvidence | CapturedParallel.
Definition binary_root tag := match tag with AppSource => 15 | AppTarget => 16 | FstEvidence => 17 | CapturedParallel => 24 end.
Definition binary_row tag := match tag with FstEvidence => 16 | CapturedParallel => 7 | _ => 6 end.
Definition binary_left tag := match tag with AppSource => 0 | AppTarget => 1 | FstEvidence => 3 | CapturedParallel => 23 end.
Definition binary_right tag := match tag with CapturedParallel => 9 | _ => 2 end.
Definition binary_left_value tag :=
  match tag with AppSource => F.Node 57 [] | AppTarget => F.Node 58 []
  | FstEvidence => F.Node 90 [] | CapturedParallel => ambient_process end.
Definition binary_right_value tag :=
  match tag with CapturedParallel => F.Node 23 [F.Bound local_name] | _ => F.Node 59 [] end.
Definition binary_left_sort tag := match tag with FstEvidence => 20 | _ => 10 end.
Definition binary_frames tag := match tag with CapturedParallel => variable_frames LocalName | _ => [] end.
Definition binary_source tag := source_object (binary_row tag) (category (binary_row tag))
  [Object.ChildRef (binary_left tag); Object.ChildRef (binary_right tag)].

Lemma the_common_binary_constructors_retain_both_ordered_source_children : forall tag,
  ValueAt tt (binary_frames tag) (binary_left tag) (binary_left_value tag) (binary_left_sort tag) ->
  ValueAt tt (binary_frames tag) (binary_right tag) (binary_right_value tag) 10 ->
  let row := binary_row tag in
  ConstructorAt tt (category row) (ordinal row) row (category row) row row
    (declaration row) (projection row) (binding row) (binary_root tag) (binary_source tag)
    (leaves row) (slots row) [binary_left_value tag; binary_right_value tag]
    [Some (binary_left_value tag); Some (binary_right_value tag)]
    (Decode.typed_op (category row) (grammar_constructor row) row None)
    [Decode.TypedChild (binary_left tag); Decode.TypedChild (binary_right tag)]
    limits (binary_frames tag) ambient (ValueAt tt).
Proof.
  intros tag Hleft Hright. cbn zeta.
  assert (Hrow : In (binary_row tag) ordinary_rows) by (destruct tag; cbn; tauto).
  constructor.
  - now apply every_authored_constructor_has_its_exact_installed_binding.
  - reflexivity.
  - destruct tag; reflexivity.
  - reflexivity.
  - destruct tag; select_physical_row.
  - destruct tag; repeat split; reflexivity.
  - now apply every_authored_parameter_roster_uses_the_existing_reader.
  - reflexivity.
  - now apply every_authored_field_schema_comes_from_its_complete_slot_roster.
  - destruct tag; reflexivity.
  - destruct tag; reflexivity.
  - destruct tag; reflexivity.
  - change (Args.ConsistentArgumentValues (leaves (binary_row tag)) (slots (binary_row tag))
      [binary_left_value tag; binary_right_value tag]
      (map (@Some F.Value) [binary_left_value tag; binary_right_value tag])).
    apply every_authored_argument_roster_has_its_exact_storage_values; [exact Hrow|destruct tag; reflexivity].
  - destruct tag; reflexivity.
  - intros argument position value expected Hassociation Hvalue Hexpected.
    pose proof (every_authored_field_has_its_exact_argument_position _ _ _ Hrow Hassociation) as <-.
    destruct argument as [|[|argument]]; cbn in Hvalue;
      try (destruct argument; discriminate); injection Hvalue as <-.
    all: destruct tag; cbn in Hexpected; injection Hexpected as <-.
    all: first
      [solve [eapply Args.required_child_argument with (name := 202) (ty := 10)
          (type_name := 10) (child_category := 0); try reflexivity;
          [exact Hassociation|split; [ordinary_physical_field|split; reflexivity]|exact Hleft]]
      |solve [eapply Args.required_child_argument with (name := 202) (ty := 20)
          (type_name := 20) (child_category := 2); try reflexivity;
          [exact Hassociation|split; [ordinary_physical_field|split; reflexivity]|exact Hleft]]
      |solve [eapply Args.required_child_argument with (name := 203) (ty := 10)
          (type_name := 10) (child_category := 0); try reflexivity;
          [exact Hassociation|split; [ordinary_physical_field|split; reflexivity]|exact Hright]]].
  - destruct tag; reflexivity.
  - exact the_common_constructor_ids_are_unique.
  - destruct tag; cbn; repeat constructor; cbn; intuition discriminate.
Qed.

Theorem the_common_binary_sources_have_recursive_readback : forall tag,
  ValueAt tt (binary_frames tag) (binary_root tag)
    (F.Node (20 + constructor_id (binary_row tag)) [binary_left_value tag; binary_right_value tag])
    (result_sort (binary_row tag)).
Proof.
  intros tag. eapply Recursive.source_constructor with (binding := binding (binary_row tag)).
  - apply the_common_binary_constructors_retain_both_ordered_source_children.
    + destruct tag.
      * exact (the_common_constants_have_recursive_source_readback 0 ltac:(lia)).
      * exact (the_common_constants_have_recursive_source_readback 1 ltac:(lia)).
      * exact (the_common_constants_have_recursive_source_readback 3 ltac:(lia)).
      * exact (the_common_name_constructors_have_recursive_source_readback UseCapturedName ltac:(cbn; tauto)).
    + destruct tag.
      all: first
        [exact (the_common_constants_have_recursive_source_readback 2 ltac:(lia))
        |exact (the_common_name_constructors_have_recursive_source_readback UseLocalName ltac:(cbn; tauto))].
  - destruct tag; reflexivity.
Qed.

Theorem the_freshness_function_retains_its_captured_ambient_name :
  ValueAt tt [] 25 captured_function 42.
Proof.
  eapply Recursive.source_hol.
  - exact (proj1 each_selected_function_has_its_actual_hol_provenance).
  - exists "Name"%string, "Proc"%string, 1, 0. repeat split; reflexivity.
  - exact (every_common_scope_retains_its_original_source_fields FreshFunction).
  - exact (the_common_binary_sources_have_recursive_readback CapturedParallel).
Qed.

Definition new_scope (right : bool) := if right then NewRight else NewLeft.
Definition new_unary (right : bool) := if right then OtherScopedName else UseScopedName.
Definition new_body_value (right : bool) := F.Node (if right then 25 else 23) [F.Bound name_x].
Definition new_argument (right : bool) := F.Bind [name_x] (new_body_value right).

Lemma the_authored_new_constructor_uses_its_original_binder_parameter : forall right,
  ConstructorAt tt 0 5 5 0 5 5 (declaration 5) (projection 5) (binding 5)
    (scope_root (new_scope right)) (scope_source (new_scope right))
    (leaves 5) (slots 5) [new_argument right] [Some (new_argument right)]
    (Decode.typed_op 0 (grammar_constructor 5) 5 None)
    [Decode.TypedScope 1 1 (scope_body (new_scope right))]
    limits [] ambient (ValueAt tt).
Proof.
  intros right. constructor.
  - exact (every_authored_constructor_has_its_exact_installed_binding 5 ltac:(cbn; tauto)).
  - reflexivity.
  - destruct right; reflexivity.
  - destruct right; reflexivity.
  - select_physical_row.
  - destruct right; repeat split; reflexivity.
  - exact (every_authored_parameter_roster_uses_the_existing_reader 5 ltac:(cbn; tauto)).
  - reflexivity.
  - exact (every_authored_field_schema_comes_from_its_complete_slot_roster 5 ltac:(cbn; tauto)).
  - destruct right; reflexivity.
  - destruct right; reflexivity.
  - reflexivity.
  - change (Args.ConsistentArgumentValues (leaves 5) (slots 5) [new_argument right]
      (map (@Some F.Value) [new_argument right])).
    apply every_authored_argument_roster_has_its_exact_storage_values; [cbn; tauto|reflexivity].
  - reflexivity.
  - intros argument position value expected Hassociation Hvalue Hexpected.
    pose proof (every_authored_field_has_its_exact_argument_position 5 argument position ltac:(cbn; tauto) Hassociation) as <-.
    destruct argument as [|argument]; cbn in Hvalue; [injection Hvalue as <-|destruct argument; discriminate].
    cbn in Hexpected. injection Hexpected as <-.
    eapply Args.unary_binder_argument with (original := 10) (binder := 200) (body_name := 201)
      (ty := 42) (metadata := new_binder) (domain_type := 11) (body_type := 10)
      (domain_name := 11) (result_name := 10) (domain_sort := 11) (body_sort := 10)
      (actions := []) (schemas := []) (body_tag := 0) (descriptor := descriptor 5)
      (schema := Scope.scope_schema 1 0 1 (Some 1)) (prefix_fields := [])
      (raw_domain := 1) (arity := 1) (body := scope_body (new_scope right))
      (binders := [name_x]) (extended := scope_frames (new_scope right)).
    + constructor; try reflexivity. now left.
    + exact Hassociation.
    + reflexivity.
    + destruct right; first
        [exact (every_common_scope_retains_its_original_source_fields NewRight)
        |exact (every_common_scope_retains_its_original_source_fields NewLeft)].
    + destruct right; first
        [exact (the_common_name_constructors_have_recursive_source_readback OtherScopedName ltac:(cbn; tauto))
        |exact (the_common_name_constructors_have_recursive_source_readback UseScopedName ltac:(cbn; tauto))].
  - reflexivity.
  - exact the_common_constructor_ids_are_unique.
  - repeat constructor; cbn; tauto.
Qed.

Theorem the_new_source_and_target_keep_the_actual_bound_bodies : forall right,
  ValueAt tt [] (scope_root (new_scope right))
    (F.Node 22 [new_argument right]) 10.
Proof.
  intros right. eapply Recursive.source_constructor with (binding := binding 5).
  - exact (the_authored_new_constructor_uses_its_original_binder_parameter right).
  - reflexivity.
Qed.

Module Adopt := RewriteInstalledValueAdoption.RewriteInstalledValueAdoption.

Definition source_scope root :=
  match root with
  | 12 => Some EvidenceFamily | 13 => Some NewLeft | 14 => Some NewRight
  | 20 => Some StoredIdentity | 25 => Some FreshFunction | _ => None
  end.
Definition source_binders root position :=
  match source_scope root, position with
  | Some tag, 0 => [scope_reference tag] | _, _ => []
  end.
Definition TypedSourceAt frames binder_roster :=
  @Adopt.TypedSourceAt unit unit context objects codecs category_sorts sorts
    limits frames ambient binder_roster.

Ltac complete_common_typed_source :=
  eexists; constructor;
  [reflexivity | select_physical_row | repeat split; reflexivity | reflexivity |];
  unfold Adopt.CompleteFields;
  intros position field Hfield;
  first [solve [destruct position; discriminate] |
    destruct position as [|[|position]]; cbn in Hfield;
    first [discriminate | solve [destruct position; discriminate] |
      injection Hfield as <-; do 3 eexists; split; [reflexivity|];
      first [ordinary_physical_field |
        constructor;
          [selected_physical_field
          |exact the_common_object_roster_has_only_backward_references
          |exact physical_operator_pairs_are_unique
          |constructor; first
            [exact (the_common_scopes_keep_the_actual_body_and_lexical_frame EvidenceFamily)
            |exact (the_common_scopes_keep_the_actual_body_and_lexical_frame NewLeft)
            |exact (the_common_scopes_keep_the_actual_body_and_lexical_frame NewRight)
            |exact (the_common_scopes_keep_the_actual_body_and_lexical_frame StoredIdentity)
            |exact (the_common_scopes_keep_the_actual_body_and_lexical_frame FreshFunction)]]]]].

Theorem every_common_source_has_complete_typed_field_admission :
  forall root source frames,
  nth_error objects root = Some source ->
  (forall tag, source_scope root = Some tag -> frames = []) ->
  exists typed,
    TypedSourceAt frames (source_binders root) root source
      (declaration (fst source)) (projection (fst source)) typed.
Proof.
  intros root source frames Hsource Hframes.
  do 26 (destruct root as [|root];
    [cbn in Hsource; injection Hsource as <-;
      try match type of Hframes with
      | forall tag, source_scope ?index = Some tag -> _ =>
        let selected := eval cbv in (source_scope index) in
        lazymatch selected with Some ?tag =>
          pose proof (Hframes tag eq_refl) as Hempty; subst frames end
      end;
      solve [complete_common_typed_source]|]).
  destruct root; discriminate.
Qed.

Module Material := RewriteProjectionComposition.RewriteProjectionComposition.
Module Emission := RewriteProjectionEmission.RewriteProjectionEmission.
Module Resource := RewriteProjectionResources.RewriteProjectionResources.
Module Publication := RewriteProjectionPublication.RewriteProjectionPublication.
Module Roots := RewriteProjectionRoots.RewriteProjectionRoots.
Module Head := RewriteSourceHeadOrigin.RewriteSourceHeadOrigin.
Module Member := RewriteProductOccurrence.RewriteProductOccurrence.
Module EG := RewriteProductOccurrence.EG.

Definition object_row index := nth index [0; 1; 2; 13; 14; 27; 28; 29; 12; 3; 4; 15; 19; 5; 5; 6; 6; 16; 17; 18; 23; 30; 12; 3; 7; 8] 0.
Definition source_roots := [0; 1; 2; 3; 4; 5; 6; 7; 9; 10; 11; 12; 14; 16; 18; 19; 20; 21; 22; 24; 26; 27; 29; 30; 31; 33].
Definition chunk_base index := nth index [0; 1; 2; 3; 4; 5; 6; 7; 8; 10; 11; 12; 13; 15; 17; 19; 20; 21; 22; 23; 25; 27; 28; 30; 31; 32] 0.
Definition chunk_root index := nth index source_roots 0.
Definition mapped_fields index := nth index
  [[];
   [];
   [];
   [];
   [];
   [];
   [];
   [];
   [Object.VariableField (Object.BoundVariable 0 0)];
   [Object.ChildRef 9];
   [Object.ChildRef 9];
   [Object.ChildRef 9];
   [Object.ScopeRef 1 1 12];
   [Object.ScopeRef 1 1 10];
   [Object.ScopeRef 1 1 11];
   [Object.ChildRef 0; Object.ChildRef 2];
   [Object.ChildRef 1; Object.ChildRef 2];
   [Object.ChildRef 3; Object.ChildRef 2];
   [Object.ChildRef 14];
   [Object.VariableField (Object.BoundVariable 0 0)];
   [Object.ScopeRef 2 1 24];
   [Object.ChildRef 26];
   [Object.VariableField (Object.FreeVariable [30])];
   [Object.ChildRef 29];
   [Object.ChildRef 30; Object.ChildRef 10];
   [Object.ScopeRef 1 1 31]] [].
Definition mapped_children index := nth index
  [[]; []; []; []; []; []; []; []; [8]; [9]; [9]; [9]; [13; 12]; [15; 10]; [17; 11]; [0; 2]; [1; 2]; [3; 2]; [14]; [23]; [25; 24]; [26]; [28]; [29]; [30; 10]; [32; 31]] [].
Definition bound_auxiliary := P.leaf (P.instantiate (Q.abstract_template Q.example_variable_template)
  (P.encode_variable (Object.BoundVariable 0 0))).
Definition free_auxiliary := P.leaf (P.instantiate (Q.abstract_template Q.example_variable_template)
  (P.encode_variable (Object.FreeVariable [30]))).
Definition scope_auxiliary := P.leaf (P.instantiate (Q.abstract_template Q.example_scope_template) [1]).
Definition bound_observation := Resource.push_observation Q.example_variable_template
  [Bytes.variable_bytes (Object.BoundVariable 0 0)] [] false.
Definition free_observation := Resource.push_observation Q.example_variable_template
  [Bytes.variable_bytes (Object.FreeVariable [30])] [] false.
Definition scope_observation := Resource.push_observation Q.example_scope_template
  [Bytes.scope_bytes 1] [] false.
Definition auxiliary_nodes index :=
  match index with
  | 8 | 19 => [bound_auxiliary] | 22 => [free_auxiliary]
  | 12 | 13 | 14 | 20 | 25 => [scope_auxiliary] | _ => []
  end.
Definition auxiliary_observations index :=
  match index with
  | 8 | 19 => [bound_observation] | 22 => [free_observation]
  | 12 | 13 | 14 | 20 | 25 => [scope_observation] | _ => []
  end.
Definition main_node index := P.machine_node
  (Q.abstract_template (Q.machine_main (projection (object_row index)))) (mapped_children index) false.
Definition main_observation index := Resource.push_observation
  (Q.machine_main (projection (object_row index))) [] (mapped_children index) false.
Definition source_chunk index : Arena.SourceChunk :=
  (auxiliary_nodes index ++ [main_node index], auxiliary_observations index ++ [main_observation index]).
Definition source_chunks := map source_chunk (seq 0 26).
Definition emitted_nodes := Arena.chunk_nodes source_chunks.
Definition concrete_nodes := Arena.chunk_observations source_chunks.
Definition direct_block child : Material.FieldBlock := (P.compiled_field [] [child], []).
Definition source_blocks index :=
  match index with
  | 8 | 12 | 13 | 14 | 19 | 20 | 22 | 25 =>
      [(P.compiled_field (auxiliary_nodes index) (mapped_children index), auxiliary_observations index)]
  | _ => map direct_block (mapped_children index)
  end.

Ltac finite_field_block :=
  unfold Material.BlockAt;
  do 3 eexists;
  split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
  split; [reflexivity|]; split; [reflexivity|];
  first [solve [constructor] |
    constructor; [|constructor];
    lazymatch goal with
    | |- Emission.IndexedNodeMaterializes _ _ ?field _ _ =>
      let actual := eval cbv in field in
      lazymatch actual with
      | Object.VariableField ?variable =>
        exists Q.example_variable_template, (P.encode_variable variable), [Bytes.variable_bytes variable]
      | Object.ScopeRef _ ?arity _ =>
        exists Q.example_scope_template, [arity], [Bytes.scope_bytes arity]
      end
    end;
    split;
      [split;
        [unfold Emission.FieldPayloadFits, Bytes.VariableFits, Bytes.U32Fits, Bytes.WordFits;
          vm_compute; repeat constructor
        |exists 0; split; [constructor|reflexivity]]
      |split; reflexivity]].

Ltac finite_source_fields :=
  unfold Material.FieldsMaterialization;
  split;
    [match goal with
     | |- Q.FieldsCompatible _ _ (fields ?row) (projections ?row) =>
       let Hchecked := fresh "Hchecked" in
       assert (Hchecked : Q.SelectedProjectionRow context row (declaration row) (projection row))
         by select_physical_row;
       destruct Hchecked as (_ & _ & _ & _ & _ & _ & _ & _ & Hchecked);
       exact Hchecked
     end|];
  split;
    [repeat constructor; unfold Emission.FieldPayloadFits, Bytes.VariableFits, Bytes.U32Fits, Bytes.WordFits;
      vm_compute; repeat constructor|];
  split; [reflexivity|]; split; [reflexivity|];
  split; [reflexivity|]; split; [reflexivity|];
  intros position block Hblock;
  first [solve [destruct position; discriminate] |
    destruct position as [|[|position]]; cbn in Hblock;
    first [discriminate | solve [destruct position; discriminate] |
      injection Hblock as <-; finite_field_block]].

Lemma every_source_field_block_has_its_exact_materialization : forall index,
  index < 26 ->
  Material.FieldsMaterialization 0 (List.length (fields (object_row index))) (chunk_base index)
    (fields (object_row index)) (projections (object_row index)) (mapped_fields index)
    (auxiliary_nodes index) (mapped_children index) (source_blocks index).
Proof.
  intros index Hindex.
  do 26 (destruct index as [|index]; [solve [finite_source_fields]|]).
  lia.
Qed.

Theorem every_common_source_has_its_exact_materialized_chunk : forall index source,
  nth_error objects index = Some source ->
  Material.SelectedNodeMaterialization context source (firstn index source_roots)
    (chunk_base index) (fst (source_chunk index)) (chunk_root index) (snd (source_chunk index)).
Proof.
  intros index source Hsource.
  assert (Hindex : index < 26).
  { change (index < List.length objects). apply nth_error_Some. rewrite Hsource. discriminate. }
  eapply Material.selected_node_materialization with
    (declaration := declaration (object_row index)) (projection := projection (object_row index))
    (mapped_fields := mapped_fields index) (auxiliaries := auxiliary_nodes index)
    (children := mapped_children index) (blocks := source_blocks index) (tokens := []) (segments := [])
    (main := main_node index) (observation := main_observation index).
  - do 26 (destruct index as [|index];
      [cbn in Hsource; injection Hsource as <-; select_physical_row|]). lia.
  - do 26 (destruct index as [|index];
      [cbn in Hsource; injection Hsource as <-; repeat split; reflexivity|]). lia.
  - do 26 (destruct index as [|index];
      [cbn in Hsource; injection Hsource as <-; repeat constructor; reflexivity|]). lia.
  - exact (every_source_field_block_has_its_exact_materialization index Hindex).
  - do 26 (destruct index as [|index];
      [cbn in Hsource; injection Hsource as <-; constructor|]). lia.
  - do 26 (destruct index as [|index];
      [cbn in Hsource; injection Hsource as <-; reflexivity|]). lia.
  - do 26 (destruct index as [|index]; [split; reflexivity|]). lia.
  - reflexivity.
  - do 26 (destruct index as [|index]; [reflexivity|]). lia.
  - do 26 (destruct index as [|index]; [reflexivity|]). lia.
Qed.

Ltac materialize_common_prefix count :=
  lazymatch count with
  | 0 => apply Arena.the_empty_existing_arena_has_empty_materialization
  | S ?previous =>
    change (Arena.ArenaMaterialization context
      (firstn previous objects ++ [nth previous objects (source_object 0 0 [])])
      (Arena.chunk_nodes (firstn previous source_chunks) ++ fst (source_chunk previous))
      (firstn previous source_roots ++ [chunk_root previous])
      (firstn previous source_chunks ++ [source_chunk previous])
      (Arena.chunk_observations (firstn previous source_chunks) ++ snd (source_chunk previous)));
    eapply Arena.one_materialized_source_appends_one_arena_chunk;
      [materialize_common_prefix previous |
        change (Material.SelectedNodeMaterialization context
          (nth previous objects (source_object 0 0 [])) (firstn previous source_roots)
          (chunk_base previous) (fst (source_chunk previous)) (chunk_root previous)
          (snd (source_chunk previous)));
        apply every_common_source_has_its_exact_materialized_chunk; reflexivity]
  end.

Theorem the_common_source_has_its_exact_concrete_arena :
  Arena.ArenaMaterialization context objects emitted_nodes source_roots source_chunks concrete_nodes.
Proof. materialize_common_prefix 26. Qed.

Definition graph_entries : list (nat * list nat) :=
  [(0, []); (1, []); (2, []); (13, []); (14, []); (27, []); (28, []); (29, []);
   (31, []); (12, [8]); (3, [9]); (4, [9]); (15, [9]); (32, []);
   (19, [13;12]); (5, [13;10]); (5, [13;11]); (6, [0;2]); (6, [1;2]);
   (16, [3;2]); (17, [14]); (18, [8]); (23, [13;21]); (30, [22]);
   (33, []); (12, [24]); (3, [25]); (7, [26;10]); (8, [13;27])].
Definition node_classes :=
  [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;13;15;13;16;17;18;19;20;8;21;13;22;23;24;25;26;27;13;28].
Definition graph := EG.mkEGraph Member.identity_union_find (fun class =>
  match nth_error graph_entries class with Some entry => [entry] | None => [] end).
Definition graph_head symbol :=
  if symbol <? 31 then Some (N.of_nat symbol, []) else
  match symbol with
  | 31 => Some (fst (fst bound_observation))
  | 32 => Some (fst (fst scope_observation))
  | 33 => Some (fst (fst free_observation))
  | _ => None
  end.
Definition graph_entry class := nth class graph_entries (0, []).
Definition LoadedAt := @Head.LoadedAt nat Nat.compare (fun _ class => class) graph_head concrete_nodes.

Ltac finite_loaded_node position output :=
  exists (nth position concrete_nodes (main_observation 0)), graph,
    (firstn position node_classes), (skipn position node_classes),
    (snd (graph_entry output)), (snd (graph_entry output)), (fst (graph_entry output));
  split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
  split; [repeat constructor; reflexivity|];
  split; [constructor|]; split; [reflexivity|];
  apply Member.an_exact_stored_node_supplies_membership; cbn; now left.

Theorem every_emitted_position_has_its_exact_shared_graph_node : forall position output,
  nth_error node_classes position = Some output -> LoadedAt graph node_classes position output.
Proof.
  intros position output Hclass.
  do 34 (destruct position as [|position];
    [cbn in Hclass; injection Hclass as <-;
      match goal with |- LoadedAt _ _ ?index ?class => finite_loaded_node index class end|]).
  destruct position; discriminate.
Qed.

Theorem every_common_source_has_its_exact_physical_head : forall index source,
  nth_error objects index = Some source ->
  exists output,
    Head.SourceHeadAt Nat.compare (fun _ class => class) graph_head concrete_nodes
      context objects source_roots source_chunks emitted_nodes graph node_classes index source output.
Proof.
  intros index source Hsource.
  assert (Hindex : index < 26).
  { change (index < List.length objects). apply nth_error_Some. rewrite Hsource. discriminate. }
  destruct (Head.each_canonical_source_selects_its_materialized_main_node
    _ _ _ _ _ _ _ _ _ _ the_common_source_has_its_exact_concrete_arena Hsource)
    as (chunk & root & row & selected & tokens & segments & main & observed &
      Hchunk & Hroot & Hmain & Hobserved & Hrow & Hheader & Hpayload & Hnode).
  assert (Hclass : nth_error node_classes root = Some (nth root node_classes 0)).
  { do 26 (destruct index as [|index]; [cbn in Hroot; injection Hroot as <-; reflexivity|]). lia. }
  exists (nth root node_classes 0), root, main, observed.
  split; [exact Hsource|]; split; [exact Hroot|]; split.
  - unfold Head.source_class. now rewrite Hroot.
  - split; [exact Hmain|]; split; [exact Hobserved|]; split.
    + exists row, selected. split; [exact Hrow|]; split; [exact Hheader|].
      exists tokens, segments. split; assumption.
    + now apply every_emitted_position_has_its_exact_shared_graph_node.
Qed.

Theorem every_common_source_has_complete_structural_adoption : forall root source frames,
  nth_error objects root = Some source ->
  (forall tag, source_scope root = Some tag -> frames = []) ->
  exists typed output,
    Adopt.StructuralAdoptionAt Nat.compare (fun _ class => class) graph_head concrete_nodes
      ET.control_owner ET.control_owner context context objects codecs category_sorts sorts
      limits frames ambient (source_binders root) source_roots source_chunks emitted_nodes graph node_classes
      root source (declaration (fst source)) (projection (fst source)) typed output.
Proof.
  intros root source frames Hsource Hframes.
  destruct (every_common_source_has_complete_typed_field_admission root source frames Hsource Hframes)
    as [typed Htyped].
  destruct (every_common_source_has_its_exact_physical_head root source Hsource) as [output Hhead].
  exists typed, output. constructor; try reflexivity; assumption.
Qed.

Definition SourceReadbackAt := @Support.SourceReadbackAt nat unit nat nat nat unit unit (nat * bool)%type
  (fun _ => seq 0 6) category_name (fun cat => cat) roster roster kind label
  (fun row => row) ordinal (fun row => Some row) grammar_category production_lookup
  generated_constructor qualified (fun _ _ row => Some (fields row)) (fun _ _ _ => Some None)
  (fun _ => signature) (fun _ => context) (fun _ => objects) (fun _ => codecs) (fun _ => category_sorts)
  (fun _ _ row => Some (plan row)) (fun _ => descriptors)
  raw_scope_names raw_fields prefix_fields field_action field_schema (fun _ => true)
  (fun _ => bindings) installed_signature installed_sort recorded_grammar_label
  (fun _ => parameter_store) (fun _ _ row => row) (fun _ _ row => slots row) slot_schema
  source_type source_name (fun _ => sort_name) resolve_sort (fun _ => theory_binders)
  (fun _ _ => None) (fun _ _ => false) (fun _ _ => None) (fun _ _ => None)
  (fun _ _ => []) (fun _ _ => None) (fun _ _ => None) (fun _ _ _ => None)
  (fun _ => "integrated"%string) (fun _ _ => None) (fun _ => value_context) (fun _ _ => None)
  nat authored (fun _ _ => 0) implicit_callback variable_callback native_callback hol_callback
  raw_pair plain repeated (fun _ cat => cat) (fun _ => [1; 2]) admitted_domain
  limits 8 ambient ambient_lookup (fun _ => ambient_carriers) tt nat Nat.compare (fun _ class => class) graph_head theory.

Definition retained_roots := [3;4;5;6;7;11;17;18;0;1;2;8;9;10;12;13;14;15;16;19;20;21;22;23;24;25].
Definition retained_root handle := nth handle retained_roots 0.
Definition retained_frames handle :=
  match handle with
  | 5 | 11 | 12 | 13 => [Scope.frame 1 [name_x]]
  | 19 => [Scope.frame 2 [evidence_parameter]]
  | 24 => [Scope.frame 1 [local_name]]
  | _ => []
  end.
Definition retained_values :=
  [F.Node 90 []; F.Node 91 []; F.Node 92 []; F.Node 93 []; F.Node 94 []; open_evidence;
   F.Node 96 [F.Node 90 []; F.Node 59 []]; F.Node 97 [scope_family];
   F.Node 57 []; F.Node 58 []; F.Node 59 []; F.Bound name_x;
   open_process 3; open_process 5; scope_family; new_process 3; new_process 5;
   F.Node 20 [F.Node 57 []; F.Node 59 []]; F.Node 20 [F.Node 58 []; F.Node 59 []];
   F.Bound evidence_parameter; identity; wrapper; F.Bound name_y; ambient_process;
   captured_body; captured_function].
Definition retained_value handle := nth handle retained_values (F.Node 0 []).
Definition retained_sort handle := nth handle
  [20;20;21;21;22;20;20;20;10;10;10;11;10;10;41;10;10;10;10;20;40;30;11;10;10;42] 0.
Definition retained_class handle := nth (chunk_root (retained_root handle)) node_classes 0.
Definition retained_symbolic (_ : unit) := symbolic.
Definition retained_object (_ : unit) handle :=
  if handle <? 26 then Some
    (ET.control_owner, retained_root handle, retained_frames handle, retained_sort handle,
     graph, retained_class handle, source_roots, source_chunks, emitted_nodes, node_classes,
     concrete_nodes, source_binders (retained_root handle)) else None.

Definition retained_row handle path physical_root field entry location view quote_root
    arena activation environment term slot binding_position : @Support.ValueReadback nat :=
  {| Support.value_retained := handle; Support.value_path := path;
     Support.value_root := physical_root; Support.value_field := field; Support.value_entry := entry;
     Support.value_location := location; Support.value_view := view; Support.value_quote_root := quote_root;
     Support.value_arena := arena; Support.value_activation := activation;
     Support.value_environment := environment; Support.value_term := term;
     Support.value_slot := slot; Support.value_binding_position := binding_position;
     Support.value_source := nth handle shared_symbolic_values (S.K.LogicApplication 0 []);
     Support.value_observed := retained_value handle; Support.value_owner := ET.control_owner;
     Support.value_object_root := retained_root handle; Support.value_object_frames := retained_frames handle;
     Support.value_expected_sort := retained_sort handle; Support.value_object_graph := graph;
     Support.value_object_class := retained_class handle; Support.value_source_roots := source_roots;
     Support.value_source_chunks := source_chunks; Support.value_emitted := emitted_nodes;
     Support.value_classes := node_classes; Support.value_concrete := concrete_nodes;
     Support.value_binder_roster := source_binders (retained_root handle) |}.

Theorem every_retained_handle_keeps_its_actual_recursive_source_value : forall handle,
  handle < 26 ->
  ValueAt tt (retained_frames handle) (retained_root handle) (retained_value handle) (retained_sort handle).
Proof.
  intros handle Hhandle.
  do 26 (destruct handle as [|handle];
    [solve [first
      [exact (the_common_constants_have_recursive_source_readback 0 ltac:(lia))
      |exact (the_common_constants_have_recursive_source_readback 1 ltac:(lia))
      |exact (the_common_constants_have_recursive_source_readback 2 ltac:(lia))
      |exact (the_common_constants_have_recursive_source_readback 3 ltac:(lia))
      |exact (the_common_constants_have_recursive_source_readback 4 ltac:(lia))
      |exact (the_common_constants_have_recursive_source_readback 5 ltac:(lia))
      |exact (the_common_constants_have_recursive_source_readback 6 ltac:(lia))
      |exact (the_common_constants_have_recursive_source_readback 7 ltac:(lia))
      |exact (the_common_source_variables_have_recursive_readback ScopeName)
      |exact (the_common_source_variables_have_recursive_readback EvidenceParameter)
      |exact (the_common_source_variables_have_recursive_readback AmbientName)
      |exact (the_common_name_constructors_have_recursive_source_readback UseScopedName ltac:(cbn; tauto))
      |exact (the_common_name_constructors_have_recursive_source_readback OtherScopedName ltac:(cbn; tauto))
      |exact (the_common_name_constructors_have_recursive_source_readback NameEvidence ltac:(cbn; tauto))
      |exact (the_common_name_constructors_have_recursive_source_readback UseAmbientName ltac:(cbn; tauto))
      |exact (the_common_binary_sources_have_recursive_readback AppSource)
      |exact (the_common_binary_sources_have_recursive_readback AppTarget)
      |exact (the_common_binary_sources_have_recursive_readback FstEvidence)
      |exact (the_common_binary_sources_have_recursive_readback CapturedParallel)
      |exact the_name_dependent_evidence_family_has_recursive_source_readback
      |exact the_stored_identity_has_complete_recursive_source_readback
      |exact (proj1 the_family_and_identity_are_stored_through_the_existing_function_field_path)
      |exact (proj2 the_family_and_identity_are_stored_through_the_existing_function_field_path)
      |exact (the_new_source_and_target_keep_the_actual_bound_bodies false)
      |exact (the_new_source_and_target_keep_the_actual_bound_bodies true)
      |exact the_freshness_function_retains_its_captured_ambient_name]]|]).
  lia.
Qed.

Theorem every_retained_row_has_complete_source_readback :
  forall handle path physical_root field entry location view quote_root arena activation environment term slot binding_position,
  handle < 26 ->
  SourceReadbackAt (retained_row handle path physical_root field entry location view quote_root
    arena activation environment term slot binding_position).
Proof.
  intros handle path physical_root field entry location view quote_root arena activation environment term slot binding_position Hhandle.
  unfold SourceReadbackAt, Support.SourceReadbackAt.
  split; [reflexivity|]; split; [reflexivity|]; split.
  - exact (every_retained_handle_keeps_its_actual_recursive_source_value handle Hhandle).
  - assert (Hsource : nth_error objects (retained_root handle) =
        Some (nth (retained_root handle) objects (source_object 0 0 []))).
    { do 26 (destruct handle as [|handle]; [reflexivity|]). lia. }
    assert (Hframes : forall tag, source_scope (retained_root handle) = Some tag -> retained_frames handle = []).
    { do 26 (destruct handle as [|handle]; [intros tag Htag; cbn in Htag; try discriminate; reflexivity|]). lia. }
    destruct (every_common_source_has_complete_structural_adoption
      (retained_root handle) _ (retained_frames handle) Hsource Hframes) as [typed [output Hadoption]].
    assert (Houtput : output = retained_class handle).
    { destruct Hadoption as [_ _ _ [machine [main [observed [_ [_ [Hclass _]]]]]]].
      unfold Head.source_class in Hclass.
      do 26 (destruct handle as [|handle]; [cbn in Hclass; injection Hclass as <-; reflexivity|]). lia. }
    subst output. do 3 eexists. exists typed. exact Hadoption.
Qed.

Theorem every_retained_row_keeps_its_joint_getter_observations :
  forall handle path physical_root field entry location view quote_root arena activation environment term slot binding_position,
  handle < 26 ->
  (match term with
   | Some root => exists node, nth_error (S.terms arena) root = Some node /\ S.node_sort node = retained_sort handle
   | None => True end) ->
  Support.JointReadbackAt tt retained_symbolic retained_object
    (retained_row handle path physical_root field entry location view quote_root
      arena activation environment term slot binding_position).
Proof.
  intros handle path physical_root field entry location view quote_root arena activation environment term slot binding_position Hhandle Hterm.
  split.
  - do 26 (destruct handle as [|handle]; [reflexivity|]). lia.
  - split; [|exact Hterm]. cbn [Support.value_retained retained_row].
    unfold retained_object. apply Nat.ltb_lt in Hhandle.
    rewrite Hhandle. reflexivity.
Qed.

Definition empty_call_arena : S.Arena :=
  {| S.variables := []; S.terms := []; S.premises := []; S.premise_roots := [] |}.
Definition call_row handle := retained_row handle [] 0 0 0
  (Support.GoalsContext empty_call_arena 0 [] []) (E.GoalsView E.goals_nil)
  0 empty_call_arena 0 [] None None None.
Definition call_values (_ : unit) parent := if Nat.eqb parent 21 then [identity] else [].
Definition call_child (_ : unit) parent position :=
  match nth_error objects parent with
  | Some source =>
    match nth_error (Object.node_fields (snd source)) position with
    | Some (Object.ChildRef child) => Some child | _ => None end
  | None => None
  end.
Definition StoredCallAt := @P14.StoredCallAt unit unit nat tt
  (fun _ => ET.control_owner) (fun _ => sorts)
  (fun _ parent => leaves (object_row parent)) (fun _ parent => slots (object_row parent))
  call_values (fun source parent => map (@Some F.Value) (call_values source parent))
  (fun _ parent => domain (object_row parent)) call_child (fun _ _ => [])
  (fun _ => tt) (fun _ => 21) (fun _ => 0) (fun _ => 0)
  (fun _ => Some 20) (fun _ => [0]) (fun _ => Some 0) (fun _ => false)
  (fun _ => Some (20, false, [evidence_parameter], F.Bound evidence_parameter)).

Theorem the_identity_call_uses_the_original_stored_function_contract :
  StoredCallAt tt 21 0 0 (call_row 20) [call_row 0] (call_row 0)
    [evidence_parameter] (F.Bound evidence_parameter) 40 20 20.
Proof.
  constructor; try reflexivity.
  - change (Args.ConsistentArgumentValues (leaves 30) (slots 30)
      [identity] (map (@Some F.Value) [identity])).
    apply every_authored_argument_roster_has_its_exact_storage_values; [cbn; tauto|reflexivity].
  - unfold Args.ArgumentAssociation. do 2 eexists. repeat split; reflexivity.
  - repeat constructor.
  - eapply RewriteStoredFunctionSafety.Roster.InstantiateInsert with (scope := 0) (slot := 0)
      (selected_binding := evidence_parameter).
    + apply RewriteStoredFunctionSafety.Roster.selected_slot_has_exact_coordinates.
      * repeat constructor; cbn; tauto.
      * unfold RewriteStoredFunctionSafety.Roster.frames_avoid. cbn; tauto.
      * reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
Qed.

Theorem the_identity_call_rows_use_the_same_source_and_retained_handles :
  Forall (fun row => SourceReadbackAt row /\
    Support.JointReadbackAt tt retained_symbolic retained_object row)
    [call_row 20; call_row 0].
Proof.
  constructor; [|constructor; [|constructor]].
  all: split.
  all: first
    [apply every_retained_row_has_complete_source_readback; lia
    |apply every_retained_row_keeps_its_joint_getter_observations; [lia|exact I]].
Qed.

Definition selected_child tag :=
  match tag with ScopeStep => NameStep | _ => Existing P13.First end.
Definition local_activation tag :=
  match tag with Existing _ => 0 | NameStep => 10 | FstStep => 20 | ScopeStep => 30 end.
Definition initial_environment tag :=
  match tag with Existing _ => [] | NameStep => name_environment
  | FstStep => fst_initial | ScopeStep => scope_initial end.
Definition final_environment tag :=
  match tag with Existing _ => [] | NameStep => name_environment
  | FstStep => fst_final | ScopeStep => scope_final end.
Definition ordered_children tag :=
  match witness tag with E.rule_witness _ _ _ _ _ _ _ _ children => children end.
Definition part_path part := nth part [[]; [8]; [8;3;0]; [8;3;0;8]; [8;4]] [].
Definition part_view tag part :=
  match part with
  | 0 => E.RuleView (witness tag)
  | 1 => E.OrderedView (ordered_children tag)
  | 2 => E.RuleView (witness (selected_child tag))
  | 3 => E.OrderedView (ordered_children (selected_child tag))
  | _ => E.OrderedView (E.ordered_nil (final_environment tag))
  end.
Definition part_context tag part :=
  match part with
  | 0 => Support.rule_context (witness tag)
  | 1 => Support.OrderedContext (S.RewriteRef (rule_index tag)) (rule_program tag)
      (local_activation tag) (S.premise_roots (S.rule_arena (rule_program tag)))
      (initial_environment tag) (final_environment tag)
  | 2 => Support.rule_context (witness (selected_child tag))
  | 3 => Support.OrderedContext (S.RewriteRef (rule_index (selected_child tag)))
      (rule_program (selected_child tag)) (local_activation (selected_child tag)) []
      (initial_environment (selected_child tag)) (final_environment (selected_child tag))
  | _ => Support.OrderedContext (S.RewriteRef (rule_index tag)) (rule_program tag)
      (local_activation tag) [] (final_environment tag) (final_environment tag)
  end.
Definition occurrence_specs tag : list (nat * nat * nat * nat) :=
  match tag with
  | Existing P13.First => [(0,3,0,8); (0,6,0,9)]
  | Existing P13.Second => [(0,3,0,9); (0,6,0,10)]
  | Existing P13.Prefer => [(0,3,0,0); (0,6,0,1)]
  | Existing P13.Back => [(0,3,0,1); (0,6,0,0)]
  | Existing P13.Higher => [(0,3,0,2); (0,6,0,3)]
  | NameStep => [(0,3,0,12); (0,6,0,13); (0,4,0,11); (0,5,0,11); (1,0,0,11)]
  | FstStep => [(0,3,0,17); (0,6,0,18); (0,4,0,8); (0,4,1,10);
      (0,5,0,9); (0,5,1,8); (0,5,2,10); (1,1,0,8); (1,1,1,10);
      (1,2,0,9); (1,2,1,8); (1,2,2,10); (2,3,0,8); (2,6,0,9);
      (4,0,0,9); (4,0,1,8); (4,0,2,10)]
  | ScopeStep => [(0,3,0,15); (0,6,0,16); (0,4,0,12); (0,4,1,11);
      (0,5,0,13); (0,5,1,12); (0,5,2,11); (1,1,0,12); (1,1,1,11);
      (1,2,0,13); (1,2,1,12); (1,2,2,11); (2,3,0,12); (2,6,0,13);
      (2,4,0,11); (2,5,0,11); (3,0,0,11); (4,0,0,13); (4,0,1,12); (4,0,2,11)]
  end.
Definition spec_part (spec : nat * nat * nat * nat) := fst (fst (fst spec)).
Definition spec_field (spec : nat * nat * nat * nat) := snd (fst (fst spec)).
Definition spec_entry (spec : nat * nat * nat * nat) := snd (fst spec).
Definition spec_handle (spec : nat * nat * nat * nat) := snd spec.
Definition spec_symbolic spec := nth (spec_handle spec) shared_symbolic_values (S.K.LogicApplication 0 []).

Ltac finite_value_coordinate :=
  lazymatch goal with
  | |- Support.ValueCoordinateAt ?view ?index ?path ?field ?entry ?value =>
    let actual_path := eval cbv in path in
    lazymatch actual_path with
    | [] =>
      let slice := eval cbv in (Support.local_value_slice view field) in
      lazymatch slice with Some (?offset, ?local_values) =>
        change (Support.ValueCoordinateAt view (offset + entry) [] field entry value);
        eapply Support.coordinate_local with (values := local_values); reflexivity
      end
    | ?child_field :: ?rest =>
      let slice := eval cbv in (Support.child_value_slice view child_field) in
      lazymatch slice with Some (?offset, ?child_view) =>
        let child_index := eval compute in (index - offset) in
        change (Support.ValueCoordinateAt view (offset + child_index) (child_field :: rest) field entry value);
        eapply Support.coordinate_child with (child := child_view); [reflexivity|finite_value_coordinate]
      end
    end
  end.

Theorem all_witness_occurrences_keep_their_exact_value_coordinates : forall tag index spec,
  nth_error (occurrence_specs tag) index = Some spec ->
  Support.ValueCoordinateAt (E.RuleView (witness tag)) index (part_path (spec_part spec))
    (spec_field spec) (spec_entry spec) (spec_symbolic spec).
Proof.
  intros [[]| | |] index spec Hspec.
  all: do 20 (destruct index as [|index];
    [cbn in Hspec; try discriminate; injection Hspec as <-; finite_value_coordinate|]).
  all: destruct index; discriminate.
Qed.

Theorem the_occurrence_rosters_cover_every_retained_value_in_order : forall tag,
  map spec_symbolic (occurrence_specs tag) = E.rule_values (witness tag).
Proof. intros [[]| | |]; reflexivity. Qed.

Theorem every_occurrence_uses_a_registered_retained_handle : forall tag spec,
  In spec (occurrence_specs tag) -> spec_handle spec < 26.
Proof.
  intros [[]| | |] spec Hspec; cbn in Hspec;
    repeat destruct Hspec as [<-|Hspec]; try contradiction; cbn; lia.
Qed.

Theorem every_occurrence_has_its_exact_located_path : forall tag spec,
  In spec (occurrence_specs tag) ->
  Support.LocatedPath theory (Support.rule_context (witness tag)) (E.RuleView (witness tag))
    (part_path (spec_part spec)) (part_context tag (spec_part spec)) (part_view tag (spec_part spec)).
Proof.
  intros [[]| | |] spec Hspec; cbn in Hspec;
    repeat destruct Hspec as [<-|Hspec]; try contradiction.
  all: repeat first [apply Support.located_here |
    eapply Support.located_child; [reflexivity|]].
Qed.

Definition available_parts tag :=
  match tag with FstStep | ScopeStep => [0;1;2;3;4] | _ => [0;1] end.

Ltac finite_physical_path :=
  lazymatch goal with
  | |- Support.ReadbackPath _ _ _ _ _ ?path _ _ =>
    let actual_path := eval cbv in path in
    lazymatch actual_path with
    | [] => apply Support.path_here; cbn [Support.ReadbackAt]; assumption
    | ?position :: ?rest =>
      eapply Support.path_child;
      [cbn [Support.ReadbackAt]; eassumption
      |lazymatch position with
        | 8 => apply E.rule_child
        | 3 => apply E.ordered_child
        | 0 => apply E.transition_child
        | 4 => apply E.ordered_rest
        end
      |reflexivity
      |eassumption
      |reflexivity
      |finite_physical_path]
    end
  end.

Theorem every_common_witness_has_its_outer_and_nested_physical_parts : forall tag arena root,
  Rep.RuleAt ET.control_codecs ET.control_layouts arena root (witness tag) ->
  exists roots,
    (forall part, In part (available_parts tag) ->
      Support.ReadbackPath ET.control_codecs ET.control_layouts arena root
        (E.RuleView (witness tag)) (part_path part) (nth part roots root) (part_view tag part)) /\
    (tag = FstStep \/ tag = ScopeStep ->
      forall part, In part (available_parts (selected_child tag)) ->
      Support.ReadbackPath ET.control_codecs ET.control_layouts arena (nth 2 roots root)
        (E.RuleView (witness (selected_child tag))) (part_path part)
        (nth (if Nat.eqb part 0 then 2 else 3) roots root) (part_view (selected_child tag) part)).
Proof.
  intros tag arena root Hread.
  destruct tag as [[]| | |].
  all: inversion Hread as [found owner_root reference_root activation_root input_root initial_root final_root
    output_root grade_root children_root owner reference activation input initial final output grade children
    Hnode Howner Hreference Hactivation Hinput Hinitial Hfinal Houtput Hgrade Hchildren]; subst.
  1-6: exists [root; children_root]; split;
    [intros part Hpart; cbn in Hpart; destruct Hpart as [<-|[<-|[]]]; finite_physical_path
    |intros [Hkind|Hkind]; discriminate].
  all: inversion Hchildren as [|found premise_root initial_root' middle_root transition_root tail_root
    premise initial middle child rest Hordered Hpremise Hinitial' Hmiddle Htransition Htail]; subst.
  all: inversion Htransition as [|found child_root child Htransition_node Hchild| | | |]; subst.
  all: inversion Hchild as [found child_owner_root child_reference_root child_activation_root
    child_input_root child_initial_root child_final_root child_output_root child_grade_root child_children_root
    child_owner child_reference child_activation child_input child_initial child_final child_output child_grade child_children
    Hchild_node Hchild_owner Hchild_reference Hchild_activation Hchild_input Hchild_initial Hchild_final
    Hchild_output Hchild_grade Hchild_children]; subst.
  all: exists [root; children_root; child_root; child_children_root; tail_root].
  all: split;
    [intros part Hpart; cbn in Hpart;
      repeat destruct Hpart as [<-|Hpart]; try contradiction; finite_physical_path
    |intros _ part Hpart; cbn in Hpart;
      destruct Hpart as [<-|[<-|[]]]; finite_physical_path].
Qed.

Theorem every_common_witness_has_all_its_physical_parts : forall tag arena root,
  Rep.RuleAt ET.control_codecs ET.control_layouts arena root (witness tag) ->
  exists roots, forall part, In part (available_parts tag) ->
    Support.ReadbackPath ET.control_codecs ET.control_layouts arena root
      (E.RuleView (witness tag)) (part_path part) (nth part roots root) (part_view tag part).
Proof.
  intros tag arena root Hread.
  destruct (every_common_witness_has_its_outer_and_nested_physical_parts tag arena root Hread)
    as [roots [Hpaths _]].
  exists roots. exact Hpaths.
Qed.

Theorem every_occurrence_selects_an_available_physical_part : forall tag spec,
  In spec (occurrence_specs tag) -> In (spec_part spec) (available_parts tag).
Proof.
  intros [[]| | |] spec Hspec; cbn in Hspec;
    repeat destruct Hspec as [<-|Hspec]; try contradiction; cbn; tauto.
Qed.

Definition spec_rule tag spec :=
  match spec_part spec with 2 | 3 => selected_child tag | _ => tag end.
Definition spec_environment tag spec :=
  match spec_part spec with
  | 0 | 2 =>
    match spec_field spec with 3 | 4 => initial_environment (spec_rule tag spec)
    | _ => final_environment (spec_rule tag spec) end
  | 1 =>
    match spec_field spec with 1 => initial_environment tag | _ => final_environment tag end
  | 3 => final_environment (selected_child tag)
  | _ => final_environment tag
  end.
Definition spec_term tag spec :=
  match spec_part spec, spec_field spec with
  | 0, 3 | 2, 3 => Some (S.rule_left (rule_program (spec_rule tag spec)))
  | 0, 6 | 2, 6 => Some (S.rule_right (rule_program (spec_rule tag spec)))
  | _, _ => None
  end.
Definition spec_slot tag spec :=
  match spec_term tag spec with
  | Some _ => None
  | None => option_map fst (nth_error (spec_environment tag spec) (spec_entry spec))
  end.
Definition spec_binding_position tag spec :=
  match spec_term tag spec with Some _ => None | None => Some (spec_entry spec) end.
Definition occurrence_row tag spec physical_root quote_root :=
  retained_row (spec_handle spec) (part_path (spec_part spec)) physical_root
    (spec_field spec) (spec_entry spec) (part_context tag (spec_part spec))
    (part_view tag (spec_part spec)) quote_root (S.rule_arena (rule_program (spec_rule tag spec)))
    (local_activation (spec_rule tag spec)) (spec_environment tag spec)
    (spec_term tag spec) (spec_slot tag spec) (spec_binding_position tag spec).

Theorem every_occurrence_keeps_its_exact_source_call : forall tag spec physical_root quote_root,
  In spec (occurrence_specs tag) ->
  Support.LocalCallAt observations theory (occurrence_row tag spec physical_root quote_root).
Proof.
  intros [[]| | |] spec physical_root quote_root Hspec; cbn in Hspec;
    repeat destruct Hspec as [<-|Hspec]; try contradiction.
  all: unfold Support.LocalCallAt, occurrence_row; cbn.
  all: repeat split; try reflexivity.
  all: try (eexists; split; [reflexivity|]).
  all: unfold Support.TermCallAt, Support.StoredEntryCallAt, Support.CallFrameAt;
    cbn; repeat split; try reflexivity.
  all: try (eexists; split; reflexivity).
  all: cbn; tauto.
Qed.

Theorem every_occurrence_term_has_its_registered_sort : forall tag spec,
  In spec (occurrence_specs tag) ->
  match spec_term tag spec with
  | Some root => exists node,
    nth_error (S.terms (S.rule_arena (rule_program (spec_rule tag spec)))) root = Some node /\
    S.node_sort node = retained_sort (spec_handle spec)
  | None => True
  end.
Proof.
  intros [[]| | |] spec Hspec; cbn in Hspec;
    repeat destruct Hspec as [<-|Hspec]; try contradiction.
  all: cbn; try exact I; eexists; split; reflexivity.
Qed.

Theorem every_occurrence_keeps_joint_and_recursive_source_readback :
  forall tag spec physical_root quote_root,
  In spec (occurrence_specs tag) ->
  Support.JointReadbackAt tt retained_symbolic retained_object
    (occurrence_row tag spec physical_root quote_root) /\
  SourceReadbackAt (occurrence_row tag spec physical_root quote_root).
Proof.
  intros tag spec physical_root quote_root Hspec.
  pose proof (every_occurrence_uses_a_registered_retained_handle tag spec Hspec) as Hhandle.
  split.
  - apply every_retained_row_keeps_its_joint_getter_observations; [exact Hhandle|].
    exact (every_occurrence_term_has_its_registered_sort tag spec Hspec).
  - apply every_retained_row_has_complete_source_readback. exact Hhandle.
Qed.

Theorem every_occurrence_has_its_exact_local_value_slice : forall tag spec,
  In spec (occurrence_specs tag) ->
  exists offset values,
    Support.local_value_slice (part_view tag (spec_part spec)) (spec_field spec) = Some (offset, values) /\
    nth_error values (spec_entry spec) = Some (spec_symbolic spec).
Proof.
  intros [[]| | |] spec Hspec; cbn in Hspec;
    repeat destruct Hspec as [<-|Hspec]; try contradiction.
  all: do 2 eexists; split; reflexivity.
Qed.

Theorem every_common_witness_has_complete_physical_value_roots_and_nested_paths : forall tag arena root,
  Rep.RuleAt ET.control_codecs ET.control_layouts arena root (witness tag) ->
  exists roots quote_roots,
    (forall part, In part (available_parts tag) ->
      Support.ReadbackPath ET.control_codecs ET.control_layouts arena root
        (E.RuleView (witness tag)) (part_path part) (nth part roots root) (part_view tag part)) /\
    Forall2 (fun spec quote_root =>
      Support.FieldValueAt ET.control_codecs ET.control_layouts arena
        (nth (spec_part spec) roots root) (spec_field spec) (spec_entry spec) quote_root (spec_symbolic spec))
      (occurrence_specs tag) quote_roots /\
    (tag = FstStep \/ tag = ScopeStep ->
      forall part, In part (available_parts (selected_child tag)) ->
      Support.ReadbackPath ET.control_codecs ET.control_layouts arena (nth 2 roots root)
        (E.RuleView (witness (selected_child tag))) (part_path part)
        (nth (if Nat.eqb part 0 then 2 else 3) roots root) (part_view (selected_child tag) part)).
Proof.
  intros tag arena root Hread.
  destruct (every_common_witness_has_its_outer_and_nested_physical_parts tag arena root Hread)
    as [roots [Hpaths Hnested]].
  assert (Hentries : forall specs, incl specs (occurrence_specs tag) ->
    exists quote_roots, Forall2 (fun spec quote_root =>
      Support.FieldValueAt ET.control_codecs ET.control_layouts arena
        (nth (spec_part spec) roots root) (spec_field spec) (spec_entry spec) quote_root (spec_symbolic spec))
      specs quote_roots).
  { intros specs. induction specs as [|spec rest IH]; intro Hin.
    - exists []; constructor.
    - assert (Hspec : In spec (occurrence_specs tag)) by (apply Hin; now left).
      destruct (IH ltac:(intros item Hitem; apply Hin; now right)) as [quote_roots Hrest].
      destruct (every_occurrence_has_its_exact_local_value_slice tag spec Hspec)
        as [offset [values [Hslice Hentry]]].
      pose proof (Hpaths (spec_part spec)
        (every_occurrence_selects_an_available_physical_part tag spec Hspec)) as Hpath.
      pose proof (Support.a_witness_path_retains_the_exact_final_readback _ _ _ _ _ _ _ _ Hpath) as Hlocal.
      destruct (Support.every_local_coordinate_has_its_exact_physical_field _ _ _ _ _ _ _ _ _ _
        Hlocal Hslice Hentry) as [quote_root Hfield].
      exists (quote_root :: quote_roots). constructor; assumption. }
  destruct (Hentries (occurrence_specs tag) (incl_refl _)) as [quote_roots Hfields].
  exists roots, quote_roots. split; [exact Hpaths|]. split; assumption.
Qed.

Theorem every_common_witness_has_complete_physical_value_roots : forall tag arena root,
  Rep.RuleAt ET.control_codecs ET.control_layouts arena root (witness tag) ->
  exists roots quote_roots,
    (forall part, In part (available_parts tag) ->
      Support.ReadbackPath ET.control_codecs ET.control_layouts arena root
        (E.RuleView (witness tag)) (part_path part) (nth part roots root) (part_view tag part)) /\
    Forall2 (fun spec quote_root =>
      Support.FieldValueAt ET.control_codecs ET.control_layouts arena
        (nth (spec_part spec) roots root) (spec_field spec) (spec_entry spec) quote_root (spec_symbolic spec))
      (occurrence_specs tag) quote_roots.
Proof.
  intros tag arena root Hread.
  destruct (every_common_witness_has_complete_physical_value_roots_and_nested_paths tag arena root Hread)
    as [roots [quote_roots [Hpaths [Hfields Hnested]]]].
  exists roots, quote_roots. split; assumption.
Qed.

Definition witness_rows tag roots root quote_roots :=
  map (fun pair => occurrence_row tag (fst pair) (nth (spec_part (fst pair)) roots root) (snd pair))
    (combine (occurrence_specs tag) quote_roots).
Definition witness_value_call (rows : RuleCase -> list (@Support.ValueReadback nat))
    (_ : unit) selected position :=
  match E.witness_reference selected with
  | S.RewriteRef index => match nth_error source_cases index with
      Some tag => nth_error (rows tag) position | None => None end
  | _ => None
  end.

Theorem the_common_value_call_selects_the_exact_witness_case : forall rows tag position,
  witness_value_call rows tt (witness tag) position = nth_error (rows tag) position.
Proof. intros rows [[]| | |] position; reflexivity. Qed.

Theorem witness_rows_preserve_both_rosters_and_their_indices : forall tag roots root quote_roots,
  List.length quote_roots = List.length (occurrence_specs tag) ->
  map (@Support.value_source nat) (witness_rows tag roots root quote_roots) = E.rule_values (witness tag) /\
  map (@Support.value_observed nat) (witness_rows tag roots root quote_roots) =
    map (fun spec => retained_value (spec_handle spec)) (occurrence_specs tag) /\
  forall position row, nth_error (witness_rows tag roots root quote_roots) position = Some row ->
    exists spec quote_root, nth_error (occurrence_specs tag) position = Some spec /\
      nth_error quote_roots position = Some quote_root /\
      row = occurrence_row tag spec (nth (spec_part spec) roots root) quote_root.
Proof.
  intros tag roots root quote_roots Hlength.
  assert (Hlist : forall specs quotes,
    List.length quotes = List.length specs ->
    let rows := map (fun pair => occurrence_row tag (fst pair)
      (nth (spec_part (fst pair)) roots root) (snd pair)) (combine specs quotes) in
    map (@Support.value_source nat) rows = map spec_symbolic specs /\
    map (@Support.value_observed nat) rows = map (fun spec => retained_value (spec_handle spec)) specs /\
    forall position row, nth_error rows position = Some row ->
      exists spec quote_root, nth_error specs position = Some spec /\
        nth_error quotes position = Some quote_root /\
        row = occurrence_row tag spec (nth (spec_part spec) roots root) quote_root).
  { intro specs. induction specs as [|spec specs IH]; intros [|quote quotes] Hlen; try discriminate.
    - split; [reflexivity|]. split; [reflexivity|]. intros [|position] row Hrow; discriminate.
    - injection Hlen as Hlen. destruct (IH quotes Hlen) as [Hsource [Hobserved Hindices]].
      split.
      + cbn. f_equal. exact Hsource.
      + split.
        * cbn. f_equal. exact Hobserved.
        * intros [|position] row Hrow.
          -- cbn in Hrow. injection Hrow as <-. exists spec, quote. repeat split; reflexivity.
          -- cbn in Hrow. destruct (Hindices position row Hrow)
               as [found [found_quote [Hspec [Hquote Hsame]]]].
             exists found, found_quote. repeat split; assumption. }
  destruct (Hlist (occurrence_specs tag) quote_roots Hlength) as [Hsource Hrest].
  split; [|exact Hrest]. rewrite <- the_occurrence_rosters_cover_every_retained_value_in_order. exact Hsource.
Qed.

Definition EvidenceSupportAt arena root rows := @Support.EvidenceSupportAt nat unit nat nat nat unit unit (nat * bool)%type
  (fun _ => seq 0 6) category_name (fun cat => cat) roster roster kind label
  (fun row => row) ordinal (fun row => Some row) grammar_category production_lookup
  generated_constructor qualified (fun _ _ row => Some (fields row)) (fun _ _ _ => Some None)
  (fun _ => signature) (fun _ => context) (fun _ => objects) (fun _ => codecs) (fun _ => category_sorts)
  (fun _ _ row => Some (plan row)) (fun _ => descriptors)
  raw_scope_names raw_fields prefix_fields field_action field_schema (fun _ => true)
  (fun _ => bindings) installed_signature installed_sort recorded_grammar_label
  (fun _ => parameter_store) (fun _ _ row => row) (fun _ _ row => slots row) slot_schema
  source_type source_name (fun _ => sort_name) resolve_sort (fun _ => theory_binders)
  (fun _ _ => None) (fun _ _ => false) (fun _ _ => None) (fun _ _ => None)
  (fun _ _ => []) (fun _ _ => None) (fun _ _ => None) (fun _ _ _ => None)
  (fun _ => "integrated"%string) (fun _ _ => None) (fun _ => value_context) (fun _ _ => None)
  nat authored (fun _ _ => 0) implicit_callback variable_callback native_callback hol_callback
  raw_pair plain repeated (fun _ cat => cat) (fun _ => [1; 2]) admitted_domain
  limits 8 ambient ambient_lookup (fun _ => ambient_carriers) tt nat Nat.compare (fun _ class => class) graph_head meaning observations theory
  ET.control_codecs ET.control_layouts [50] arena root (witness_value_call rows)
  retained_symbolic retained_object (fun _ _ => None).

Theorem the_common_witnesses_have_no_guard_occurrences :
  forall tag arena root path target payload commitment,
  ~ Support.GuardOccurrenceAt ET.control_codecs ET.control_layouts arena root
    (witness tag) path target payload commitment.
Proof.
  intros [[]| | |] arena root path target payload commitment Hpath.
  all: unfold Support.GuardOccurrenceAt in Hpath.
  all: repeat match goal with
    | H : E.ChildWitness _ _ |- _ => inversion H; clear H; subst
    | H : Support.ReadbackPath _ _ _ _ _ _ _ _ |- _ => inversion H; clear H; subst
    end.
Qed.

Definition witness_dependencies tag :=
  match tag with NameStep => repeat 31 5 | ScopeStep => repeat 31 18 | _ => [] end.

Theorem assembled_rows_have_complete_evidence_support :
  forall tag arena root roots quote_roots rows,
  EncodedAt tag (arena, root) ->
  (forall part, In part (available_parts tag) ->
    Support.ReadbackPath ET.control_codecs ET.control_layouts arena root
      (E.RuleView (witness tag)) (part_path part) (nth part roots root) (part_view tag part)) ->
  Forall2 (fun spec quote_root =>
    Support.FieldValueAt ET.control_codecs ET.control_layouts arena
      (nth (spec_part spec) roots root) (spec_field spec) (spec_entry spec) quote_root (spec_symbolic spec))
    (occurrence_specs tag) quote_roots ->
  rows tag = witness_rows tag roots root quote_roots ->
  EvidenceSupportAt arena root rows (witness tag) (rows tag) [] (witness_dependencies tag).
Proof.
  intros tag arena root roots quote_roots rows Hencoded Hpaths Hfields Hrows.
  destruct Hencoded as [items [Hencoding [Hshape Hread]]].
  pose proof (RewriteEvidenceSupport.PE.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hfields) as Hlength.
  destruct (witness_rows_preserve_both_rosters_and_their_indices tag roots root quote_roots
    (eq_sym Hlength)) as [Hsymbolic [Hobserved Hindices]].
  unfold EvidenceSupportAt, Support.EvidenceSupportAt.
  split.
  - split; [apply the_shared_witnesses_have_valid_located_evidence|].
    split; [exact Hread|]. split; [exact ET.control_layouts_are_checked|exact Hshape].
  - split.
    + split; [rewrite Hrows; exact Hsymbolic|].
      intros position row Hrow.
      rewrite Hrows in Hrow.
      destruct (Hindices position row Hrow) as [spec [quote_root [Hspec [Hquote ->]]]].
      assert (Hin : In spec (occurrence_specs tag)) by (eapply nth_error_In; exact Hspec).
      pose proof (RewriteEvidenceSupport.PA.ordered_related_rosters_retain_both_lookups
        _ _ _ _ _ Hfields position spec quote_root Hspec Hquote) as Hfield.
      unfold Support.ValueReadbackAt.
      split.
      * rewrite the_common_value_call_selects_the_exact_witness_case, Hrows. exact Hrow.
      * split; [exact (all_witness_occurrences_keep_their_exact_value_coordinates tag position spec Hspec)|].
        split; [exact (every_occurrence_has_its_exact_located_path tag spec Hin)|].
        split; [apply Hpaths; apply every_occurrence_selects_an_available_physical_part; exact Hin|].
        split; [exact Hfield|].
        split; [exact (every_occurrence_has_its_exact_local_value_slice tag spec Hin)|].
        split; [exact (every_occurrence_keeps_its_exact_source_call tag spec _ _ Hin)|].
        exact (every_occurrence_keeps_joint_and_recursive_source_readback tag spec _ _ Hin).
    + split.
      * split; [constructor|]. intros path target payload commitment Hguard.
        exfalso. exact (the_common_witnesses_have_no_guard_occurrences
          tag arena root path target payload commitment Hguard).
      * cbn [map]. rewrite app_nil_r.
        unfold Support.value_support. rewrite <- map_map.
        rewrite Hrows, Hobserved. destruct tag as [[]| | |]; reflexivity.
Qed.

Theorem one_encoded_witness_has_complete_retained_rows : forall tag arena root,
  EncodedAt tag (arena, root) ->
  exists values, forall rows, rows tag = values ->
    EvidenceSupportAt arena root rows (witness tag) (rows tag) [] (witness_dependencies tag).
Proof.
  intros tag arena root Hencoded.
  pose proof Hencoded as [items [Hencoding [Hshape Hread]]].
  destruct (every_common_witness_has_complete_physical_value_roots tag arena root Hread)
    as [roots [quote_roots [Hpaths Hfields]]].
  exists (witness_rows tag roots root quote_roots).
  intros rows Hrows. eapply assembled_rows_have_complete_evidence_support; eassumption.
Qed.

Theorem all_shared_encoded_witnesses_have_one_complete_support_assignment :
  forall encoded, (forall tag, EncodedAt tag (encoded tag)) ->
  exists rows, forall tag,
    EvidenceSupportAt (fst (encoded tag)) (snd (encoded tag)) rows
      (witness tag) (rows tag) [] (witness_dependencies tag).
Proof.
  intros encoded Hexact.
  assert (Hone : forall tag, exists values, forall rows, rows tag = values ->
    EvidenceSupportAt (fst (encoded tag)) (snd (encoded tag)) rows
      (witness tag) (rows tag) [] (witness_dependencies tag)).
  { intro tag. apply one_encoded_witness_has_complete_retained_rows.
    replace (fst (encoded tag), snd (encoded tag)) with (encoded tag)
      by (destruct (encoded tag); reflexivity).
    exact (Hexact tag). }
  destruct (Hone (Existing P13.First)) as [first Hfirst].
  destruct (Hone (Existing P13.Second)) as [second Hsecond].
  destruct (Hone (Existing P13.Prefer)) as [prefer Hprefer].
  destruct (Hone (Existing P13.Back)) as [back Hback].
  destruct (Hone (Existing P13.Higher)) as [higher Hhigher].
  destruct (Hone NameStep) as [name Hname].
  destruct (Hone FstStep) as [fst Hfst].
  destruct (Hone ScopeStep) as [scope Hscope].
  exists (fun tag => match tag with
    | Existing P13.First => first | Existing P13.Second => second | Existing P13.Prefer => prefer
    | Existing P13.Back => back | Existing P13.Higher => higher
    | NameStep => name | FstStep => fst | ScopeStep => scope end).
  intros [[]| | |]; first
    [apply Hfirst | apply Hsecond | apply Hprefer | apply Hback | apply Hhigher |
     apply Hname | apply Hfst | apply Hscope]; reflexivity.
Qed.

End PhysicalSource.

Module CompleteEvidenceConnection.
Module RS := RewriteEvidenceSupport.RS.
Section SourceConnection.
Context {Retained : Type}.
Context {Source Category Variant Entry Grammar Bindings Field : Type}.
Variable categories : Source -> list Category.
Variable category_name : Category -> string.
Variable category_tag : Category -> nat.
Variable roster : Source -> Category -> list Variant.
Variable layout : Source -> Category -> list Entry.
Variable source_kind : Variant -> RS.B.SourceKind.
Variable variant_label : Variant -> string.
Variable entry_variant : Entry -> Variant.
Variable constructor_tag : Entry -> nat.
Variable accepted_discriminant : Entry -> option nat.
Variable grammar_category : Source -> string -> option nat.
Variable production_lookup : Source -> string -> string -> option (nat * nat).
Variable generated_constructor : Source -> Category -> Entry -> option nat.
Variable qualified_label : Source -> Category -> Variant -> RS.Bytes.Bytes.
Variable artifact_fields : Source -> Category -> Entry -> option (list RS.Q.SchemaView).
Variable artifact_payload : Source -> Category -> Entry -> option (option nat).
Variable signature : Source -> list RS.Q.SignatureRow.
Variable source_context : Source -> RS.Q.ProjectionContext Grammar Bindings.
Variable source_nodes : Source -> list RS.Q.SourceNode.
Variable source_codecs : Source -> RS.G.CodecEnvironment.
Variable category_sort : Source -> RS.O.CategorySorts.
Variable reconstruction_plan : Source -> Category -> Entry -> option RS.R.ConstructorPlan.
Variable descriptors : Source -> list RS.R.DispatchSlot.
Variable raw_scope_names : Variant -> option (string * string).
Variable raw_prefix_fields : Variant -> list Field.
Variable entry_prefix_fields : Entry -> list (nat * Field).
Variable source_field_action : Source -> Category -> Entry -> nat -> option RS.R.FieldPlan.
Variable source_field_schema : Source -> Category -> Entry -> nat -> option RS.Q.SchemaView.
Variable all_fields_invertible : Entry -> bool.
Variable installed_bindings : Source -> list RS.H.ConstructorBinding.
Variable installed_signature : Source -> nat -> option RS.E.AdmittedSignature.
Variable installed_sort : Source -> nat -> option (string * RS.E.AdmittedSortShape).
Variable recorded_grammar_label : Source -> nat -> option string.
Variable parameter_store : Source -> RS.Params.SourceStore.
Variable parameter_context : Source -> Category -> Entry -> nat.
Variable source_slots : Source -> Category -> Entry -> list RS.Args.Slot.
Variable source_slot_schema : Source -> Category -> Entry -> RS.Args.Slot -> RS.Q.SchemaView.
Variable source_type : Source -> nat -> RS.Types.SourceType.
Variable source_name : Source -> nat -> string.
Variable source_type_name : Source -> nat -> string.
Variable resolve_sort : Source -> string -> option nat.
Variable theory_binders : Source -> list RS.Args.TheoryBinderObservation.
Variable native_type : Source -> Category -> option string.
Variable boolean_atom_schema : Source -> nat -> bool.
Variable source_boolean : Source -> nat -> option bool.
Variable reflected_boolean_text : Source -> nat -> option string.
Variable reflected_children : Source -> nat -> list nat.
Variable reflected_owner : Source -> nat -> option S.SourceOwner.
Variable reflected_category : Source -> nat -> option nat.
Variable reflected_constructor : Source -> nat -> string -> option nat.
Variable installed_fingerprint : Source -> string.
Variable reflected_fingerprint : Source -> nat -> option string.
Variable value_context : Source -> RS.View.SourceContext.
Variable carrier_view : Source -> nat -> option RS.Native.LiteralCarrier.
Context {State : Type}.
Variable authored : Source -> Category -> list Variant.
Variable initial : Source -> Category -> State.
Variable implicit_callback : Source -> Category -> State -> bool * State.
Variable variable_callback : Source -> Category -> State -> Variant * State.
Variable native_callback : Source -> Category -> list Variant -> State -> option Variant * State.
Variable hol_callback : Source -> Category -> State -> list Variant * State.
Variable raw_pair : Variant -> option (nat * nat).
Variable plain_field sequence_field : nat -> Field.
Variable raw_result : Source -> Category -> nat.
Variable declared_domains : Source -> list nat.
Variable admitted_domain : Source -> Category -> nat -> bool.
Variable limits : RS.O.ScopeLimits.
Variable maximum_depth : nat.
Variable ambient : list RS.F.Binding.
Variable ambient_lookup : RS.O.AmbientLookup.
Variable ambient_carriers : Source -> RS.Scope.AmbientCarriers.

Variable source : Source.
Context {Key : Type}.
Variable compare_key : Key -> Key -> comparison.
Variable canonical_class_key : RS.EG.EGraph -> RS.EG.ClassId -> Key.
Variable graph_head : RS.EG.Symbol -> option RewriteInstalledValueAdoption.B.OperatorObservation.

Variable meaning : S.PrimitiveMeaning.
Variable observations : S.PrimitiveObservations.
Variable theory : S.SourceTheory.
Variable codecs : Codec.CodecEnvironment.
Variable layouts : Rep.LayoutAssignment.
Variable ordinary_discriminants : list nat.
Variable arena : Canon.CoreArena.
Variable root : nat.
Variable value_call : Source -> E.RuleWitness -> nat -> option (@Support.ValueReadback Retained).
Variable retained_symbolic : Source -> Retained -> option S.Value.
Variable retained_object : Source -> Retained ->
  option (S.SourceOwner * nat * list RS.O.Frame * nat * RS.EG.EGraph * RS.EG.ClassId *
    list nat * list RewriteInstalledValueAdoption.Arena.SourceChunk *
    list RewriteInstalledValueAdoption.P.MachineNode * list nat *
    list RewriteInstalledValueAdoption.E.NodeObservation * (nat -> list F.Binding)).
Variable guard_call : E.RuleWitness -> list nat -> option Support.GuardReadback.


Definition CompleteSupport := @Support.EvidenceSupportAt
  Retained Source Category Variant Entry Grammar Bindings Field categories category_name category_tag roster layout
  source_kind variant_label entry_variant constructor_tag accepted_discriminant grammar_category production_lookup
  generated_constructor qualified_label artifact_fields artifact_payload signature source_context source_nodes
  source_codecs category_sort reconstruction_plan descriptors raw_scope_names raw_prefix_fields entry_prefix_fields
  source_field_action source_field_schema all_fields_invertible installed_bindings installed_signature
  installed_sort recorded_grammar_label parameter_store parameter_context source_slots source_slot_schema
  source_type source_name source_type_name resolve_sort theory_binders native_type boolean_atom_schema
  source_boolean reflected_boolean_text reflected_children reflected_owner reflected_category reflected_constructor
  installed_fingerprint reflected_fingerprint value_context carrier_view State authored initial implicit_callback
  variable_callback native_callback hol_callback raw_pair plain_field sequence_field raw_result declared_domains
  admitted_domain limits maximum_depth ambient ambient_lookup ambient_carriers source Key compare_key
  canonical_class_key graph_head meaning observations theory codecs layouts ordinary_discriminants arena root
  value_call retained_symbolic retained_object guard_call.
Definition atom_observer := Support.atom_dependencies installed_sort value_context carrier_view source.

Theorem the_original_complete_support_derives_the_existing_child_projection :
  forall witness values guards names,
  CompleteSupport witness values guards names ->
  P12.ChildSupportFacts atom_observer witness values guards names.
Proof.
  intros witness values guards names Hsupport.
  pose proof (@Support.complete_support_covers_every_value_and_guard_observation
    Retained Source Category Variant Entry Grammar Bindings Field categories category_name category_tag roster
    layout source_kind variant_label entry_variant constructor_tag accepted_discriminant grammar_category
    production_lookup generated_constructor qualified_label artifact_fields artifact_payload signature
    source_context source_nodes source_codecs category_sort reconstruction_plan descriptors raw_scope_names
    raw_prefix_fields entry_prefix_fields source_field_action source_field_schema all_fields_invertible
    installed_bindings installed_signature installed_sort recorded_grammar_label parameter_store parameter_context
    source_slots source_slot_schema source_type source_name source_type_name resolve_sort theory_binders native_type
    boolean_atom_schema source_boolean reflected_boolean_text reflected_children reflected_owner reflected_category
    reflected_constructor installed_fingerprint reflected_fingerprint value_context carrier_view State authored
    initial implicit_callback variable_callback native_callback hol_callback raw_pair plain_field sequence_field
    raw_result declared_domains admitted_domain limits maximum_depth ambient ambient_lookup ambient_carriers source
    Key compare_key canonical_class_key graph_head meaning observations theory codecs layouts ordinary_discriminants
    arena root value_call retained_symbolic retained_object guard_call witness values guards names Hsupport)
    as [Hvalues [Hguards Hnames]].
  constructor; try assumption. exact (proj1 (proj1 (proj2 Hsupport))).
Qed.

Theorem complete_evidence_dependencies_use_the_same_context_allowance :
  forall witness values guards names entry,
  CompleteSupport witness values guards names ->
  incl names (T.permitted_dependencies entry) ->
  Forall (fun row => T.check_dependency_bound atom_observer entry (Support.value_observed row) = true) values.
Proof.
  intros witness values guards names entry Hsupport Hallowed.
  pose proof (the_original_complete_support_derives_the_existing_child_projection
    witness values guards names Hsupport) as Hfacts.
  destruct Hfacts as [Hroster Hvalues Hguards Hmembers].
  apply Forall_forall. intros row Hin.
  apply Forall_forall with (x := row) in Hvalues; [|exact Hin].
  destruct Hvalues as [dependencies Hdependencies].
  apply T.dependency_allowance_check_is_exact. split.
  - apply T.support_observation_covers_every_retained_leaf. exists dependencies. exact Hdependencies.
  - intros name Hfree. apply Hallowed, Hmembers. left.
    exists row, dependencies. repeat split; try assumption.
    exact (proj2 (T.support_membership_matches_independent_free_dependency
      _ _ _ Hdependencies name) Hfree).
Qed.

Corollary a_new_rhs_binder_cannot_capture_any_completely_observed_evidence_value :
  forall witness values guards names entry reference,
  CompleteSupport witness values guards names ->
  incl names (T.permitted_dependencies entry) ->
  ~ In (F.binder_identity reference) (T.permitted_dependencies entry) ->
  Forall (fun row => T.check_fresh atom_observer (F.binder_identity reference)
    (Support.value_observed row) = true) values.
Proof.
  intros witness values guards names entry reference Hsupport Hallowed Hnew.
  pose proof (complete_evidence_dependencies_use_the_same_context_allowance
    witness values guards names entry Hsupport Hallowed) as Hchecks.
  apply Forall_forall. intros row Hin.
  apply Forall_forall with (x := row) in Hchecks; [|exact Hin].
  eapply T.context_allowance_proves_the_explicit_scope_extrusion_condition;
    [exact Hchecks|exact Hnew].
Qed.

End SourceConnection.
End CompleteEvidenceConnection.

Module IntegratedSupport.
Module PS := PhysicalSource.
Definition atom_observer := Support.atom_dependencies PS.installed_sort
  (fun _ : unit => value_context) (fun _ _ => None) tt.

Theorem the_shared_support_assignment_has_complete_child_facts :
  forall encoded, (forall tag, EncodedAt tag (encoded tag)) ->
  exists rows, forall tag,
    PS.EvidenceSupportAt (fst (encoded tag)) (snd (encoded tag)) rows
      (witness tag) (rows tag) [] (PS.witness_dependencies tag) /\
    P12.ChildSupportFacts atom_observer (witness tag) (rows tag) [] (PS.witness_dependencies tag).
Proof.
  intros encoded Hexact.
  destruct (PS.all_shared_encoded_witnesses_have_one_complete_support_assignment encoded Hexact) as [rows Hrows].
  exists rows. intro tag. split; [exact (Hrows tag)|].
  eapply CompleteEvidenceConnection.the_original_complete_support_derives_the_existing_child_projection.
  exact (Hrows tag).
Qed.

Definition ReturnedIdentityAt encoded values := @P14.ReturnedEvidenceFacts unit unit nat tt
  (fun _ => sorts) (fun _ => Some 0) meaning theory headers ordinary graphs ordinary_constructors registrations
  ET.control_codecs ET.control_layouts [50] shapes variable_sorts value_context symbolic (evidence encoded)
  atom_observer tt (PS.call_row 0) (operand encoded (Existing P13.First)) values [] [].

Theorem the_stored_identity_returns_the_same_fully_observed_evidence :
  forall encoded, (forall tag, EncodedAt tag (encoded tag)) ->
  forall values, P12.ChildSupportFacts atom_observer (witness (Existing P13.First)) values [] [] ->
  ReturnedIdentityAt encoded values.
Proof.
  intros encoded Hexact values Hsupport.
  pose proof (@P14.the_identity_call_returns_the_same_admitted_argument_evidence
    unit unit nat tt (fun _ => ET.control_owner) (fun _ => sorts)
    (fun _ parent => PS.leaves (PS.object_row parent)) (fun _ parent => PS.slots (PS.object_row parent))
    PS.call_values (fun source parent => map (@Some F.Value) (PS.call_values source parent))
    (fun _ parent => PS.domain (PS.object_row parent)) PS.call_child (fun _ _ => [])
    (fun _ => tt) (fun _ => 21) (fun _ => 0) (fun _ => 0)
    (fun _ => Some 20) (fun _ => [0]) (fun _ => Some 0) (fun _ => false)
    (fun _ => Some (20, false, [evidence_parameter], F.Bound evidence_parameter))
    meaning theory headers ordinary graphs ordinary_constructors registrations
    ET.control_codecs ET.control_layouts [50] shapes variable_sorts value_context symbolic (evidence encoded)
    atom_observer tt 21 0 0 (PS.call_row 20) (PS.call_row 0) (PS.call_row 0) evidence_parameter 40
    (operand encoded (Existing P13.First)) values [] []
    PS.the_identity_call_uses_the_original_stored_function_contract
    eq_refl eq_refl eq_refl eq_refl
    (every_shared_operand_has_complete_endpoint_admission encoded Hexact (Existing P13.First))
    Hsupport eq_refl) as Hresult.
  exact (proj2 (proj2 Hresult)).
Qed.

Theorem the_identity_and_all_rewrite_levels_share_one_complete_source_assignment :
  forall encoded, (forall tag, EncodedAt tag (encoded tag)) ->
  exists rows,
    (forall tag,
      PS.EvidenceSupportAt (fst (encoded tag)) (snd (encoded tag)) rows
        (witness tag) (rows tag) [] (PS.witness_dependencies tag) /\
      P12.ChildSupportFacts atom_observer (witness tag) (rows tag) [] (PS.witness_dependencies tag)) /\
    ReturnedIdentityAt encoded (rows (Existing P13.First)).
Proof.
  intros encoded Hexact.
  destruct (the_shared_support_assignment_has_complete_child_facts encoded Hexact) as [rows Hrows].
  exists rows. split; [exact Hrows|].
  apply the_stored_identity_returns_the_same_fully_observed_evidence; [exact Hexact|].
  exact (proj2 (Hrows (Existing P13.First))).
Qed.

End IntegratedSupport.

Module IntegratedFamilies.
Module PS := PhysicalSource.
Module Boundary := RewriteScopedFamilyEvidence.Boundary.
Module Extract := RewriteScopedFamilyEvidence.Extract.
Module Prem := RewriteScopedFamilyEvidence.Prem.
Module Names := RewriteScopedFamilyEvidence.Names.

Definition parent (scoped : bool) := if scoped then ScopeStep else FstStep.
Definition child scoped := PS.selected_child (parent scoped).
Definition arguments (scoped : bool) := if scoped then [name_x] else [].
Definition descriptor scoped := F.family (map F.binder_category (arguments scoped)) 10.
Definition surface (scoped : bool) side :=
  if scoped then Extract.SNode 22
    (Extract.SMore (Extract.SBind [name_x] (Extract.SProjection side 7 [name_x])) Extract.SEmpty)
  else Extract.SNode 20
    (Extract.SMore (Extract.SProjection side 7 []) (Extract.SMore (Extract.SMeta 9) Extract.SEmpty)).
Definition shape (scoped : bool) :=
  if scoped then Extract.QNode 22
    (Extract.QMore (Extract.QBind [name_x] (Extract.QHole 7 [name_x])) Extract.QEmpty)
  else Extract.QNode 20
    (Extract.QMore (Extract.QHole 7 []) (Extract.QMore (Extract.QMeta 9) Extract.QEmpty)).
Definition occurrence scoped :=
  Extract.occurrence 7 (arguments scoped) (if scoped then [0;0] else [0]) (arguments scoped).
Definition authored_names (scoped : bool) := Names.complete_names F.binder_identity (fun name => name)
  (if scoped then [7] else [7;9]) (surface scoped Extract.Source) (surface scoped Extract.Target) [].
Definition ordinary_context (scoped : bool) := if scoped then [] else [(9,10)].
Definition request scoped := Prem.make_request (authored_names scoped) PS.ambient
  (descriptor scoped) (occurrence scoped).
Definition original scoped := Boundary.rule (rule_index (parent scoped)) (ordinary_context scoped)
  [(7,descriptor scoped)] (surface scoped Extract.Source) (surface scoped Extract.Target) [] (authored_names scoped).
Definition normalized scoped := Boundary.rule (rule_index (parent scoped))
  (ordinary_context scoped ++ [(Prem.request_source (request scoped),10)]) []
  (Extract.render Extract.Source (Extract.lower (Extract.source_name (authored_names scoped)) (shape scoped)))
  (Extract.render Extract.Target (Extract.lower (Extract.target_name (authored_names scoped)) (shape scoped)))
  [Boundary.FamilyPremise (request scoped)] (authored_names scoped).
Definition compiler_names (scoped : bool) :=
  [Prem.request_source (request scoped); Prem.request_target (request scoped); if scoped then 31 else 9].
Definition generated_requests scoped := [request scoped].
Definition context_indices (_ : bool) := [0].
Definition declared_graph (_ : bool) index := if Nat.eqb index 0 then Some 20 else None.
Definition normalized_names scoped :=
  [(Prem.request_source (request scoped), Prem.request_target (request scoped))].
Definition compiled scoped := rule_program (parent scoped).
Definition categories := ordinary ++ map G.graph_name graphs.
Definition SourceRequestAt scoped := @P12.SourceRequestAt bool original normalized
  generated_requests context_indices declared_graph normalized_names compiler_names compiled graphs
  scoped categories PS.ambient 0 0 20 (request scoped) (occurrence scoped) (descriptor scoped) 0 0 0 1.

Theorem the_shared_families_use_the_existing_source_normalization_and_slots : forall scoped,
  SourceRequestAt scoped.
Proof.
  intros []; constructor; try reflexivity.
  - eexists; split; reflexivity.
  - exists (shape true). split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. left; reflexivity.
  - eexists; split; reflexivity.
  - exists (shape false). split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. left; reflexivity.
Qed.

Definition source_spec (scoped : bool) := (2,3,0,if scoped then 12 else 8).
Definition target_spec (scoped : bool) := (2,6,0,if scoped then 13 else 9).

Theorem the_shared_family_endpoint_rows_keep_the_actual_child_context :
  forall scoped root source_quote target_quote,
  P12.EndpointRowsAt theory (witness (parent scoped)) [8;3] (witness (child scoped)) PS.ambient (request scoped)
    (PS.occurrence_row (parent scoped) (source_spec scoped) root source_quote)
    (PS.occurrence_row (parent scoped) (target_spec scoped) root target_quote).
Proof.
  intros [] root source_quote target_quote; unfold P12.EndpointRowsAt; repeat split; try reflexivity.
  - exact (proj2 (proj2 the_shared_scope_parent_preserves_its_exact_open_child)).
  - exact (proj2 (proj2 the_shared_fst_parent_preserves_its_exact_child_and_sibling)).
Qed.

Theorem the_shared_family_rows_join_the_original_compiled_transition :
  forall scoped root source_quote target_quote,
  @P12.CompiledFamilyRowsAt bool original normalized generated_requests context_indices declared_graph
    normalized_names compiler_names compiled graphs nat meaning theory headers ordinary ordinary_constructors registrations
    scoped categories PS.ambient 0 0 20 (request scoped) (occurrence scoped) (descriptor scoped) 0 0 0 1
    (witness (parent scoped)) [8;3] (S.RewriteRef (rule_index (parent scoped))) (PS.local_activation (parent scoped))
    (PS.initial_environment (parent scoped)) (PS.final_environment (parent scoped)) (witness (child scoped))
    (rule_constructor (child scoped))
    (PS.occurrence_row (parent scoped) (source_spec scoped) root source_quote)
    (PS.occurrence_row (parent scoped) (target_spec scoped) root target_quote).
Proof.
  intros scoped root source_quote target_quote.
  split; [apply the_shared_families_use_the_existing_source_normalization_and_slots|].
  split; [apply all_shared_rule_cases_have_their_exact_source_program|].
  split.
  - destruct scoped.
    + exact (proj1 (proj2 the_shared_scope_parent_preserves_its_exact_open_child)).
    + exact (proj1 (proj2 the_shared_fst_parent_preserves_its_exact_child_and_sibling)).
  - split.
    + destruct scoped.
      * exact (every_shared_witness_has_its_exact_registration (child true)).
      * exact (every_shared_witness_has_its_exact_registration (child false)).
    + apply the_shared_family_endpoint_rows_keep_the_actual_child_context.
Qed.

Definition nested_roots (roots : list nat) (root : nat) := [nth 2 roots root; nth 3 roots root].
Definition nested_quotes (scoped : bool) (quotes : list nat) := firstn (if scoped then 5 else 2) (skipn 12 quotes).

Theorem the_parent_field_roster_contains_the_complete_child_roster :
  forall scoped arena root roots quotes,
  Forall2 (fun spec quote =>
    Support.FieldValueAt ET.control_codecs ET.control_layouts arena
      (nth (PS.spec_part spec) roots root) (PS.spec_field spec) (PS.spec_entry spec) quote (PS.spec_symbolic spec))
    (PS.occurrence_specs (parent scoped)) quotes ->
  Forall2 (fun spec quote =>
    Support.FieldValueAt ET.control_codecs ET.control_layouts arena
      (nth (PS.spec_part spec) (nested_roots roots root) (nth 2 roots root))
      (PS.spec_field spec) (PS.spec_entry spec) quote (PS.spec_symbolic spec))
    (PS.occurrence_specs (child scoped)) (nested_quotes scoped quotes).
Proof.
  intros [] arena root roots quotes Hfields.
  all: cbn [parent child PS.selected_child PS.occurrence_specs] in Hfields |- *.
  all: do 12 match goal with H : Forall2 _ (_ :: _) _ |- _ => inversion H; subst; clear H end.
  - do 5 match goal with H : Forall2 _ (_ :: _) _ |- _ => inversion H; subst; clear H end.
    cbn [nested_quotes nested_roots firstn skipn].
    repeat (apply Forall2_cons; [assumption|]). constructor.
  - do 2 match goal with H : Forall2 _ (_ :: _) _ |- _ => inversion H; subst; clear H end.
    cbn [nested_quotes nested_roots firstn skipn].
    repeat (apply Forall2_cons; [assumption|]). constructor.
Qed.

Definition child_source_spec (scoped : bool) := (0,3,0,if scoped then 12 else 8).
Definition child_target_spec (scoped : bool) := (0,6,0,if scoped then 13 else 9).

Theorem the_child_relative_rows_preserve_exact_parent_endpoint_roots :
  forall scoped root source_quote target_quote,
  P12.EndpointSupportRowsAgree
    (PS.occurrence_row (parent scoped) (source_spec scoped) root source_quote)
    (PS.occurrence_row (child scoped) (child_source_spec scoped) root source_quote) /\
  P12.EndpointSupportRowsAgree
    (PS.occurrence_row (parent scoped) (target_spec scoped) root target_quote)
    (PS.occurrence_row (child scoped) (child_target_spec scoped) root target_quote).
Proof. intros [] root source_quote target_quote; repeat split; reflexivity. Qed.

Theorem one_parent_encoding_supplies_its_exact_child_assembly :
  forall scoped arena root, EncodedAt (parent scoped) (arena, root) ->
  exists roots quotes,
    (forall part, In part (PS.available_parts (parent scoped)) ->
      Support.ReadbackPath ET.control_codecs ET.control_layouts arena root
        (E.RuleView (witness (parent scoped))) (PS.part_path part)
        (nth part roots root) (PS.part_view (parent scoped) part)) /\
    Forall2 (fun spec quote =>
      Support.FieldValueAt ET.control_codecs ET.control_layouts arena
        (nth (PS.spec_part spec) roots root) (PS.spec_field spec) (PS.spec_entry spec) quote (PS.spec_symbolic spec))
      (PS.occurrence_specs (parent scoped)) quotes /\
    EncodedAt (child scoped) (arena, nth 2 roots root) /\
    (forall part, In part (PS.available_parts (child scoped)) ->
      Support.ReadbackPath ET.control_codecs ET.control_layouts arena (nth 2 roots root)
        (E.RuleView (witness (child scoped))) (PS.part_path part)
        (nth part (nested_roots roots root) (nth 2 roots root)) (PS.part_view (child scoped) part)) /\
    Forall2 (fun spec quote =>
      Support.FieldValueAt ET.control_codecs ET.control_layouts arena
        (nth (PS.spec_part spec) (nested_roots roots root) (nth 2 roots root))
        (PS.spec_field spec) (PS.spec_entry spec) quote (PS.spec_symbolic spec))
      (PS.occurrence_specs (child scoped)) (nested_quotes scoped quotes).
Proof.
  intros scoped arena root [items [Hmaterialized [Hwellformed Hread]]].
  destruct (PS.every_common_witness_has_complete_physical_value_roots_and_nested_paths
    (parent scoped) arena root Hread) as [roots [quotes [Houter [Hfields Hnested]]]].
  assert (Hparent : parent scoped = FstStep \/ parent scoped = ScopeStep)
    by (destruct scoped; cbn; tauto).
  assert (Hchild : Rep.RuleAt ET.control_codecs ET.control_layouts arena
    (nth 2 roots root) (witness (child scoped))).
  { pose proof (Hnested Hparent 0 ltac:(destruct scoped; cbn; tauto)) as Hpath.
    exact (Support.a_witness_path_retains_the_exact_final_readback _ _ _ _ _ _ _ _ Hpath). }
  exists roots, quotes. split; [exact Houter|]. split; [exact Hfields|].
  split.
  - exists items. split; [exact Hmaterialized|]. split; assumption.
  - split.
    + intros part Hpart. destruct scoped; cbn in Hpart;
        destruct Hpart as [<-|[<-|[]]].
      all: apply Hnested; [exact Hparent|cbn; tauto].
    + apply the_parent_field_roster_contains_the_complete_child_roster. exact Hfields.
Qed.

Definition FamilyRowsAt scoped source_row target_row :=
  @P12.CompiledFamilyRowsAt bool original normalized generated_requests context_indices declared_graph
    normalized_names compiler_names compiled graphs nat meaning theory headers ordinary ordinary_constructors registrations
    scoped categories PS.ambient 0 0 20 (request scoped) (occurrence scoped) (descriptor scoped) 0 0 0 1
    (witness (parent scoped)) [8;3] (S.RewriteRef (rule_index (parent scoped))) (PS.local_activation (parent scoped))
    (PS.initial_environment (parent scoped)) (PS.final_environment (parent scoped)) (witness (child scoped))
    (rule_constructor (child scoped)) source_row target_row.
Definition FamilySupportAt scoped := @P12.SelectedFamilySupport nat PS.ambient
  (occurrence scoped) (witness (child scoped)) IntegratedSupport.atom_observer.
Definition JoinedFamilyAt scoped (rows : RuleCase -> list (@Support.ValueReadback nat)) :=
  exists source_row target_row,
    nth_error (rows (parent scoped)) 12 = Some source_row /\
    nth_error (rows (parent scoped)) 13 = Some target_row /\
    FamilyRowsAt scoped source_row target_row /\ FamilySupportAt scoped source_row target_row.

Theorem the_parent_and_child_rosters_select_the_same_physical_endpoints :
  forall scoped roots root quotes,
  List.length quotes = List.length (PS.occurrence_specs (parent scoped)) ->
  let source_quote := nth 12 quotes 0 in
  let target_quote := nth 13 quotes 0 in
  let child_root := nth 2 roots root in
  nth_error (PS.witness_rows (parent scoped) roots root quotes) 12 =
    Some (PS.occurrence_row (parent scoped) (source_spec scoped) child_root source_quote) /\
  nth_error (PS.witness_rows (parent scoped) roots root quotes) 13 =
    Some (PS.occurrence_row (parent scoped) (target_spec scoped) child_root target_quote) /\
  P12.ChildEndpointRowsAt (witness (child scoped))
    (PS.witness_rows (child scoped) (nested_roots roots root) child_root (nested_quotes scoped quotes))
    (PS.occurrence_row (child scoped) (child_source_spec scoped) child_root source_quote)
    (PS.occurrence_row (child scoped) (child_target_spec scoped) child_root target_quote).
Proof.
  intros [] roots root quotes Hlength.
  all: do 14 (let quote := fresh "quote" in
    destruct quotes as [|quote quotes]; [discriminate Hlength|]).
  all: repeat split; reflexivity.
Qed.

Theorem one_parent_encoding_supplies_complete_family_support :
  forall scoped arena root, EncodedAt (parent scoped) (arena, root) ->
  exists child_root parent_values child_values,
    EncodedAt (child scoped) (arena, child_root) /\
    forall rows, rows (parent scoped) = parent_values -> rows (child scoped) = child_values ->
      PS.EvidenceSupportAt arena root rows (witness (parent scoped))
        (rows (parent scoped)) [] (PS.witness_dependencies (parent scoped)) /\
      PS.EvidenceSupportAt arena child_root rows (witness (child scoped))
        (rows (child scoped)) [] (PS.witness_dependencies (child scoped)) /\
      JoinedFamilyAt scoped rows.
Proof.
  intros scoped arena root Hencoded.
  destruct (one_parent_encoding_supplies_its_exact_child_assembly scoped arena root Hencoded)
    as [roots [quotes [Hpaths [Hfields [Hchild [Hchildpaths Hchildfields]]]]]].
  exists (nth 2 roots root), (PS.witness_rows (parent scoped) roots root quotes),
    (PS.witness_rows (child scoped) (nested_roots roots root) (nth 2 roots root) (nested_quotes scoped quotes)).
  split; [exact Hchild|]. intros rows Hparentrows Hchildrows.
  assert (Hparentsupport : PS.EvidenceSupportAt arena root rows (witness (parent scoped))
    (rows (parent scoped)) [] (PS.witness_dependencies (parent scoped))).
  { eapply PS.assembled_rows_have_complete_evidence_support; eassumption. }
  assert (Hchildsupport : PS.EvidenceSupportAt arena (nth 2 roots root) rows (witness (child scoped))
    (rows (child scoped)) [] (PS.witness_dependencies (child scoped))).
  { eapply PS.assembled_rows_have_complete_evidence_support; eassumption. }
  split; [exact Hparentsupport|]. split; [exact Hchildsupport|].
  pose proof (RewriteEvidenceSupport.PE.ordered_related_rosters_have_equal_lengths _ _ _ _ _ Hfields) as Hlength.
  destruct (the_parent_and_child_rosters_select_the_same_physical_endpoints
    scoped roots root quotes (eq_sym Hlength)) as [Hsource [Htarget Hchildendpoints]].
  exists (PS.occurrence_row (parent scoped) (source_spec scoped) (nth 2 roots root) (nth 12 quotes 0)),
    (PS.occurrence_row (parent scoped) (target_spec scoped) (nth 2 roots root) (nth 13 quotes 0)).
  split; [rewrite Hparentrows; exact Hsource|].
  split; [rewrite Hparentrows; exact Htarget|].
  split; [apply the_shared_family_rows_join_the_original_compiled_transition|].
  exists (rows (child scoped)), [], (PS.witness_dependencies (child scoped)),
    (PS.occurrence_row (child scoped) (child_source_spec scoped) (nth 2 roots root) (nth 12 quotes 0)),
    (PS.occurrence_row (child scoped) (child_target_spec scoped) (nth 2 roots root) (nth 13 quotes 0)).
  split.
  - eapply CompleteEvidenceConnection.the_original_complete_support_derives_the_existing_child_projection.
    exact Hchildsupport.
  - split; [rewrite Hchildrows; exact Hchildendpoints|].
    destruct (the_child_relative_rows_preserve_exact_parent_endpoint_roots
      scoped (nth 2 roots root) (nth 12 quotes 0) (nth 13 quotes 0)) as [Hsame_source Hsame_target].
    split; [exact Hsame_source|]. split; [exact Hsame_target|].
    destruct scoped; intros name Hin.
    + change (In name (repeat 31 5)) in Hin. apply repeat_spec in Hin. subst name. cbn. auto.
    + inversion Hin.
Qed.

Theorem all_shared_witnesses_and_families_have_one_coherent_support_assignment :
  exists encoded rows,
    (forall tag, EncodedAt tag (encoded tag)) /\
    (forall tag, PS.EvidenceSupportAt (fst (encoded tag)) (snd (encoded tag)) rows
      (witness tag) (rows tag) [] (PS.witness_dependencies tag)) /\
    (forall scoped, JoinedFamilyAt scoped rows).
Proof.
  destruct the_common_witness_roster_has_one_encoded_assignment as [base Hbase].
  assert (Hpair : forall tag, EncodedAt tag (fst (base tag), snd (base tag))).
  { intro tag. replace (fst (base tag), snd (base tag)) with (base tag)
      by (destruct (base tag); reflexivity). exact (Hbase tag). }
  destruct (one_parent_encoding_supplies_complete_family_support false _ _ (Hpair FstStep))
    as [first_root [fst_values [first_values [Hfirst Hfst]]]].
  destruct (one_parent_encoding_supplies_complete_family_support true _ _ (Hpair ScopeStep))
    as [name_root [scope_values [name_values [Hname Hscope]]]].
  destruct (PS.one_encoded_witness_has_complete_retained_rows (Existing P13.Second) _ _ (Hpair (Existing P13.Second)))
    as [second_values Hsecond].
  destruct (PS.one_encoded_witness_has_complete_retained_rows (Existing P13.Prefer) _ _ (Hpair (Existing P13.Prefer)))
    as [prefer_values Hprefer].
  destruct (PS.one_encoded_witness_has_complete_retained_rows (Existing P13.Back) _ _ (Hpair (Existing P13.Back)))
    as [back_values Hback].
  destruct (PS.one_encoded_witness_has_complete_retained_rows (Existing P13.Higher) _ _ (Hpair (Existing P13.Higher)))
    as [higher_values Hhigher].
  set (encoded := fun tag => match tag with
    | Existing P13.First => (fst (base FstStep), first_root)
    | NameStep => (fst (base ScopeStep), name_root)
    | _ => base tag end).
  set (rows := fun tag => match tag with
    | Existing P13.First => first_values | Existing P13.Second => second_values
    | Existing P13.Prefer => prefer_values | Existing P13.Back => back_values
    | Existing P13.Higher => higher_values | NameStep => name_values
    | FstStep => fst_values | ScopeStep => scope_values end).
  destruct (Hfst rows eq_refl eq_refl) as [Hfst_support [Hfirst_support Hfst_joined]].
  destruct (Hscope rows eq_refl eq_refl) as [Hscope_support [Hname_support Hscope_joined]].
  exists encoded, rows. split.
  - intros [[]| | |]; first [exact Hfirst|exact Hname|apply Hbase].
  - split.
    + intros [[]| | |]; first
        [exact Hfirst_support|apply Hsecond|apply Hprefer|apply Hback|apply Hhigher|
         exact Hname_support|exact Hfst_support|exact Hscope_support]; reflexivity.
    + intros []; assumption.
Qed.

Definition family_context (scoped : bool) :=
  if scoped then F.NodeContext 22 [] (F.BinderContext [name_x] F.Hole) []
  else F.NodeContext 20 [] F.Hole [PS.retained_value 10].
Definition ordinary_values : F.Environment :=
  fun name => if Nat.eqb name 9 then Some (PS.retained_value 10) else None.
Definition endpoint_values (source_row : @Support.ValueReadback nat) : F.Environment :=
  fun name => if Nat.eqb name 7 then Some (Support.value_observed source_row) else None.
Definition FamilyStep scoped :=
  @P12.SelectedFamilyStep bool original normalized generated_requests context_indices declared_graph
    normalized_names compiler_names compiled graphs nat meaning theory headers ordinary ordinary_constructors registrations
    scoped categories PS.ambient 0 0 20 (request scoped) (occurrence scoped) (descriptor scoped) 0 0 0 1
    (witness (parent scoped)) [8;3] (S.RewriteRef (rule_index (parent scoped))) (PS.local_activation (parent scoped))
    (PS.initial_environment (parent scoped)) (PS.final_environment (parent scoped)) (witness (child scoped))
    (rule_constructor (child scoped)) IntegratedSupport.atom_observer.
Definition FamilyExecutionAt scoped (source_row target_row : @Support.ValueReadback nat) :=
  F.CoreStep (FamilyStep scoped) PS.ambient (descriptor scoped) (family_context scoped)
    (Prem.request_source (request scoped)) (Prem.request_target (request scoped)) (fun _ => None)
    (F.plug (family_context scoped) (Support.value_observed source_row))
    (F.plug (family_context scoped) (Support.value_observed target_row)) /\
  Extract.instantiate ordinary_values (endpoint_values source_row) (shape scoped) =
    Some (F.plug (family_context scoped) (Support.value_observed source_row)) /\
  Extract.instantiate ordinary_values
    (F.write_binding (endpoint_values source_row) 7 (Support.value_observed target_row)) (shape scoped) =
    Some (F.plug (family_context scoped) (Support.value_observed target_row)).

Theorem the_common_family_support_executes_in_its_exact_authored_focus :
  forall scoped source_row target_row,
  FamilyRowsAt scoped source_row target_row -> FamilySupportAt scoped source_row target_row ->
  FamilyExecutionAt scoped source_row target_row.
Proof.
  intros scoped source_row target_row Hrows Hsupport.
  unfold FamilyExecutionAt, FamilyStep.
  replace 7 with (Extract.occurrence_family (occurrence scoped)) by (destruct scoped; reflexivity).
  eapply P12.selected_compiled_family_executes_in_the_exact_authored_focus.
  - exact Hrows.
  - exact Hsupport.
  - destruct scoped; reflexivity.
  - destruct scoped; reflexivity.
  - destruct scoped; reflexivity.
  - destruct scoped; discriminate.
  - reflexivity.
  - reflexivity.
Qed.

Theorem identity_and_scoped_families_share_one_complete_evidence_assignment :
  exists encoded rows,
    (forall tag, EncodedAt tag (encoded tag)) /\
    (forall tag, PS.EvidenceSupportAt (fst (encoded tag)) (snd (encoded tag)) rows
      (witness tag) (rows tag) [] (PS.witness_dependencies tag)) /\
    IntegratedSupport.ReturnedIdentityAt encoded (rows (Existing P13.First)) /\
    LevelEvidenceAt encoded 2 (operand encoded (Existing P13.Prefer)) /\
    P13.EndpointOperandsAt endpoint_handles (operand encoded (Existing P13.Prefer))
      (operand encoded (Existing P13.First)) (operand encoded (Existing P13.Second)) /\
    (forall scoped, exists source_row target_row,
      nth_error (rows (parent scoped)) 12 = Some source_row /\
      nth_error (rows (parent scoped)) 13 = Some target_row /\
      FamilyRowsAt scoped source_row target_row /\ FamilySupportAt scoped source_row target_row /\
      FamilyExecutionAt scoped source_row target_row).
Proof.
  destruct all_shared_witnesses_and_families_have_one_coherent_support_assignment
    as [encoded [rows [Hencoded [Hsupport Hfamilies]]]].
  exists encoded, rows. split; [exact Hencoded|]. split; [exact Hsupport|]. split.
  - apply IntegratedSupport.the_stored_identity_returns_the_same_fully_observed_evidence; [exact Hencoded|].
    eapply CompleteEvidenceConnection.the_original_complete_support_derives_the_existing_child_projection.
    exact (Hsupport (Existing P13.First)).
  - destruct (the_higher_graph_uses_the_same_admitted_base_handles encoded Hencoded) as [Hlevel Hendpoints].
    split; [exact Hlevel|]. split; [exact Hendpoints|].
    intro scoped. destruct (Hfamilies scoped) as [source_row [target_row [Hsource [Htarget [Hrows Hfamily]]]]].
    exists source_row, target_row. split; [exact Hsource|]. split; [exact Htarget|].
    split; [exact Hrows|]. split; [exact Hfamily|].
    apply the_common_family_support_executes_in_its_exact_authored_focus; assumption.
Qed.

End IntegratedFamilies.

Module CommonFrontend.
Module PS := PhysicalSource.
Module Ddl := RewriteCanonicalExtensionTransport.Ddl.
Module Wire := RewriteCanonicalExtensionTransport.Wire.

Inductive ContextKind := OldEquation | FreshnessEquation | RewriteContext (tag : RuleCase).
Definition Source := option ContextKind.

Definition type_head (_ : Source) handle :=
  match PS.source_type tt handle with
  | PS.Types.Arrow domain codomain => Macro.ArrowHead domain codomain
  | PS.Types.Base name => Macro.BaseHead name
  | _ => Macro.BaseHead handle
  end.
Definition type_ast handle :=
  match PS.source_type tt handle with
  | PS.Types.Arrow domain codomain => Ddl.Arrow (Ddl.Category domain) (Ddl.Category codomain)
  | PS.Types.Base name => Ddl.Category name
  | _ => Ddl.Category handle
  end.
Definition type_wire ast := Wire.encode_canonical (Ddl.type_observation ast).
Definition type_meaning := P16.common_type.
Definition represented_type (_ : Source) (_ : nat) (ast : Ddl.TypeAst) := Some ast.
Definition legacy_type (_ : Source) (_ : nat) : option Ddl.TypeAst := None.
Definition parameter_groups := map PS.leaves PS.ordinary_rows.
Definition typed_parameters := Macro.typed_parameters (List.concat parameter_groups).
Definition type_projection : list (@Macro.ProjectedType Ddl.TypeAst) :=
  map (fun entry => let '(position, original, handle) := entry in
    Macro.projected_type position original (type_ast handle) (type_ast handle))
    [(0,6,11); (1,8,11); (2,10,42); (3,12,10); (4,13,10); (5,14,10);
     (6,15,10); (7,30,11); (8,32,20); (9,33,10); (10,34,41); (11,60,40)].
Definition semantic_fields := map Macro.semantic_row type_projection.
Definition field_identities := map Macro.field_identity type_projection.
Definition complete_type_rows := map
  (fun row => (Macro.field_identity row, type_meaning (Macro.complete_payload row))) type_projection.

Theorem the_common_frontend_retains_every_original_parameter_group :
  Forall2 (fun root leaves => PS.Args.SourceParameters PS.parameter_store root false leaves)
    PS.ordinary_rows parameter_groups.
Proof.
  unfold parameter_groups, PS.ordinary_rows. cbn [map].
  repeat (apply Forall2_cons;
    [apply PS.every_authored_parameter_roster_uses_the_existing_reader; cbn; tauto|]).
  constructor.
Qed.

Theorem the_common_parameter_types_retain_the_original_type_heads_and_meanings :
  forall handle, In handle [10;11;20;40;41;42] ->
  Macro.TypeAt (type_head None) handle (type_ast handle) /\
  P16.TypeTransportAt ordinary graphs (type_wire (type_ast handle))
    (type_ast handle) (type_meaning (type_ast handle)).
Proof.
  intros handle [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; split.
  all: try solve [repeat econstructor; reflexivity].
  all: split; reflexivity.
Qed.

Theorem the_complete_physical_type_roster_uses_the_original_macro_projection :
  @Macro.TypeProjectionFrom Source Ddl.TypeAst type_head legacy_type represented_type
    type_wire type_meaning (fun _ => ordinary) (fun _ => graphs) None 0
    typed_parameters semantic_fields type_projection.
Proof.
  cbn [typed_parameters parameter_groups PS.ordinary_rows map List.concat PS.leaves
    Macro.typed_parameters filter Macro.parameter_type PS.simple_leaf PS.Params.kind
    type_projection semantic_fields Macro.semantic_row].
  repeat (eapply Macro.projection_represented;
    [reflexivity
    |match goal with |- Macro.TypeAt _ ?handle _ =>
       exact (proj1 (the_common_parameter_types_retain_the_original_type_heads_and_meanings
         handle ltac:(cbn; tauto))) end
    |reflexivity
    |match goal with |- P16.TypeTransportAt _ _ _ (type_ast ?handle) _ =>
       exact (proj2 (the_common_parameter_types_retain_the_original_type_heads_and_meanings
         handle ltac:(cbn; tauto))) end
    |]).
  constructor.
Qed.

Definition source_contexts (_ : Source) :=
  [Some OldEquation; Some FreshnessEquation] ++ map (fun tag => Some (RewriteContext tag)) source_cases.
Definition context_parent (_ : Source) : Source := None.
Definition context_reference (source : Source) :=
  match source with
  | Some FreshnessEquation => S.EquationRef 1 S.Forward
  | Some (RewriteContext tag) => S.RewriteRef (rule_index tag)
  | _ => S.EquationRef 0 S.Forward
  end.
Definition context_program (source : Source) :=
  match source with
  | Some FreshnessEquation => freshness_rule
  | Some (RewriteContext tag) => rule_program tag
  | _ => P13.control_program 20 70 71
  end.
Inductive Declaration := FreshP | FreshQ | NameInput | FstFamily | FstSource | FstTarget | FstSibling
  | ScopeFamily | ScopeSource | ScopeTarget | ScopeName.
Definition original_declarations (source : Source) :=
  match source with
  | Some FreshnessEquation => [FreshP; FreshQ]
  | Some (RewriteContext NameStep) => [NameInput]
  | Some (RewriteContext FstStep) => [FstFamily; FstSibling]
  | Some (RewriteContext ScopeStep) => [ScopeFamily]
  | _ => []
  end.
Definition compiled_declarations (source : Source) :=
  match source with
  | Some FreshnessEquation => [FreshP; FreshQ]
  | Some (RewriteContext NameStep) => [NameInput]
  | Some (RewriteContext FstStep) => [FstSource; FstTarget; FstSibling]
  | Some (RewriteContext ScopeStep) => [ScopeSource; ScopeTarget; ScopeName]
  | _ => []
  end.
Definition declaration_name declaration :=
  match declaration with
  | FreshP => 0 | FreshQ => 1 | NameInput | ScopeName => 31
  | FstFamily | ScopeFamily => 7 | FstSource => 24 | FstTarget => 25 | FstSibling => 9
  | ScopeSource => 46 | ScopeTarget => 47
  end.
Definition declaration_identity declaration := 100 + declaration_name declaration.
Definition declaration_sort (_ : Source) declaration :=
  match declaration with
  | FreshQ => 42 | NameInput | ScopeName => 11 | FstFamily => 20 | ScopeFamily => 41 | _ => 10
  end.
Definition declaration_role (_ : Source) declaration :=
  match declaration with FstFamily | ScopeFamily => T.EndpointFamily | _ => T.OrdinaryValue end.
Definition declaration_variable_role (_ : Source) declaration :=
  match declaration with
  | FstTarget | ScopeTarget => S.Core.DerivedVariable
  | ScopeName => S.Core.BoundVariable
  | _ => S.Core.InputVariable
  end.
Definition lexical_declarations (_ : Source) := PS.ambient.
Definition object_binding (_ : Source) (reference : F.Binding) := reference.
Definition declaration_frames (_ : Source) declaration :=
  match declaration with
  | NameInput | ScopeSource | ScopeTarget | ScopeName => PS.retained_frames 11
  | _ => []
  end.
Definition declaration_variable := @P10.declaration_variable Source Declaration
  declaration_sort declaration_variable_role.
Definition declaration_context := @P10.declaration_context Source Declaration F.Binding
  declaration_name declaration_identity declaration_sort declaration_role
  lexical_declarations object_binding declaration_frames.
Definition context_row source position declaration := P10.dependency_row position position
  (declaration_variable source declaration) (declaration_context source declaration).
Definition context_rows source := map (fun entry => context_row source (fst entry) (snd entry))
  (combine (seq 0 (List.length (compiled_declarations source))) (compiled_declarations source)).
Definition ContextRowsAt := @P10.ProgramContextAt Source Declaration F.Binding compiled_declarations
  declaration_name declaration_identity declaration_sort declaration_role declaration_variable_role
  lexical_declarations object_binding declaration_frames.

Theorem every_common_context_keeps_its_original_source_program : forall source,
  S.lookup_rule theory (context_reference source) = Some (context_program source).
Proof. intros [[| |[[]| | |]]|]; reflexivity. Qed.

Theorem every_common_context_has_its_exact_compiled_dependency_rows : forall source,
  ContextRowsAt source (S.rule_arena (context_program source)) (context_rows source).
Proof.
  intros [[| |[[]| | |]]|]; split; try reflexivity.
  all: intros position declaration Hdeclaration.
  all: destruct position as [|[|[|position]]]; cbn in Hdeclaration; try discriminate.
  all: first
    [solve [injection Hdeclaration as <-; eexists; split; [reflexivity|constructor; reflexivity]]
    |solve [destruct position; discriminate]].
Qed.

Theorem the_common_freshness_rows_retain_the_existing_allowance :
  context_rows (Some FreshnessEquation) = RewriteIntegratedExtension.context_rows /\
  FreshnessContextAt tt freshness_arena (context_rows (Some FreshnessEquation)).
Proof.
  split; [reflexivity|]. change (FreshnessContextAt tt freshness_arena RewriteIntegratedExtension.context_rows).
  exact the_shared_freshness_context_retains_the_actual_function_sort.
Qed.

Module CV := RewriteCanonicalExtensionTransport.CV.
Module Families := IntegratedFamilies.
Module Extract := RewriteScopedFamilyEvidence.Extract.

Definition raw_value_eq_dec : forall left right : CV.Value, {left = right} + {left <> right}.
Proof. decide equality; first [apply Nat.eq_dec|apply Bool.bool_dec|apply (list_eq_dec Nat.eq_dec)]. Defined.
Definition spelling declaration :=
  match declaration with
  | FreshP => "P"%string | FreshQ => "Q"%string | NameInput | ScopeName => "x"%string
  | FstFamily => "r"%string | FstSibling => "q"%string | ScopeFamily => "f"%string
  | FstSource => "rS"%string | FstTarget => "rT"%string
  | ScopeSource => "fS"%string | ScopeTarget => "fT"%string
  end.
Definition name_bytes declaration := Lower.bytes (spelling declaration).
Definition name_table :=
  map (fun sort => (Lower.bytes (PS.sort_name sort), sort)) [10;11;20;21;22;30] ++
  map (fun declaration => (name_bytes declaration, declaration_name declaration))
    [FreshP;FreshQ;NameInput;FstFamily;FstSource;FstTarget;FstSibling;ScopeFamily;ScopeSource;ScopeTarget;ScopeName].
Definition intern_name (_ : Source) bytes := option_map snd
  (find (fun entry => P16.same_key bytes (fst entry)) name_table).
Definition raw_type_value handle :=
  match handle with
  | 40 => Lower.node "arrow" [Lower.text "R"; Lower.text "R"]
  | 41 => Lower.node "arrow" [Lower.text "Name"; Lower.text "R"]
  | 42 => Lower.node "arrow" [Lower.text "Name"; Lower.text "Proc"]
  | 43 => Lower.node "arrow" [Lower.text "Proc"; Lower.text "Proc"]
  | _ => Lower.text (PS.sort_name handle)
  end.
Definition raw_type declaration := raw_type_value (declaration_sort None declaration).
Definition raw_entry declaration := P16.raw_list
  [Lower.text "typed"; CV.VString (name_bytes declaration); raw_type declaration].
Definition raw_context source := map raw_entry (original_declarations source).
Definition observed_type_handles := [10;11;20;21;22;30;40;41;42;43].
Definition type_observation (_ : Source) raw := option_map (fun handle => type_wire (type_ast handle))
  (find (fun handle => if raw_value_eq_dec raw (raw_type_value handle) then true else false)
    observed_type_handles).
Definition type_sort (_ : Source) normalized :=
  match normalized with
  | G.NamedType name => Some name
  | G.StructuralType 0 [] (G.MoreFields (G.NamedType 20) (G.MoreFields (G.NamedType 20) G.NoFields)) => Some 40
  | G.StructuralType 0 [] (G.MoreFields (G.NamedType 11) (G.MoreFields (G.NamedType 20) G.NoFields)) => Some 41
  | G.StructuralType 0 [] (G.MoreFields (G.NamedType 11) (G.MoreFields (G.NamedType 10) G.NoFields)) => Some 42
  | G.StructuralType 0 [] (G.MoreFields (G.NamedType 10) (G.MoreFields (G.NamedType 10) G.NoFields)) => Some 43
  | _ => None
  end.
Definition source_rule_index source :=
  match context_reference source with S.EquationRef index _ | S.RewriteRef index => index end.
Definition scoped source := match source with Some (RewriteContext ScopeStep) => true | _ => false end.
Definition plan_graph source position :=
  match source with
  | Some (RewriteContext FstStep) | Some (RewriteContext ScopeStep) =>
      if Nat.eqb position 0 then Some 20 else None
  | _ => None
  end.
Definition original_position declaration := match declaration with FreshQ | FstSibling => 1 | _ => 0 end.
Definition Origin := (Source * nat * CV.Value)%type.
Definition Use := (Extract.Side * list nat * (S.TermNode + Extract.Surface))%type.
Definition source_origin source declaration : Origin := (source, original_position declaration, raw_entry declaration).
Definition term_use source side path index : Use :=
  (side, path, inl (nth index (S.terms (S.rule_arena (context_program source)))
    (source_node 10 (S.SourceVariable 0)))).
Definition surface_use side path value : Use := (side, path, inr value).
Definition source_uses source declaration : list Use :=
  match declaration with
  | FreshP => [term_use source Extract.Source [0] 0; term_use source Extract.Target [0;0;0] 0]
  | FreshQ => [term_use source Extract.Source [1;0] 1; term_use source Extract.Target [0;0;1;0] 1]
  | NameInput => [term_use source Extract.Source [0] 0; term_use source Extract.Target [0] 0]
  | FstFamily => [surface_use Extract.Source [0] (Extract.SProjection Extract.Source 7 []);
      surface_use Extract.Target [0] (Extract.SProjection Extract.Target 7 [])]
  | FstSibling => [surface_use Extract.Source [1] (Extract.SMeta 9); surface_use Extract.Target [1] (Extract.SMeta 9)]
  | ScopeFamily => [surface_use Extract.Source [0;0] (Extract.SProjection Extract.Source 7 [name_x]);
      surface_use Extract.Target [0;0] (Extract.SProjection Extract.Target 7 [name_x])]
  | _ => []
  end.
Inductive RoleCall := FreshPCall | FreshQCall | NameInputCall | FstFamilyCall | FstSiblingCall | ScopeFamilyCall.
Definition call_source call : Source :=
  match call with
  | FreshPCall | FreshQCall => Some FreshnessEquation
  | NameInputCall => Some (RewriteContext NameStep)
  | FstFamilyCall | FstSiblingCall => Some (RewriteContext FstStep)
  | ScopeFamilyCall => Some (RewriteContext ScopeStep)
  end.
Definition call_declaration call :=
  match call with
  | FreshPCall => FreshP | FreshQCall => FreshQ | NameInputCall => NameInput
  | FstFamilyCall => FstFamily | FstSiblingCall => FstSibling | ScopeFamilyCall => ScopeFamily
  end.
Definition call_position call := original_position (call_declaration call).
Definition call_rule call := source_rule_index (call_source call).
Definition call_type call := raw_type (call_declaration call).
Definition call_origin call := source_origin (call_source call) (call_declaration call).
Definition call_uses call := source_uses (call_source call) (call_declaration call).
Definition call_result call := match call with
  | FreshPCall | FreshQCall | NameInputCall | FstSiblingCall => Some (T.OrdinaryValue, None)
  | FstFamilyCall | ScopeFamilyCall => Some (T.EndpointFamily, Some 20)
  end.
Definition call_descriptor call := match call with
  | FstFamilyCall => Some (Families.descriptor false)
  | ScopeFamilyCall => Some (Families.descriptor true)
  | _ => None
  end.
Definition original_family_rule source := Families.original (scoped source).
Definition normalized_family_rule source := Families.normalized (scoped source).
Definition generated_requests source := Families.generated_requests (scoped source).
Definition family_context_indices source := Families.context_indices (scoped source).
Definition normalized_names source := Families.normalized_names (scoped source).
Definition compiler_names source := Families.compiler_names (scoped source).
Definition legacy_family_decode (_ : Source) (_ : CV.Value) : option F.Family := None.
Definition CanonicalContextAt := @P16.ContextRosterAt Source Declaration F.Binding RoleCall Origin Use
  original_declarations compiled_declarations declaration_name declaration_identity declaration_sort
  declaration_role declaration_variable_role lexical_declarations object_binding declaration_frames
  source_rule_index raw_context name_bytes raw_type intern_name type_observation type_sort
  (fun _ => ordinary) (fun _ => graphs) source_origin source_uses plan_graph
  call_source call_rule call_position call_type call_origin call_uses call_result context_reference context_program
  original_family_rule normalized_family_rule generated_requests family_context_indices normalized_names compiler_names
  (fun _ => Families.categories) (fun _ => PS.ambient) legacy_family_decode call_descriptor.

Theorem every_original_declaration_keeps_both_ordered_source_uses :
  forall call,
  nth_error (original_declarations (call_source call)) (call_position call) = Some (call_declaration call) /\
  call_origin call = (call_source call, call_position call, raw_entry (call_declaration call)) /\
  List.length (call_uses call) = 2.
Proof. intros []; repeat split; reflexivity. Qed.

Theorem every_observed_common_type_has_its_original_structural_readback :
  forall handle, In handle observed_type_handles ->
  Lower.TypeValueAt (intern_name None) (raw_type_value handle) (type_wire (type_ast handle)) /\
  type_observation None (raw_type_value handle) = Some (type_wire (type_ast handle)).
Proof.
  intros handle [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]; split.
  all: try reflexivity.
  all: repeat first [apply Lower.type_unary with (spelling := "sort-category"%string)
    |apply Lower.type_binary with (spelling := "arrow"%string)
    |apply Lower.type_name|constructor|reflexivity].
Qed.

Definition compiled_position call := match call with FstSiblingCall => 2 | _ => call_position call end.
Definition OrdinaryCallAt call :=
  @P16.ContextTransportAt Source Declaration F.Binding RoleCall Origin Use
    original_declarations compiled_declarations declaration_name declaration_identity declaration_sort
    declaration_role declaration_variable_role lexical_declarations object_binding declaration_frames
    source_rule_index raw_context name_bytes raw_type intern_name type_observation type_sort
    (fun _ => ordinary) (fun _ => graphs) source_origin source_uses plan_graph
    call_source call_rule call_position call_type call_origin call_uses call_result
    (call_source call) (S.rule_arena (context_program (call_source call))) (call_position call)
    (compiled_position call) (call_declaration call)
    (context_row (call_source call) (compiled_position call) (call_declaration call)) call
    (type_wire (type_ast (declaration_sort (call_source call) (call_declaration call))))
    (type_ast (declaration_sort (call_source call) (call_declaration call)))
    (type_meaning (type_ast (declaration_sort (call_source call) (call_declaration call)))).
Definition FamilyCallAt call :=
  @P16.FamilyTransportAt Source Declaration RoleCall Origin Use original_declarations declaration_name
    declaration_role source_rule_index raw_context name_bytes raw_type intern_name (fun _ => graphs)
    source_origin source_uses plan_graph call_source call_rule call_position call_type call_origin call_uses
    call_result context_reference context_program original_family_rule normalized_family_rule generated_requests
    family_context_indices normalized_names compiler_names (fun _ => Families.categories) (fun _ => PS.ambient)
    legacy_family_decode call_descriptor (call_source call) (call_position call) (call_declaration call) call 0
    (Families.descriptor (scoped (call_source call))) (Some 20).

Theorem every_ordinary_source_call_retains_its_exact_compiled_context :
  forall call, In call [FreshPCall;FreshQCall;NameInputCall;FstSiblingCall] -> OrdinaryCallAt call.
Proof.
  intros call [<-|[<-|[<-|[<-|[]]]]]; constructor; try reflexivity.
  all: first [solve [constructor; reflexivity]|solve [split; reflexivity]].
Qed.

Theorem every_family_source_call_reuses_the_existing_request :
  forall call, In call [FstFamilyCall;ScopeFamilyCall] -> FamilyCallAt call.
Proof.
  intros call [<-|[<-|[]]]; unfold FamilyCallAt, P16.FamilyTransportAt.
  all: repeat split; try reflexivity.
  all: try solve [eexists; reflexivity].
  - exists (Families.request false), (Families.occurrence false), 0, 0, 0, 1.
    pose proof (Families.the_shared_families_use_the_existing_source_normalization_and_slots false) as Hrequest.
    destruct Hrequest. constructor; assumption.
  - exists (Families.request true), (Families.occurrence true), 0, 0, 0, 1.
    pose proof (Families.the_shared_families_use_the_existing_source_normalization_and_slots true) as Hrequest.
    destruct Hrequest. constructor; assumption.
Qed.

Theorem every_original_context_position_has_its_exact_role_call :
  forall source position declaration,
  nth_error (original_declarations source) position = Some declaration ->
  exists call, call_source call = source /\ call_position call = position /\ call_declaration call = declaration.
Proof.
  intros [[| |[[]| | |]]|] [|[|position]] declaration Hdeclaration;
    cbn in Hdeclaration; try discriminate.
  all: try solve [destruct position; discriminate].
  all: injection Hdeclaration as <-.
  all: first
    [solve [exists FreshPCall; repeat split; reflexivity]
    |solve [exists FreshQCall; repeat split; reflexivity]
    |solve [exists NameInputCall; repeat split; reflexivity]
    |solve [exists FstFamilyCall; repeat split; reflexivity]
    |solve [exists FstSiblingCall; repeat split; reflexivity]
    |solve [exists ScopeFamilyCall; repeat split; reflexivity]].
Qed.

Theorem all_ten_common_contexts_have_complete_original_source_coverage :
  forall source, CanonicalContextAt source (context_rows source).
Proof.
  intro source. split; [unfold raw_context; rewrite length_map; reflexivity|].
  split; [apply every_common_context_has_its_exact_compiled_dependency_rows|].
  intros position declaration Hdeclaration.
  destruct (every_original_context_position_has_its_exact_role_call source position declaration Hdeclaration)
    as [call [<- [<- <-]]].
  destruct call.
  all: first
    [solve [left; do 6 eexists; split;
      [|exact (every_ordinary_source_call_retains_its_exact_compiled_context FreshPCall ltac:(cbn; auto))]; reflexivity]
    |solve [left; do 6 eexists; split;
      [|exact (every_ordinary_source_call_retains_its_exact_compiled_context FreshQCall ltac:(cbn; auto))]; reflexivity]
    |solve [left; do 6 eexists; split;
      [|exact (every_ordinary_source_call_retains_its_exact_compiled_context NameInputCall ltac:(cbn; auto))]; reflexivity]
    |solve [left; do 6 eexists; split;
      [|exact (every_ordinary_source_call_retains_its_exact_compiled_context FstSiblingCall ltac:(cbn; auto))]; reflexivity]
    |solve [right; do 4 eexists;
      exact (every_family_source_call_reuses_the_existing_request FstFamilyCall ltac:(cbn; auto))]
    |solve [right; do 4 eexists;
      exact (every_family_source_call_reuses_the_existing_request ScopeFamilyCall ltac:(cbn; auto))]].
Qed.

Definition TypeField := (nat * nat)%type.
Definition projected_field (field : TypeField) := nth (fst field) type_projection
  (Macro.projected_type 0 0 (Ddl.Category 10) (Ddl.Category 10)).
Definition field_type (_ : Source) field := Macro.complete_type (projected_field field).
Definition field_wire source field := type_wire (field_type source field).

Record Candidate := candidate {
  candidate_theory : S.SourceTheory;
  candidate_graphs : list G.Declaration;
  candidate_headers : E.HeaderAssignments;
  candidate_registrations : list E.Registration;
  candidate_types : list (TypeField * G.TypeTree);
  candidate_contexts : list (Source * list P10.DependencyRow)
}.
Definition complete_candidate := candidate theory graphs headers registrations complete_type_rows
  (map (fun source => (source, context_rows source)) (source_contexts None)).

Theorem the_common_field_readers_select_the_original_projection : forall row,
  In row type_projection ->
  field_wire None (Macro.field_identity row) = type_wire (Macro.complete_payload row) /\
  field_type None (Macro.field_identity row) = Macro.complete_type row.
Proof.
  intros row [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]];
    split; reflexivity.
Qed.

Definition CompleteTypeFieldsAt := @P16.TypeFieldsAt Source (fun _ => ordinary) (fun _ => graphs)
  Candidate TypeField (fun _ => field_identities) field_wire field_type candidate_types.

Theorem the_common_candidate_retains_the_complete_original_type_projection :
  CompleteTypeFieldsAt None complete_candidate.
Proof.
  unfold CompleteTypeFieldsAt, P16.TypeFieldsAt.
  change (Forall2 (fun field row => fst row = field /\
    P16.TypeTransportAt ordinary graphs (field_wire None field) (field_type None field) (snd row))
    field_identities complete_type_rows).
  eapply (@Macro.the_exact_indexed_projection_satisfies_existing_canonical_type_transport
    Source Ddl.TypeAst (fun _ => PS.parameter_store) (fun _ => 0) type_head
    (fun _ => semantic_fields) legacy_type represented_type type_wire type_meaning
    (fun _ => ordinary) (fun _ => graphs) None 0 typed_parameters semantic_fields type_projection).
  - exact the_complete_physical_type_roster_uses_the_original_macro_projection.
  - intros row Hin. exact (proj1 (the_common_field_readers_select_the_original_projection row Hin)).
  - intros row Hin. exact (proj2 (the_common_field_readers_select_the_original_projection row Hin)).
Qed.

Definition CompleteContextFieldsAt := @P16.ContextFieldsAt Source Declaration F.Binding RoleCall Origin Use
  original_declarations compiled_declarations declaration_name declaration_identity declaration_sort
  declaration_role declaration_variable_role lexical_declarations object_binding declaration_frames
  source_rule_index raw_context name_bytes raw_type intern_name type_observation type_sort
  (fun _ => ordinary) (fun _ => graphs) source_origin source_uses plan_graph
  call_source call_rule call_position call_type call_origin call_uses call_result context_reference context_program
  original_family_rule normalized_family_rule generated_requests family_context_indices normalized_names compiler_names
  (fun _ => Families.categories) (fun _ => PS.ambient) legacy_family_decode call_descriptor
  Candidate (fun _ => theory) source_contexts context_parent candidate_contexts.

Theorem the_common_candidate_retains_all_ten_complete_source_contexts :
  CompleteContextFieldsAt None complete_candidate.
Proof.
  unfold CompleteContextFieldsAt, P16.ContextFieldsAt.
  change (Forall2 (fun source row => fst row = source /\ context_parent source = None /\
    ordinary = ordinary /\ graphs = graphs /\
    S.lookup_rule theory (context_reference source) = Some (context_program source) /\
    CanonicalContextAt source (snd row))
    (source_contexts None) (map (fun source => (source, context_rows source)) (source_contexts None))).
  generalize (source_contexts None) as contexts. intro contexts.
  induction contexts as [|source rest IH]; cbn; constructor; [|exact IH].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [apply every_common_context_keeps_its_original_source_program|].
  apply all_ten_common_contexts_have_complete_original_source_coverage.
Qed.

Definition registration_rows := map (fun tag => (rule_index tag, registration tag)) source_cases.

Theorem the_common_registration_rows_preserve_the_existing_metadata_checks :
  P16.MetadataChecks ordinary graphs ordinary_constructors registration_rows /\
  candidate_headers complete_candidate = P16.derived_headers theory registration_rows /\
  candidate_registrations complete_candidate = P16.derived_registrations registration_rows.
Proof.
  split; [|split; reflexivity].
  destruct the_common_registration_table_matches_all_source_programs as
    [[Howner [Hindices Hprograms]] [Hregistry [Hconstructors Hregistrations]]].
  split; [exact Hregistry|]. split; [exact Hindices|]. split; [exact Hconstructors|].
  unfold registration_rows. rewrite Forall_map. apply Forall_forall.
  intros tag Hin. rewrite Forall_forall in Hregistrations.
  specialize (Hregistrations (registration tag) (in_map registration source_cases tag Hin)).
  destruct Hregistrations as [[_ [Hseparate [_ [_ Hendpoints]]]] _].
  split; [exact Hseparate|exact Hendpoints].
Qed.

Definition raw_graph declaration := P16.raw_map
  [(P16.key_endpoint, Lower.text (PS.sort_name (G.endpoint_name declaration)));
   (P16.key_name, Lower.text (PS.sort_name (G.graph_name declaration)))].
Definition graph_member (_ : Source) := Some (P16.raw_list (map raw_graph graphs)).

Theorem the_common_graph_roster_retains_each_actual_named_record :
  P16.GraphMetadataAt (intern_name None) (graph_member None) graphs.
Proof.
  exists (map raw_graph graphs). split; [reflexivity|].
  unfold graphs. cbn [map]. repeat (apply Forall2_cons; [|]).
  all: try solve [constructor].
  all: do 2 eexists; repeat split; reflexivity.
Qed.

Definition CompleteMacroTypesAt := @Macro.MacroTypesAt Source (fun _ => ordinary) (fun _ => graphs)
  Candidate Ddl.TypeAst (fun _ => field_identities) field_wire field_type candidate_types type_head
  (fun _ => PS.parameter_store) (fun _ => PS.ordinary_rows) (fun _ => parameter_groups)
  (fun _ => semantic_fields) legacy_type represented_type type_wire type_meaning (fun _ => type_projection).

Theorem the_same_candidate_has_the_complete_macro_type_roster :
  CompleteMacroTypesAt None complete_candidate.
Proof.
  split; [exact the_common_frontend_retains_every_original_parameter_group|].
  split; [exact the_complete_physical_type_roster_uses_the_original_macro_projection|].
  split; [reflexivity|]. split; [reflexivity|]. split.
  - intros row Hin. exact (proj1 (the_common_field_readers_select_the_original_projection row Hin)).
  - intros row Hin. exact (proj2 (the_common_field_readers_select_the_original_projection row Hin)).
Qed.

Definition rule_name tag := match tag with
  | Existing P13.First => PS.label 13 | Existing P13.Second => PS.label 14
  | Existing P13.Prefer => PS.label 27 | Existing P13.Back => PS.label 28
  | Existing P13.Higher => PS.label 29 | NameStep => PS.label 15
  | FstStep => PS.label 16 | ScopeStep => PS.label 17
  end.
Definition raw_existing_endpoint constructor :=
  Lower.node (match constructor with
    | 37 => PS.label 0 | 38 => PS.label 1 | 39 => PS.label 2
    | 70 => PS.label 13 | 71 => PS.label 14 | 72 => PS.label 27 | 73 => PS.label 28
    | _ => ""%string end) [].
Definition raw_projection side family arguments :=
  Lower.node (match side with Extract.Source => "s"%string | Extract.Target => "t"%string end)
    [match arguments with [] => Lower.text family | _ => Lower.node family arguments end].
Definition raw_rule_endpoint tag side := match tag with
  | Existing old => raw_existing_endpoint
      (match side with Extract.Source => P13.control_left false old | Extract.Target => P13.control_right false old end)
  | NameStep => Lower.node (match side with Extract.Source => PS.label 3 | Extract.Target => PS.label 4 end)
      [Lower.text "x"]
  | FstStep => Lower.node (PS.label 6) [raw_projection side "r" []; Lower.text "q"]
  | ScopeStep => Lower.node (PS.label 5)
      [Lower.node "^" [Lower.text "x"; raw_projection side "f" [Lower.text "x"]]]
  end.
Definition raw_rule_fields tag :=
  (match raw_context (Some (RewriteContext tag)) with
   | [] => [] | entries => [(P16.key_context, P16.raw_list entries)] end) ++
  [(P16.key_graph, Lower.text (PS.sort_name (rule_graph tag)));
   (P16.key_left, raw_rule_endpoint tag Extract.Source);
   (P16.key_name, Lower.text (rule_name tag));
   (P16.key_right, raw_rule_endpoint tag Extract.Target)].
Definition raw_rule tag := P16.raw_map (raw_rule_fields tag).
Definition original_rules (_ : Source) := map raw_rule source_cases.
Definition raw_equation_endpoint (fresh : bool) side :=
  if fresh then match side with
  | Extract.Source => Lower.node (PS.label 7)
      [Lower.text "P"; Lower.node (PS.label 5) [Lower.text "Q"]]
  | Extract.Target => Lower.node (PS.label 5) [Lower.node "^" [Lower.text "x";
      Lower.node (PS.label 7) [Lower.text "P"; Lower.node "eval" [Lower.text "Q"; Lower.text "x"]]]]
  end else raw_existing_endpoint (match side with Extract.Source => 70 | Extract.Target => 71 end).
Definition equation_source (fresh : bool) := Some (if fresh then FreshnessEquation else OldEquation).
Definition raw_equation fresh := P16.raw_map
  [(P16.key_context, P16.raw_list (raw_context (equation_source fresh)));
   (P16.key_left, raw_equation_endpoint fresh Extract.Source);
   (P16.key_name, Lower.text (if fresh then "Extrude" else "EvidenceEquation"));
   (P16.key_premises, CV.VListNil);
   (P16.key_right, raw_equation_endpoint fresh Extract.Target)].
Definition original_equations := [raw_equation false; raw_equation true].

Theorem each_complete_raw_rule_retains_its_original_graph_and_body : forall tag,
  P16.RuleGraphAt (intern_name None) (raw_rule tag) (Some (rule_graph tag)) /\
  P16.field_value P16.key_context (raw_rule_fields tag) =
    (match raw_context (Some (RewriteContext tag)) with
     | [] => None | entries => Some (P16.raw_list entries) end) /\
  P16.field_value P16.key_left (raw_rule_fields tag) = Some (raw_rule_endpoint tag Extract.Source) /\
  P16.field_value P16.key_right (raw_rule_fields tag) = Some (raw_rule_endpoint tag Extract.Target).
Proof.
  intro tag. split.
  - exists (raw_rule_fields tag). split; [reflexivity|]. split.
    + destruct tag as [[]| | |]; repeat constructor; cbn; intuition discriminate.
    + split.
      * destruct tag as [[]| | |]; cbn [raw_rule_fields raw_context original_declarations];
          repeat (apply Forall_cons; [cbn; auto 8|]); constructor.
      * destruct tag as [[]| | |]; reflexivity.
  - destruct tag as [[]| | |]; repeat split; reflexivity.
Qed.

Module DdlSource.

Definition names bytes :=
  match intern_name None bytes with
  | Some name => Some name
  | None => option_map snd (find (fun entry => P16.same_key bytes (fst entry))
      [(Lower.bytes "body",201); (Lower.bytes "left",202); (Lower.bytes "right",203);
       (Lower.bytes "EvidenceEquation",90); (Lower.bytes "Extrude",91)])
  end.
Definition structural_type handle := match handle with
  | 40 | 41 | 42 => raw_type_value handle
  | _ => Lower.node "sort-category" [Lower.text (PS.sort_name handle)] end.
Definition type_occurrences :=
  [(200,11);(201,11);(203,10);(204,10);(205,10);(206,10);
   (207,11);(208,20);(209,10);(210,41);(211,40);(212,10);(213,42)].
Definition type_tag handle := match handle with 40 | 41 | 42 => "arrow"%string | _ => "sort-category"%string end.
Definition type_children handle := match handle with
  | 40 => [Lower.text "R";Lower.text "R"]
  | 41 => [Lower.text "Name";Lower.text "R"]
  | 42 => [Lower.text "Name";Lower.text "Proc"]
  | _ => [Lower.text (PS.sort_name handle)] end.
Definition TypeCallsAt plan position := forall original handle,
  In (original,handle) type_occurrences -> exists work,
    Lower.TypeReadbackAt plan original (position original) (type_ast handle) (structural_type handle)
      (Wire.select_wire (Ddl.type_observation (type_ast handle))) work.
Definition binding_originals := [6;8;10;12;13;14;15;60].
Definition binding_ast original := match PS.parameter original with
  | PS.Params.SSimple name ty => Ddl.PlainBinding name (type_ast ty)
  | PS.Params.SAbstraction _ body ty => Ddl.BinderBinding 31 body (type_ast ty)
  | _ => Ddl.PlainBinding 202 (Ddl.Category 10) end.
Definition binding_tag original := if Nat.eqb original 10 then "binder"%string else "binding"%string.
Definition binding_children original := match original with
  | 10 => [Lower.text "x"; Lower.text "body"; Lower.text "Name"; Lower.text "Proc"]
  | 6 | 8 => [Lower.text "left"; structural_type 11]
  | 13 | 15 => [Lower.text "right"; structural_type 10]
  | 60 => [Lower.text "left"; structural_type 40]
  | _ => [Lower.text "left"; structural_type 10] end.
Definition binding_value original := Lower.node (binding_tag original) (binding_children original).
Definition context_type declaration := structural_type (declaration_sort None declaration).
Definition context_entry declaration := Lower.node "rewrite-binding"
  [Lower.text (spelling declaration); context_type declaration].
Definition context_entries source := map context_entry (original_declarations source).
Definition variable name := Lower.node "ast-var" [Lower.text name].
Definition application label arguments := Lower.node "ast-sexp" [Lower.text label; Lower.node "sequence" arguments].
Definition abstraction name body := Lower.node "ast-abs" [Lower.text name; body].
Definition projection side family arguments := application
  (match side with Extract.Source => "s"%string | Extract.Target => "t"%string end)
  [match arguments with [] => variable family | _ => application family arguments end].
Definition existing_endpoint constructor := application
  (match constructor with 37 => PS.label 0 | 38 => PS.label 1 | 39 => PS.label 2
  | 70 => PS.label 13 | 71 => PS.label 14 | 72 => PS.label 27 | 73 => PS.label 28 | _ => ""%string end) [].
Definition rule_endpoint tag side := match tag with
  | Existing old => existing_endpoint
      (match side with Extract.Source => P13.control_left false old | Extract.Target => P13.control_right false old end)
  | NameStep => application (match side with Extract.Source => PS.label 3 | Extract.Target => PS.label 4 end) [variable "x"]
  | FstStep => application (PS.label 6) [projection side "r" []; variable "q"]
  | ScopeStep => application (PS.label 5) [abstraction "x" (projection side "f" [variable "x"])] end.
Definition rule_tag tag := match original_declarations (Some (RewriteContext tag)) with
  | [] => "rewrite"%string | _ => "rewrite-typed"%string end.
Definition rule_children tag := [Lower.text (rule_name tag)] ++
  (match original_declarations (Some (RewriteContext tag)) with
   | [] => [] | _ => [Lower.node "sequence" (context_entries (Some (RewriteContext tag)))] end) ++
  [Lower.node "sequence" []; rule_endpoint tag Extract.Source; rule_endpoint tag Extract.Target].
Definition rule_value tag := Lower.node (rule_tag tag) (rule_children tag).
Definition equation_endpoint (fresh : bool) side :=
  if fresh then match side with
  | Extract.Source => application (PS.label 7) [variable "P"; application (PS.label 5) [variable "Q"]]
  | Extract.Target => application (PS.label 5) [abstraction "x" (application (PS.label 7)
      [variable "P"; Lower.node "ast-subst" [variable "Q"; variable "x"]])]
  end else existing_endpoint (match side with Extract.Source => 70 | Extract.Target => 71 end).
Definition equation_ast (fresh : bool) := Ddl.equation_ast
  (Some (if fresh then 91 else 90,
    map (fun entry => (declaration_name entry, type_ast (declaration_sort None entry)))
      (original_declarations (equation_source fresh)))) None
  (if fresh then 152 else 150) (if fresh then 153 else 151).
Definition equation_children (fresh : bool) :=
  [Lower.text (if fresh then "Extrude" else "EvidenceEquation");
   Lower.node "sequence" (context_entries (equation_source fresh)); Lower.node "sequence" [];
   equation_endpoint fresh Extract.Source; equation_endpoint fresh Extract.Target].
Definition equation_value fresh := Lower.node "equation-typed" (equation_children fresh).
Definition term_rows := [0;1;2;3;4;5;6;7;30].
Definition term_parameters row := map binding_value (PS.parameter_handles row).
Definition term_children row syntax :=
  [Lower.text (PS.label row); Lower.node "sequence" (term_parameters row);
   Lower.node "sequence" (syntax row); Lower.text (PS.sort_name (PS.result_sort row))].
Definition term_value row syntax := Lower.node "term" (term_children row syntax).
Definition graph_cases index := match index with
  | 0 => [Existing P13.First;Existing P13.Second;NameStep;FstStep;ScopeStep]
  | 1 => [Existing P13.Prefer;Existing P13.Back]
  | _ => [Existing P13.Higher] end.
Definition graph_name index := nth index [20;21;22] 20.
Definition graph_endpoint index := nth index [10;20;21] 10.
Definition graph_ast index := Ddl.graph_ast (Some (if Nat.eqb index 0 then 169 else 164 + index))
  (Some (graph_name index,graph_endpoint index)) (map (fun tag => 130 + rule_index tag) (graph_cases index)).
Definition graph_children index := [Lower.text (PS.sort_name (graph_name index));
  Lower.text (PS.sort_name (graph_endpoint index)); Lower.node "sequence" (map rule_value (graph_cases index))].
Definition graph_value index := Lower.node "rewrites-named" (graph_children index).
Definition build base block := Lower.node "build" [base;block].
Definition type_base := build (Lower.node "empty" []) (Lower.node "types" [Lower.node "sequence"
  [Lower.node "category-noadmit" [Lower.text "Proc"]; Lower.node "category" [Lower.text "Name"];
   Lower.node "category-noadmit" [Lower.text "Wrapper"]]]).
Definition terms_base syntax := build type_base (Lower.node "terms"
  [Lower.node "sequence" (map (fun row => term_value row syntax) (seq 0 8))]).
Definition graph_base index syntax := match index with
  | 0 => terms_base syntax
  | 1 => build (terms_base syntax) (graph_value 0)
  | _ => build (build (terms_base syntax) (graph_value 0)) (graph_value 1) end.
Definition graph_build index syntax := build (graph_base index syntax) (graph_value index).
Definition equation_block := Lower.node "equations" [Lower.node "sequence" [equation_value false;equation_value true]].
Definition transformer_block syntax := Lower.node "terms" [Lower.node "sequence" [term_value 30 syntax]].
Definition transformer_build syntax := build (graph_build 2 syntax) (transformer_block syntax).
Definition complete_build syntax := build (transformer_build syntax) equation_block.
Definition structural_root syntax := Lower.node "theory"
  [Lower.text "IntegratedRewrite"; Lower.node "sequence" []; complete_build syntax].
Definition returned_value syntax := Lower.node "mettail-ddl-ast/2" [structural_root syntax].
Definition child_results syntax handle :=
  match handle with
  | 150 => Some (equation_endpoint false Extract.Source)
  | 151 => Some (equation_endpoint false Extract.Target)
  | 152 => Some (equation_endpoint true Extract.Source)
  | 153 => Some (equation_endpoint true Extract.Target)
  | 160 => Some (equation_value false) | 161 => Some (equation_value true)
  | 162 => Some (graph_value 0) | 163 => Some (graph_value 1) | 164 => Some (graph_value 2)
  | 165 => Some (graph_build 0 syntax) | 166 => Some (graph_build 1 syntax) | 167 => Some (graph_build 2 syntax)
  | 168 => Some type_base | 169 => Some (terms_base syntax)
  | 170 => Some equation_block | 171 => Some (complete_build syntax)
  | 172 => Some (structural_root syntax) | 173 => Some (returned_value syntax)
  | 174 => Some (transformer_block syntax) | 175 => Some (transformer_build syntax)
  | _ => match find (fun tag => Nat.eqb handle (130 + rule_index tag)) source_cases with
    | Some tag => Some (rule_value tag)
    | None => match find (fun original => Nat.eqb handle (20 + original)) binding_originals with
      | Some original => Some (binding_value original)
      | None => match find (fun row => Nat.eqb handle (90 + row)) term_rows with
        | Some row => Some (term_value row syntax)
        | None => option_map (fun row => structural_type (snd row))
            (find (fun row => Nat.eqb handle (fst row)) type_occurrences)
        end
      end
    end
  end.

Theorem the_same_binding_branches_retain_the_original_function_and_base_types : forall original,
  In original binding_originals ->
  Lower.BindingFieldsAt names (binding_ast original) (binding_tag original) (binding_children original).
Proof.
  intros original Hin. cbn in Hin. repeat (destruct Hin as [<-|Hin]); try contradiction.
  all: first [apply Lower.old_binder_fields; reflexivity
    |apply Lower.plain_fields; [reflexivity|]].
  all: unfold Lower.SelectedTypeAt; cbn [binding_ast type_ast PS.source_type Ddl.type_observation Wire.select_wire
    Wire.encode_canonical structural_type raw_type_value]; repeat constructor; reflexivity.
Qed.

Theorem all_three_graph_branches_select_the_same_grouped_source_rules : forall syntax index,
  index < 3 -> Lower.GraphFieldsAt names (child_results syntax) (graph_ast index)
    (graph_base index syntax) "rewrites-named" (graph_children index).
Proof.
  intros syntax index Hindex. do 3 (destruct index as [|index];
    [apply Lower.named_graph_fields; try reflexivity;
      [apply Lower.explicit_base; reflexivity|repeat constructor; reflexivity]|]). lia.
Qed.

Theorem both_typed_equation_branches_keep_the_exact_context_and_endpoints : forall syntax fresh,
  Lower.EquationFieldsAt names (child_results syntax) (equation_ast fresh)
    "equation-typed" (equation_children fresh).
Proof.
  intros syntax []; eapply Lower.typed_equation_fields; try reflexivity.
  - constructor; [constructor; [reflexivity|]|].
    + unfold Lower.SelectedTypeAt. repeat constructor.
    + constructor; [constructor; [reflexivity|]|constructor].
      unfold Lower.SelectedTypeAt. repeat constructor; reflexivity.
  - repeat split; constructor.
  - constructor.
  - repeat split; constructor.
Qed.

Theorem original_binding_outputs_are_the_children_of_the_same_terms : forall syntax row original,
  In row term_rows -> In original (PS.parameter_handles row) ->
  child_results syntax (20 + original) = Some (binding_value original) /\
  In (binding_value original) (term_parameters row) /\
  child_results syntax (90 + row) = Some (term_value row syntax).
Proof.
  intros syntax row original Hrow Hparameter.
  cbn in Hrow. repeat (destruct Hrow as [<-|Hrow]); try contradiction;
    cbn in Hparameter; try contradiction;
    repeat (destruct Hparameter as [<-|Hparameter]); try contradiction.
  all: solve [split; [reflexivity|]; split; [apply in_map; cbn; tauto|reflexivity]].
Qed.

Theorem the_enclosing_builds_use_the_same_graph_equation_and_term_outputs : forall syntax,
  (forall index, index < 3 ->
    child_results syntax (162 + index) = Some (graph_value index) /\
    child_results syntax (165 + index) = Some (build (graph_base index syntax) (graph_value index))) /\
  child_results syntax 170 = Some (Lower.node "equations"
    [Lower.node "sequence" [equation_value false;equation_value true]]) /\
  child_results syntax 171 = Some (build (transformer_build syntax) equation_block) /\
  child_results syntax 172 = Some (structural_root syntax) /\
  child_results syntax 173 = Some (returned_value syntax).
Proof.
  intro syntax. split.
  - intros index Hindex. do 3 (destruct index as [|index]; [split;reflexivity|]). lia.
  - repeat split; reflexivity.
Qed.


Definition type_call (original handle : nat) := (original,type_tag handle,type_children handle).
Definition binding_call original := (20 + original,binding_tag original,binding_children original).
Definition term_call row syntax := (90 + row,"term"%string,term_children row syntax).
Definition graph_call index := (162 + index,"rewrites-named"%string,graph_children index).
Definition equation_call (fresh : bool) := (if fresh then 161 else 160,"equation-typed"%string,equation_children fresh).
Definition selected_finishes syntax :=
  [term_call 0 syntax;term_call 1 syntax;term_call 2 syntax;
   type_call 200 11;binding_call 6;term_call 3 syntax;
   type_call 201 11;binding_call 8;term_call 4 syntax;
   binding_call 10;term_call 5 syntax;
   type_call 203 10;binding_call 12;type_call 204 10;binding_call 13;term_call 6 syntax;
   type_call 205 10;binding_call 14;type_call 206 10;binding_call 15;term_call 7 syntax;
   type_call 207 11;type_call 208 20;type_call 209 10;type_call 210 41;
   graph_call 0;(165,"build"%string,[graph_base 0 syntax;graph_value 0]);
   graph_call 1;(166,"build"%string,[graph_base 1 syntax;graph_value 1]);
   graph_call 2;(167,"build"%string,[graph_base 2 syntax;graph_value 2]);
   type_call 211 40;binding_call 60;term_call 30 syntax;
   (174,"terms"%string,[Lower.node "sequence" [term_value 30 syntax]]);
   (175,"build"%string,[graph_build 2 syntax;transformer_block syntax]);
   equation_call false;type_call 212 10;type_call 213 42;equation_call true;
   (170,"equations"%string,[Lower.node "sequence" [equation_value false;equation_value true]]);
   (171,"build"%string,[transformer_build syntax;equation_block]);
   (172,"theory"%string,[Lower.text "IntegratedRewrite";Lower.node "sequence" [];complete_build syntax]);
   (173,"mettail-ddl-ast/2"%string,[structural_root syntax])].

Definition parent_calls syntax :=
  map (fun row => (90 + row,"term"%string,term_children row syntax)) term_rows ++
  [(165,"build"%string,[graph_base 0 syntax;graph_value 0]);
   (166,"build"%string,[graph_base 1 syntax;graph_value 1]);
   (167,"build"%string,[graph_base 2 syntax;graph_value 2]);
   (174,"terms"%string,[Lower.node "sequence" [term_value 30 syntax]]);
   (175,"build"%string,[graph_build 2 syntax;transformer_block syntax]);
   (170,"equations"%string,[Lower.node "sequence" [equation_value false;equation_value true]]);
   (171,"build"%string,[transformer_build syntax;equation_block]);
   (172,"theory"%string,[Lower.text "IntegratedRewrite";Lower.node "sequence" [];complete_build syntax]);
   (173,"mettail-ddl-ast/2"%string,[structural_root syntax])].
Definition SharedChildrenAt plan syntax := forall handle value,
  child_results syntax handle = Some value -> Lower.plan_child_result plan handle = Some value.
Definition OriginalCallsAt plan syntax position :=
  Lower.plan_names plan = names /\ SharedChildrenAt plan syntax /\
  (forall original, In original binding_originals ->
    Lower.plan_binding_source plan (20 + original) = Some (binding_ast original) /\
    exists before after, Lower.NodeCallAt plan (20 + original) (position (20 + original))
      (binding_tag original) (binding_children original) before after) /\
  (forall index, index < 3 ->
    Lower.plan_graph_source plan (162 + index) = Some (graph_ast index) /\
    exists before after, Lower.NodeCallAt plan (162 + index) (position (162 + index))
      "rewrites-named" (graph_children index) before after) /\
  (forall fresh : bool, Lower.plan_equation_source plan (if fresh then 161 else 160) = Some (equation_ast fresh) /\
    exists before after, Lower.NodeCallAt plan (if fresh then 161 else 160)
      (position (if fresh then 161 else 160)) "equation-typed" (equation_children fresh) before after) /\
  (forall original tag children, In (original,tag,children) (parent_calls syntax) ->
    exists before after, Lower.NodeCallAt plan original (position original) tag children before after) /\
  Lower.TerminalCallAt plan (position 173).

Theorem the_original_plan_calls_join_the_same_source_branches_and_publication :
  forall plan syntax position returned,
  OriginalCallsAt plan syntax position -> Lower.publish_plan plan = Some returned ->
  (forall original, In original binding_originals ->
    Lower.DecodedBindingAt names (binding_tag original) (binding_children original)
      (fst (Lower.binding_names (binding_ast original))) (snd (Lower.binding_names (binding_ast original)))
      (Ddl.type_observation (Ddl.binding_type (binding_ast original))) /\
    Lower.plan_child_result plan (20 + original) = Some (binding_value original)) /\
  (forall index, index < 3 ->
    Lower.ChildRosterAt (Lower.plan_child_result plan) (Ddl.graph_rules (graph_ast index))
      (map rule_value (graph_cases index)) /\
    Lower.DecodedGraphAt names "rewrites-named" (graph_children index) (Ddl.graph_header (graph_ast index))
      (map rule_value (graph_cases index)) /\
    Lower.plan_child_result plan (162 + index) = Some (graph_value index)) /\
  (forall fresh, Lower.EquationChildrenAt names (Lower.plan_child_result plan) (equation_ast fresh) []
      (equation_endpoint fresh Extract.Source) (equation_endpoint fresh Extract.Target) /\
    Lower.DecodedEquationAt names "equation-typed" (equation_children fresh)
      (Lower.observed_context (equation_ast fresh)) []
      (equation_endpoint fresh Extract.Source) (equation_endpoint fresh Extract.Target) /\
    Lower.plan_child_result plan (if fresh then 161 else 160) = Some (equation_value fresh)) /\
  (forall original tag children, In (original,tag,children) (parent_calls syntax) ->
    exists before after prefix,
      Lower.NodeCallAt plan original (position original) tag children before after /\
      before = prefix ++ children /\ after = prefix ++ [Lower.node tag children]) /\
  returned = returned_value syntax.
Proof.
  intros plan syntax position returned [Hnames [Hchildren [Hbindings [Hgraphs [Hequations [Hparents Hterminal]]]]]] Hpublished.
  split.
  - intros original Hin. destruct (Hbindings original Hin) as [Hsource [before [after Hcall]]].
    assert (Hbranch : Lower.BindingFieldsAt (Lower.plan_names plan) (binding_ast original)
      (binding_tag original) (binding_children original)).
    { rewrite Hnames. now apply the_same_binding_branches_retain_the_original_function_and_base_types. }
    pose proof (Lower.binding_call_joins_the_original_ast_to_its_actual_finish_position
      plan (20+original) (position (20+original)) (binding_ast original) (binding_tag original)
      (binding_children original) before after Hsource Hbranch Hcall) as [Hdecoded _].
    rewrite Hnames in Hdecoded. split; [exact Hdecoded|]. apply Hchildren.
    cbn in Hin. repeat (destruct Hin as [<-|Hin]); try contradiction; reflexivity.
  - split.
    + intros index Hindex. destruct (Hgraphs index Hindex) as [Hsource [before [after Hcall]]].
      assert (Hbranch : Lower.GraphFieldsAt (Lower.plan_names plan) (Lower.plan_child_result plan)
        (graph_ast index) (graph_base index syntax) "rewrites-named" (graph_children index)).
      { rewrite Hnames. revert Hindex. do 3 (destruct index as [|index]; [intro Hindex;
          apply Lower.named_graph_fields; try reflexivity;
          [apply Lower.explicit_base; apply Hchildren; reflexivity
          |repeat (apply Forall2_cons; [apply Hchildren; reflexivity|]); constructor]|]). lia. }
      pose proof (Lower.graph_call_joins_the_original_ast_to_its_actual_finish_position plan (162+index)
        (position (162+index)) (graph_ast index) (graph_base index syntax) "rewrites-named"
        (graph_children index) before after Hsource Hbranch Hcall) as [values [prefix [Hrows [Hdecoded _]]]].
      rewrite Hnames in Hdecoded.
      assert (Hvalues : values = map rule_value (graph_cases index)).
      { inversion Hdecoded; subst.
        destruct index as [|[|[|index]]]; try lia.
        all: destruct values as [|v1 [|v2 [|v3 [|v4 [|v5 [|v6 tail]]]]]];
          cbn [P16.raw_list fold_right graph_cases map] in H1 |- *; congruence. }
      subst values. split; [exact Hrows|]. split; [exact Hdecoded|]. apply Hchildren.
      do 3 (destruct index as [|index]; [reflexivity|]). lia.
    + split.
      * intro fresh. destruct (Hequations fresh) as [Hsource [before [after Hcall]]].
        assert (Hbranch : Lower.EquationFieldsAt (Lower.plan_names plan) (Lower.plan_child_result plan)
          (equation_ast fresh) "equation-typed" (equation_children fresh)).
        { rewrite Hnames. destruct fresh; eapply Lower.typed_equation_fields; try reflexivity.
          - constructor; [constructor; [reflexivity|]|].
            + unfold Lower.SelectedTypeAt. repeat constructor.
            + constructor; [constructor; [reflexivity|]|constructor].
              unfold Lower.SelectedTypeAt. repeat constructor; reflexivity.
          - split; [constructor|]. split; apply Hchildren; reflexivity.
          - constructor.
          - split; [constructor|]. split; apply Hchildren; reflexivity. }
        pose proof (Lower.equation_call_joins_the_original_ast_to_its_actual_finish_position plan
          (if fresh then 161 else 160) (position (if fresh then 161 else 160)) (equation_ast fresh)
          "equation-typed" (equation_children fresh) before after Hsource Hbranch Hcall)
          as [fresh_values [left [right [prefix [Hendpoints [Hdecoded _]]]]]].
        rewrite Hnames in Hendpoints,Hdecoded.
        assert (Hempty : fresh_values = []).
        { pose proof (proj1 Hendpoints) as Hfresh. destruct fresh; inversion Hfresh; reflexivity. }
        subst fresh_values.
        assert (Hvalues : left = equation_endpoint fresh Extract.Source /\
          right = equation_endpoint fresh Extract.Target).
        { destruct fresh; inversion Hdecoded; subst; split; reflexivity. }
        destruct Hvalues as [-> ->]. split; [exact Hendpoints|]. split; [exact Hdecoded|].
        apply Hchildren. destruct fresh; reflexivity.
      * split.
        -- intros original tag children Hin. destruct (Hparents original tag children Hin) as [before [after Hcall]].
           pose proof Hcall as [_ [_ Hfinish]].
           destruct (Lower.finish_node_consumes_its_actual_ordered_children _ _ _ _ _ _ Hfinish)
             as [prefix [Hbefore Hafter]]. exists before,after,prefix. auto.
        -- destruct (Hparents 173 "mettail-ddl-ast/2"%string [structural_root syntax]
             ltac:(unfold parent_calls; apply in_or_app; right; cbn; tauto)) as [before [after Hcall]].
           eapply Lower.terminal_publication_returns_the_same_finished_node; eassumption.
Qed.


Section ObservedOperationBlocks.
Variable syntax : nat -> list CV.Value.
Definition OperationObservation :=
  (option ((string * nat) + nat) * option nat * option (list CV.Value * list CV.Value))%type.
Variable unchanged_entries : nat -> list OperationObservation.
Variable observed_prefix : nat -> list CV.Value.
Variable interval_entry interval_exit : nat -> list CV.Value.
Variable remaining : RholangInitialGraphResources.Allowance.
Variable decoder_call : CV.Value -> option (Wire.WireValue * list WireAdmission.DepthObservation).
Variable depth_budget : WireAdmission.SectionedDepthBudget.
Definition finish_prefix original := if Nat.eqb original 173 then [] else observed_prefix original.
Definition finish_entry call := let '(original,tag,children) := call in
  (Some (inl (tag,List.length children)) : option ((string * nat) + nat), Some original,
   Some (finish_prefix original ++ children,finish_prefix original ++ [Lower.node tag children])).
Definition operation_segment call := let '(original,_,_) := call in
  unchanged_entries original ++ [finish_entry call].
Definition operation_transcript := List.concat (map operation_segment (selected_finishes syntax)).
Definition previous_values index := match index with
  | 0 => []
  | S previous => match nth_error (selected_finishes syntax) previous with
    | Some (original,tag,children) => finish_prefix original ++ [Lower.node tag children]
    | None => [] end
  end.
Definition OriginalIntervalsAt := forall index original tag children,
  nth_error (selected_finishes syntax) index = Some (original,tag,children) ->
  interval_entry original = previous_values index /\
  interval_exit original = finish_prefix original ++ children /\
  (unchanged_entries original = [] -> interval_entry original = interval_exit original) /\
  Forall (fun entry => forall slot, fst (fst entry) <> Some (inr slot)) (unchanged_entries original) /\
  (forall operation origin before after,
    hd_error (unchanged_entries original) = Some (operation,origin,Some (before,after)) ->
    before = interval_entry original) /\
  (forall operation origin before after,
    last (unchanged_entries original) (None,None,None) = (operation,origin,Some (before,after)) ->
    after = interval_exit original).
Definition finish_ordinal original :=
  match find (fun entry => Nat.eqb original (fst (fst (snd entry))))
    (combine (seq 0 (List.length (selected_finishes syntax))) (selected_finishes syntax)) with
  | Some entry => fst entry | None => 0 end.
Definition finish_position original :=
  List.length (List.concat (map operation_segment (firstn (finish_ordinal original) (selected_finishes syntax)))) +
  List.length (unchanged_entries original).
Definition original_binding original := option_map binding_ast
  (find (fun binding => Nat.eqb original (20 + binding)) binding_originals).
Definition original_graph original := match original with
  | 162 => Some (graph_ast 0) | 163 => Some (graph_ast 1) | 164 => Some (graph_ast 2) | _ => None end.
Definition original_equation original := match original with
  | 160 => Some (equation_ast false) | 161 => Some (equation_ast true) | _ => None end.
Definition original_type original := option_map (fun entry => type_ast (snd entry))
  (find (fun entry => Nat.eqb original (fst entry)) type_occurrences).
Definition observed_plan : Lower.PlanObservation := {|
  Lower.plan_operations := map (fun entry => fst (fst entry)) operation_transcript;
  Lower.plan_origin := fun position => match nth_error operation_transcript position with
    | Some entry => snd (fst entry) | None => None end;
  Lower.plan_names := names;
  Lower.plan_child_result := child_results syntax;
  Lower.plan_binding_source := original_binding;
  Lower.plan_graph_source := original_graph;
  Lower.plan_equation_source := original_equation;
  Lower.plan_type_source := original_type;
  Lower.plan_process_source := fun _ => None;
  Lower.plan_process_jobs := [];
  Lower.plan_values_at := fun position => match nth_error operation_transcript position with
    | Some entry => snd entry | None => None end;
  Lower.plan_slots_at := fun _ => Some ([],[]);
  Lower.plan_result := RholangInitialGraphResources.Accepted remaining ([],[returned_value syntax]);
  Lower.plan_decoder_call := decoder_call;
  Lower.plan_depth_budget := depth_budget
|}.

Lemma each_selected_finish_keeps_its_position_after_complete_unchanged_blocks : forall original tag children,
  nth_error (selected_finishes syntax) (finish_ordinal original) = Some (original,tag,children) ->
  nth_error operation_transcript (finish_position original) = Some (finish_entry (original,tag,children)).
Proof.
  intros original tag children Hselected.
  apply nth_error_split in Hselected. destruct Hselected as [before [after [Hlist Hlength]]].
  assert (Hprefix : firstn (finish_ordinal original) (selected_finishes syntax) = before).
  { rewrite Hlist, <- Hlength, firstn_app, firstn_all, Nat.sub_diag. cbn. now rewrite app_nil_r. }
  unfold finish_position. rewrite Hprefix. unfold operation_transcript. rewrite Hlist, map_app, concat_app.
  cbn [map List.concat].
  rewrite nth_error_app2 by lia.
  replace (List.length (List.concat (map operation_segment before)) +
    List.length (unchanged_entries original) - List.length (List.concat (map operation_segment before)))
    with (List.length (unchanged_entries original)) by lia.
  unfold operation_segment. cbn [fst snd]. rewrite <- app_assoc.
  rewrite nth_error_app2 by lia.
  rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma every_selected_finish_supplies_its_original_node_call : forall original tag children,
  nth_error (selected_finishes syntax) (finish_ordinal original) = Some (original,tag,children) ->
  Lower.NodeCallAt observed_plan original (finish_position original) tag children
    (finish_prefix original ++ children) (finish_prefix original ++ [Lower.node tag children]).
Proof.
  intros original tag children Hselected.
  pose proof (each_selected_finish_keeps_its_position_after_complete_unchanged_blocks original tag children Hselected) as Hentry.
  unfold Lower.NodeCallAt. split.
  - cbn [observed_plan Lower.plan_origin]. now rewrite Hentry.
  - split.
    + cbn [observed_plan Lower.plan_values_at]. now rewrite Hentry.
    + unfold Lower.FinishNodeAt. split.
      * change (nth_error (map (fun entry : OperationObservation => fst (fst entry)) operation_transcript)
          (finish_position original) = Some (Some (inl (tag,List.length children)))).
        rewrite nth_error_map, Hentry. reflexivity.
      * exists (finish_prefix original). split; [reflexivity|].
        unfold DdlFinishErasure.assemble_suffix. rewrite length_app.
        assert (Hbound : Nat.leb (List.length children)
          (List.length (finish_prefix original) + List.length children) = true)
          by (apply Nat.leb_le; lia).
        rewrite Hbound.
        replace (List.length (finish_prefix original) + List.length children - List.length children)
          with (List.length (finish_prefix original)) by lia.
        rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r,
          skipn_app, skipn_all, Nat.sub_diag, skipn_O. reflexivity.
Qed.


Lemma the_constructed_plan_has_the_original_terminal_call :
  Lower.TerminalCallAt observed_plan (finish_position 173).
Proof.
  assert (Hlast : selected_finishes syntax = firstn 43 (selected_finishes syntax) ++
    [(173,"mettail-ddl-ast/2"%string,[structural_root syntax])]) by reflexivity.
  assert (Hordinal : finish_ordinal 173 = 43) by reflexivity.
  split.
  - cbn [observed_plan Lower.plan_operations]. rewrite length_map.
    unfold finish_position. rewrite Hordinal. unfold operation_transcript.
    rewrite Hlast, map_app, concat_app. cbn [map List.concat]. rewrite app_nil_r.
    rewrite length_app. unfold operation_segment. cbn [fst snd].
    rewrite length_app. cbn. lia.
  - pose proof (every_selected_finish_supplies_its_original_node_call 173 "mettail-ddl-ast/2"%string
      [structural_root syntax] ltac:(reflexivity)) as [_ [Hstate _]].
    exists remaining,[structural_root syntax],[returned_value syntax],[],[].
    split; [exact Hstate|]. split; reflexivity.
Qed.

Theorem the_finite_plan_constructs_every_required_source_branch_call :
  OriginalCallsAt observed_plan syntax finish_position /\
  Lower.publish_plan observed_plan = Some (returned_value syntax).
Proof.
  split; [|reflexivity]. unfold OriginalCallsAt.
  split; [reflexivity|]. split; [intros handle value Hvalue;exact Hvalue|].
  split.
  - intros original Hin. cbn in Hin. repeat (destruct Hin as [<-|Hin]); try contradiction.
    all: split; [reflexivity|]; do 2 eexists;
      apply every_selected_finish_supplies_its_original_node_call; reflexivity.
  - split.
    + intros index Hindex. destruct index as [|[|[|index]]]; try lia.
      all: split; [reflexivity|]; do 2 eexists;
        apply every_selected_finish_supplies_its_original_node_call; reflexivity.
    + split.
      * intros [].
        all: split; [reflexivity|]; do 2 eexists;
          apply every_selected_finish_supplies_its_original_node_call; reflexivity.
      * split.
        -- intros original tag children Hin. unfold parent_calls in Hin. apply in_app_or in Hin.
           destruct Hin as [Hin|Hin].
           ++ apply in_map_iff in Hin. destruct Hin as [row [Hequal Hrow]]. inversion Hequal; subst.
              cbn in Hrow. repeat (destruct Hrow as [<-|Hrow]); try contradiction.
              all: do 2 eexists; apply every_selected_finish_supplies_its_original_node_call; reflexivity.
           ++ cbn in Hin. repeat (destruct Hin as [Hequal|Hin]); try contradiction;
                inversion Hequal; subst; do 2 eexists;
                apply every_selected_finish_supplies_its_original_node_call; reflexivity.
        -- exact the_constructed_plan_has_the_original_terminal_call.
Qed.

Definition OriginalTypeDecoderAt := forall original handle,
  In (original,handle) type_occurrences -> exists work,
    decoder_call (structural_type handle) =
      Some (Wire.select_wire (Ddl.type_observation (type_ast handle)),work) /\
    WireAdmission.admit_depth_worklist depth_budget work = true.

Lemma each_original_type_occurrence_has_its_actual_selected_finish : forall original handle,
  In (original,handle) type_occurrences ->
  original_type original = Some (type_ast handle) /\
  nth_error (selected_finishes syntax) (finish_ordinal original) = Some (type_call original handle) /\
  Lower.SelectedTypeAt names (type_ast handle) (structural_type handle) /\
  structural_type handle = Lower.node (type_tag handle) (type_children handle).
Proof.
  intros original handle Hin. cbn in Hin.
  repeat (destruct Hin as [Hequal|Hin]); try contradiction; inversion Hequal; subst.
  all: split; [reflexivity|]; split; [reflexivity|]; split; [|reflexivity].
  all: unfold Lower.SelectedTypeAt; repeat constructor; reflexivity.
Qed.

Theorem the_same_plan_retains_each_original_type_decoder_and_depth_call :
  OriginalTypeDecoderAt -> TypeCallsAt observed_plan finish_position.
Proof.
  intros Hdecoder original handle Hin.
  destruct (each_original_type_occurrence_has_its_actual_selected_finish original handle Hin)
    as [Hsource [Hselected [Htype Hraw]]].
  destruct (Hdecoder original handle Hin) as [work [Hdecode Hdepth]]. exists work.
  unfold Lower.TypeReadbackAt. split; [exact Hsource|].
  split; [exact Htype|]. split; [exact Htype|]. split; [exact Hdecode|].
  split; [exact Hdepth|].
  exists (type_tag handle),(type_children handle),
    (finish_prefix original ++ type_children handle),
    (finish_prefix original ++ [Lower.node (type_tag handle) (type_children handle)]),
    (finish_prefix original).
  split; [now apply every_selected_finish_supplies_its_original_node_call|].
  split; [now rewrite Hraw|exact Hraw].
Qed.

Theorem the_original_intervals_and_extension_finishes_form_one_ddl_control :
  OriginalIntervalsAt -> OriginalTypeDecoderAt ->
  exists plan position,
    Lower.plan_operations plan = map (fun entry => fst (fst entry)) operation_transcript /\
    Lower.plan_origin plan = Lower.plan_origin observed_plan /\
    Lower.plan_values_at plan = Lower.plan_values_at observed_plan /\
    OriginalIntervalsAt /\ OriginalCallsAt plan syntax position /\
    TypeCallsAt plan position /\ Lower.publish_plan plan = Some (returned_value syntax).
Proof.
  intros Hintervals Hdecoder. exists observed_plan,finish_position.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Hintervals|].
  destruct the_finite_plan_constructs_every_required_source_branch_call as [Hcalls Hpublished].
  split; [exact Hcalls|]. split; [now apply the_same_plan_retains_each_original_type_decoder_and_depth_call|].
  exact Hpublished.
Qed.

End ObservedOperationBlocks.

End DdlSource.

Section OriginalSourceCalls.
Variable compiled_rule : Source -> nat -> CV.Value -> option (nat * S.SourceRule).
Variable evidence_constructor : Source -> nat -> option nat.
Variable source_candidate : Source -> option Candidate.

Definition OriginalRuleCallsAt := forall tag,
  compiled_rule None (rule_index tag) (raw_rule tag) = Some (rule_index tag, rule_program tag) /\
  evidence_constructor None (rule_index tag) = Some (rule_constructor tag).

Theorem the_original_complete_rule_calls_derive_the_same_registration_rows :
  OriginalRuleCallsAt ->
  P16.CompiledRulesAt None theory intern_name original_rules compiled_rule evidence_constructor registration_rows.
Proof.
  intros Hcalls. unfold P16.CompiledRulesAt, original_rules, registration_rows, source_cases.
  cbn [map app].
  repeat (eapply P16.rules_named;
    [exact (proj1 (each_complete_raw_rule_retains_its_original_graph_and_body _))
    |exact (proj1 (Hcalls _))
    |reflexivity
    |exact (proj2 (Hcalls _))
    |]).
  constructor.
Qed.

Definition CompleteCandidateAt := @P16.SourceCandidateAt Source Declaration F.Binding RoleCall Origin Use
  original_declarations compiled_declarations declaration_name declaration_identity declaration_sort
  declaration_role declaration_variable_role lexical_declarations object_binding declaration_frames
  source_rule_index raw_context name_bytes raw_type intern_name type_observation type_sort
  (fun _ => ordinary) (fun _ => graphs) source_origin source_uses plan_graph
  call_source call_rule call_position call_type call_origin call_uses call_result context_reference context_program
  original_family_rule normalized_family_rule generated_requests family_context_indices normalized_names compiler_names
  (fun _ => Families.categories) (fun _ => PS.ambient) legacy_family_decode call_descriptor
  Candidate TypeField (fun _ => theory) graph_member original_rules compiled_rule evidence_constructor
  (fun _ => ordinary_constructors) (fun _ => field_identities) field_wire field_type source_contexts context_parent
  candidate_theory candidate_graphs candidate_headers candidate_registrations candidate_types candidate_contexts
  source_candidate (fun _ => true) (fun _ => 3).

Theorem the_original_source_calls_supply_one_complete_common_candidate :
  OriginalRuleCallsAt -> source_candidate None = Some complete_candidate ->
  CompleteCandidateAt None complete_candidate registration_rows.
Proof.
  intros Hcalls Hcandidate. constructor.
  - exact Hcandidate.
  - split; [intros _; left; discriminate|intros _; reflexivity].
  - intros _. now left.
  - reflexivity.
  - exact the_common_graph_roster_retains_each_actual_named_record.
  - now apply the_original_complete_rule_calls_derive_the_same_registration_rows.
  - exact (proj1 the_common_registration_rows_preserve_the_existing_metadata_checks).
  - reflexivity.
  - exact (proj1 (proj2 the_common_registration_rows_preserve_the_existing_metadata_checks)).
  - exact (proj2 (proj2 the_common_registration_rows_preserve_the_existing_metadata_checks)).
  - exact the_common_candidate_retains_the_complete_original_type_projection.
  - exact the_common_candidate_retains_all_ten_complete_source_contexts.
Qed.

Variable validation_result : Candidate -> bool.

Theorem completed_canonical_source_retains_this_same_candidate_and_rosters :
  OriginalRuleCallsAt -> source_candidate None = Some complete_candidate ->
  validation_result complete_candidate = true ->
  @P16.completed_source Source Candidate source_candidate validation_result None = Some complete_candidate /\
  E.RegistrationTableMatchesSource theory headers ordinary graphs ordinary_constructors registrations /\
  map fst (candidate_types complete_candidate) = field_identities /\
  map fst (candidate_contexts complete_candidate) = source_contexts None.
Proof.
  intros Hcalls Hcandidate Hvalid.
  pose proof (the_original_source_calls_supply_one_complete_common_candidate Hcalls Hcandidate) as Hcomplete.
  exact (@P16.completed_canonical_transport_retains_the_source_derived_registration_table_and_complete_rosters
    Source Declaration F.Binding RoleCall Origin Use
  original_declarations compiled_declarations declaration_name declaration_identity declaration_sort
  declaration_role declaration_variable_role lexical_declarations object_binding declaration_frames
  source_rule_index raw_context name_bytes raw_type intern_name type_observation type_sort
  (fun _ => ordinary) (fun _ => graphs) source_origin source_uses plan_graph
  call_source call_rule call_position call_type call_origin call_uses call_result context_reference context_program
  original_family_rule normalized_family_rule generated_requests family_context_indices normalized_names compiler_names
  (fun _ => Families.categories) (fun _ => PS.ambient) legacy_family_decode call_descriptor
  Candidate TypeField (fun _ => theory) graph_member original_rules compiled_rule evidence_constructor
  (fun _ => ordinary_constructors) (fun _ => field_identities) field_wire field_type source_contexts context_parent
  candidate_theory candidate_graphs candidate_headers candidate_registrations candidate_types candidate_contexts
  source_candidate validation_result (fun _ => true) (fun _ => 3) None complete_candidate registration_rows Hcomplete Hvalid).
Qed.

Definition raw_snapshot source := match source with
  | Some (RewriteContext tag) => raw_rule tag
  | Some FreshnessEquation => raw_equation true
  | _ => raw_equation false
  end.
Variable macro_snapshot : Source -> option CV.Value.
Variable macro_declarations : CV.Value -> list Declaration.
Variable macro_compile : Source -> CV.Value -> option S.SourceRule.

Definition OriginalMacroCallsAt := forall source, In source (source_contexts None) ->
  macro_snapshot source = Some (raw_snapshot source) /\
  macro_declarations (raw_snapshot source) = original_declarations source /\
  macro_compile source (raw_snapshot source) = Some (context_program source).

Definition CompleteMacroRostersAt := @Macro.LanguageRostersAt Source CV.Value nat G.Declaration RuleCase bool
  graph_member original_rules source_contexts (fun _ => PS.ordinary_rows) macro_snapshot
  (fun _ => PS.ordinary_rows) (fun _ row => row) (fun _ => Some graphs) (fun _ => raw_graph)
  (fun _ => source_cases) (fun _ => raw_rule) (fun _ => [false;true]) (fun _ => equation_source)
  (fun _ tag => Some (RewriteContext tag)) raw_equation raw_rule.

Theorem the_macro_rosters_retain_the_same_rules_equations_and_snapshots :
  OriginalMacroCallsAt -> CompleteMacroRostersAt None.
Proof.
  intro Hcalls. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split.
  - intros fresh Hin. destruct fresh.
    + exact (proj1 (Hcalls (equation_source true) ltac:(cbn; auto))).
    + exact (proj1 (Hcalls (equation_source false) ltac:(cbn; auto))).
  - intros tag Hin. assert (Hsource : In (Some (RewriteContext tag)) (source_contexts None)).
    { unfold source_contexts. apply in_or_app. right. apply in_map_iff. exists tag. now split. }
    exact (proj1 (Hcalls (Some (RewriteContext tag)) Hsource)).
Qed.

Definition CompleteMacroContextsAt := @Macro.MacroContextsAt Source Declaration F.Binding RoleCall Origin Use
  original_declarations compiled_declarations declaration_name declaration_identity declaration_sort
  declaration_role declaration_variable_role lexical_declarations object_binding declaration_frames
  source_rule_index raw_context name_bytes raw_type intern_name type_observation type_sort
  (fun _ => ordinary) (fun _ => graphs) source_origin source_uses plan_graph
  call_source call_rule call_position call_type call_origin call_uses call_result context_reference context_program
  original_family_rule normalized_family_rule generated_requests family_context_indices normalized_names compiler_names
  (fun _ => Families.categories) (fun _ => PS.ambient) legacy_family_decode call_descriptor
  Candidate CV.Value (fun _ => theory) source_contexts context_parent candidate_contexts
  macro_snapshot macro_declarations macro_compile.

Theorem the_macro_context_calls_retain_every_complete_common_context :
  OriginalMacroCallsAt -> CompleteMacroContextsAt None complete_candidate.
Proof.
  intro Hcalls. unfold CompleteMacroContextsAt, Macro.MacroContextsAt.
  change (Forall2 (fun source row => fst row = source /\ context_parent source = None /\
    ordinary = ordinary /\ graphs = graphs /\
    S.lookup_rule theory (context_reference source) = Some (context_program source) /\
    exists snapshot, macro_snapshot source = Some snapshot /\
      original_declarations source = macro_declarations snapshot /\
      macro_compile source snapshot = Some (context_program source) /\
      CanonicalContextAt source (snd row))
    (source_contexts None) (map (fun source => (source, context_rows source)) (source_contexts None))).
  assert (Hrows : forall contexts, incl contexts (source_contexts None) ->
    Forall2 (fun source row => fst row = source /\ context_parent source = None /\
      ordinary = ordinary /\ graphs = graphs /\
      S.lookup_rule theory (context_reference source) = Some (context_program source) /\
      exists snapshot, macro_snapshot source = Some snapshot /\
        original_declarations source = macro_declarations snapshot /\
        macro_compile source snapshot = Some (context_program source) /\
        CanonicalContextAt source (snd row)) contexts
      (map (fun source => (source, context_rows source)) contexts)).
  { intros contexts. induction contexts as [|source rest IH]; intros Hin; cbn; constructor.
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [apply every_common_context_keeps_its_original_source_program|].
      destruct (Hcalls source (Hin source (or_introl eq_refl))) as [Hsnapshot [Hdeclarations Hcompile]].
      exists (raw_snapshot source). split; [exact Hsnapshot|]. split; [symmetry; exact Hdeclarations|].
      split; [exact Hcompile|apply all_ten_common_contexts_have_complete_original_source_coverage].
    - apply IH. intros context Hcontext. apply Hin. now right. }
  apply Hrows. apply incl_refl.
Qed.

Theorem the_same_complete_candidate_follows_from_original_macro_calls :
  OriginalRuleCallsAt -> OriginalMacroCallsAt -> source_candidate None = Some complete_candidate ->
  CompleteCandidateAt None complete_candidate registration_rows.
Proof.
  intros Hrules Hmacro Hcandidate.
  eapply Macro.local_macro_source_connections_derive_complete_common_admission with
    (Snapshot := CV.Value) (Term := nat) (Graph := G.Declaration) (Rule := RuleCase) (Equation := bool)
    (macro_head := type_head) (macro_parameters := fun _ => PS.parameter_store)
    (macro_roots := fun _ => PS.ordinary_rows) (macro_groups := fun _ => parameter_groups)
    (macro_fields := fun _ => semantic_fields) (legacy_result := legacy_type)
    (represented_result := represented_type) (payload_wire := type_wire) (payload_type := type_meaning)
    (projection := fun _ => type_projection) (context_snapshot := macro_snapshot)
    (snapshot_declarations := macro_declarations) (compile_snapshot := macro_compile)
    (language_terms := fun _ => PS.ordinary_rows) (term_parameters := fun _ row => row)
    (language_graphs := fun _ => Some graphs) (graph_observation := fun _ => raw_graph)
    (language_rules := fun _ => source_cases) (rule_observation := fun _ => raw_rule)
    (language_equations := fun _ => [false;true]) (equation_context := fun _ => equation_source)
    (rewrite_context := fun _ tag => Some (RewriteContext tag))
    (equation_snapshot := raw_equation) (rewrite_snapshot := raw_rule).
  - now apply the_macro_rosters_retain_the_same_rules_equations_and_snapshots.
  - exact Hcandidate.
  - split; [intros _; left; discriminate|intros _; reflexivity].
  - intros _. now left.
  - reflexivity.
  - exact the_common_graph_roster_retains_each_actual_named_record.
  - now apply the_original_complete_rule_calls_derive_the_same_registration_rows.
  - exact (proj1 the_common_registration_rows_preserve_the_existing_metadata_checks).
  - reflexivity.
  - exact (proj1 (proj2 the_common_registration_rows_preserve_the_existing_metadata_checks)).
  - exact (proj2 (proj2 the_common_registration_rows_preserve_the_existing_metadata_checks)).
  - exact the_same_candidate_has_the_complete_macro_type_roster.
  - now apply the_macro_context_calls_retain_every_complete_common_context.
Qed.

Variable ordinary_type_input : CV.Value.
Variable ordinary_term_inputs : list CV.Value.

Definition canonical_language := P16.raw_map
  [(Lower.bytes "equations", P16.raw_list original_equations);
   (Lower.bytes "mettail", Lower.text "language/3");
   (Lower.bytes "name", Lower.text "IntegratedRewrite");
   (Lower.bytes "rewrite_graphs", P16.raw_list (map raw_graph graphs));
   (Lower.bytes "rewrites", P16.raw_list (original_rules None));
   (Lower.bytes "terms", P16.raw_list ordinary_term_inputs);
   (Lower.bytes "types", ordinary_type_input)].

Definition producer_origin row : option (nat + RuleCase) :=
  match row with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => Some (inl row)
  | 30 => Some (inl 8)
  | 13 => Some (inr (Existing P13.First)) | 14 => Some (inr (Existing P13.Second))
  | 15 => Some (inr NameStep) | 16 => Some (inr FstStep) | 17 => Some (inr ScopeStep)
  | 27 => Some (inr (Existing P13.Prefer)) | 28 => Some (inr (Existing P13.Back))
  | 29 => Some (inr (Existing P13.Higher)) | _ => None
  end.
Variable producer_input : CV.Value -> nat -> option CV.Value.
Definition OriginalProducerInputsAt := forall row, In row PS.ordinary_rows ->
  exists raw, producer_input canonical_language row = Some raw /\
    match producer_origin row with
    | Some (inl position) => nth_error ordinary_term_inputs position = Some raw
    | Some (inr tag) => nth_error (original_rules None) (rule_index tag) = Some raw
    | None => False
    end.

Theorem named_rule_producers_select_the_same_complete_authored_records :
  OriginalProducerInputsAt -> forall row tag,
  In row PS.ordinary_rows -> producer_origin row = Some (inr tag) ->
  producer_input canonical_language row = Some (raw_rule tag).
Proof.
  intros Hinputs row tag Hin Horigin.
  destruct (Hinputs row Hin) as [raw [Hinput Hraw]]. rewrite Horigin in Hraw.
  assert (Hexact : nth_error (original_rules None) (rule_index tag) = Some (raw_rule tag))
    by (destruct tag as [[]| | |]; reflexivity).
  rewrite Hexact in Hraw. injection Hraw as <-. exact Hinput.
Qed.

Definition raw_field_value (field : TypeField) := raw_type_value
  (nth (fst field) [11;11;42;10;10;10;10;11;20;10;41;40] 10).
Definition complete_raw_type_fields := map (fun field => (field, raw_field_value field)) field_identities.

Theorem every_common_field_has_its_original_canonical_readback : forall field,
  In field field_identities ->
  type_observation None (raw_field_value field) = Some (field_wire None field) /\
  Lower.TypeValueAt (intern_name None) (raw_field_value field) (field_wire None field) /\
  Wire.decode_wire (field_wire None field) = Ddl.type_observation (field_type None field) /\
  G.normalize_registered_value_type ordinary graphs (type_meaning (field_type None field)) =
    Some (type_meaning (field_type None field)).
Proof.
  intros field [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]].
  all: repeat split; try reflexivity.
  all: repeat first [apply Lower.type_binary with (spelling := "arrow"%string)
    |apply Lower.type_name|constructor|reflexivity].
Qed.

Variable encoded_result : Source -> option CV.Value.
Variable actual_input : Source -> CV.Value.
Variable decode_input : CV.Value -> option Candidate.
Variable read_graph_member : CV.Value -> option CV.Value.
Variable read_rules : CV.Value -> list CV.Value.
Variable read_type_fields : CV.Value -> list (TypeField * CV.Value).
Variable read_field : CV.Value -> TypeField -> option CV.Value.
Variable read_contexts : Source -> CV.Value -> list Source.
Variable read_context : CV.Value -> S.RuleReference -> option CV.Value.
Variable read_bindings : CV.Value -> list CV.Value.
Variable compile_context : Source -> CV.Value -> option S.SourceRule.

Definition OriginalCanonicalInputAt :=
  actual_input None = canonical_language /\
  source_candidate None = decode_input canonical_language /\
  read_graph_member canonical_language = graph_member None /\
  read_rules canonical_language = original_rules None /\
  read_contexts None canonical_language = source_contexts None.
Definition OriginalFieldReadsAt := read_type_fields canonical_language = complete_raw_type_fields /\
  forall field, In field field_identities -> read_field canonical_language field = Some (raw_field_value field).
Definition OriginalContextReadsAt := forall source, In source (source_contexts None) ->
  read_context canonical_language (context_reference source) = Some (raw_snapshot source) /\
  read_bindings (raw_snapshot source) = raw_context source /\
  compile_context source (raw_snapshot source) = Some (context_program source).

Definition CompleteModuleInputAt := @Modules.ModuleInputAt Source Candidate graph_member original_rules
  source_contexts source_candidate encoded_result actual_input decode_input read_graph_member read_rules read_contexts.
Definition CompleteModuleTypesAt := @Modules.ModuleTypesAt Source intern_name type_observation
  (fun _ => ordinary) (fun _ => graphs) Candidate TypeField (fun _ => field_identities)
  field_wire field_type candidate_types actual_input read_type_fields read_field.

Theorem the_returned_canonical_value_is_the_exact_module_decoder_input :
  OriginalCanonicalInputAt -> encoded_result None = Some canonical_language ->
  CompleteModuleInputAt None canonical_language.
Proof.
  intros [Hinput [Hcandidate [Hgraph [Hrules Hcontexts]]]] Hreturned.
  unfold CompleteModuleInputAt, Modules.ModuleInputAt. repeat split; congruence.
Qed.

Theorem module_field_reads_retain_the_complete_original_type_roster :
  OriginalCanonicalInputAt -> OriginalFieldReadsAt -> CompleteModuleTypesAt None complete_candidate.
Proof.
  intros [Hinput _] [Hfields Hread]. unfold CompleteModuleTypesAt, Modules.ModuleTypesAt.
  rewrite Hinput, Hfields. split.
  - unfold complete_raw_type_fields. rewrite map_map. symmetry. apply map_id.
  - change (Forall2 (fun entry row => fst row = fst entry /\
      read_field canonical_language (fst entry) = Some (snd entry) /\
      type_observation None (snd entry) = Some (field_wire None (fst entry)) /\
      Lower.TypeValueAt (intern_name None) (snd entry) (field_wire None (fst entry)) /\
      Wire.decode_wire (field_wire None (fst entry)) = Ddl.type_observation (field_type None (fst entry)) /\
      G.normalize_registered_value_type ordinary graphs (type_meaning (field_type None (fst entry))) = Some (snd row))
      (map (fun field => (field, raw_field_value field)) field_identities)
      (map (fun field => (field, type_meaning (field_type None field))) field_identities)).
    assert (Hrows : forall fields, incl fields field_identities ->
      Forall2 (fun entry row => fst row = fst entry /\
        read_field canonical_language (fst entry) = Some (snd entry) /\
        type_observation None (snd entry) = Some (field_wire None (fst entry)) /\
        Lower.TypeValueAt (intern_name None) (snd entry) (field_wire None (fst entry)) /\
        Wire.decode_wire (field_wire None (fst entry)) = Ddl.type_observation (field_type None (fst entry)) /\
        G.normalize_registered_value_type ordinary graphs (type_meaning (field_type None (fst entry))) = Some (snd row))
        (map (fun field => (field, raw_field_value field)) fields)
        (map (fun field => (field, type_meaning (field_type None field))) fields)).
    { intros fields. induction fields as [|field rest IH]; intros Hin; cbn; constructor.
      - split; [reflexivity|]. split; [apply Hread, Hin; now left|].
        apply every_common_field_has_its_original_canonical_readback, Hin. now left.
      - apply IH. intros other_field Hinfield. apply Hin. now right. }
    apply Hrows. apply incl_refl.
Qed.

Definition CompleteModuleContextsAt := @Modules.ModuleContextsAt Source Declaration F.Binding RoleCall Origin Use
  original_declarations compiled_declarations declaration_name declaration_identity declaration_sort
  declaration_role declaration_variable_role lexical_declarations object_binding declaration_frames
  source_rule_index raw_context name_bytes raw_type intern_name type_observation type_sort
  (fun _ => ordinary) (fun _ => graphs) source_origin source_uses plan_graph
  call_source call_rule call_position call_type call_origin call_uses call_result context_reference context_program
  original_family_rule normalized_family_rule generated_requests family_context_indices normalized_names compiler_names
  (fun _ => Families.categories) (fun _ => PS.ambient) legacy_family_decode call_descriptor
  Candidate (fun _ => theory) source_contexts context_parent candidate_contexts
  actual_input read_context read_bindings compile_context.

Theorem module_context_reads_retain_every_original_equation_and_rule :
  OriginalCanonicalInputAt -> OriginalContextReadsAt -> CompleteModuleContextsAt None complete_candidate.
Proof.
  intros [Hinput _] Hcalls. unfold CompleteModuleContextsAt, Modules.ModuleContextsAt.
  change (Forall2 (fun source row => fst row = source /\ context_parent source = None /\
    ordinary = ordinary /\ graphs = graphs /\
    S.lookup_rule theory (context_reference source) = Some (context_program source) /\
    exists snapshot, read_context (actual_input None) (context_reference source) = Some snapshot /\
      raw_context source = read_bindings snapshot /\
      compile_context source snapshot = Some (context_program source) /\
      CanonicalContextAt source (snd row))
    (source_contexts None) (map (fun source => (source, context_rows source)) (source_contexts None))).
  rewrite Hinput.
  assert (Hrows : forall contexts, incl contexts (source_contexts None) ->
    Forall2 (fun source row => fst row = source /\ context_parent source = None /\
      ordinary = ordinary /\ graphs = graphs /\
      S.lookup_rule theory (context_reference source) = Some (context_program source) /\
      exists snapshot, read_context canonical_language (context_reference source) = Some snapshot /\
        raw_context source = read_bindings snapshot /\
        compile_context source snapshot = Some (context_program source) /\
        CanonicalContextAt source (snd row)) contexts
      (map (fun source => (source, context_rows source)) contexts)).
  { intros contexts. induction contexts as [|source rest IH]; intros Hin; cbn; constructor.
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [apply every_common_context_keeps_its_original_source_program|].
      destruct (Hcalls source (Hin source (or_introl eq_refl))) as [Hsnapshot [Hbindings Hcompile]].
      exists (raw_snapshot source). split; [exact Hsnapshot|]. split; [symmetry; exact Hbindings|].
      split; [exact Hcompile|apply all_ten_common_contexts_have_complete_original_source_coverage].
    - apply IH. intros context Hcontext. apply Hin. now right. }
  apply Hrows. apply incl_refl.
Qed.

Theorem the_exact_canonical_return_supplies_the_same_module_candidate :
  OriginalRuleCallsAt -> OriginalCanonicalInputAt -> OriginalFieldReadsAt -> OriginalContextReadsAt ->
  encoded_result None = Some canonical_language -> decode_input canonical_language = Some complete_candidate ->
  CompleteCandidateAt None complete_candidate registration_rows.
Proof.
  intros Hrules Hinput Hfields Hcontexts Hreturned Hdecode.
  eapply Modules.local_module_decode_connections_derive_complete_common_admission with
    (encoded_result := encoded_result) (actual_input := actual_input) (decode_input := decode_input)
    (read_graph_member := read_graph_member) (read_rules := read_rules) (read_contexts := read_contexts)
    (read_type_fields := read_type_fields) (read_field := read_field) (read_context := read_context)
    (read_bindings := read_bindings) (compile_context := compile_context).
  - now apply the_returned_canonical_value_is_the_exact_module_decoder_input.
  - exact Hdecode.
  - split; [intros _; left; discriminate|intros _; reflexivity].
  - intros _. now left.
  - reflexivity.
  - exact the_common_graph_roster_retains_each_actual_named_record.
  - now apply the_original_complete_rule_calls_derive_the_same_registration_rows.
  - exact (proj1 the_common_registration_rows_preserve_the_existing_metadata_checks).
  - reflexivity.
  - exact (proj1 (proj2 the_common_registration_rows_preserve_the_existing_metadata_checks)).
  - exact (proj2 (proj2 the_common_registration_rows_preserve_the_existing_metadata_checks)).
  - now apply module_field_reads_retain_the_complete_original_type_roster.
  - now apply module_context_reads_retain_every_original_equation_and_rule.
Qed.

Context {Entry Core : Type}.
Variable source_event_groups : Source -> list (list Entry).
Variable excluded_data_entry : Source -> Entry -> bool.
Variable emitted_entries : Source -> list Entry.
Variable elem_id : Entry -> nat.
Variable emitted_fragment : Source -> Entry -> option CV.Value.
Variable unsorted_events sorted_events : Source -> list (nat * CV.Value).
Variable actual_sort : list (nat * CV.Value) -> list (nat * CV.Value).
Variable merge_call : CV.Value -> CV.Value -> option CV.Value.
Variable finish_envelope : Source -> CV.Value -> option CV.Value.
Variable completed_core : Source -> option Core.
Variable core_encoding : Source -> Core -> option CV.Value.

Definition CompleteEncodingAt :=
  (exists merged, @Modules.EncodedAt Source Entry Core source_event_groups excluded_data_entry
    emitted_entries elem_id emitted_fragment unsorted_events sorted_events actual_sort merge_call
    finish_envelope encoded_result completed_core None merged canonical_language) \/
  (exists core, @Modules.CoreEncodedAt Source Core encoded_result completed_core core_encoding
    None core canonical_language).

Theorem either_original_module_encoder_retains_the_same_complete_candidate :
  OriginalRuleCallsAt -> OriginalCanonicalInputAt -> OriginalFieldReadsAt -> OriginalContextReadsAt ->
  CompleteEncodingAt -> decode_input canonical_language = Some complete_candidate ->
  (match encoded_result None with Some value => decode_input value | None => None end) = Some complete_candidate /\
  CompleteCandidateAt None complete_candidate registration_rows.
Proof.
  intros Hrules Hinput Hfields Hcontexts Hencoding Hdecode.
  assert (Hreturned : encoded_result None = Some canonical_language).
  { destruct Hencoding as [[merged [_ [_ [_ [_ Hreturned]]]]] | [core [_ [_ Hreturned]]]];
      exact Hreturned. }
  eapply Modules.either_encoding_path_supplies_the_same_complete_common_candidate with
    (encoded_result := encoded_result) (actual_input := actual_input) (decode_input := decode_input)
    (read_graph_member := read_graph_member) (read_rules := read_rules) (read_contexts := read_contexts)
    (read_type_fields := read_type_fields) (read_field := read_field) (read_context := read_context)
    (read_bindings := read_bindings) (compile_context := compile_context)
    (source_event_groups := source_event_groups) (excluded_data_entry := excluded_data_entry)
    (emitted_entries := emitted_entries) (elem_id := elem_id) (emitted_fragment := emitted_fragment)
    (unsorted_events := unsorted_events) (sorted_events := sorted_events) (actual_sort := actual_sort)
    (merge_call := merge_call) (finish_envelope := finish_envelope)
    (completed_core := completed_core) (core_encoding := core_encoding).
  - exact Hencoding.
  - now apply the_returned_canonical_value_is_the_exact_module_decoder_input.
  - exact Hdecode.
  - split; [intros _; left; discriminate|intros _; reflexivity].
  - intros _. now left.
  - reflexivity.
  - exact the_common_graph_roster_retains_each_actual_named_record.
  - now apply the_original_complete_rule_calls_derive_the_same_registration_rows.
  - exact (proj1 the_common_registration_rows_preserve_the_existing_metadata_checks).
  - reflexivity.
  - exact (proj1 (proj2 the_common_registration_rows_preserve_the_existing_metadata_checks)).
  - exact (proj2 (proj2 the_common_registration_rows_preserve_the_existing_metadata_checks)).
  - now apply module_field_reads_retain_the_complete_original_type_roster.
  - now apply module_context_reads_retain_every_original_equation_and_rule.
Qed.

Context {DdlModule Presentation : Type}.
Variable decode_ddl : CV.Value -> option DdlModule.
Variable elaborate_ddl : DdlModule -> option Presentation.
Variable encode_presentation : Presentation -> option CV.Value.

Theorem terminal_ddl_and_existing_elaboration_feed_the_same_common_candidate :
  forall plan original position structural_root before after returned decoded presentation,
  Lower.NodeCallAt plan original position "mettail-ddl-ast/2" [structural_root] before after ->
  Lower.TerminalCallAt plan position -> Lower.publish_plan plan = Some returned ->
  decode_ddl returned = Some decoded -> elaborate_ddl decoded = Some presentation ->
  encode_presentation presentation = Some canonical_language ->
  encoded_result None = encode_presentation presentation ->
  OriginalRuleCallsAt -> OriginalCanonicalInputAt -> OriginalFieldReadsAt -> OriginalContextReadsAt ->
  decode_input canonical_language = Some complete_candidate ->
  returned = Lower.node "mettail-ddl-ast/2" [structural_root] /\
  decode_ddl (Lower.node "mettail-ddl-ast/2" [structural_root]) = Some decoded /\
  elaborate_ddl decoded = Some presentation /\
  encode_presentation presentation = Some canonical_language /\
  CompleteCandidateAt None complete_candidate registration_rows.
Proof.
  intros plan original position structural_root before after returned decoded presentation
    Hnode Hterminal Hpublished Hdecoded Helaborated Hencoded Hresult
    Hrules Hinput Hfields Hcontexts Hcandidate.
  assert (Hreturned : returned = Lower.node "mettail-ddl-ast/2" [structural_root]).
  { eapply Lower.terminal_publication_returns_the_same_finished_node; eassumption. }
  split; [exact Hreturned|]. split; [now rewrite <- Hreturned|].
  split; [exact Helaborated|]. split; [exact Hencoded|].
  apply the_exact_canonical_return_supplies_the_same_module_candidate; try assumption.
  now rewrite Hresult.
Qed.


Definition CompleteFrontendControlAt syntax returned decoded presentation :=
  @P16.completed_source Source Candidate source_candidate validation_result None = Some complete_candidate /\
  CompleteMacroRostersAt None /\ CompleteMacroTypesAt None complete_candidate /\
  CompleteMacroContextsAt None complete_candidate /\
  CompleteModuleInputAt None canonical_language /\ CompleteModuleTypesAt None complete_candidate /\
  CompleteModuleContextsAt None complete_candidate /\
  returned = DdlSource.returned_value syntax /\
  decode_ddl (DdlSource.returned_value syntax) = Some decoded /\
  elaborate_ddl decoded = Some presentation /\ encode_presentation presentation = Some canonical_language /\
  CompleteCandidateAt None complete_candidate registration_rows /\ OriginalProducerInputsAt /\
  exists encoded rows,
    (forall tag, EncodedAt tag (encoded tag)) /\
    (forall tag, PS.EvidenceSupportAt (fst (encoded tag)) (snd (encoded tag)) rows
      (witness tag) (rows tag) [] (PS.witness_dependencies tag)) /\
    IntegratedSupport.ReturnedIdentityAt encoded (rows (Existing P13.First)) /\
    LevelEvidenceAt encoded 2 (operand encoded (Existing P13.Prefer)) /\
    P13.EndpointOperandsAt endpoint_handles (operand encoded (Existing P13.Prefer))
      (operand encoded (Existing P13.First)) (operand encoded (Existing P13.Second)) /\
    (forall scoped, exists source_row target_row,
      nth_error (rows (Families.parent scoped)) 12 = Some source_row /\
      nth_error (rows (Families.parent scoped)) 13 = Some target_row /\
      Families.FamilyRowsAt scoped source_row target_row /\
      Families.FamilySupportAt scoped source_row target_row /\
      Families.FamilyExecutionAt scoped source_row target_row).

Theorem all_four_frontends_retain_one_candidate_and_the_same_semantic_witnesses :
  forall plan syntax position returned decoded presentation,
  OriginalRuleCallsAt -> OriginalMacroCallsAt -> OriginalProducerInputsAt ->
  OriginalCanonicalInputAt -> OriginalFieldReadsAt -> OriginalContextReadsAt ->
  CompleteEncodingAt -> decode_input canonical_language = Some complete_candidate ->
  validation_result complete_candidate = true ->
  DdlSource.OriginalCallsAt plan syntax position -> Lower.publish_plan plan = Some returned ->
  decode_ddl returned = Some decoded -> elaborate_ddl decoded = Some presentation ->
  encode_presentation presentation = Some canonical_language ->
  CompleteFrontendControlAt syntax returned decoded presentation.
Proof.
  intros plan syntax position returned decoded presentation
    Hrules Hmacro Hproducers Hinput Hfields Hcontexts Hencoding Hdecode Hvalid
    Hplan Hpublished Hdecoded Helaborated Hencoded.
  unfold CompleteFrontendControlAt.
  assert (Hcandidate : source_candidate None = Some complete_candidate).
  { destruct Hinput as [_ [Hsource _]]. now rewrite Hsource. }
  pose proof (completed_canonical_source_retains_this_same_candidate_and_rosters Hrules Hcandidate Hvalid)
    as [Hcanonical _].
  pose proof (the_same_complete_candidate_follows_from_original_macro_calls Hrules Hmacro Hcandidate) as Hcomplete.
  assert (Hreturned : encoded_result None = Some canonical_language).
  { destruct Hencoding as [[merged [_ [_ [_ [_ Hreturned]]]]] | [core [_ [_ Hreturned]]]];
      exact Hreturned. }
  destruct (DdlSource.the_original_plan_calls_join_the_same_source_branches_and_publication
    plan syntax position returned Hplan Hpublished) as [_ [_ [_ [_ Hroot]]]].
  split; [exact Hcanonical|].
  split; [now apply the_macro_rosters_retain_the_same_rules_equations_and_snapshots|].
  split; [exact the_same_candidate_has_the_complete_macro_type_roster|].
  split; [now apply the_macro_context_calls_retain_every_complete_common_context|].
  split; [now apply the_returned_canonical_value_is_the_exact_module_decoder_input|].
  split; [now apply module_field_reads_retain_the_complete_original_type_roster|].
  split; [now apply module_context_reads_retain_every_original_equation_and_rule|].
  split; [exact Hroot|]. split; [now rewrite <- Hroot|].
  split; [exact Helaborated|]. split; [exact Hencoded|].
  split; [exact Hcomplete|]. split; [exact Hproducers|].
  exact Families.identity_and_scoped_families_share_one_complete_evidence_assignment.
Qed.


Theorem the_constructed_ddl_plan_joins_the_same_original_frontend_calls :
  forall syntax unchanged_entries observed_prefix interval_entry interval_exit remaining decoder_call depth_budget
    decoded presentation,
  OriginalRuleCallsAt -> OriginalMacroCallsAt -> OriginalProducerInputsAt ->
  OriginalCanonicalInputAt -> OriginalFieldReadsAt -> OriginalContextReadsAt ->
  CompleteEncodingAt -> decode_input canonical_language = Some complete_candidate ->
  validation_result complete_candidate = true ->
  DdlSource.OriginalIntervalsAt syntax unchanged_entries observed_prefix interval_entry interval_exit ->
  DdlSource.OriginalTypeDecoderAt decoder_call depth_budget ->
  decode_ddl (DdlSource.returned_value syntax) = Some decoded ->
  elaborate_ddl decoded = Some presentation -> encode_presentation presentation = Some canonical_language ->
  exists plan position,
    Lower.plan_operations plan = map (fun entry => fst (fst entry))
      (DdlSource.operation_transcript syntax unchanged_entries observed_prefix) /\
    Lower.plan_origin plan = Lower.plan_origin
      (DdlSource.observed_plan syntax unchanged_entries observed_prefix remaining decoder_call depth_budget) /\
    Lower.plan_values_at plan = Lower.plan_values_at
      (DdlSource.observed_plan syntax unchanged_entries observed_prefix remaining decoder_call depth_budget) /\
    DdlSource.OriginalIntervalsAt syntax unchanged_entries observed_prefix interval_entry interval_exit /\
    DdlSource.OriginalCallsAt plan syntax position /\ DdlSource.TypeCallsAt plan position /\
    Lower.publish_plan plan = Some (DdlSource.returned_value syntax) /\
    CompleteFrontendControlAt syntax (DdlSource.returned_value syntax) decoded presentation.
Proof.
  intros syntax unchanged_entries observed_prefix interval_entry interval_exit remaining decoder_call depth_budget
    decoded presentation Hrules Hmacro Hproducers Hinput Hfields Hcontexts Hencoding Hdecode Hvalid
    Hintervals Htypes Hdecoded Helaborated Hencoded.
  destruct (DdlSource.the_original_intervals_and_extension_finishes_form_one_ddl_control
    syntax unchanged_entries observed_prefix interval_entry interval_exit remaining decoder_call depth_budget
    Hintervals Htypes) as [plan [position [Hoperations [Horigins [Hvalues [Hintervals' [Hcalls [Hreadbacks Hpublished]]]]]]]].
  exists plan,position.
  split; [exact Hoperations|]. split; [exact Horigins|]. split; [exact Hvalues|].
  split; [exact Hintervals'|]. split; [exact Hcalls|]. split; [exact Hreadbacks|].
  split; [exact Hpublished|].
  eapply all_four_frontends_retain_one_candidate_and_the_same_semantic_witnesses; eassumption.
Qed.

End OriginalSourceCalls.




Definition assembled_source (source : Source) := match source with
  | None => Some (candidate theory graphs headers registrations complete_type_rows
      (map (fun context => (context,context_rows context)) (source_contexts None)))
  | Some _ => None
  end.

Theorem the_constructed_candidate_uses_the_original_complete_rosters :
  forall compiled_rule evidence_constructor,
  OriginalRuleCallsAt compiled_rule evidence_constructor ->
  CompleteCandidateAt compiled_rule evidence_constructor assembled_source None complete_candidate registration_rows.
Proof.
  intros compiled_rule evidence_constructor Hrules.
  apply the_original_source_calls_supply_one_complete_common_candidate; [exact Hrules|reflexivity].
Qed.

End CommonFrontend.

End RewriteIntegratedExtension.
