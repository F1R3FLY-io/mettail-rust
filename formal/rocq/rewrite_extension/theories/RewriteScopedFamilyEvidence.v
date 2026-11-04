From Stdlib Require Import List PeanoNat.
From IntegratedRewrite Require Import RewriteEvidenceSupport RewriteFamilyNormalization
  RewriteFamilyPremises RewriteFamilyBoundary RewriteFamilyNames RewriteFamilyFocus.
Import ListNotations.
Module ES := RewriteEvidenceSupport.RewriteEvidenceSupport.
Module E := RewriteEvidenceSupport.E.
Module S := RewriteEvidenceSupport.S.
Module F := RewriteFamilyNormalization.RewriteFamilyNormalization.
Module Prem := RewriteFamilyPremises.RewriteFamilyPremises.
Module Boundary := RewriteFamilyBoundary.RewriteFamilyBoundary.
Module Extract := RewriteFamilyExtraction.RewriteFamilyExtraction.
Module Names := RewriteFamilyNames.RewriteFamilyNames.
Module Focus := RewriteFamilyFocus.RewriteFamilyFocus.
Module Authored := RewriteFamilyAuthored.RewriteFamilyAuthored.
Module O := RewriteEvidenceSupport.RS.O.

Module RewriteScopedFamilyEvidence.



Section SelectedRows.
Context {Retained : Type}.
Variable theory : S.SourceTheory.

Definition EndpointRowsAt root parent_path child ambient (request : Prem.Request)
    (source target : @ES.ValueReadback Retained) :=
  ES.LocatedPath theory (ES.rule_context root) (E.RuleView root) (parent_path ++ [0])
    (ES.rule_context child) (E.RuleView child) /\
  ES.value_path source = parent_path ++ [0] /\
  ES.value_path target = parent_path ++ [0] /\
  ES.value_location source = ES.rule_context child /\
  ES.value_location target = ES.rule_context child /\
  ES.value_view source = E.RuleView child /\
  ES.value_view target = E.RuleView child /\
  ES.value_field source = 3 /\ ES.value_field target = 6 /\
  ES.value_entry source = 0 /\ ES.value_entry target = 0 /\
  ES.value_source source = fst (E.witness_endpoints child) /\
  ES.value_source target = snd (E.witness_endpoints child) /\
  O.lexical_scope (ES.value_object_frames source) ambient = Prem.request_scope request /\
  O.lexical_scope (ES.value_object_frames target) ambient = Prem.request_scope request /\
  ES.value_expected_sort source = Prem.request_category request /\
  ES.value_expected_sort target = Prem.request_category request.

Theorem selected_endpoint_rows_keep_one_child_occurrence :
  forall root path child ambient request source target,
  EndpointRowsAt root path child ambient request source target ->
  ES.value_path source = ES.value_path target /\
  ES.value_view source = E.RuleView child /\ ES.value_view target = E.RuleView child /\
  ES.value_source source = fst (E.witness_endpoints child) /\
  ES.value_source target = snd (E.witness_endpoints child).
Proof. unfold EndpointRowsAt. intros. intuition congruence. Qed.

Theorem a_different_occurrence_cannot_replace_a_selected_endpoint :
  forall root path child ambient request source target other_path,
  EndpointRowsAt root path child ambient request source target ->
  other_path <> path ++ [0] -> ES.value_path source <> other_path.
Proof. unfold EndpointRowsAt. intros. intuition congruence. Qed.

Theorem selected_endpoint_rows_retain_the_exact_request_scope_and_sort :
  forall root path child ambient request source target,
  EndpointRowsAt root path child ambient request source target ->
  O.lexical_scope (ES.value_object_frames source) ambient = Prem.request_scope request /\
  O.lexical_scope (ES.value_object_frames target) ambient = Prem.request_scope request /\
  ES.value_expected_sort source = Prem.request_category request /\
  ES.value_expected_sort target = Prem.request_category request.
Proof. unfold EndpointRowsAt. intros. tauto. Qed.

End SelectedRows.

Section ChildTransition.
Variable meaning : S.PrimitiveMeaning.
Variable theory : S.SourceTheory.

Definition SelectedTransitionAt root path reference rule activation premise initial final child :=
  ES.LocatedPath theory (ES.rule_context root) (E.RuleView root) path
    (ES.PremiseContext reference rule activation premise initial final)
    (E.PremiseView (E.transition_witness child)) /\
  E.ValidPremise meaning theory reference rule activation premise initial final
    (E.transition_witness child).

Theorem an_actual_selected_transition_retains_the_valid_child :
  forall root path reference rule activation premise initial final child,
  SelectedTransitionAt root path reference rule activation premise initial final child ->
  ES.ValidLocated meaning theory (ES.rule_context child) (E.RuleView child).
Proof.
  intros root path reference rule activation premise initial final child [_ Hvalid].
  eapply ES.a_projected_child_retains_its_existing_validity with
    (context := ES.PremiseContext reference rule activation premise initial final)
    (parent := E.PremiseView (E.transition_witness child)) (position := 0).
  - exact Hvalid.
  - reflexivity.
Qed.

Theorem an_actual_selected_transition_retains_the_exact_child_path :
  forall root path reference rule activation premise initial final child,
  SelectedTransitionAt root path reference rule activation premise initial final child ->
  ES.LocatedPath theory (ES.rule_context root) (E.RuleView root) (path ++ [0])
    (ES.rule_context child) (E.RuleView child).
Proof.
  intros root path reference rule activation premise initial final child [Hpath _].
  assert (Happend : forall target_context target_view,
    ES.project_child theory (ES.PremiseContext reference rule activation premise initial final)
      (E.PremiseView (E.transition_witness child)) 0 = Some (target_context, target_view) ->
    ES.LocatedPath theory (ES.rule_context root) (E.RuleView root) (path ++ [0])
      target_context target_view).
  { induction Hpath; intros target_context target_view Hstep.
    - simpl. econstructor; [exact Hstep|constructor].
    - simpl. econstructor; [exact H|now apply IHHpath]. }
  apply Happend. reflexivity.
Qed.

End ChildTransition.

Definition ObservedChildStep {Retained : Type}
    (admitted : list F.Binding -> nat -> @ES.ValueReadback Retained ->
      @ES.ValueReadback Retained -> Prop)
    scope category source target :=
  exists source_row target_row,
    admitted scope category source_row target_row /\
    source = ES.value_observed source_row /\ target = ES.value_observed target_row.

Theorem selected_child_observations_use_the_existing_family_normalization :
  forall Retained admitted ambient descriptor context source_name target_name prior
    (source_row target_row : @ES.ValueReadback Retained),
  source_name <> target_name -> prior source_name = None -> prior target_name = None ->
  admitted (ambient ++ F.introduced_scope context) (F.family_result descriptor) source_row target_row ->
  F.CoreStep (ObservedChildStep admitted) ambient descriptor context source_name target_name prior
    (F.plug context (ES.value_observed source_row))
    (F.plug context (ES.value_observed target_row)).
Proof.
  intros Retained admitted ambient descriptor context source_name target_name prior
    source_row target_row Hnames Hsource Htarget Hadmitted.
  apply (proj1 (F.explicit_family_step_iff_existing_premise _ _ _ _ _ _ _ _ _
    Hnames Hsource Htarget)).
  exists (ES.value_observed source_row), (ES.value_observed target_row).
  split; [exists source_row, target_row; auto|auto].
Qed.

Theorem selected_child_observations_preserve_the_existing_parent_types :
  forall Retained (admitted : list F.Binding -> nat -> @ES.ValueReadback Retained ->
    @ES.ValueReadback Retained -> Prop) categories signature literal_types ambient descriptor arguments context result
    (source_row target_row : @ES.ValueReadback Retained),
  F.AdmittedFamily categories signature literal_types ambient descriptor arguments context result ->
  admitted (ambient ++ F.introduced_scope context) (F.family_result descriptor) source_row target_row ->
  F.TypedValue signature literal_types (ambient ++ F.introduced_scope context)
    (ES.value_observed source_row) (F.Category (F.family_result descriptor)) ->
  F.TypedValue signature literal_types (ambient ++ F.introduced_scope context)
    (ES.value_observed target_row) (F.Category (F.family_result descriptor)) ->
  F.TypedValue signature literal_types ambient (F.plug context (ES.value_observed source_row)) result /\
  F.TypedValue signature literal_types ambient (F.plug context (ES.value_observed target_row)) result.
Proof.
  intros Retained admitted categories signature literal_types ambient descriptor arguments context result
    source_row target_row Hfamily Hadmitted Hsource Htarget.
  eapply F.checked_family_execution_preserves_parent_types
    with (step := ObservedChildStep admitted); [exact Hfamily|].
  exists (ES.value_observed source_row), (ES.value_observed target_row).
  split.
  - split; [exact Hsource|]. split; [exists source_row, target_row; auto|exact Htarget].
  - auto.
Qed.

Section SupportProjection.
Context {Retained : Type}.
Variable atom_observer : RewriteEvidenceSupport.T.AtomDependencies.

Definition EndpointSupportRowsAgree (parent_row child_row : @ES.ValueReadback Retained) :=
  ES.value_retained parent_row = ES.value_retained child_row /\
  ES.value_root parent_row = ES.value_root child_row /\
  ES.value_quote_root parent_row = ES.value_quote_root child_row /\
  ES.value_observed parent_row = ES.value_observed child_row.

Record ChildSupportFacts child (values : list (@ES.ValueReadback Retained))
    (guards : list ES.GuardReadback) names : Prop := {
  child_support_value_roster : map ES.value_source values = E.rule_values child;
  child_support_values_known : Forall (fun row => exists dependencies,
    RewriteEvidenceSupport.T.dependencies atom_observer (ES.value_observed row) = Some dependencies) values;
  child_support_guards_known : Forall (fun row => exists dependencies,
    ES.guard_support row = Some dependencies) guards;
  child_support_membership : forall name, In name names <->
    (exists row dependencies, In row values /\
      RewriteEvidenceSupport.T.dependencies atom_observer (ES.value_observed row) = Some dependencies /\
      In name dependencies) \/
    (exists row dependencies, In row guards /\ ES.guard_support row = Some dependencies /\
      In name dependencies)
}.

Definition ChildEndpointRowsAt child (values : list (@ES.ValueReadback Retained)) source target :=
  nth_error values 0 = Some source /\ nth_error values 1 = Some target /\
  ES.value_path source = [] /\ ES.value_path target = [] /\
  ES.value_view source = E.RuleView child /\ ES.value_view target = E.RuleView child /\
  ES.value_field source = 3 /\ ES.value_field target = 6 /\
  ES.value_entry source = 0 /\ ES.value_entry target = 0.

Theorem joined_endpoint_dependencies_obey_the_same_complete_child_allowance :
  forall child values guards names allowed source target parent_source parent_target,
  ChildSupportFacts child values guards names ->
  ChildEndpointRowsAt child values source target ->
  EndpointSupportRowsAgree parent_source source ->
  EndpointSupportRowsAgree parent_target target ->
  incl names allowed ->
  (forall name, RewriteEvidenceSupport.T.FreeDependency atom_observer name
    (ES.value_observed parent_source) -> In name allowed) /\
  (forall name, RewriteEvidenceSupport.T.FreeDependency atom_observer name
    (ES.value_observed parent_target) -> In name allowed).
Proof.
  intros child values guards names allowed source target parent_source parent_target
    Hsupport [Hsource [Htarget _]] [_ [_ [_ Hsource_value]]] [_ [_ [_ Htarget_value]]] Hallowed.
  destruct Hsupport as [_ Hknown _ Hmembers].
  assert (Hrow : forall row name, In row values ->
    RewriteEvidenceSupport.T.FreeDependency atom_observer name (ES.value_observed row) ->
    In name allowed).
  { intros row name Hin Hfree. apply Hallowed. apply Hmembers. left.
    apply Forall_forall with (x := row) in Hknown; [|exact Hin].
    destruct Hknown as [dependencies Hdependencies]. exists row, dependencies. repeat split; try assumption.
    exact (proj2 (RewriteEvidenceSupport.T.support_membership_matches_independent_free_dependency
      _ _ _ Hdependencies name) Hfree). }
  split; intros name Hfree.
  - rewrite Hsource_value in Hfree. eapply Hrow; [eapply nth_error_In; exact Hsource|exact Hfree].
  - rewrite Htarget_value in Hfree. eapply Hrow; [eapply nth_error_In; exact Htarget|exact Hfree].
Qed.

Theorem an_unknown_child_value_cannot_supply_the_support_projection :
  forall child values guards names row,
  ChildSupportFacts child values guards names -> In row values ->
  RewriteEvidenceSupport.T.dependencies atom_observer (ES.value_observed row) <> None.
Proof.
  intros child values guards names row [_ Hknown _ _] Hin.
  apply Forall_forall with (x := row) in Hknown; [|exact Hin].
  destruct Hknown as [dependencies Hdependencies]. congruence.
Qed.

Theorem an_unknown_child_guard_cannot_supply_the_support_projection :
  forall child values guards names row,
  ChildSupportFacts child values guards names -> In row guards -> ES.guard_support row <> None.
Proof.
  intros child values guards names row [_ _ Hknown _] Hin.
  apply Forall_forall with (x := row) in Hknown; [|exact Hin].
  destruct Hknown as [dependencies Hdependencies]. congruence.
Qed.

End SupportProjection.

Module Controls.

Inductive Kind := Fst | Snd | Body | Scope | Nested.
Definition proc_binder := F.binding 10 0.
Definition name_binder := F.binding 11 1.
Definition arguments kind :=
  match kind with
  | Fst | Snd => []
  | Body => [proc_binder]
  | Scope => [name_binder]
  | Nested => [proc_binder; name_binder]
  end.
Definition descriptor kind := F.family (map F.binder_category (arguments kind)) 0.
Definition context kind :=
  match kind with
  | Fst => F.NodeContext 0 [] F.Hole [F.Atom 40]
  | Snd => F.NodeContext 0 [F.Atom 40] F.Hole []
  | Body => F.NodeContext 1 [] (F.BinderContext [proc_binder] F.Hole) []
  | Scope => F.NodeContext 2 [] (F.BinderContext [name_binder] F.Hole) []
  | Nested => F.NodeContext 1 [] (F.BinderContext [proc_binder]
      (F.NodeContext 2 [] (F.BinderContext [name_binder] F.Hole) [])) []
  end.
Definition shape kind :=
  let hole := Extract.QHole 7 (arguments kind) in
  match kind with
  | Fst => Extract.QNode 0 (Extract.QMore hole (Extract.QMore (Extract.QMeta 9) Extract.QEmpty))
  | Snd => Extract.QNode 0 (Extract.QMore (Extract.QMeta 9) (Extract.QMore hole Extract.QEmpty))
  | Body => Extract.QNode 1 (Extract.QMore (Extract.QBind [proc_binder] hole) Extract.QEmpty)
  | Scope => Extract.QNode 2 (Extract.QMore (Extract.QBind [name_binder] hole) Extract.QEmpty)
  | Nested => Extract.QNode 1 (Extract.QMore (Extract.QBind [proc_binder]
      (Extract.QNode 2 (Extract.QMore (Extract.QBind [name_binder] hole) Extract.QEmpty))) Extract.QEmpty)
  end.
Definition path kind :=
  match kind with Fst => [0] | Snd => [1] | Body | Scope => [0; 0] | Nested => [0; 0; 0; 0] end.
Definition occurrence kind := Extract.occurrence 7 (arguments kind) (path kind) (arguments kind).
Definition ordinary : F.Environment := fun name => if Nat.eqb name 9 then Some (F.Atom 40) else None.
Definition signature : F.Signature := fun constructor =>
  match constructor with
  | 0 => Some ([F.Category 0; F.Category 0], F.Category 0)
  | 1 => Some ([F.Arrow [0] (F.Category 0)], F.Category 0)
  | 2 => Some ([F.Arrow [1] (F.Category 0)], F.Category 0)
  | 3 => Some ([F.Category 1], F.Category 0)
  | _ => None
  end.
Definition literals : F.LiteralTypes := fun literal => if Nat.eqb literal 40 then Some (F.Category 0) else None.
Definition endpoint kind :=
  match kind with
  | Fst | Snd => F.Atom 40
  | Body => F.Bound proc_binder
  | Scope => F.Node 3 [F.Bound name_binder]
  | Nested => F.Node 0 [F.Bound proc_binder; F.Node 3 [F.Bound name_binder]]
  end.
Definition target_endpoint kind := F.Node 0 [endpoint kind; F.Atom 40].

End Controls.
Import Controls.

Theorem controls_select_the_actual_authored_occurrence : forall kind endpoints,
  Extract.occurrences (shape kind) [] [] = [occurrence kind] /\
  Extract.shape_check [0; 1] [(7, descriptor kind)] [] (shape kind) = true /\
  Focus.focus ordinary endpoints (shape kind) (path kind) = Some (context kind) /\
  F.introduced_scope (context kind) = arguments kind.
Proof. intros kind endpoints. destruct kind; repeat split; reflexivity. Qed.

Theorem controls_have_the_declared_parent_type : forall kind,
  F.AdmittedFamily [0; 1] signature literals [] (descriptor kind) (arguments kind)
    (context kind) (F.Category 0).
Proof.
  intro kind. split; [destruct kind; reflexivity|].
  destruct kind; cbn [context descriptor arguments F.family_result].
  - eapply F.typed_node_context with (before_sorts := []) (inside_sort := F.Category 0)
      (after_sorts := [F.Category 0]); try reflexivity; repeat constructor; reflexivity.
  - eapply F.typed_node_context with (before_sorts := [F.Category 0]) (inside_sort := F.Category 0)
      (after_sorts := []); try reflexivity; repeat constructor; reflexivity.
  - eapply F.typed_node_context with (before_sorts := []) (inside_sort := F.Arrow [0] (F.Category 0))
      (after_sorts := []); try reflexivity; try solve [constructor].
    apply F.typed_binder_context; [repeat constructor; simpl; tauto|constructor].
  - eapply F.typed_node_context with (before_sorts := []) (inside_sort := F.Arrow [1] (F.Category 0))
      (after_sorts := []); try reflexivity; try solve [constructor].
    apply F.typed_binder_context; [repeat constructor; simpl; tauto|constructor].
  - eapply F.typed_node_context with (before_sorts := []) (inside_sort := F.Arrow [0] (F.Category 0))
      (after_sorts := []); try reflexivity; try solve [constructor].
    apply F.typed_binder_context; [repeat constructor; simpl; tauto|].
    eapply F.typed_node_context with (before_sorts := []) (inside_sort := F.Arrow [1] (F.Category 0))
      (after_sorts := []); try reflexivity; try solve [constructor].
    apply F.typed_binder_context; [repeat constructor; simpl; intuition congruence|constructor].
Qed.

Theorem control_endpoints_have_their_actual_lexical_types : forall kind,
  F.TypedValue signature literals (arguments kind) (endpoint kind) (F.Category 0) /\
  F.TypedValue signature literals (arguments kind) (target_endpoint kind) (F.Category 0).
Proof.
  intro kind.
  assert (Hsource : F.TypedValue signature literals (arguments kind) (endpoint kind) (F.Category 0)).
  { destruct kind; cbn [endpoint arguments].
    - apply F.typed_atom. reflexivity.
    - apply F.typed_atom. reflexivity.
    - apply F.typed_bound. simpl. auto.
    - eapply F.typed_node with (arguments := [F.Category 1]); [reflexivity|].
      constructor; [apply F.typed_bound; simpl; auto|constructor].
    - eapply F.typed_node with (arguments := [F.Category 0; F.Category 0]); [reflexivity|].
      constructor; [apply F.typed_bound; simpl; auto|].
      constructor; [|constructor].
      eapply F.typed_node with (arguments := [F.Category 1]); [reflexivity|].
      constructor; [apply F.typed_bound; simpl; auto|constructor]. }
  split; [exact Hsource|].
  unfold target_endpoint.
  eapply F.typed_node with (arguments := [F.Category 0; F.Category 0]); [reflexivity|].
  constructor; [exact Hsource|]. constructor; [apply F.typed_atom; reflexivity|constructor].
Qed.

Example a_missing_introduced_argument_is_refused :
  F.family_check [0; 1] (descriptor Nested) [] (arguments Nested) [proc_binder] = false.
Proof. reflexivity. Qed.

Example an_escaped_argument_is_refused :
  F.family_check [0; 1] (descriptor Body) [] (arguments Body) [F.binding 12 0] = false.
Proof. reflexivity. Qed.

Theorem open_control_support_uses_the_actual_binder_identities : forall observe kind,
  observe 40 = Some [] ->
  RewriteEvidenceSupport.T.dependencies observe (endpoint kind) =
    Some (map F.binder_identity (arguments kind)) /\
  RewriteEvidenceSupport.T.dependencies observe (target_endpoint kind) =
    Some (map F.binder_identity (arguments kind)).
Proof.
  intros observe kind Hliteral. destruct kind;
    cbn [endpoint target_endpoint arguments proc_binder name_binder
      RewriteEvidenceSupport.T.dependencies RewriteEvidenceSupport.T.collect_dependencies
      map F.binder_identity app]; rewrite ?Hliteral; split; reflexivity.
Qed.

Section SourceCoordinates.
Context {Source : Type}.
Variable original_rule : Source -> Boundary.Rule.
Variable normalized_rule : Source -> Boundary.Rule.
Variable generated_requests : Source -> list Prem.Request.
Variable family_context_indices : Source -> list nat.
Variable declared_graph : Source -> nat -> option nat.
Variable normalized_names : Source -> list (nat * nat).
Variable compiler_names : Source -> list nat.
Variable compiled_rule : Source -> S.SourceRule.
Variable graphs : list RewriteEvidenceSupport.G.Declaration.

Record SourceRequestAt source categories ambient ordinal context_index graph
    (request : Prem.Request) (occurrence : Extract.Occurrence) descriptor
    premise_ordinal premise_id source_slot target_slot : Prop := {
  request_normalization_succeeded :
    Boundary.normalize_rule categories ambient (original_rule source) = Some (normalized_rule source);
  request_selected : nth_error (generated_requests source) ordinal = Some request;
  request_declaration_selected : nth_error (Boundary.rule_families (original_rule source)) ordinal =
    Some (Prem.request_family request, descriptor);
  request_original_context_selected : nth_error (family_context_indices source) ordinal = Some context_index;
  request_named_graph_selected : declared_graph source context_index = Some graph;
  request_graph_endpoint : exists declaration,
    RewriteEvidenceSupport.G.lookup graph graphs = Some declaration /\
    RewriteEvidenceSupport.G.endpoint_name declaration = Prem.request_category request;
  request_source_shape : exists shape,
    Extract.extract_pair (Boundary.rule_left (original_rule source))
      (Boundary.rule_right (original_rule source)) = Some shape /\
    Extract.shape_check categories (Boundary.rule_families (original_rule source)) ambient shape = true /\
    Prem.build_requests (Boundary.rule_authored_names (original_rule source)) ambient
      (Boundary.rule_families (original_rule source)) (Extract.occurrences shape [] []) =
      Some (generated_requests source) /\
    In occurrence (Extract.occurrences shape [] []);
  request_occurrence_family : Extract.occurrence_family occurrence = Prem.request_family request;
  request_occurrence_scope : Prem.request_scope request = ambient ++ Extract.occurrence_introduced occurrence;
  request_endpoint_category : Prem.request_category request = F.family_result descriptor;
  request_checked_arguments : F.family_check categories descriptor ambient
    (Extract.occurrence_introduced occurrence) (Extract.occurrence_arguments occurrence) = true;
  request_normalized_names : nth_error (normalized_names source) ordinal =
    Some (Prem.request_source request, Prem.request_target request);
  request_source_slot : Names.slot_for (Prem.request_source request) (compiler_names source) = Some source_slot;
  request_target_slot : Names.slot_for (Prem.request_target request) (compiler_names source) = Some target_slot;
  request_generated_premise_position : premise_ordinal =
    length (Boundary.rule_premises (original_rule source)) + ordinal;
  request_normalized_premise : nth_error (Boundary.rule_premises (normalized_rule source)) premise_ordinal =
    Some (Boundary.FamilyPremise request);
  request_compiled_premise_root : nth_error (S.premise_roots (S.rule_arena (compiled_rule source))) premise_ordinal =
    Some premise_id;
  request_compiled_transition : nth_error (S.premises (S.rule_arena (compiled_rule source))) premise_id =
    Some (S.Transition source_slot target_slot)
}.

Theorem source_coordinates_retain_their_exact_lookup_joins :
  forall source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot,
  SourceRequestAt source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot ->
  nth_error (compiler_names source) source_slot = Some (Prem.request_source request) /\
  nth_error (compiler_names source) target_slot = Some (Prem.request_target request) /\
  nth_error (S.premise_roots (S.rule_arena (compiled_rule source))) premise_ordinal = Some premise_id /\
  nth_error (S.premises (S.rule_arena (compiled_rule source))) premise_id =
    Some (S.Transition source_slot target_slot).
Proof.
  intros source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot Hrequest.
  destruct Hrequest. repeat split; try assumption;
    eapply Names.resolved_slot_contains_the_requested_name; eassumption.
Qed.

Theorem checked_source_request_cannot_escape_its_lexical_arguments :
  forall source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot item,
  SourceRequestAt source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot ->
  In item (Extract.occurrence_arguments occurrence) -> In item (Prem.request_scope request).
Proof.
  intros source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot item Hrequest Hin.
  destruct Hrequest. rewrite request_occurrence_scope0.
  eapply F.accepted_family_has_no_escaped_argument; eassumption.
Qed.

Context {Retained : Type}.
Variable meaning : S.PrimitiveMeaning.
Variable theory : S.SourceTheory.
Variable headers : E.HeaderAssignments.
Variable ordinary ordinary_constructors : list nat.
Variable registrations : list E.Registration.

Definition CompiledFamilyRowsAt source categories ambient ordinal context_index graph
    request occurrence descriptor premise_ordinal premise_id source_slot target_slot
    root path reference activation initial final child constructor
    (source_row target_row : @ES.ValueReadback Retained) :=
  SourceRequestAt source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot /\
  S.lookup_rule theory reference = Some (compiled_rule source) /\
  SelectedTransitionAt meaning theory root path reference (compiled_rule source) activation
    premise_id initial final child /\
  E.RegisteredEvidence meaning theory headers ordinary graphs ordinary_constructors registrations
    graph constructor child /\
  EndpointRowsAt theory root path child ambient request source_row target_row.

Theorem compiled_family_rows_keep_the_exact_named_child :
  forall source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot root path reference activation initial final
    child constructor source_row target_row,
  CompiledFamilyRowsAt source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot root path reference activation initial final
    child constructor source_row target_row ->
  ES.ValidLocated meaning theory (ES.rule_context child) (E.RuleView child) /\
  ES.LocatedPath theory (ES.rule_context root) (E.RuleView root) (path ++ [0])
    (ES.rule_context child) (E.RuleView child) /\
  E.RegisteredEvidence meaning theory headers ordinary graphs ordinary_constructors registrations
    graph constructor child /\
  ES.value_source source_row = fst (E.witness_endpoints child) /\
  ES.value_source target_row = snd (E.witness_endpoints child).
Proof.
  intros source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot root path reference activation initial final
    child constructor source_row target_row [_ [_ [Hselected [Hregistered Hrows]]]].
  split.
  - eapply an_actual_selected_transition_retains_the_valid_child; exact Hselected.
  - split.
    + eapply an_actual_selected_transition_retains_the_exact_child_path; exact Hselected.
    + split; [exact Hregistered|].
      apply selected_endpoint_rows_keep_one_child_occurrence in Hrows. tauto.
Qed.

Theorem another_child_cannot_replace_the_selected_family_occurrence :
  forall source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot root path reference activation initial final
    child constructor source_row target_row other_context other_child,
  CompiledFamilyRowsAt source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot root path reference activation initial final
    child constructor source_row target_row ->
  ES.LocatedPath theory (ES.rule_context root) (E.RuleView root) (path ++ [0])
    other_context (E.RuleView other_child) ->
  other_child = child.
Proof.
  intros source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot root path reference activation initial final
    child constructor source_row target_row other_context other_child Hadmitted Hother.
  pose proof (compiled_family_rows_keep_the_exact_named_child _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hadmitted) as [_ [Hpath _]].
  destruct (ES.one_witness_path_determines_one_context_and_view
    _ _ _ _ _ _ _ _ Hpath Hother) as [_ Hsame].
  now inversion Hsame.
Qed.

Section SelectedFamily.
Variable source : Source.
Variable categories : list nat.
Variable ambient : list F.Binding.
Variable ordinal context_index graph : nat.
Variable request : Prem.Request.
Variable occurrence : Extract.Occurrence.
Variable descriptor : F.Family.
Variable premise_ordinal premise_id source_slot target_slot : nat.
Variable root : E.RuleWitness.
Variable path : list nat.
Variable reference : S.RuleReference.
Variable activation : S.Activation.
Variable initial final : S.Environment.
Variable child : E.RuleWitness.
Variable constructor : nat.
Variable atom_observer : RewriteEvidenceSupport.T.AtomDependencies.

Definition SelectedFamilySupport (source_row target_row : @ES.ValueReadback Retained) :=
  exists values guards names child_source child_target,
    ChildSupportFacts atom_observer child values guards names /\
    ChildEndpointRowsAt child values child_source child_target /\
    EndpointSupportRowsAgree source_row child_source /\
    EndpointSupportRowsAgree target_row child_target /\
    incl names (map F.binder_identity (ambient ++ Extract.occurrence_arguments occurrence)).

Definition SelectedFamilyRows scope category :=
  fun source_row target_row =>
    scope = Prem.request_scope request /\ category = Prem.request_category request /\
    CompiledFamilyRowsAt source categories ambient ordinal context_index graph request occurrence descriptor
      premise_ordinal premise_id source_slot target_slot root path reference activation initial final
      child constructor source_row target_row /\ SelectedFamilySupport source_row target_row.

Definition SelectedFamilyStep := ObservedChildStep SelectedFamilyRows.

Theorem selected_family_support_preserves_the_actual_argument_allowance :
  forall source_row target_row,
  SelectedFamilySupport source_row target_row ->
  (forall name, RewriteEvidenceSupport.T.FreeDependency atom_observer name
    (ES.value_observed source_row) ->
    In name (map F.binder_identity (ambient ++ Extract.occurrence_arguments occurrence))) /\
  (forall name, RewriteEvidenceSupport.T.FreeDependency atom_observer name
    (ES.value_observed target_row) ->
    In name (map F.binder_identity (ambient ++ Extract.occurrence_arguments occurrence))).
Proof.
  intros source_row target_row [values [guards [names [child_source [child_target Hsupport]]]]].
  destruct Hsupport as [Hfacts [Hrows [Hsource [Htarget Hallowed]]]].
  eapply joined_endpoint_dependencies_obey_the_same_complete_child_allowance; eassumption.
Qed.

Theorem an_escaped_child_dependency_refuses_selected_family_support :
  forall source_row target_row name,
  RewriteEvidenceSupport.T.FreeDependency atom_observer name (ES.value_observed target_row) ->
  ~ In name (map F.binder_identity (ambient ++ Extract.occurrence_arguments occurrence)) ->
  ~ SelectedFamilySupport source_row target_row.
Proof.
  intros source_row target_row name Hfree Houtside Hsupport. apply Houtside.
  exact (proj2 (selected_family_support_preserves_the_actual_argument_allowance
    source_row target_row Hsupport) name Hfree).
Qed.

Theorem selected_compiled_family_executes_in_the_exact_authored_focus :
  forall shape ordinary_values endpoints context prior source_row target_row,
  CompiledFamilyRowsAt source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot root path reference activation initial final
    child constructor source_row target_row ->
  SelectedFamilySupport source_row target_row ->
  Extract.extract_pair (Boundary.rule_left (original_rule source))
    (Boundary.rule_right (original_rule source)) = Some shape ->
  Focus.focus ordinary_values endpoints shape (Extract.occurrence_path occurrence) = Some context ->
  endpoints (Extract.occurrence_family occurrence) = Some (ES.value_observed source_row) ->
  Prem.request_source request <> Prem.request_target request ->
  prior (Prem.request_source request) = None -> prior (Prem.request_target request) = None ->
  F.CoreStep SelectedFamilyStep ambient descriptor context
    (Prem.request_source request) (Prem.request_target request) prior
    (F.plug context (ES.value_observed source_row)) (F.plug context (ES.value_observed target_row)) /\
  Extract.instantiate ordinary_values endpoints shape = Some (F.plug context (ES.value_observed source_row)) /\
  Extract.instantiate ordinary_values
    (F.write_binding endpoints (Extract.occurrence_family occurrence) (ES.value_observed target_row)) shape =
    Some (F.plug context (ES.value_observed target_row)).
Proof.
  intros shape ordinary_values endpoints context prior source_row target_row
    Hcompiled Hsupport Hshape Hfocus Hvalue Hnames Hsource Htarget.
  destruct Hcompiled as [Hrequest Hrest].
  destruct (request_source_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Hrequest)
    as [found [Hfound [Hchecked [Hbuild Hin]]]].
  rewrite Hshape in Hfound. inversion Hfound; subst found.
  pose proof (Focus.each_collected_occurrence_has_its_recorded_path_and_scope _ _ Hin) as Hlocated.
  destruct (Focus.focused_family_uses_the_existing_single_hole_context
    _ _ _ _ _ _ _ Hlocated Hfocus Hvalue) as [Hparent Hscope].
  cbn in Hscope.
  assert (Hrows : SelectedFamilyRows (ambient ++ F.introduced_scope context)
    (F.family_result descriptor) source_row target_row).
  { unfold SelectedFamilyRows. split.
    - rewrite Hscope. symmetry. exact (request_occurrence_scope _ _ _ _ _ _ _ _ _ _ _ _ _ Hrequest).
    - split.
      + symmetry. exact (request_endpoint_category _ _ _ _ _ _ _ _ _ _ _ _ _ Hrequest).
      + split; [split; assumption|exact Hsupport]. }
  split.
  - unfold SelectedFamilyStep.
    apply selected_child_observations_use_the_existing_family_normalization; assumption.
  - split; [exact Hparent|].
    assert (Hunique : NoDup (Extract.hole_names shape)).
    { rewrite Authored.hole_names_are_exactly_checked_family_ids.
      eapply Extract.accepted_shape_has_unique_family_occurrences; exact Hchecked. }
    exact (proj1 (Focus.updating_a_unique_family_is_single_hole_plugging
      _ _ _ _ _ _ (ES.value_observed target_row) Hunique Hlocated Hfocus)).
Qed.

Theorem selected_family_controls_execute_with_unchanged_siblings :
  forall kind endpoints prior source_row target_row,
  occurrence = Controls.occurrence kind ->
  CompiledFamilyRowsAt source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot root path reference activation initial final
    child constructor source_row target_row ->
  SelectedFamilySupport source_row target_row ->
  Extract.extract_pair (Boundary.rule_left (original_rule source))
    (Boundary.rule_right (original_rule source)) = Some (Controls.shape kind) ->
  endpoints 7 = Some (ES.value_observed source_row) ->
  Prem.request_source request <> Prem.request_target request ->
  prior (Prem.request_source request) = None -> prior (Prem.request_target request) = None ->
  F.CoreStep SelectedFamilyStep ambient descriptor (Controls.context kind)
    (Prem.request_source request) (Prem.request_target request) prior
    (F.plug (Controls.context kind) (ES.value_observed source_row))
    (F.plug (Controls.context kind) (ES.value_observed target_row)) /\
  Extract.instantiate Controls.ordinary endpoints (Controls.shape kind) =
    Some (F.plug (Controls.context kind) (ES.value_observed source_row)) /\
  Extract.instantiate Controls.ordinary
    (F.write_binding endpoints 7 (ES.value_observed target_row)) (Controls.shape kind) =
    Some (F.plug (Controls.context kind) (ES.value_observed target_row)).
Proof.
  intros kind endpoints prior source_row target_row Hoccurrence Hcompiled Hsupport Hshape Hvalue
    Hnames Hsource Htarget.
  assert (Hfocus : Focus.focus Controls.ordinary endpoints (Controls.shape kind)
    (Extract.occurrence_path occurrence) = Some (Controls.context kind)).
  { rewrite Hoccurrence. exact (proj1 (proj2 (proj2
      (controls_select_the_actual_authored_occurrence kind endpoints)))). }
  assert (Hfamily : Extract.occurrence_family occurrence = 7).
  { rewrite Hoccurrence. reflexivity. }
  rewrite <- Hfamily in Hvalue |- *.
  eapply selected_compiled_family_executes_in_the_exact_authored_focus; eassumption.
Qed.

Theorem actual_open_control_rows_execute_and_preserve_parent_types :
  forall kind source_row target_row,
  ambient = [] -> descriptor = Controls.descriptor kind ->
  occurrence = Controls.occurrence kind ->
  CompiledFamilyRowsAt source categories ambient ordinal context_index graph request occurrence descriptor
    premise_ordinal premise_id source_slot target_slot root path reference activation initial final
    child constructor source_row target_row ->
  SelectedFamilySupport source_row target_row ->
  Extract.extract_pair (Boundary.rule_left (original_rule source))
    (Boundary.rule_right (original_rule source)) = Some (Controls.shape kind) ->
  ES.value_observed source_row = Controls.endpoint kind ->
  ES.value_observed target_row = Controls.target_endpoint kind ->
  Prem.request_source request <> Prem.request_target request ->
  F.CoreStep SelectedFamilyStep ambient descriptor (Controls.context kind)
    (Prem.request_source request) (Prem.request_target request) (fun _ => None)
    (F.plug (Controls.context kind) (Controls.endpoint kind))
    (F.plug (Controls.context kind) (Controls.target_endpoint kind)) /\
  F.TypedValue Controls.signature Controls.literals []
    (F.plug (Controls.context kind) (Controls.endpoint kind)) (F.Category 0) /\
  F.TypedValue Controls.signature Controls.literals []
    (F.plug (Controls.context kind) (Controls.target_endpoint kind)) (F.Category 0).
Proof.
  intros kind source_row target_row Hambient Hdescriptor Hoccurrence Hcompiled Hsupport Hshape
    Hsource_value Htarget_value Hnames.
  split.
  - rewrite <- Hsource_value, <- Htarget_value.
    eapply (proj1 (selected_family_controls_execute_with_unchanged_siblings kind
      (F.write_binding (fun _ => None) 7 (ES.value_observed source_row))
      (fun _ => None) source_row target_row Hoccurrence Hcompiled Hsupport Hshape
      eq_refl Hnames eq_refl eq_refl)).
  - destruct (controls_have_the_declared_parent_type kind) as [_ Hcontext].
    destruct (control_endpoints_have_their_actual_lexical_types kind) as [Hsource Htarget].
    pose proof (proj2 (proj2 (proj2
      (controls_select_the_actual_authored_occurrence kind (fun _ => None))))) as Hscope.
    split; eapply F.typed_context_plugging_preserves_endpoint_type; [exact Hcontext| |exact Hcontext|];
      simpl; rewrite Hscope; assumption.
Qed.

End SelectedFamily.

End SourceCoordinates.

Theorem failed_family_normalization_cannot_supply_an_admitted_result :
  forall categories ambient original,
  Boundary.normalize_rule categories ambient original = None ->
  ~ exists normalized, Boundary.normalize_rule categories ambient original = Some normalized.
Proof. intros categories ambient original Hfailed [normalized Hsuccess]. congruence. Qed.

End RewriteScopedFamilyEvidence.
