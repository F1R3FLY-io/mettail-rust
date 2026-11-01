From Stdlib Require Import List Bool PeanoNat.
From IntegratedRewrite Require Import NamedRewriteGraphs.
From RuntimeGrammar Require Import AuthoredSourceExecution.
Import ListNotations.
Module G := NamedRewriteGraphs.NamedRewriteGraphs.
Module S := AuthoredSourceExecution.AuthoredSourceExecution.
Module K := S.K.
Module Core := S.Core.
Module Intr := S.Intr.

Module RewriteEvidence.

Record HeaderAssignments := header_assignments {
  header_owner : S.SourceOwner;
  header_rule_graphs : list (nat * nat)
}.

Definition HeaderAssignmentsMatchSource theory graphs headers :=
  header_owner headers = S.source_owner theory /\
  NoDup (map fst (header_rule_graphs headers)) /\
  Forall (fun entry => exists rule graph left right,
    nth_error (S.source_rewrites theory) (fst entry) = Some rule /\
    G.lookup (snd entry) graphs = Some graph /\
    nth_error (S.terms (S.rule_arena rule)) (S.rule_left rule) = Some left /\
    nth_error (S.terms (S.rule_arena rule)) (S.rule_right rule) = Some right /\
    S.node_sort left = G.endpoint_name graph /\
    S.node_sort right = G.endpoint_name graph) (header_rule_graphs headers).

Record Registration := registration {
  registration_constructor : nat;
  registration_owner : S.SourceOwner;
  registration_graph : nat;
  registration_rule : nat;
  registration_program : S.SourceRule;
  registration_parameters : list Core.VariableDecl
}.

Definition RegistrationMatchesSource theory graphs ordinary_constructors row :=
  registration_owner row = S.source_owner theory /\
  ~ In (registration_constructor row) ordinary_constructors /\
  nth_error (S.source_rewrites theory) (registration_rule row) =
    Some (registration_program row) /\
  registration_parameters row = S.variables (S.rule_arena (registration_program row)) /\
  exists graph left right,
    G.lookup (registration_graph row) graphs = Some graph /\
    nth_error (S.terms (S.rule_arena (registration_program row)))
      (S.rule_left (registration_program row)) = Some left /\
    nth_error (S.terms (S.rule_arena (registration_program row)))
      (S.rule_right (registration_program row)) = Some right /\
    S.node_sort left = G.endpoint_name graph /\
    S.node_sort right = G.endpoint_name graph.

Definition RegistrationTableMatchesSource theory headers ordinary graphs ordinary_constructors rows :=
  HeaderAssignmentsMatchSource theory graphs headers /\
  (exists root, G.admit_registry ordinary graphs = Some root) /\
  NoDup (map registration_constructor rows) /\
  Forall (fun row =>
    RegistrationMatchesSource theory graphs ordinary_constructors row /\
    In (registration_rule row, registration_graph row) (header_rule_graphs headers)) rows.

Lemma authored_rule_index_determines_its_assigned_graph :
  forall (entries : list (nat * nat)) rule left right,
  NoDup (map fst entries) -> In (rule, left) entries -> In (rule, right) entries -> left = right.
Proof.
  induction entries as [|[head_rule head_graph] tail IH]; intros rule left right Hdistinct Hleft Hright.
  - contradiction.
  - inversion Hdistinct as [|? ? Habsent Htail]; subst.
    destruct Hleft as [Heq|Hleft]; destruct Hright as [Heq'|Hright].
    + congruence.
    + inversion Heq; subst. exfalso. apply Habsent.
      change (In (fst (rule, right)) (map fst tail)). now apply in_map.
    + inversion Heq'; subst. exfalso. apply Habsent.
      change (In (fst (rule, left)) (map fst tail)). now apply in_map.
    + eapply IH; eauto.
Qed.

Theorem missing_authored_graph_assignment_cannot_register_a_rule :
  forall theory headers ordinary graphs ordinary_constructors rows row,
  RegistrationTableMatchesSource theory headers ordinary graphs ordinary_constructors rows ->
  In row rows ->
  In (registration_rule row, registration_graph row) (header_rule_graphs headers).
Proof.
  intros theory headers ordinary graphs ordinary_constructors rows row [_ [_ [_ Hrows]]] Hin.
  rewrite Forall_forall in Hrows. exact (proj2 (Hrows row Hin)).
Qed.

Lemma registered_rule_retains_the_exact_source_program :
  forall theory graphs ordinary_constructors row,
  RegistrationMatchesSource theory graphs ordinary_constructors row ->
  S.lookup_rule theory (S.RewriteRef (registration_rule row)) =
    Some (registration_program row).
Proof.
  intros theory graphs ordinary_constructors row [_ [_ [H _]]]. exact H.
Qed.

Lemma registered_rule_retains_the_complete_parameter_telescope :
  forall theory graphs ordinary_constructors row,
  RegistrationMatchesSource theory graphs ordinary_constructors row ->
  registration_parameters row = S.variables (S.rule_arena (registration_program row)).
Proof.
  intros theory graphs ordinary_constructors row [_ [_ [_ [H _]]]]. exact H.
Qed.

Lemma registered_constructor_is_separate_from_ordinary_constructors :
  forall theory graphs ordinary_constructors row,
  RegistrationMatchesSource theory graphs ordinary_constructors row ->
  ~ In (registration_constructor row) ordinary_constructors.
Proof.
  intros theory graphs ordinary_constructors row [_ [H _]]. exact H.
Qed.

Lemma registered_graph_preserves_both_declared_endpoint_sorts :
  forall theory graphs ordinary_constructors row,
  RegistrationMatchesSource theory graphs ordinary_constructors row ->
  exists graph left right,
    G.lookup (registration_graph row) graphs = Some graph /\
    nth_error (S.terms (S.rule_arena (registration_program row)))
      (S.rule_left (registration_program row)) = Some left /\
    nth_error (S.terms (S.rule_arena (registration_program row)))
      (S.rule_right (registration_program row)) = Some right /\
    S.node_sort left = G.endpoint_name graph /\
    S.node_sort right = G.endpoint_name graph.
Proof.
  intros theory graphs ordinary_constructors row [_ [_ [_ [_ H]]]]. exact H.
Qed.

Lemma unique_constructor_identity_determines_the_registration : forall rows left right,
  NoDup (map registration_constructor rows) ->
  In left rows -> In right rows ->
  registration_constructor left = registration_constructor right -> left = right.
Proof.
  induction rows as [|head tail IH]; intros left right Hdistinct Hleft Hright Hsame.
  - contradiction.
  - inversion Hdistinct as [|? ? Habsent Htail]; subst.
    destruct Hleft as [<-|Hleft]; destruct Hright as [<-|Hright]; auto.
    + exfalso. apply Habsent. rewrite Hsame. now apply in_map.
    + exfalso. apply Habsent. rewrite <- Hsame. now apply in_map.
Qed.

Inductive RuleWitness : Type :=
| rule_witness (owner : S.SourceOwner) (reference : S.RuleReference)
    (activation : S.Activation) (input : S.Value) (initial final : S.Environment)
    (output : S.Value) (grade : option S.Value) (children : OrderedWitness)
with PremiseWitness : Type :=
| freshness_witness (variable target : S.Value)
| transition_witness (child : RuleWitness)
| judgment_witness (arguments : list S.Value) (child : HornWitness)
| forall_witness (collection : S.Value) (children : ElementsWitness)
| intrinsic_witness (invocation : Intr.IntrinsicInvocation)
    (inputs outputs : list S.Value)
| guard_witness (payload commitment : S.Bytes)
with OrderedWitness : Type :=
| ordered_nil (environment : S.Environment)
| ordered_cons (premise : Core.PremiseId) (initial middle : S.Environment)
    (child : PremiseWitness) (rest : OrderedWitness)
with ElementsWitness : Type :=
| elements_nil
| elements_cons (element : S.Value) (private : S.Environment)
    (child : PremiseWitness) (rest : ElementsWitness)
with HornWitness : Type :=
| horn_witness (owner : S.SourceOwner) (index : nat) (activation : S.Activation)
    (environment : S.Environment) (arguments : list S.Value) (children : GoalsWitness)
with GoalsWitness : Type :=
| goals_nil
| goals_cons (atom : S.JudgmentAtom) (arguments : list S.Value)
    (child : HornWitness) (rest : GoalsWitness).

Inductive ValidRule (meaning : S.PrimitiveMeaning) (theory : S.SourceTheory) :
    S.RuleReference -> S.Activation -> S.Value -> S.Environment -> S.Environment ->
    S.Value -> option S.Value -> RuleWitness -> Prop :=
| valid_rule : forall reference activation rule input initial final output grade children,
    S.lookup_rule theory reference = Some rule ->
    S.term_matches meaning theory (S.rule_arena rule) activation (S.rule_left rule) input initial ->
    ValidOrdered meaning theory reference rule activation
      (S.premise_roots (S.rule_arena rule)) initial final children ->
    S.term_instantiates meaning theory (S.rule_arena rule) activation (S.rule_right rule) final output ->
    S.GradeInstantiation meaning theory (S.rule_arena rule) activation final (S.rule_grade rule) grade ->
    ValidRule meaning theory reference activation input initial final output grade
      (rule_witness (S.source_owner theory) reference activation input initial final output grade children)
with ValidPremise (meaning : S.PrimitiveMeaning) (theory : S.SourceTheory) :
    S.RuleReference -> S.SourceRule -> S.Activation -> Core.PremiseId ->
    S.Environment -> S.Environment -> PremiseWitness -> Prop :=
| valid_freshness : forall reference rule activation premise environment variable target
    remainder variable_value target_value,
    nth_error (S.premises (S.rule_arena rule)) premise = Some (S.Freshness variable target remainder) ->
    S.lookup activation variable environment = Some variable_value ->
    S.lookup activation target environment = Some target_value ->
    S.freshness_true meaning remainder variable_value target_value ->
    ValidPremise meaning theory reference rule activation premise environment environment
      (freshness_witness variable_value target_value)
| valid_transition : forall reference rule activation premise environment source target input
    child_rule child_activation child_initial child_final output child_grade child,
    S.is_rewrite reference = true ->
    nth_error (S.premises (S.rule_arena rule)) premise = Some (S.Transition source target) ->
    S.lookup activation source environment = Some input ->
    S.lookup activation target environment = None ->
    ValidRule meaning theory (S.RewriteRef child_rule) child_activation input
      child_initial child_final output child_grade child ->
    ValidPremise meaning theory reference rule activation premise environment
      (K.resume_nested_transition (S.return_frame activation target environment) output child_final)
      (transition_witness child)
| valid_judgment : forall reference rule activation premise environment atom arguments child,
    nth_error (S.premises (S.rule_arena rule)) premise = Some (S.Judgment atom) ->
    S.InstantiateArguments meaning theory (S.rule_arena rule) activation environment
      (S.judgment_terms atom) arguments ->
    ValidHorn meaning theory (S.judgment_id atom) arguments child ->
    ValidPremise meaning theory reference rule activation premise environment environment
      (judgment_witness arguments child)
| valid_forall : forall reference rule activation premise environment collection parameter body
    collection_value elements children,
    nth_error (S.premises (S.rule_arena rule)) premise = Some (S.ForAll collection parameter body) ->
    S.lookup activation collection environment = Some collection_value ->
    S.collection_has_elements meaning collection_value elements ->
    ValidElements meaning theory reference rule activation parameter body environment elements children ->
    ValidPremise meaning theory reference rule activation premise environment environment
      (forall_witness collection_value children)
| valid_intrinsic : forall reference rule activation premise initial final invocation inputs outputs,
    nth_error (S.premises (S.rule_arena rule)) premise = Some (S.Intrinsic invocation) ->
    Intr.intrinsic_invocation_well_shaped invocation ->
    S.ReadSlots activation initial (Intr.invocation_inputs invocation) inputs ->
    S.intrinsic_computes meaning (Intr.invocation_opcode invocation) inputs outputs ->
    S.FreshBindings activation initial (Intr.invocation_outputs invocation) outputs final ->
    ValidPremise meaning theory reference rule activation premise initial final
      (intrinsic_witness invocation inputs outputs)
| valid_guard : forall reference rule activation premise environment payload commitment,
    nth_error (S.premises (S.rule_arena rule)) premise = Some (S.Guard payload commitment) ->
    S.guard_true meaning theory (S.rule_arena rule) activation payload commitment environment ->
    ValidPremise meaning theory reference rule activation premise environment environment
      (guard_witness payload commitment)
with ValidOrdered (meaning : S.PrimitiveMeaning) (theory : S.SourceTheory) :
    S.RuleReference -> S.SourceRule -> S.Activation -> list Core.PremiseId ->
    S.Environment -> S.Environment -> OrderedWitness -> Prop :=
| valid_ordered_nil : forall reference rule activation environment,
    ValidOrdered meaning theory reference rule activation [] environment environment
      (ordered_nil environment)
| valid_ordered_cons : forall reference rule activation premise rest initial middle final child children,
    ValidPremise meaning theory reference rule activation premise initial middle child ->
    ValidOrdered meaning theory reference rule activation rest middle final children ->
    ValidOrdered meaning theory reference rule activation (premise :: rest) initial final
      (ordered_cons premise initial middle child children)
with ValidElements (meaning : S.PrimitiveMeaning) (theory : S.SourceTheory) :
    S.RuleReference -> S.SourceRule -> S.Activation -> Core.VariableId -> Core.PremiseId ->
    S.Environment -> list S.Value -> ElementsWitness -> Prop :=
| valid_elements_nil : forall reference rule activation parameter body environment,
    ValidElements meaning theory reference rule activation parameter body environment [] elements_nil
| valid_elements_cons : forall reference rule activation parameter body environment element rest private
    child children,
    ValidPremise meaning theory reference rule activation body
      (K.enter_forall_scope (S.element_scope activation parameter element environment)) private child ->
    ValidElements meaning theory reference rule activation parameter body environment rest children ->
    ValidElements meaning theory reference rule activation parameter body environment (element :: rest)
      (elements_cons element private child children)
with ValidHorn (meaning : S.PrimitiveMeaning) (theory : S.SourceTheory) :
    nat -> list S.Value -> HornWitness -> Prop :=
| valid_horn : forall index clause activation environment arguments children,
    nth_error (S.source_judgment_clauses theory) index = Some clause ->
    S.InstantiateArguments meaning theory (S.clause_arena clause) activation environment
      (S.judgment_terms (S.clause_conclusion clause)) arguments ->
    ValidGoals meaning theory (S.clause_arena clause) activation environment (S.clause_premises clause) children ->
    ValidHorn meaning theory (S.judgment_id (S.clause_conclusion clause)) arguments
      (horn_witness (S.source_owner theory) index activation environment arguments children)
with ValidGoals (meaning : S.PrimitiveMeaning) (theory : S.SourceTheory) :
    S.Arena -> S.Activation -> S.Environment -> list S.JudgmentAtom -> GoalsWitness -> Prop :=
| valid_goals_nil : forall arena activation environment,
    ValidGoals meaning theory arena activation environment [] goals_nil
| valid_goals_cons : forall arena activation environment atom rest arguments child children,
    S.InstantiateArguments meaning theory arena activation environment (S.judgment_terms atom) arguments ->
    ValidHorn meaning theory (S.judgment_id atom) arguments child ->
    ValidGoals meaning theory arena activation environment rest children ->
    ValidGoals meaning theory arena activation environment (atom :: rest)
      (goals_cons atom arguments child children).

Scheme ValidRule_mut := Induction for ValidRule Sort Prop
with ValidPremise_mut := Induction for ValidPremise Sort Prop
with ValidOrdered_mut := Induction for ValidOrdered Sort Prop
with ValidElements_mut := Induction for ValidElements Sort Prop
with ValidHorn_mut := Induction for ValidHorn Sort Prop
with ValidGoals_mut := Induction for ValidGoals Sort Prop.
Combined Scheme ValidWitness_mutual from ValidRule_mut, ValidPremise_mut,
  ValidOrdered_mut, ValidElements_mut, ValidHorn_mut, ValidGoals_mut.

Theorem valid_witnesses_erase_to_independent_source_derivations : forall meaning theory,
  (forall reference activation input initial final output grade witness,
    ValidRule meaning theory reference activation input initial final output grade witness ->
    S.RuleDerivation meaning theory reference activation input initial final output grade) /\
  (forall reference rule activation premise initial final witness,
    ValidPremise meaning theory reference rule activation premise initial final witness ->
    S.PremiseDerivation meaning theory reference rule activation premise initial final) /\
  (forall reference rule activation roots initial final witness,
    ValidOrdered meaning theory reference rule activation roots initial final witness ->
    S.OrderedPremises meaning theory reference rule activation roots initial final) /\
  (forall reference rule activation parameter body environment elements witness,
    ValidElements meaning theory reference rule activation parameter body environment elements witness ->
    S.ForAllElements meaning theory reference rule activation parameter body environment elements) /\
  (forall judgment arguments witness,
    ValidHorn meaning theory judgment arguments witness ->
    S.HornDerivation meaning theory judgment arguments) /\
  (forall arena activation environment atoms witness,
    ValidGoals meaning theory arena activation environment atoms witness ->
    S.HornGoals meaning theory arena activation environment atoms).
Proof.
  intros meaning theory. apply ValidWitness_mutual; intros.
  - eapply S.derive_rule; eauto.
  - eapply S.derive_freshness; eauto.
  - eapply S.derive_transition; eauto.
  - eapply S.derive_judgment; eauto.
  - eapply S.derive_forall; eauto.
  - eapply S.derive_intrinsic; eauto.
  - eapply S.derive_guard; eauto.
  - apply S.premises_nil.
  - eapply S.premises_cons; eauto.
  - apply S.elements_nil.
  - eapply S.elements_cons; eauto.
  - eapply S.derive_horn; eauto.
  - apply S.horn_goals_nil.
  - eapply S.horn_goals_cons; eauto.
Qed.

Theorem valid_rule_evidence_requires_an_actual_source_derivation :
  forall meaning theory reference activation input initial final output grade witness,
  ValidRule meaning theory reference activation input initial final output grade witness ->
  S.RuleDerivation meaning theory reference activation input initial final output grade.
Proof.
  intros meaning theory. exact (proj1 (valid_witnesses_erase_to_independent_source_derivations meaning theory)).
Qed.

Scheme SourceRule_mut := Induction for S.RuleDerivation Sort Prop
with SourcePremise_mut := Induction for S.PremiseDerivation Sort Prop
with SourceOrdered_mut := Induction for S.OrderedPremises Sort Prop
with SourceElements_mut := Induction for S.ForAllElements Sort Prop
with SourceHorn_mut := Induction for S.HornDerivation Sort Prop
with SourceGoals_mut := Induction for S.HornGoals Sort Prop.
Combined Scheme SourceDerivation_mutual from SourceRule_mut, SourcePremise_mut,
  SourceOrdered_mut, SourceElements_mut, SourceHorn_mut, SourceGoals_mut.

Theorem finite_source_derivations_have_semantic_witnesses : forall meaning theory,
  (forall reference activation input initial final output grade,
    S.RuleDerivation meaning theory reference activation input initial final output grade ->
    exists witness, ValidRule meaning theory reference activation input initial final output grade witness) /\
  (forall reference rule activation premise initial final,
    S.PremiseDerivation meaning theory reference rule activation premise initial final ->
    exists witness, ValidPremise meaning theory reference rule activation premise initial final witness) /\
  (forall reference rule activation roots initial final,
    S.OrderedPremises meaning theory reference rule activation roots initial final ->
    exists witness, ValidOrdered meaning theory reference rule activation roots initial final witness) /\
  (forall reference rule activation parameter body environment elements,
    S.ForAllElements meaning theory reference rule activation parameter body environment elements ->
    exists witness, ValidElements meaning theory reference rule activation parameter body environment elements witness) /\
  (forall judgment arguments,
    S.HornDerivation meaning theory judgment arguments ->
    exists witness, ValidHorn meaning theory judgment arguments witness) /\
  (forall arena activation environment atoms,
    S.HornGoals meaning theory arena activation environment atoms ->
    exists witness, ValidGoals meaning theory arena activation environment atoms witness).
Proof.
  intros meaning theory. apply SourceDerivation_mutual; intros;
    repeat match goal with H : exists _, _ |- _ => destruct H end; eexists.
  - eapply valid_rule; eauto.
  - eapply valid_freshness; eauto.
  - eapply valid_transition; eauto.
  - eapply valid_judgment; eauto.
  - eapply valid_forall; eauto.
  - eapply valid_intrinsic; eauto.
  - eapply valid_guard; eauto.
  - apply valid_ordered_nil.
  - eapply valid_ordered_cons; eauto.
  - apply valid_elements_nil.
  - eapply valid_elements_cons; eauto.
  - eapply valid_horn; eauto.
  - apply valid_goals_nil.
  - eapply valid_goals_cons; eauto.
Qed.

Theorem finite_rule_evidence_is_exact_at_the_source_boundary :
  forall meaning theory reference activation input initial final output grade,
  (exists witness, ValidRule meaning theory reference activation input initial final output grade witness) <->
  S.RuleDerivation meaning theory reference activation input initial final output grade.
Proof.
  intros. split.
  - intros [witness H]. eapply valid_rule_evidence_requires_an_actual_source_derivation; exact H.
  - apply (proj1 (finite_source_derivations_have_semantic_witnesses meaning theory)).
Qed.

Definition witness_owner witness :=
  match witness with rule_witness owner _ _ _ _ _ _ _ _ => owner end.

Definition witness_reference witness :=
  match witness with rule_witness _ reference _ _ _ _ _ _ _ => reference end.

Definition witness_endpoints witness :=
  match witness with rule_witness _ _ _ input _ _ output _ _ => (input, output) end.

Definition witness_grade witness :=
  match witness with rule_witness _ _ _ _ _ _ _ grade _ => grade end.

Fixpoint witness_premise_roots witness :=
  match witness with
  | ordered_nil _ => []
  | ordered_cons premise _ _ _ rest => premise :: witness_premise_roots rest
  end.

Fixpoint witness_elements witness :=
  match witness with
  | elements_nil => []
  | elements_cons element _ _ rest => element :: witness_elements rest
  end.

Fixpoint witness_goal_atoms witness :=
  match witness with
  | goals_nil => []
  | goals_cons atom _ _ rest => atom :: witness_goal_atoms rest
  end.

Theorem valid_rule_retains_exact_owner_reference_endpoints_and_grade :
  forall meaning theory reference activation input initial final output grade witness,
  ValidRule meaning theory reference activation input initial final output grade witness ->
  witness_owner witness = S.source_owner theory /\ witness_reference witness = reference /\
  witness_endpoints witness = (input, output) /\ witness_grade witness = grade.
Proof.
  intros. inversion H; subst. repeat split.
Qed.

Theorem ordered_witness_retains_premise_order_and_multiplicity :
  forall meaning theory reference rule activation roots initial final witness,
  ValidOrdered meaning theory reference rule activation roots initial final witness ->
  witness_premise_roots witness = roots.
Proof.
  intros meaning theory reference rule activation roots initial final witness H.
  induction H; simpl; congruence.
Qed.

Theorem forall_witness_retains_element_order_and_multiplicity :
  forall meaning theory reference rule activation parameter body environment elements witness,
  ValidElements meaning theory reference rule activation parameter body environment elements witness ->
  witness_elements witness = elements.
Proof.
  intros meaning theory reference rule activation parameter body environment elements witness H.
  induction H; simpl; [reflexivity | now rewrite IHValidElements].
Qed.

Theorem horn_witness_retains_goal_order_and_multiplicity :
  forall meaning theory arena activation environment atoms witness,
  ValidGoals meaning theory arena activation environment atoms witness ->
  witness_goal_atoms witness = atoms.
Proof.
  intros meaning theory arena activation environment atoms witness H.
  induction H; simpl; congruence.
Qed.

Theorem wrong_owner_cannot_supply_valid_rule_evidence :
  forall meaning theory reference activation input initial final output grade witness,
  witness_owner witness <> S.source_owner theory ->
  ~ ValidRule meaning theory reference activation input initial final output grade witness.
Proof.
  intros meaning theory reference activation input initial final output grade witness Hwrong Hvalid.
  apply Hwrong. now apply (proj1 (valid_rule_retains_exact_owner_reference_endpoints_and_grade
    _ _ _ _ _ _ _ _ _ _ Hvalid)).
Qed.

Theorem a_guard_receipt_requires_truth_in_its_exact_environment :
  forall meaning theory reference rule activation premise initial final payload commitment,
  ValidPremise meaning theory reference rule activation premise initial final
    (guard_witness payload commitment) ->
  initial = final /\
  nth_error (S.premises (S.rule_arena rule)) premise = Some (S.Guard payload commitment) /\
  S.guard_true meaning theory (S.rule_arena rule) activation payload commitment initial.
Proof.
  intros. inversion H; subst. auto.
Qed.

Theorem guard_payload_equality_does_not_authorize_a_changed_environment :
  forall meaning theory reference rule activation premise environment final payload commitment,
  ~ S.guard_true meaning theory (S.rule_arena rule) activation payload commitment environment ->
  ~ ValidPremise meaning theory reference rule activation premise environment final
    (guard_witness payload commitment).
Proof.
  intros meaning theory reference rule activation premise environment final payload commitment Hfalse Hvalid.
  apply Hfalse. exact (proj2 (proj2 (a_guard_receipt_requires_truth_in_its_exact_environment
    _ _ _ _ _ _ _ _ _ _ Hvalid))).
Qed.

Theorem distinct_source_rules_remain_distinct_evidence :
  forall meaning theory left_reference right_reference left_activation right_activation
    input left_initial left_final right_initial right_final output left_grade right_grade left right,
  ValidRule meaning theory left_reference left_activation input left_initial left_final output left_grade left ->
  ValidRule meaning theory right_reference right_activation input right_initial right_final output right_grade right ->
  left_reference <> right_reference -> left <> right.
Proof.
  intros meaning theory left_reference right_reference left_activation right_activation
    input left_initial left_final right_initial right_final output left_grade right_grade left right
    Hleft Hright Hdifferent Hequal.
  pose proof (valid_rule_retains_exact_owner_reference_endpoints_and_grade _ _ _ _ _ _ _ _ _ _ Hleft)
    as [_ [Hleft_reference _]].
  pose proof (valid_rule_retains_exact_owner_reference_endpoints_and_grade _ _ _ _ _ _ _ _ _ _ Hright)
    as [_ [Hright_reference _]].
  apply Hdifferent. rewrite <- Hleft_reference, <- Hright_reference. now rewrite Hequal.
Qed.

Inductive RegisteredEvidence (meaning : S.PrimitiveMeaning) (theory : S.SourceTheory) headers
    ordinary graphs ordinary_constructors rows : nat -> nat -> RuleWitness -> Prop :=
| registered_evidence : forall row activation input initial final output grade witness,
    RegistrationTableMatchesSource theory headers ordinary graphs ordinary_constructors rows ->
    In row rows ->
    ValidRule meaning theory (S.RewriteRef (registration_rule row)) activation input initial final output grade witness ->
    RegisteredEvidence meaning theory headers ordinary graphs ordinary_constructors rows
      (registration_graph row) (registration_constructor row) witness.

Theorem registered_evidence_requires_the_exact_registered_source_rule :
  forall meaning theory headers ordinary graphs ordinary_constructors rows graph constructor witness,
  RegisteredEvidence meaning theory headers ordinary graphs ordinary_constructors rows graph constructor witness ->
  exists row activation input initial final output grade,
    In row rows /\
    registration_graph row = graph /\ registration_constructor row = constructor /\
    RegistrationMatchesSource theory graphs ordinary_constructors row /\
    S.lookup_rule theory (S.RewriteRef (registration_rule row)) = Some (registration_program row) /\
    S.RuleDerivation meaning theory (S.RewriteRef (registration_rule row)) activation
      input initial final output grade /\
    witness_owner witness = S.source_owner theory /\
    witness_endpoints witness = (input, output) /\ witness_grade witness = grade.
Proof.
  intros meaning theory headers ordinary graphs ordinary_constructors rows graph constructor witness H.
  inversion H; subst.
  match goal with Htable : RegistrationTableMatchesSource _ _ _ _ _ _ |- _ =>
    destruct Htable as [_ [_ [_ Hrows]]] end.
  rewrite Forall_forall in Hrows.
  match goal with Hin : In ?row rows |- _ => specialize (Hrows row Hin); destruct Hrows as [Hrows Hassignment] end.
  match goal with Hvalid : ValidRule _ _ _ _ _ _ _ _ _ _ |- _ =>
    pose proof (valid_rule_evidence_requires_an_actual_source_derivation _ _ _ _ _ _ _ _ _ _ Hvalid) as Hsource;
    pose proof (valid_rule_retains_exact_owner_reference_endpoints_and_grade _ _ _ _ _ _ _ _ _ _ Hvalid)
      as [Howner [_ [Hendpoints Hgrade]]] end.
  exists row, activation, input, initial, final, output, grade.
  repeat first [assumption | reflexivity | split];
    eauto using registered_rule_retains_the_exact_source_program.
Qed.

Theorem registered_evidence_retains_its_exact_authored_graph_assignment :
  forall meaning theory headers ordinary graphs ordinary_constructors rows graph constructor witness,
  RegisteredEvidence meaning theory headers ordinary graphs ordinary_constructors rows graph constructor witness ->
  exists rule,
    witness_reference witness = S.RewriteRef rule /\
    In (rule, graph) (header_rule_graphs headers) /\
    HeaderAssignmentsMatchSource theory graphs headers.
Proof.
  intros meaning theory headers ordinary graphs ordinary_constructors rows graph constructor witness H.
  inversion H; subst.
  match goal with Htable : RegistrationTableMatchesSource _ _ _ _ _ _ |- _ =>
    destruct Htable as [Hheaders [_ [_ Hrows]]] end.
  rewrite Forall_forall in Hrows.
  match goal with Hin : In ?row rows |- _ => specialize (Hrows row Hin); destruct Hrows as [_ Hassignment] end.
  match goal with Hvalid : ValidRule _ _ _ _ _ _ _ _ _ _ |- _ =>
    pose proof (valid_rule_retains_exact_owner_reference_endpoints_and_grade _ _ _ _ _ _ _ _ _ _ Hvalid)
      as [_ [Hreference _]] end.
  exists (registration_rule row). auto.
Qed.

Theorem a_rule_cannot_move_to_another_graph_with_the_same_endpoint :
  forall meaning theory headers ordinary graphs ordinary_constructors rows graph expected constructor witness rule,
  RegisteredEvidence meaning theory headers ordinary graphs ordinary_constructors rows graph constructor witness ->
  witness_reference witness = S.RewriteRef rule ->
  In (rule, expected) (header_rule_graphs headers) -> graph = expected.
Proof.
  intros meaning theory headers ordinary graphs ordinary_constructors rows graph expected constructor witness rule
    Hregistered Hreference Hin.
  destruct (registered_evidence_retains_its_exact_authored_graph_assignment
    _ _ _ _ _ _ _ _ _ _ Hregistered) as [found [Hfound [Hassigned [_ [Hdistinct _]]]]].
  rewrite Hreference in Hfound. inversion Hfound; subst found.
  eapply authored_rule_index_determines_its_assigned_graph; eauto.
Qed.

Theorem unassigned_legacy_rules_do_not_acquire_named_graph_evidence :
  forall meaning theory headers ordinary graphs ordinary_constructors rows graph constructor witness rule,
  (forall assigned, ~ In (rule, assigned) (header_rule_graphs headers)) ->
  witness_reference witness = S.RewriteRef rule ->
  ~ RegisteredEvidence meaning theory headers ordinary graphs ordinary_constructors rows graph constructor witness.
Proof.
  intros meaning theory headers ordinary graphs ordinary_constructors rows graph constructor witness rule
    Hmissing Hreference Hregistered.
  destruct (registered_evidence_retains_its_exact_authored_graph_assignment
    _ _ _ _ _ _ _ _ _ _ Hregistered) as [found [Hfound [Hassigned _]]].
  rewrite Hreference in Hfound. inversion Hfound; subst found. now apply (Hmissing graph).
Qed.

Definition environment_values (environment : S.Environment) := map snd environment.
Definition grade_values (grade : option S.Value) :=
  match grade with None => [] | Some value => [value] end.

Fixpoint horn_values (witness : HornWitness) : list S.Value :=
  match witness with
  | horn_witness _ _ _ environment arguments children =>
      arguments ++ environment_values environment ++ goal_values children
  end
with goal_values (witness : GoalsWitness) : list S.Value :=
  match witness with
  | goals_nil => []
  | goals_cons _ arguments child rest => arguments ++ horn_values child ++ goal_values rest
  end.

Fixpoint rule_values (witness : RuleWitness) : list S.Value :=
  match witness with
  | rule_witness _ _ _ input initial final output grade children =>
      input :: output :: (environment_values initial ++ environment_values final ++
        grade_values grade ++ ordered_values children)
  end
with premise_values (witness : PremiseWitness) : list S.Value :=
  match witness with
  | freshness_witness variable target => [variable; target]
  | transition_witness child => rule_values child
  | judgment_witness arguments child => arguments ++ horn_values child
  | forall_witness collection children => collection :: element_values children
  | intrinsic_witness _ inputs outputs => inputs ++ outputs
  | guard_witness _ _ => []
  end
with ordered_values (witness : OrderedWitness) : list S.Value :=
  match witness with
  | ordered_nil environment => environment_values environment
  | ordered_cons _ initial middle child rest =>
      environment_values initial ++ environment_values middle ++ premise_values child ++ ordered_values rest
  end
with element_values (witness : ElementsWitness) : list S.Value :=
  match witness with
  | elements_nil => []
  | elements_cons element private child rest =>
      element :: (environment_values private ++ premise_values child ++ element_values rest)
  end.

Inductive WitnessView :=
| RuleView (witness : RuleWitness)
| PremiseView (witness : PremiseWitness)
| OrderedView (witness : OrderedWitness)
| ElementsView (witness : ElementsWitness)
| HornView (witness : HornWitness)
| GoalsView (witness : GoalsWitness).

Definition retained_values view :=
  match view with
  | RuleView witness => rule_values witness
  | PremiseView witness => premise_values witness
  | OrderedView witness => ordered_values witness
  | ElementsView witness => element_values witness
  | HornView witness => horn_values witness
  | GoalsView witness => goal_values witness
  end.

Inductive LocalValue (value : S.Value) : WitnessView -> Prop :=
| local_rule_input : forall owner reference activation initial final output grade children,
    LocalValue value (RuleView (rule_witness owner reference activation value initial final output grade children))
| local_rule_output : forall owner reference activation input initial final grade children,
    LocalValue value (RuleView (rule_witness owner reference activation input initial final value grade children))
| local_rule_initial : forall owner reference activation input initial final output grade children slot,
    In (slot, value) initial ->
    LocalValue value (RuleView (rule_witness owner reference activation input initial final output grade children))
| local_rule_final : forall owner reference activation input initial final output grade children slot,
    In (slot, value) final ->
    LocalValue value (RuleView (rule_witness owner reference activation input initial final output grade children))
| local_rule_grade : forall owner reference activation input initial final output children,
    LocalValue value (RuleView (rule_witness owner reference activation input initial final output (Some value) children))
| local_freshness_variable : forall target,
    LocalValue value (PremiseView (freshness_witness value target))
| local_freshness_target : forall variable,
    LocalValue value (PremiseView (freshness_witness variable value))
| local_judgment_argument : forall arguments child,
    In value arguments -> LocalValue value (PremiseView (judgment_witness arguments child))
| local_forall_collection : forall children,
    LocalValue value (PremiseView (forall_witness value children))
| local_intrinsic_input : forall invocation inputs outputs,
    In value inputs -> LocalValue value (PremiseView (intrinsic_witness invocation inputs outputs))
| local_intrinsic_output : forall invocation inputs outputs,
    In value outputs -> LocalValue value (PremiseView (intrinsic_witness invocation inputs outputs))
| local_ordered_final : forall environment slot,
    In (slot, value) environment -> LocalValue value (OrderedView (ordered_nil environment))
| local_ordered_initial : forall premise initial middle child rest slot,
    In (slot, value) initial -> LocalValue value (OrderedView (ordered_cons premise initial middle child rest))
| local_ordered_middle : forall premise initial middle child rest slot,
    In (slot, value) middle -> LocalValue value (OrderedView (ordered_cons premise initial middle child rest))
| local_element : forall private child rest,
    LocalValue value (ElementsView (elements_cons value private child rest))
| local_element_private : forall element private child rest slot,
    In (slot, value) private -> LocalValue value (ElementsView (elements_cons element private child rest))
| local_horn_environment : forall owner index activation environment arguments children slot,
    In (slot, value) environment ->
    LocalValue value (HornView (horn_witness owner index activation environment arguments children))
| local_horn_argument : forall owner index activation environment arguments children,
    In value arguments ->
    LocalValue value (HornView (horn_witness owner index activation environment arguments children))
| local_goal_argument : forall atom arguments child rest,
    In value arguments -> LocalValue value (GoalsView (goals_cons atom arguments child rest)).

Inductive ChildWitness : WitnessView -> WitnessView -> Prop :=
| rule_child : forall owner reference activation input initial final output grade children,
    ChildWitness (RuleView (rule_witness owner reference activation input initial final output grade children))
      (OrderedView children)
| transition_child : forall child,
    ChildWitness (PremiseView (transition_witness child)) (RuleView child)
| judgment_child : forall arguments child,
    ChildWitness (PremiseView (judgment_witness arguments child)) (HornView child)
| forall_children : forall collection children,
    ChildWitness (PremiseView (forall_witness collection children)) (ElementsView children)
| ordered_child : forall premise initial middle child rest,
    ChildWitness (OrderedView (ordered_cons premise initial middle child rest)) (PremiseView child)
| ordered_rest : forall premise initial middle child rest,
    ChildWitness (OrderedView (ordered_cons premise initial middle child rest)) (OrderedView rest)
| element_child : forall element private child rest,
    ChildWitness (ElementsView (elements_cons element private child rest)) (PremiseView child)
| element_rest : forall element private child rest,
    ChildWitness (ElementsView (elements_cons element private child rest)) (ElementsView rest)
| horn_children : forall owner index activation environment arguments children,
    ChildWitness (HornView (horn_witness owner index activation environment arguments children)) (GoalsView children)
| goal_child : forall atom arguments child rest,
    ChildWitness (GoalsView (goals_cons atom arguments child rest)) (HornView child)
| goal_rest : forall atom arguments child rest,
    ChildWitness (GoalsView (goals_cons atom arguments child rest)) (GoalsView rest).

Inductive ValueOccurrence (value : S.Value) : WitnessView -> Prop :=
| occurrence_here : forall view, LocalValue value view -> ValueOccurrence value view
| occurrence_child : forall parent child,
    ChildWitness parent child -> ValueOccurrence value child -> ValueOccurrence value parent.

Lemma environment_projection_retains_exact_values : forall environment value,
  In value (environment_values environment) <-> exists slot, In (slot, value) environment.
Proof.
  intros. unfold environment_values. rewrite in_map_iff. split.
  - intros [[slot stored] [Heq Hin]]. simpl in Heq. subst stored. now exists slot.
  - intros [slot Hin]. exists (slot, value). auto.
Qed.

Lemma every_local_value_occurs_in_the_complete_projection : forall value view,
  LocalValue value view -> In value (retained_values view).
Proof.
  intros value view H. destruct H; simpl;
    repeat rewrite in_app_iff;
    repeat match goal with
    | Henv : In (?slot, value) ?env |- _ =>
        let Hvalues := fresh "Hvalues" in
        assert (Hvalues : In value (environment_values env)) by
          (apply environment_projection_retains_exact_values; now exists slot);
        clear Henv
    end; simpl; tauto.
Qed.

Lemma every_child_projection_is_retained : forall parent child,
  ChildWitness parent child -> forall value,
  In value (retained_values child) -> In value (retained_values parent).
Proof.
  intros parent child H value Hin. destruct H; simpl in *;
    repeat rewrite in_app_iff; tauto.
Qed.

Theorem every_witness_value_occurrence_is_retained : forall value view,
  ValueOccurrence value view -> In value (retained_values view).
Proof.
  intros value view H. induction H.
  - now apply every_local_value_occurs_in_the_complete_projection.
  - eapply every_child_projection_is_retained; eauto.
Qed.

Scheme RuleWitness_mut := Induction for RuleWitness Sort Prop
with PremiseWitness_mut := Induction for PremiseWitness Sort Prop
with OrderedWitness_mut := Induction for OrderedWitness Sort Prop
with ElementsWitness_mut := Induction for ElementsWitness Sort Prop
with HornWitness_mut := Induction for HornWitness Sort Prop
with GoalsWitness_mut := Induction for GoalsWitness Sort Prop.
Combined Scheme WitnessData_mutual from RuleWitness_mut, PremiseWitness_mut,
  OrderedWitness_mut, ElementsWitness_mut, HornWitness_mut, GoalsWitness_mut.

Local Hint Constructors LocalValue ChildWitness ValueOccurrence : evidence_occurrence.

Theorem every_projected_value_has_a_witness_occurrence :
  (forall witness value, In value (rule_values witness) -> ValueOccurrence value (RuleView witness)) /\
  (forall witness value, In value (premise_values witness) -> ValueOccurrence value (PremiseView witness)) /\
  (forall witness value, In value (ordered_values witness) -> ValueOccurrence value (OrderedView witness)) /\
  (forall witness value, In value (element_values witness) -> ValueOccurrence value (ElementsView witness)) /\
  (forall witness value, In value (horn_values witness) -> ValueOccurrence value (HornView witness)) /\
  (forall witness value, In value (goal_values witness) -> ValueOccurrence value (GoalsView witness)).
Proof.
  apply WitnessData_mutual; intros; simpl in *; repeat rewrite in_app_iff in *;
    repeat match goal with
    | H : _ \/ _ |- _ => destruct H
    | H : In _ (environment_values _) |- _ =>
        apply environment_projection_retains_exact_values in H; destruct H
    | H : In _ (grade_values ?grade) |- _ => destruct grade; simpl in H
    end; subst; try contradiction; eauto 6 with evidence_occurrence.
Qed.

Theorem complete_value_projection_is_exact : forall value view,
  In value (retained_values view) <-> ValueOccurrence value view.
Proof.
  intros value view. split.
  - destruct view; simpl;
      destruct every_projected_value_has_a_witness_occurrence as [Hr [Hp [Ho [He [Hh Hg]]]]]; auto.
  - apply every_witness_value_occurrence_is_retained.
Qed.

Theorem a_private_branch_value_cannot_disappear_from_dependency_observation :
  forall element private child rest slot value,
  In (slot, value) private ->
  In value (element_values (elements_cons element private child rest)).
Proof.
  intros. apply complete_value_projection_is_exact with
    (view := ElementsView (elements_cons element private child rest)).
  apply occurrence_here. eapply local_element_private; eauto.
Qed.

End RewriteEvidence.
