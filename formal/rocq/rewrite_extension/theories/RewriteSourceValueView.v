From Stdlib Require Import List Bool PeanoNat Lia.
From IntegratedRewrite Require Import TypedRewriteContext RewriteEvidenceRepresentation.
From RuntimeGrammar Require Import AuthoredTermConstruction.
Import ListNotations.
Module T := TypedRewriteContext.TypedRewriteContext.
Module F := TypedRewriteContext.F.
Module D := TypedRewriteContext.D.
Module P := AuthoredTermConstruction.AuthoredTermConstruction.
Module S := P.S.
Module K := P.K.

Module RewriteSourceValueView.

Record SourceContext := {
  context_owner : S.SourceOwner;
  context_sorts : D.Sorts;
  context_constructors : D.Constructors;
  context_operators : nat -> option P.Operator;
  context_literal_admitted : nat -> S.Literal -> Prop
}.

Definition CheckedRegistry context :=
  NoDup (map fst (context_sorts context)) /\
  NoDup (map fst (context_constructors context)).

Definition literal_sorts context identity :=
  match context_operators context identity with
  | Some (P.LiteralOperator sort _) => Some sort
  | _ => None
  end.

Definition node_contract context := T.ConstructorNodeContract (context_constructors context).

Inductive ValueView (context : SourceContext) (environment : S.Environment) :
    S.Value -> F.Value -> nat -> Prop :=
| view_slot : forall slot next value sort,
    K.lookup_scoped slot environment = Some next ->
    ValueView context environment next value sort ->
    ValueView context environment (K.LogicVariable slot) value sort
| view_constructor : forall operator constructor arguments values domains result,
    context_operators context operator = Some (P.ConstructorOperator constructor) ->
    D.constructor_view (context_constructors context) constructor (length arguments) None = Some (domains, result) ->
    T.RegisteredSort (context_sorts context) result ->
    Forall (T.RegisteredSort (context_sorts context)) domains ->
    ArgumentViews context environment arguments values domains ->
    ValueView context environment (K.LogicApplication operator arguments) (F.Node constructor values) result
| view_literal : forall operator sort payload,
    context_operators context operator = Some (P.LiteralOperator sort payload) ->
    T.RegisteredSort (context_sorts context) sort ->
    context_literal_admitted context sort payload ->
    ValueView context environment (K.LogicApplication operator []) (F.Atom operator) sort
with ArgumentViews (context : SourceContext) (environment : S.Environment) :
    list S.Value -> list F.Value -> list nat -> Prop :=
| view_arguments_nil : ArgumentViews context environment [] [] []
| view_arguments_cons : forall source value sort sources values sorts,
    ValueView context environment source value sort ->
    ArgumentViews context environment sources values sorts ->
    ArgumentViews context environment (source :: sources) (value :: values) (sort :: sorts).

Scheme ValueView_mut := Induction for ValueView Sort Prop
with ArgumentViews_mut := Induction for ArgumentViews Sort Prop.
Combined Scheme ValueView_mutual from ValueView_mut, ArgumentViews_mut.

Definition SourceValueView context owner environment source value sort :=
  owner = context_owner context /\ CheckedRegistry context /\
  ValueView context environment source value sort.

Theorem ordered_argument_views_retain_both_exact_lengths : forall context environment sources values sorts,
  ArgumentViews context environment sources values sorts ->
  length sources = length values /\ length values = length sorts.
Proof.
  intros context environment sources values sorts Hviews. induction Hviews; simpl; lia.
Qed.

Theorem checked_value_view_is_deterministic : forall context environment,
  (forall source value sort, ValueView context environment source value sort ->
    forall other other_sort, ValueView context environment source other other_sort ->
      value = other /\ sort = other_sort) /\
  (forall sources values sorts, ArgumentViews context environment sources values sorts ->
    forall others other_sorts, ArgumentViews context environment sources others other_sorts ->
      values = others /\ sorts = other_sorts).
Proof.
  intros context environment. apply ValueView_mutual.
  - intros slot next value sort Hlookup Hview IH other other_sort Hother.
    inversion Hother; subst. match goal with H : K.lookup_scoped slot environment = Some _ |- _ =>
      rewrite Hlookup in H; inversion H; subst end.
    eauto.
  - intros operator constructor arguments values domains result Hop Hdescriptor Hresult Hdomains Hviews IH
      other other_sort Hother.
    inversion Hother; subst.
    + match goal with H : context_operators context operator = Some (P.ConstructorOperator _) |- _ =>
        rewrite Hop in H; inversion H; subst end.
      match goal with H : D.constructor_view _ _ _ _ = Some (_, _) |- _ =>
        rewrite Hdescriptor in H; inversion H; subst end.
      match goal with H : ArgumentViews _ _ _ _ _ |- _ =>
        destruct (IH _ _ H) as [Hvalues Hsorts] end.
      subst. auto.
    + congruence.
  - intros operator sort payload Hop Hsort Hadmitted other other_sort Hother.
    inversion Hother; subst; [congruence|]. split; [reflexivity|congruence].
  - intros others other_sorts Hother. inversion Hother; subst. auto.
  - intros source value sort sources values sorts Hview IHhead Hviews IHtail others other_sorts Hother.
    inversion Hother; subst.
    match goal with H : ValueView _ _ source _ _ |- _ => destruct (IHhead _ _ H) as [Hvalue Hsort] end.
    match goal with H : ArgumentViews _ _ sources _ _ |- _ => destruct (IHtail _ _ H) as [Hvalues Hsorts] end.
    subst. auto.
Qed.

Theorem checked_value_view_derives_registered_typing : forall context environment scope,
  CheckedRegistry context -> NoDup (map F.binder_identity scope) ->
  (forall source value sort, ValueView context environment source value sort ->
    T.RegisteredTyped (context_sorts context) (node_contract context) (literal_sorts context) scope value sort) /\
  (forall sources values sorts, ArgumentViews context environment sources values sorts ->
    Forall2 (T.RegisteredTyped (context_sorts context) (node_contract context)
      (literal_sorts context) scope) values sorts).
Proof.
  intros context environment scope [Hsorts Hconstructors] Hscope.
  apply ValueView_mutual.
  - intros. assumption.
  - intros operator constructor arguments values domains result Hop Hdescriptor Hresult Hdomains Hviews IH.
    eapply T.RegisteredNode; eauto.
    apply D.constructor_projection_is_exact in Hdescriptor; [|exact Hconstructors].
    destruct Hdescriptor as [Hmember Hrest]. exact Hmember.
  - intros operator sort payload Hop Hsort Hadmitted.
    apply T.RegisteredAtom; [exact Hscope|exact Hsort|]. unfold literal_sorts. now rewrite Hop.
  - constructor.
  - intros. constructor; assumption.
Qed.

Theorem owner_checked_value_view_has_one_registered_result : forall context owner environment source value sort scope,
  SourceValueView context owner environment source value sort ->
  NoDup (map F.binder_identity scope) ->
  T.RegisteredTyped (context_sorts context) (node_contract context) (literal_sorts context) scope value sort.
Proof.
  intros context owner environment source value sort scope [Howner [Hregistry Hview]] Hscope.
  eapply (proj1 (checked_value_view_derives_registered_typing _ _ _ Hregistry Hscope)); eauto.
Qed.

Theorem an_unresolved_rule_slot_has_no_object_value : forall context environment slot value sort,
  K.lookup_scoped slot environment = None ->
  ~ ValueView context environment (K.LogicVariable slot) value sort.
Proof.
  intros context environment slot value sort Hmissing Hview. inversion Hview; subst. congruence.
Qed.

Theorem a_different_owner_cannot_supply_this_value_view : forall context owner environment source value sort,
  owner <> context_owner context -> ~ SourceValueView context owner environment source value sort.
Proof.
  intros context owner environment source value sort Howner [Hequal Hrest]. contradiction.
Qed.

Theorem an_unknown_operator_has_no_object_value : forall context environment operator arguments value sort,
  context_operators context operator = None ->
  ~ ValueView context environment (K.LogicApplication operator arguments) value sort.
Proof.
  intros context environment operator arguments value sort Hmissing Hview. inversion Hview; subst; congruence.
Qed.

Theorem a_constructor_view_retains_its_exact_declared_arity :
  forall context environment operator constructor arguments value sort,
  CheckedRegistry context ->
  context_operators context operator = Some (P.ConstructorOperator constructor) ->
  ValueView context environment (K.LogicApplication operator arguments) value sort ->
  exists values domains,
    value = F.Node constructor values /\
    T.ConstructorNodeContract (context_constructors context) constructor domains sort /\
    length arguments = length domains /\ ArgumentViews context environment arguments values domains.
Proof.
  intros context environment operator constructor arguments value sort [Hsorts Hconstructors] Hop Hview.
  inversion Hview; subst; [|congruence].
  match goal with H : context_operators context operator = Some (P.ConstructorOperator _) |- _ =>
    rewrite Hop in H; inversion H; subst end.
  match goal with H : D.constructor_view _ _ _ _ = Some (_, _) |- _ =>
    apply D.constructor_projection_is_exact in H; [|exact Hconstructors];
    destruct H as [Hmember [Hlength Hexpected]] end.
  eexists _, _. split; [reflexivity|]. unfold T.ConstructorNodeContract. eauto.
Qed.

Theorem a_literal_view_retains_the_exact_carrier_payload_and_empty_children :
  forall context environment operator sort payload arguments value result,
  context_operators context operator = Some (P.LiteralOperator sort payload) ->
  ValueView context environment (K.LogicApplication operator arguments) value result ->
  arguments = [] /\ value = F.Atom operator /\ result = sort /\
  context_literal_admitted context sort payload /\
  T.RegisteredSort (context_sorts context) sort.
Proof.
  intros context environment operator sort payload arguments value result Hop Hview.
  inversion Hview; subst; [congruence|].
  match goal with H : context_operators context operator = Some (P.LiteralOperator _ _) |- _ =>
    rewrite Hop in H; inversion H; subst end.
  auto.
Qed.

Theorem a_literal_with_nonempty_children_is_refused : forall context environment operator sort payload arguments value result,
  context_operators context operator = Some (P.LiteralOperator sort payload) -> arguments <> [] ->
  ~ ValueView context environment (K.LogicApplication operator arguments) value result.
Proof.
  intros context environment operator sort payload arguments value result Hop Hnonempty Hview.
  apply (a_literal_view_retains_the_exact_carrier_payload_and_empty_children _ _ _ _ _ _ _ _ Hop) in Hview.
  tauto.
Qed.

Theorem rejected_native_literal_admission_cannot_supply_an_object_value :
  forall context environment operator sort payload arguments value result,
  context_operators context operator = Some (P.LiteralOperator sort payload) ->
  ~ context_literal_admitted context sort payload ->
  ~ ValueView context environment (K.LogicApplication operator arguments) value result.
Proof.
  intros context environment operator sort payload arguments value result Hop Hrejected Hview.
  apply (a_literal_view_retains_the_exact_carrier_payload_and_empty_children _ _ _ _ _ _ _ _ Hop) in Hview.
  tauto.
Qed.

Theorem a_resolved_slot_has_exactly_its_target_view : forall context environment slot target value sort,
  K.lookup_scoped slot environment = Some target ->
  (ValueView context environment (K.LogicVariable slot) value sort <->
   ValueView context environment target value sort).
Proof.
  intros context environment slot target value sort Hlookup. split.
  - intros Hview. inversion Hview; subst.
    match goal with H : K.lookup_scoped slot environment = Some _ |- _ =>
      rewrite Hlookup in H; inversion H; subst end. assumption.
  - intros. econstructor; eauto.
Qed.

Theorem a_closed_slot_cycle_has_no_completed_value : forall context environment blocked,
  (forall slot, In slot blocked -> exists next,
    K.lookup_scoped slot environment = Some (K.LogicVariable next) /\ In next blocked) ->
  forall source value sort, ValueView context environment source value sort ->
  forall slot, source = K.LogicVariable slot -> In slot blocked -> False.
Proof.
  intros context environment blocked Hclosed source value sort Hview.
  induction Hview; intros selected Hequal Hmember; inversion Hequal; subst.
  destruct (Hclosed selected Hmember) as [next_slot [Hnext Hmember_next]].
  match goal with H : K.lookup_scoped selected environment = Some _ |- _ =>
    assert (next = K.LogicVariable next_slot) by congruence end.
  subst next. eapply IHHview; eauto.
Qed.

Theorem a_self_referencing_rule_slot_has_no_object_value : forall context environment slot value sort,
  K.lookup_scoped slot environment = Some (K.LogicVariable slot) ->
  ~ ValueView context environment (K.LogicVariable slot) value sort.
Proof.
  intros context environment slot value sort Hlookup Hview.
  eapply (a_closed_slot_cycle_has_no_completed_value context environment [slot]);
    [|exact Hview|reflexivity|now left].
  intros selected [Hequal|Hfalse]; [subst selected|contradiction].
  exists slot. split; [exact Hlookup|now left].
Qed.

Theorem ordered_argument_views_retain_each_position : forall context environment sources values sorts,
  ArgumentViews context environment sources values sorts ->
  forall position source, nth_error sources position = Some source ->
  exists value sort, nth_error values position = Some value /\
    nth_error sorts position = Some sort /\ ValueView context environment source value sort.
Proof.
  intros context environment sources values sorts Hviews. induction Hviews;
    intros position selected Hposition; destruct position; simpl in *; try discriminate.
  - inversion Hposition; subst selected. eauto.
  - eauto.
Qed.

Theorem constructor_descriptor_refusal_prevents_a_value_view :
  forall context environment operator constructor (arguments : list S.Value) value sort,
  context_operators context operator = Some (P.ConstructorOperator constructor) ->
  D.constructor_view (context_constructors context) constructor (length arguments) None = None ->
  ~ ValueView context environment (K.LogicApplication operator arguments) value sort.
Proof.
  intros context environment operator constructor arguments value sort Hop Hmissing Hview.
  inversion Hview; subst; [|congruence].
  match goal with H : context_operators context operator = Some (P.ConstructorOperator _) |- _ =>
    rewrite Hop in H; inversion H; subst end.
  match goal with H : D.constructor_view _ _ _ _ = Some _ |- _ =>
    rewrite Hmissing in H; discriminate end.
Qed.

Theorem lookup_equivalent_environments_preserve_views : forall context environment other_environment,
  (forall slot, K.lookup_scoped slot environment = K.lookup_scoped slot other_environment) ->
  (forall source value sort, ValueView context environment source value sort ->
    ValueView context other_environment source value sort) /\
  (forall sources values sorts, ArgumentViews context environment sources values sorts ->
    ArgumentViews context other_environment sources values sorts).
Proof.
  intros context environment other_environment Hlookup. apply ValueView_mutual.
  - intros slot next value sort Hresolved Hview IH. eapply view_slot; [|exact IH].
    now rewrite <- Hlookup.
  - intros. eapply view_constructor; eauto.
  - intros. eapply view_literal; eauto.
  - constructor.
  - intros. constructor; assumption.
Qed.

Theorem a_typed_literal_with_unknown_support_cannot_prove_freshness :
  forall context environment operator sort payload arguments value result observe name,
  context_operators context operator = Some (P.LiteralOperator sort payload) ->
  ValueView context environment (K.LogicApplication operator arguments) value result ->
  observe operator = None ->
  T.dependencies observe value = None /\ T.check_fresh observe name value = false.
Proof.
  intros context environment operator sort payload arguments value result observe name Hop Hview Hunknown.
  apply (a_literal_view_retains_the_exact_carrier_payload_and_empty_children _ _ _ _ _ _ _ _ Hop) in Hview.
  destruct Hview as [_ [-> _]]. split; [exact Hunknown|].
  unfold T.check_fresh. simpl. now rewrite Hunknown.
Qed.

Theorem checked_literals_with_closed_observers_have_closed_values : forall context environment observe,
  (forall operator sort payload,
    context_operators context operator = Some (P.LiteralOperator sort payload) ->
    context_literal_admitted context sort payload -> observe operator = Some []) ->
  (forall source value sort, ValueView context environment source value sort ->
    T.dependencies observe value = Some []) /\
  (forall sources values sorts, ArgumentViews context environment sources values sorts ->
    T.collect_dependencies (map (T.dependencies observe) values) = Some []).
Proof.
  intros context environment observe Hliteral. apply ValueView_mutual.
  - intros. assumption.
  - intros. assumption.
  - intros. simpl. eauto.
  - reflexivity.
  - intros source value sort sources values sorts Hview IHhead Hviews IHtail.
    simpl. rewrite IHhead, IHtail. reflexivity.
Qed.

End RewriteSourceValueView.
