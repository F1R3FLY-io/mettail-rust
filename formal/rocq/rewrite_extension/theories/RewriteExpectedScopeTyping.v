From Stdlib Require Import List PeanoNat Lia.
From IntegratedRewrite Require Import RewriteSourceBoundTyping.
Import ListNotations.
Module O := RewriteSourceBoundTyping.O.
Module C := RewriteSourceBoundTyping.C.
Module F := RewriteSourceBoundTyping.F.
Module D := RewriteSourceBoundTyping.D.
Module T := RewriteSourceBoundTyping.T.
Module U := RewriteSourceBoundTyping.RewriteSourceBoundTyping.

Module RewriteExpectedScopeTyping.

Definition AmbientCarriers := list (nat * F.Binding).
Definition ambient_bindings (ambient : AmbientCarriers) := map snd ambient.

Inductive ReferenceCarrier (maximum_depth : nat) (frames : list O.Frame)
    (ambient : AmbientCarriers) (lookup : O.AmbientLookup) :
    nat -> C.TermVariable -> F.Binding -> Prop :=
| carrier_bound : forall category depth slot selected reference,
    depth <= maximum_depth ->
    nth_error frames depth = Some selected ->
    O.frame_domain selected = category ->
    nth_error (O.frame_roster selected) slot = Some reference ->
    ReferenceCarrier maximum_depth frames ambient lookup category
      (C.BoundVariable depth slot) reference
| carrier_free : forall category identity reference,
    identity <> [] -> lookup identity = Some reference ->
    In (category, reference) ambient ->
    ReferenceCarrier maximum_depth frames ambient lookup category
      (C.FreeVariable identity) reference.

Definition ExpectedReference sorts maximum_depth frames ambient lookup category variable reference expected :=
  ReferenceCarrier maximum_depth frames ambient lookup category variable reference /\
  F.binder_category reference = expected /\ T.RegisteredSort sorts expected /\
  O.AmbientIdentityFaithful lookup /\
  NoDup (map F.binder_identity (O.lexical_scope frames (ambient_bindings ambient))).

Theorem reference_carrier_uses_the_exact_lexical_binding :
  forall maximum_depth frames ambient lookup category variable left right,
  ReferenceCarrier maximum_depth frames ambient lookup category variable left ->
  ReferenceCarrier maximum_depth frames ambient lookup category variable right -> left = right.
Proof.
  intros maximum_depth frames ambient lookup category variable left right Hleft Hright.
  inversion Hleft; subst; inversion Hright; subst; congruence.
Qed.

Theorem expected_reference_derives_typing_from_its_binding :
  forall sorts maximum_depth frames ambient lookup category variable reference expected contract literals,
  ExpectedReference sorts maximum_depth frames ambient lookup category variable reference expected ->
  T.RegisteredTyped sorts contract literals (O.lexical_scope frames (ambient_bindings ambient))
    (F.Bound reference) expected.
Proof.
  intros sorts maximum_depth frames ambient lookup category variable reference expected contract literals
    [Hcarrier [Hsort [Hregistered [Hfaithful Hunique]]]].
  rewrite <- Hsort. apply T.RegisteredBound; [exact Hunique|congruence|].
  inversion Hcarrier; subst.
  - eapply O.a_selected_binding_belongs_to_its_lexical_scope; eauto.
  - unfold O.lexical_scope. apply in_or_app. left.
    unfold ambient_bindings. apply in_map_iff. exists (category, reference). auto.
Qed.

Theorem one_reference_cannot_change_its_expected_nominal_sort :
  forall sorts maximum_depth frames ambient lookup category variable left left_sort right right_sort,
  ExpectedReference sorts maximum_depth frames ambient lookup category variable left left_sort ->
  ExpectedReference sorts maximum_depth frames ambient lookup category variable right right_sort ->
  left = right /\ left_sort = right_sort.
Proof.
  intros sorts maximum_depth frames ambient lookup category variable left left_sort right right_sort
    [Hleft [Hleft_sort _]] [Hright [Hright_sort _]].
  assert (left = right) by (eapply reference_carrier_uses_the_exact_lexical_binding; eauto).
  split; congruence.
Qed.

Theorem legacy_reference_has_the_same_physical_observation :
  forall category_sorts sorts maximum_depth frames ambient carriers lookup category variable reference,
  O.ReferenceView category_sorts sorts maximum_depth frames ambient lookup category variable reference ->
  (forall physical binding, In binding ambient ->
    category_sorts physical = Some (F.binder_category binding) -> In (physical, binding) carriers) ->
  ReferenceCarrier maximum_depth frames carriers lookup category variable reference.
Proof.
  intros category_sorts sorts maximum_depth frames ambient carriers lookup category variable reference Hview Hcarriers.
  inversion Hview; subst; [eapply carrier_bound|eapply carrier_free]; eauto.
Qed.

Inductive ScopeCarrier (arena : C.CoreArena) (schema : O.ScopeSchema) (limits : O.ScopeLimits)
    (frames : list O.Frame) (ambient roster : list F.Binding) :
    C.Field -> nat -> list O.Frame -> Prop :=
| carrier_scope : forall domain arity body body_node,
    domain = O.scope_domain schema ->
    nth_error arena body = Some body_node ->
    C.core_category (C.node_op body_node) = O.scope_body_category schema ->
    arity = length roster ->
    O.scope_minimum_arity schema <= arity ->
    (forall maximum, O.scope_maximum_arity schema = Some maximum -> arity <= maximum) ->
    arity <= O.limit_scope_arity limits -> S (length frames) <= O.limit_scope_depth limits ->
    NoDup (map F.binder_identity (O.lexical_scope frames ambient ++ roster)) ->
    ScopeCarrier arena schema limits frames ambient roster
      (C.ScopeRef domain arity body) body (O.frame domain roster :: frames).

Definition ExpectedUnaryScope sorts arena schema limits frames ambient reference
    field body extended function_sort domain_sort body_sort :=
  ScopeCarrier arena schema limits frames ambient [reference] field body extended /\
  D.unary_view sorts function_sort 1 = Some (domain_sort, body_sort) /\
  F.binder_category reference = domain_sort /\
  T.RegisteredSort sorts domain_sort /\ T.RegisteredSort sorts body_sort.

Theorem legacy_scope_has_the_same_physical_observation :
  forall category_sorts sorts arena schema limits frames ambient roster field body extended,
  O.ScopeView category_sorts sorts arena schema limits frames ambient roster field body extended ->
  ScopeCarrier arena schema limits frames ambient roster field body extended.
Proof.
  intros category_sorts sorts arena schema limits frames ambient roster field body extended Hview.
  inversion Hview; subst. econstructor; eauto.
Qed.

Theorem expected_scope_types_only_its_declared_body :
  forall sorts arena schema limits frames ambient reference field body extended
    function_sort domain_sort body_sort value contract literals,
  ExpectedUnaryScope sorts arena schema limits frames ambient reference field body extended
    function_sort domain_sort body_sort ->
  T.RegisteredTyped sorts contract literals (O.lexical_scope extended ambient) value body_sort ->
  T.RegisteredTyped sorts contract literals (O.lexical_scope frames ambient)
    (F.Bind [reference] value) function_sort.
Proof.
  intros sorts arena schema limits frames ambient reference field body extended
    function_sort domain_sort body_sort value contract literals
    [Hcarrier [Hfunction [Hreference [Hdomain Hbody]]]] Htyped.
  assert (Hunique : NoDup (map F.binder_identity (O.lexical_scope frames ambient ++ [reference]))).
  { inversion Hcarrier; assumption. }
  assert (Hframes : O.lexical_scope extended ambient = O.lexical_scope frames ambient ++ [reference]).
  { inversion Hcarrier; subst. apply O.pushing_one_frame_extends_only_its_lexical_scope. }
  rewrite Hframes in Htyped.
  eapply T.RegisteredBind with (domain := domain_sort) (codomain := body_sort).
  - exact Hunique.
  - eapply U.an_expected_unary_function_sort_is_registered; exact Hfunction.
  - exact Hdomain.
  - exact Hbody.
  - exact Hfunction.
  - exact Hreference.
  - exact Htyped.
Qed.

Theorem a_scope_cannot_replace_its_exact_domain_with_the_carrier_sort :
  forall sorts arena schema limits frames ambient reference field body extended
    function_sort domain_sort body_sort,
  F.binder_category reference <> domain_sort ->
  ~ ExpectedUnaryScope sorts arena schema limits frames ambient reference field body extended
    function_sort domain_sort body_sort.
Proof. intros. intros [_ [_ [Hcategory _]]]. contradiction. Qed.

Definition fixture_sorts : D.Sorts :=
  [(10, D.Syntax); (20, D.Function 10 10 false); (30, D.Function 20 20 false)].
Definition fixture_schema := O.scope_schema 7 7 1 (Some 1).
Definition fixture_limits := O.scope_limits 8 8.
Definition fixture_body := C.node (C.core_op 7 43 1 None) [C.VariableField (C.BoundVariable 0 0)].
Definition fixture_arena := [fixture_body].
Definition fixture_reference sort := F.binding 11 sort.
Definition fixture_frame sort := O.frame 7 [fixture_reference sort].

Lemma fixture_registered_sorts : forall sort,
  In sort [10; 20; 30] -> T.RegisteredSort fixture_sorts sort.
Proof.
  intros sort [<-|[<-|[<-|[]]]]; eexists; reflexivity.
Qed.

Lemma fixture_reference_observation : forall sort,
  In sort [10; 20] ->
  ExpectedReference fixture_sorts 8 [fixture_frame sort] [] (fun _ => None)
    7 (C.BoundVariable 0 0) (fixture_reference sort) sort.
Proof.
  intros sort Hsort. unfold ExpectedReference. split.
  - eapply carrier_bound; reflexivity || lia.
  - split; [reflexivity|]. split.
    + apply fixture_registered_sorts. destruct Hsort as [<-|[<-|[]]]; cbn; auto.
    + split.
      * unfold O.AmbientIdentityFaithful. intros. discriminate.
      * cbn. constructor; [cbn; tauto|constructor].
Qed.

Lemma fixture_scope_observation : forall function_sort domain_sort,
  D.unary_view fixture_sorts function_sort 1 = Some (domain_sort, domain_sort) ->
  In domain_sort [10; 20] ->
  ExpectedUnaryScope fixture_sorts fixture_arena fixture_schema fixture_limits [] []
    (fixture_reference domain_sort) (C.ScopeRef 7 1 0) 0 [fixture_frame domain_sort]
    function_sort domain_sort domain_sort.
Proof.
  intros function_sort domain_sort Hfunction Hsort.
  unfold ExpectedUnaryScope. split.
  - econstructor; cbn; try reflexivity; try lia.
    + intros maximum Hequal. inversion Hequal; lia.
    + constructor; [cbn; tauto|constructor].
  - split; [exact Hfunction|]. split; [reflexivity|].
    assert (T.RegisteredSort fixture_sorts domain_sort).
    { apply fixture_registered_sorts. destruct Hsort as [<-|[<-|[]]]; cbn; auto. }
    auto.
Qed.

Example ordinary_and_function_domain_identities_share_one_physical_carrier :
  forall contract literals,
  T.RegisteredTyped fixture_sorts contract literals []
    (F.Bind [fixture_reference 10] (F.Bound (fixture_reference 10))) 20 /\
  T.RegisteredTyped fixture_sorts contract literals []
    (F.Bind [fixture_reference 20] (F.Bound (fixture_reference 20))) 30.
Proof.
  intros contract literals. split.
  - eapply expected_scope_types_only_its_declared_body with
      (arena := fixture_arena) (schema := fixture_schema) (limits := fixture_limits)
      (frames := []) (ambient := []) (field := C.ScopeRef 7 1 0) (body := 0)
      (extended := [fixture_frame 10]) (domain_sort := 10) (body_sort := 10).
    + apply fixture_scope_observation; [reflexivity|cbn; auto].
    + eapply expected_reference_derives_typing_from_its_binding with
        (maximum_depth := 8) (frames := [fixture_frame 10]) (ambient := [])
        (lookup := fun _ => None) (category := 7) (variable := C.BoundVariable 0 0).
      apply fixture_reference_observation. cbn; auto.
  - eapply expected_scope_types_only_its_declared_body with
      (arena := fixture_arena) (schema := fixture_schema) (limits := fixture_limits)
      (frames := []) (ambient := []) (field := C.ScopeRef 7 1 0) (body := 0)
      (extended := [fixture_frame 20]) (domain_sort := 20) (body_sort := 20).
    + apply fixture_scope_observation; [reflexivity|cbn; auto].
    + eapply expected_reference_derives_typing_from_its_binding with
        (maximum_depth := 8) (frames := [fixture_frame 20]) (ambient := [])
        (lookup := fun _ => None) (category := 7) (variable := C.BoundVariable 0 0).
      apply fixture_reference_observation. cbn; auto.
Qed.

Example the_same_physical_variable_cannot_erase_its_function_domain :
  ~ ExpectedReference fixture_sorts 8 [fixture_frame 20] [] (fun _ => None)
    7 (C.BoundVariable 0 0) (fixture_reference 20) 10.
Proof. intros [_ [Hcategory _]]. discriminate. Qed.

End RewriteExpectedScopeTyping.
