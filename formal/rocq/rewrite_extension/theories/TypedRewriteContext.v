From Stdlib Require Import List Bool PeanoNat Lia.
From IntegratedRewrite Require Import NamedRewriteGraphs RewriteFamilyNormalization
  RewriteFamilyAllocator MonikerLeafOperations RewriteFamilyDescriptors.
From RhoBridge Require Import DeBruijnSubstTRS MonikerScopeInstantiation.
Import ListNotations.
Module G := NamedRewriteGraphs.NamedRewriteGraphs.
Module F := RewriteFamilyNormalization.RewriteFamilyNormalization.
Module A := RewriteFamilyAllocator.RewriteFamilyAllocator.
Module K := MonikerLeafOperations.KnownRosterLeaves.
Module D := RewriteFamilyDescriptors.RewriteFamilyDescriptors.
Module M := MonikerScopeInstantiation.MonikerScopeInstantiation.

Module TypedRewriteContext.
Import F.

Definition Value_deep_induction (P : Value -> Prop)
  (Hatom : forall literal, P (Atom literal))
  (Hbound : forall reference, P (Bound reference))
  (Hnode : forall label children, Forall P children -> P (Node label children))
  (Hbind : forall binders body, P body -> P (Bind binders body)) : forall value, P value :=
  fix visit (value : Value) : P value :=
    match value with
    | Atom literal => Hatom literal
    | Bound reference => Hbound reference
    | Node label children => Hnode label children
        ((fix visit_children (rows : list Value) : Forall P rows :=
          match rows with
          | [] => Forall_nil P
          | first :: rest => Forall_cons first (visit first) (visit_children rest)
          end) children)
    | Bind binders body => Hbind binders body (visit body)
    end.

Definition AtomDependencies := nat -> option (list nat).

Fixpoint collect_dependencies (rows : list (option (list nat))) : option (list nat) :=
  match rows with
  | [] => Some []
  | None :: _ => None
  | Some first :: rest => option_map (app first) (collect_dependencies rest)
  end.

Fixpoint dependencies (observe : AtomDependencies) (value : Value) : option (list nat) :=
  match value with
  | Atom literal => observe literal
  | Bound reference => Some [binder_identity reference]
  | Node _ children => collect_dependencies (map (dependencies observe) children)
  | Bind binders body => option_map
      (filter (fun name => negb (G.ordinary_member name (map binder_identity binders))))
      (dependencies observe body)
  end.

Inductive FreeDependency (observe : AtomDependencies) (name : nat) : Value -> Prop :=
| DependencyAtom : forall literal names,
    observe literal = Some names -> In name names -> FreeDependency observe name (Atom literal)
| DependencyBound : forall reference,
    name = binder_identity reference -> FreeDependency observe name (Bound reference)
| DependencyNode : forall label children child,
    In child children -> FreeDependency observe name child ->
    FreeDependency observe name (Node label children)
| DependencyBind : forall binders body,
    ~ In name (map binder_identity binders) -> FreeDependency observe name body ->
    FreeDependency observe name (Bind binders body).

Inductive FullyObserved (observe : AtomDependencies) : Value -> Prop :=
| ObservedAtom : forall literal names,
    observe literal = Some names -> FullyObserved observe (Atom literal)
| ObservedBound : forall reference, FullyObserved observe (Bound reference)
| ObservedNode : forall label children,
    Forall (FullyObserved observe) children -> FullyObserved observe (Node label children)
| ObservedBind : forall binders body,
    FullyObserved observe body -> FullyObserved observe (Bind binders body).

Lemma collected_dependencies_have_exact_membership : forall rows names,
  collect_dependencies rows = Some names -> forall name,
  In name names <-> exists part, In (Some part) rows /\ In name part.
Proof.
  induction rows as [|first rest IH]; intros names Hcollect name; simpl in Hcollect.
  - inversion Hcollect; subst. simpl. split; [contradiction|intros [part [H _]]; contradiction].
  - destruct first as [part|]; [|discriminate].
    destruct (collect_dependencies rest) as [tail|] eqn:Htail; [|discriminate].
    inversion Hcollect; subst names. rewrite in_app_iff, (IH tail eq_refl name). split.
    + intros [Hpart|[other [Hin Hname]]].
      * exists part. split; [now left|exact Hpart].
      * exists other. split; [now right|exact Hname].
    + intros [other [[Heq|Hin] Hname]].
      * inversion Heq; subst other. now left.
      * right. exists other. auto.
Qed.

Lemma collection_observation_is_complete : forall rows,
  (exists names, collect_dependencies rows = Some names) <->
  Forall (fun row => exists names, row = Some names) rows.
Proof.
  induction rows as [|first rest IH]; simpl.
  - split; [intros; constructor|intros; eauto].
  - destruct first as [part|].
    + split.
      * intros [names H]. destruct (collect_dependencies rest) as [tail|] eqn:Htail;
          [|discriminate]. constructor; [eauto|]. apply IH. eauto.
      * intros H. inversion H; subst.
        match goal with Hrest : Forall _ rest |- _ =>
          apply IH in Hrest; destruct Hrest as [tail Htail]; rewrite Htail end.
        eexists. reflexivity.
    + split; [intros [? H]; discriminate|]. intros H. inversion H; subst.
      match goal with Hnone : exists names, None = Some names |- _ =>
        destruct Hnone as [? Hnone]; discriminate end.
Qed.

Theorem support_observation_covers_every_retained_leaf : forall observe value,
  (exists names, dependencies observe value = Some names) <-> FullyObserved observe value.
Proof.
  intros observe value. induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction; simpl.
  - split; [intros [names H]; econstructor; eauto|intros H; inversion H; eauto].
  - split; [intros; constructor|intros; eauto].
  - rewrite collection_observation_is_complete. split.
    + intros H. constructor. apply Forall_forall. intros child Hin.
      pose proof (proj1 (Forall_forall _ _) IH child Hin) as Hchild.
      apply Hchild. apply (proj1 (Forall_forall _ _) H).
      now apply in_map.
    + intros H. inversion H; subst. apply Forall_forall. intros result Hin.
      apply in_map_iff in Hin. destruct Hin as [child [<- Hchild]].
      apply (proj1 (Forall_forall _ _) IH child Hchild).
      match goal with Hchildren : Forall (FullyObserved observe) children |- _ =>
        exact (proj1 (Forall_forall _ _) Hchildren child Hchild) end.
  - split.
    + intros [names H]. destruct (dependencies observe body) as [inner|] eqn:Hbody;
        [|discriminate]. constructor. apply IH. eauto.
    + intros H. inversion H; subst.
      match goal with Hbody : FullyObserved observe body |- _ =>
        apply IH in Hbody; destruct Hbody as [names Hbody]; rewrite Hbody end.
      eexists. reflexivity.
Qed.

Theorem support_membership_matches_independent_free_dependency : forall observe value names,
  dependencies observe value = Some names -> forall name,
  In name names <-> FreeDependency observe name value.
Proof.
  intros observe value. induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction; intros names Hsupport name; simpl in Hsupport.
  - split; [intros Hin; econstructor; eauto|].
    intros H. inversion H; subst. congruence.
  - inversion Hsupport; subst names. simpl. split.
    + intros [H|H]; [constructor; congruence|contradiction].
    + intros H. inversion H; subst. auto.
  - rewrite (collected_dependencies_have_exact_membership _ _ Hsupport name). split.
    + intros [part [Hin Hname]]. apply in_map_iff in Hin.
      destruct Hin as [child [Hchild Hin]].
      eapply DependencyNode; [exact Hin|].
      exact (proj1 (proj1 (Forall_forall _ _) IH child Hin part Hchild name) Hname).
    + intros H. inversion H; subst.
      match goal with Hin : In ?child children, Hfree : FreeDependency observe name ?child |- _ =>
        assert (Hobserved : FullyObserved observe child) by
          (pose proof (proj1 (support_observation_covers_every_retained_leaf observe (Node label children))
            (ex_intro _ names Hsupport)) as Hall;
           inversion Hall; subst; rewrite Forall_forall in *; auto);
        destruct (proj2 (support_observation_covers_every_retained_leaf observe child) Hobserved)
          as [part Hpart];
        exists part; split;
        [apply in_map_iff; exists child; auto|
         exact (proj2 (proj1 (Forall_forall _ _) IH child Hin part Hpart name) Hfree)] end.
  - destruct (dependencies observe body) as [inner|] eqn:Hbody; [|discriminate].
    inversion Hsupport; subst names. rewrite filter_In, (IH inner eq_refl name).
    assert (Hexcluded : negb (G.ordinary_member name (map binder_identity binders)) = true <->
      ~ In name (map binder_identity binders)).
    { rewrite negb_true_iff. split.
      - intros H Hin. apply G.ordinary_member_exact in Hin. congruence.
      - intros H. destruct (G.ordinary_member name (map binder_identity binders)) eqn:Hin; auto.
        apply G.ordinary_member_exact in Hin. contradiction. }
    rewrite Hexcluded. split.
    + intros [Hfree Hnot]. now constructor.
    + intros H. inversion H; subst. auto.
Qed.

Definition check_fresh observe name value :=
  match dependencies observe value with
  | Some names => negb (G.ordinary_member name names)
  | None => false
  end.

Theorem checked_freshness_requires_complete_observation : forall observe name value,
  check_fresh observe name value = true <->
  FullyObserved observe value /\ ~ FreeDependency observe name value.
Proof.
  intros observe name value. unfold check_fresh. split.
  - destruct (dependencies observe value) as [names|] eqn:Hsupport; [|discriminate].
    intros H. split.
    + apply support_observation_covers_every_retained_leaf. eauto.
    + intros Hfree. apply (proj2 (support_membership_matches_independent_free_dependency _ _ _ Hsupport _)) in Hfree.
      apply G.ordinary_member_exact in Hfree. now rewrite Hfree in H.
  - intros [Hobserved Hfree]. apply support_observation_covers_every_retained_leaf in Hobserved.
    destruct Hobserved as [names Hsupport]. rewrite Hsupport. apply negb_true_iff.
    destruct (G.ordinary_member name names) eqn:Hmember; auto.
    exfalso. apply Hfree. apply (proj1 (support_membership_matches_independent_free_dependency _ _ _ Hsupport _)).
    now apply G.ordinary_member_exact.
Qed.

Theorem unknown_atom_support_never_proves_freshness : forall observe literal name,
  observe literal = None -> check_fresh observe name (Atom literal) = false.
Proof. intros. unfold check_fresh. simpl. now rewrite H. Qed.

Theorem every_retained_child_dependency_prevents_freshness : forall observe label children child name,
  In child children -> FreeDependency observe name child ->
  check_fresh observe name (Node label children) = false.
Proof.
  intros observe label children child name Hin Hfree.
  destruct (check_fresh observe name (Node label children)) eqn:H; auto.
  apply checked_freshness_requires_complete_observation in H. destruct H as [_ Habsent].
  exfalso. apply Habsent. econstructor; eauto.
Qed.

Inductive BindingRole := OrdinaryValue | EndpointFamily.

Record ContextEntry := context_entry {
  entry_spelling : nat;
  entry_identity : nat;
  entry_sort : nat;
  entry_role : BindingRole;
  permitted_dependencies : list nat
}.

Definition entry_binding entry := binding (entry_identity entry) (entry_sort entry).
Definition entry_named_binding entry := named_binding (entry_spelling entry) (entry_binding entry).

Definition resolve_context_entry spelling context :=
  find (fun entry => Nat.eqb spelling (entry_spelling entry)) context.

Theorem context_lookup_refines_existing_lexical_resolution : forall spelling context,
  option_map entry_binding (resolve_context_entry spelling context) =
  resolve_lexical spelling (map entry_named_binding context).
Proof.
  intros spelling context. induction context as [|entry rest IH]; simpl; auto.
  unfold resolve_context_entry in *. simpl.
  destruct (Nat.eqb spelling (entry_spelling entry)); auto.
Qed.

Theorem context_lookup_selects_the_nearest_complete_entry : forall entry context,
  resolve_context_entry (entry_spelling entry) (entry :: context) = Some entry.
Proof. intros. unfold resolve_context_entry. simpl. now rewrite Nat.eqb_refl. Qed.

Definition check_dependency_bound observe entry value :=
  match dependencies observe value with
  | None => false
  | Some names => forallb (fun name => G.ordinary_member name (permitted_dependencies entry)) names
  end.

Definition DependenciesAllowed observe entry value :=
  FullyObserved observe value /\ forall name,
    FreeDependency observe name value -> In name (permitted_dependencies entry).

Theorem dependency_allowance_check_is_exact : forall observe entry value,
  check_dependency_bound observe entry value = true <-> DependenciesAllowed observe entry value.
Proof.
  intros observe entry value. unfold check_dependency_bound, DependenciesAllowed. split.
  - destruct (dependencies observe value) as [names|] eqn:Hsupport; [|discriminate].
    intros H. split.
    + apply support_observation_covers_every_retained_leaf. eauto.
    + intros name Hfree. apply G.ordinary_member_exact.
      apply (proj1 (forallb_forall _ _) H).
      exact (proj2 (support_membership_matches_independent_free_dependency _ _ _ Hsupport _) Hfree).
  - intros [Hobserved Hallowed].
    apply support_observation_covers_every_retained_leaf in Hobserved.
    destruct Hobserved as [names Hsupport]. rewrite Hsupport. apply forallb_forall.
    intros name Hin. apply G.ordinary_member_exact, Hallowed.
    exact (proj1 (support_membership_matches_independent_free_dependency _ _ _ Hsupport _) Hin).
Qed.

Theorem new_binders_cannot_capture_an_existing_allowance : forall observe entry value introduced,
  check_dependency_bound observe entry value = true ->
  ~ In introduced (permitted_dependencies entry) ->
  check_fresh observe introduced value = true.
Proof.
  intros observe entry value introduced Hcheck Hnew.
  apply dependency_allowance_check_is_exact in Hcheck. destruct Hcheck as [Hobserved Hallowed].
  apply checked_freshness_requires_complete_observation. split; [exact Hobserved|].
  intros Hfree. apply Hnew. now apply Hallowed.
Qed.

Theorem reverse_capture_refuses_the_dependency_assignment : forall observe entry value introduced,
  ~ In introduced (permitted_dependencies entry) -> FreeDependency observe introduced value ->
  check_dependency_bound observe entry value = false.
Proof.
  intros observe entry value introduced Hnew Hfree.
  destruct (check_dependency_bound observe entry value) eqn:Hcheck; auto.
  apply dependency_allowance_check_is_exact in Hcheck. destruct Hcheck as [_ Hallowed].
  exfalso. apply Hnew. now apply Hallowed.
Qed.

Theorem unknown_retained_children_never_prove_freshness : forall observe label children child name,
  In child children -> ~ FullyObserved observe child ->
  check_fresh observe name (Node label children) = false.
Proof.
  intros observe label children child name Hin Hunknown.
  destruct (check_fresh observe name (Node label children)) eqn:Hcheck; auto.
  apply checked_freshness_requires_complete_observation in Hcheck.
  destruct Hcheck as [Hobserved _]. inversion Hobserved; subst.
  exfalso. apply Hunknown.
  match goal with Hall : Forall _ children |- _ =>
    exact (proj1 (Forall_forall _ _) Hall child Hin) end.
Qed.

Lemma collected_support_commutes_with_rename : forall rename rows,
  collect_dependencies (map (option_map (map rename)) rows) =
  option_map (map rename) (collect_dependencies rows).
Proof.
  intros rename rows. induction rows as [|first rest IH]; simpl; auto.
  destruct first as [part|]; simpl; [|reflexivity]. rewrite IH.
  destruct (collect_dependencies rest); simpl; [|reflexivity]. now rewrite map_app.
Qed.

Lemma bound_support_filter_commutes_with_injective_rename : forall rename,
  G.Injective rename -> forall names bound,
  filter (fun name => negb (G.ordinary_member name (map rename bound))) (map rename names) =
  map rename (filter (fun name => negb (G.ordinary_member name bound)) names).
Proof.
  intros rename Hinjective names bound. induction names as [|name rest IH]; simpl; auto.
  rewrite G.ordinary_membership_commutes_with_injective_rename; auto.
  destruct (negb (G.ordinary_member name bound)); simpl; now rewrite IH.
Qed.

Theorem complete_support_commutes_with_checked_alpha_rename : forall rename old_observer new_observer,
  G.Injective rename ->
  (forall literal, new_observer literal = option_map (map rename) (old_observer literal)) ->
  forall value,
  dependencies new_observer (rename_value rename value) =
  option_map (map rename) (dependencies old_observer value).
Proof.
  intros rename old_observer new_observer Hinjective Hobserver value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction; simpl.
  - apply Hobserver.
  - reflexivity.
  - assert (Hchildren : map (dependencies new_observer) (map (rename_value rename) children) =
        map (option_map (map rename)) (map (dependencies old_observer) children)).
    { rewrite !map_map. apply map_ext_in. intros child Hin.
      exact (proj1 (Forall_forall _ _) IH child Hin). }
    rewrite Hchildren. apply collected_support_commutes_with_rename.
  - rewrite IH. destruct (dependencies old_observer body) as [names|]; simpl; [|reflexivity].
    assert (Hbinders : map binder_identity (map (rename_binding rename) binders) =
      map rename (map binder_identity binders)) by (rewrite !map_map; reflexivity).
    rewrite Hbinders. f_equal. now apply bound_support_filter_commutes_with_injective_rename.
Qed.

Theorem checked_freshness_commutes_with_checked_alpha_rename : forall rename old_observer new_observer,
  G.Injective rename ->
  (forall literal, new_observer literal = option_map (map rename) (old_observer literal)) ->
  forall name value,
  check_fresh new_observer (rename name) (rename_value rename value) =
  check_fresh old_observer name value.
Proof.
  intros rename old_observer new_observer Hinjective Hobserver name value. unfold check_fresh.
  rewrite (complete_support_commutes_with_checked_alpha_rename _ _ _ Hinjective Hobserver).
  destruct (dependencies old_observer value); simpl; [|reflexivity].
  now rewrite G.ordinary_membership_commutes_with_injective_rename.
Qed.

Theorem binder_shielding_removes_exactly_bound_dependencies : forall observe binders body names,
  dependencies observe body = Some names ->
  dependencies observe (Bind binders body) = Some
    (filter (fun name => negb (G.ordinary_member name (map binder_identity binders))) names).
Proof. intros. simpl. now rewrite H. Qed.

Definition allocate_rhs_binding capacity reserved next sort :=
  option_map (fun result => (binding (fst result) sort, snd result))
    (A.allocate Nat.eqb (fun identity => identity) capacity reserved next).

Theorem allocated_rhs_binding_has_requested_sort_freshness_and_bound :
  forall capacity reserved next sort reference after,
  allocate_rhs_binding capacity reserved next sort = Some (reference, after) ->
  binder_category reference = sort /\ ~ In (binder_identity reference) reserved /\
  binder_identity reference < capacity /\ next < after /\ after <= capacity.
Proof.
  intros capacity reserved next sort reference after H. unfold allocate_rhs_binding in H.
  destruct (A.allocate Nat.eqb (fun identity => identity) capacity reserved next)
    as [[identity finish]|] eqn:Hallocate; [|discriminate].
  inversion H; subst. simpl.
  pose proof (A.checked_allocation_preserves_counter_bound Nat.eqb Nat.eqb_eq
    (fun identity => identity) capacity reserved next identity after Hallocate)
    as [Hnext [Hbound Hfresh]].
  unfold A.allocate in Hallocate.
  pose proof (A.search_success_contract Nat.eqb Nat.eqb_eq (fun identity => identity)
    (capacity - next) reserved next identity after Hallocate) as [_ [_ [_ Hidentity]]].
  simpl in Hidentity. repeat split; auto; lia.
Qed.

Theorem exhausted_rhs_allocation_returns_no_binding : forall capacity reserved next sort,
  capacity <= next -> allocate_rhs_binding capacity reserved next sort = None.
Proof.
  intros. unfold allocate_rhs_binding.
  rewrite A.exhausted_counter_refuses_atomically; auto.
Qed.

Theorem rhs_allocation_preserves_observed_ambient_values :
  forall observe value names capacity reserved next sort reference after,
  dependencies observe value = Some names -> incl names reserved ->
  allocate_rhs_binding capacity reserved next sort = Some (reference, after) ->
  check_fresh observe (binder_identity reference) value = true.
Proof.
  intros observe value names capacity reserved next sort reference after Hsupport Hincluded Hallocate.
  pose proof (allocated_rhs_binding_has_requested_sort_freshness_and_bound _ _ _ _ _ _ Hallocate)
    as [_ [Hfresh _]].
  apply checked_freshness_requires_complete_observation. split.
  - apply support_observation_covers_every_retained_leaf. eauto.
  - intros Hfree. apply Hfresh, Hincluded.
    exact (proj2 (support_membership_matches_independent_free_dependency _ _ _ Hsupport _) Hfree).
Qed.

Lemma first_identity_preserves_exact_unique_position : forall identities wanted index,
  NoDup identities ->
  (K.first_identity wanted identities = Some index <-> nth_error identities index = Some wanted).
Proof.
  induction identities as [|first rest IH]; intros wanted index Hunique.
  - destruct index; simpl; split; discriminate.
  - inversion Hunique as [|? ? Habsent Hrest]; subst. simpl.
    destruct (Nat.eqb wanted first) eqn:Hequal.
    + apply Nat.eqb_eq in Hequal. subst wanted. destruct index as [|index]; simpl.
      * split; intros; reflexivity.
      * split; [discriminate|]. intros H. exfalso. apply Habsent. now apply nth_error_In in H.
    + apply Nat.eqb_neq in Hequal. destruct index as [|index]; simpl.
      * split.
        -- destruct (K.first_identity wanted rest); discriminate.
        -- intros H. inversion H. congruence.
      * rewrite <- (IH wanted index Hrest).
        destruct (K.first_identity wanted rest); simpl; split; intros H; try discriminate;
          inversion H; reflexivity.
Qed.

Definition moniker_name reference : @K.FreeName nat :=
  {| K.name_identity := binder_identity reference; K.name_pretty := None |}.

Definition moniker_roster binders := map moniker_name binders.

Lemma moniker_roster_keeps_lexical_identities : forall binders,
  map K.name_identity (moniker_roster binders) = map binder_identity binders.
Proof. intros. unfold moniker_roster. rewrite map_map. reflexivity. Qed.

Theorem moniker_roster_lookup_preserves_declared_binder_position : forall binders reference index,
  NoDup (map binder_identity binders) -> nth_error binders index = Some reference ->
  K.roster_lookup (binder_identity reference) (moniker_roster binders) = Some index.
Proof.
  intros binders reference index Hunique Hposition. unfold K.roster_lookup.
  rewrite moniker_roster_keeps_lexical_identities.
  apply first_identity_preserves_exact_unique_position; [exact Hunique|].
  rewrite nth_error_map, Hposition. reflexivity.
Qed.

Theorem closing_a_declared_binder_uses_its_checked_position :
  forall binders reference index depth maximum,
  NoDup (map binder_identity binders) -> nth_error binders index = Some reference ->
  index <= maximum ->
  K.checked_close maximum depth (moniker_roster binders) (K.Free (moniker_name reference)) =
  Some (K.Bound depth index None).
Proof.
  intros binders reference index depth maximum Hunique Hposition Hmaximum.
  unfold K.checked_close. simpl.
  rewrite (moniker_roster_lookup_preserves_declared_binder_position _ _ _ Hunique Hposition).
  apply Nat.leb_le in Hmaximum. now rewrite Hmaximum.
Qed.

Theorem opening_a_declared_binder_returns_its_selected_identity : forall binders reference index depth,
  nth_error binders index = Some reference ->
  K.reference_open depth (moniker_roster binders) (K.Bound depth index None) =
  Some (K.Free (moniker_name reference)).
Proof.
  intros binders reference index depth Hposition.
  unfold K.reference_open, moniker_roster. rewrite Nat.eqb_refl, nth_error_map, Hposition. reflexivity.
Qed.

Theorem closing_and_opening_a_representable_binder_preserves_its_identity :
  forall binders reference index depth maximum closed,
  NoDup (map binder_identity binders) -> nth_error binders index = Some reference ->
  index <= maximum ->
  K.checked_close maximum depth (moniker_roster binders) (K.Free (moniker_name reference)) = Some closed ->
  K.reference_open depth (moniker_roster binders) closed = Some (K.Free (moniker_name reference)).
Proof.
  intros binders reference index depth maximum closed Hunique Hposition Hmaximum Hclose.
  rewrite (closing_a_declared_binder_uses_its_checked_position _ _ _ _ _ Hunique Hposition Hmaximum) in Hclose.
  inversion Hclose; subst. now apply opening_a_declared_binder_returns_its_selected_identity.
Qed.

Lemma missing_identity_is_exactly_absence : forall identities wanted,
  K.first_identity wanted identities = None <-> ~ In wanted identities.
Proof.
  induction identities as [|first rest IH]; intros wanted; simpl.
  - tauto.
  - destruct (Nat.eqb wanted first) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst. split; [discriminate|tauto].
    + apply Nat.eqb_neq in Heq.
      destruct (K.first_identity wanted rest) as [index|] eqn:Htail.
      * split; [discriminate|]. intros Habsent.
        assert (Hnone : K.first_identity wanted rest = None).
        { apply IH. tauto. }
        congruence.
      * split; intros; [|reflexivity].
        pose proof (proj1 (IH wanted) Htail). intuition congruence.
Qed.

Fixpoint locate_reference name frames : option (nat * nat) :=
  match frames with
  | [] => None
  | frame :: outer =>
      match K.roster_lookup name (moniker_roster frame) with
      | Some index => Some (0, index)
      | None => option_map (fun position => (S (fst position), snd position))
          (locate_reference name outer)
      end
  end.

Inductive FrameOccurrence name : list (list Binding) -> nat -> nat -> Prop :=
| InNearestFrame : forall frame outer index,
    nth_error (map binder_identity frame) index = Some name ->
    FrameOccurrence name (frame :: outer) 0 index
| InOuterFrame : forall frame outer scope index,
    ~ In name (map binder_identity frame) -> FrameOccurrence name outer scope index ->
    FrameOccurrence name (frame :: outer) (S scope) index.

Theorem frame_lookup_has_exact_scope_and_index : forall frames name scope index,
  Forall (fun frame => NoDup (map binder_identity frame)) frames ->
  (locate_reference name frames = Some (scope, index) <-> FrameOccurrence name frames scope index).
Proof.
  induction frames as [|frame outer IH]; intros name scope index Hunique; simpl.
  - split; [discriminate|intros H; inversion H].
  - inversion Hunique as [|? ? Hframe Houter]; subst.
    unfold K.roster_lookup. rewrite moniker_roster_keeps_lexical_identities.
    destruct (K.first_identity name (map binder_identity frame)) as [found|] eqn:Hfound.
    + pose proof (proj1 (first_identity_preserves_exact_unique_position _ _ _ Hframe) Hfound) as Hposition.
      split.
      * intros H. inversion H; subst. now constructor.
      * intros H. inversion H as [frame' outer' index' Hnth|frame' outer' scope' index' Hnot Hocc]; subst.
        -- pose proof (proj2 (first_identity_preserves_exact_unique_position _ _ _ Hframe) Hnth)
             as Hselected.
           rewrite Hfound in Hselected. inversion Hselected. reflexivity.
        -- exfalso. apply Hnot. now apply nth_error_In in Hposition.
    + pose proof (proj1 (missing_identity_is_exactly_absence _ _) Hfound) as Habsent.
      split.
      * destruct (locate_reference name outer) as [[depth offset]|] eqn:Houter_lookup;
          [|discriminate]. intros H. inversion H; subst.
        constructor; [exact Habsent|]. now apply IH.
      * intros H. inversion H as [frame' outer' index' Hnth|frame' outer' scope' index' Hnot Hocc]; subst.
        -- exfalso. apply Habsent. now apply nth_error_In in Hnth.
        -- apply (proj2 (IH name _ _ Houter)) in Hocc. now rewrite Hocc.
Qed.

Theorem missing_frame_reference_is_ambient : forall frames name,
  locate_reference name frames = None <->
  forall frame, In frame frames -> ~ In name (map binder_identity frame).
Proof.
  induction frames as [|frame outer IH]; intros name; simpl.
  - split; intros; auto; contradiction.
  - unfold K.roster_lookup. rewrite moniker_roster_keeps_lexical_identities.
    destruct (K.first_identity name (map binder_identity frame)) as [index|] eqn:Hfirst.
    + split; [discriminate|]. intros H.
      assert (Habsent : ~ In name (map binder_identity frame)) by (apply H; now left).
      apply missing_identity_is_exactly_absence in Habsent. congruence.
    + apply missing_identity_is_exactly_absence in Hfirst. split.
      * intros H item [<-|Hin]; [exact Hfirst|]. apply IH; auto.
        destruct (locate_reference name outer); [discriminate|reflexivity].
      * intros H. assert (Houter : locate_reference name outer = None).
        { apply IH. intros item Hin. apply H. now right. }
        now rewrite Houter.
Qed.

Fixpoint reference_close_frames depth frames (variable : @K.LeafVariable nat) :=
  match frames with
  | [] => variable
  | frame :: outer => reference_close_frames (S depth) outer
      (K.reference_close depth (moniker_roster frame) variable)
  end.

Lemma closing_outer_frames_preserves_a_bound_reference : forall frames depth scope index pretty,
  reference_close_frames depth frames (K.Bound scope index pretty) = K.Bound scope index pretty.
Proof. induction frames; intros; simpl; auto. Qed.

Definition encode_reference_at depth frames reference :=
  match locate_reference (binder_identity reference) frames with
  | Some (scope, index) => K.Bound (depth + scope) index None
  | None => K.Free (moniker_name reference)
  end.

Theorem nominal_frame_encoding_refines_existing_moniker_closing : forall frames depth reference,
  encode_reference_at depth frames reference =
  reference_close_frames depth frames (K.Free (moniker_name reference)).
Proof.
  induction frames as [|frame outer IH]; intros depth reference; [reflexivity|].
  unfold encode_reference_at at 1. simpl.
  unfold K.reference_close. simpl.
  destruct (K.roster_lookup (binder_identity reference) (moniker_roster frame)) as [index|] eqn:Hlookup.
  - rewrite closing_outer_frames_preserves_a_bound_reference. now rewrite Nat.add_0_r.
  - rewrite <- IH. unfold encode_reference_at.
    destruct (locate_reference (binder_identity reference) outer) as [[scope index]|]; simpl;
      [|reflexivity]. f_equal. lia.
Qed.

Theorem unary_frames_have_zero_binder_index : forall frames name scope index,
  Forall (fun frame => length frame = 1) frames ->
  FrameOccurrence name frames scope index -> index = 0.
Proof.
  intros frames name scope index Hlength Hoccurrence. induction Hoccurrence.
  - inversion Hlength; subst.
    assert (Hbound : index < length (map binder_identity frame)).
    { apply nth_error_Some. rewrite H. discriminate. }
    rewrite length_map in Hbound. lia.
  - apply IHHoccurrence. now inversion Hlength.
Qed.

Definition RegisteredSort (sorts : D.Sorts) name :=
  exists descriptor, D.lookup name sorts = Some descriptor.

Definition NodeContract := nat -> list nat -> nat -> Prop.
Definition LiteralSorts := nat -> option nat.

Inductive RegisteredTyped (sorts : D.Sorts) (contract : NodeContract) (literals : LiteralSorts) :
  list Binding -> Value -> nat -> Prop :=
| RegisteredAtom : forall scope literal sort,
    NoDup (map binder_identity scope) -> RegisteredSort sorts sort ->
    literals literal = Some sort -> RegisteredTyped sorts contract literals scope (Atom literal) sort
| RegisteredBound : forall scope reference,
    NoDup (map binder_identity scope) -> RegisteredSort sorts (binder_category reference) ->
    In reference scope ->
    RegisteredTyped sorts contract literals scope (Bound reference) (binder_category reference)
| RegisteredNode : forall scope label children arguments result,
    NoDup (map binder_identity scope) -> RegisteredSort sorts result ->
    Forall (RegisteredSort sorts) arguments -> contract label arguments result ->
    Forall2 (RegisteredTyped sorts contract literals scope) children arguments ->
    RegisteredTyped sorts contract literals scope (Node label children) result
| RegisteredBind : forall scope reference body function_sort domain codomain,
    NoDup (map binder_identity (scope ++ [reference])) ->
    RegisteredSort sorts function_sort -> RegisteredSort sorts domain -> RegisteredSort sorts codomain ->
    D.unary_view sorts function_sort 1 = Some (domain, codomain) ->
    binder_category reference = domain ->
    RegisteredTyped sorts contract literals (scope ++ [reference]) body codomain ->
    RegisteredTyped sorts contract literals scope (Bind [reference] body) function_sort.

Theorem registered_typing_requires_known_result_sorts : forall sorts contract literals scope value sort,
  RegisteredTyped sorts contract literals scope value sort -> RegisteredSort sorts sort.
Proof. intros. inversion H; subst; assumption. Qed.

Theorem registered_typing_requires_distinct_scope_identities : forall sorts contract literals scope value sort,
  RegisteredTyped sorts contract literals scope value sort -> NoDup (map binder_identity scope).
Proof.
  intros sorts contract literals scope value sort H. inversion H; subst; auto.
  rewrite map_app in H0. now apply NoDup_app_remove_r in H0.
Qed.

Theorem registered_node_typing_preserves_exact_child_contract :
  forall sorts contract literals scope label children result,
  RegisteredTyped sorts contract literals scope (Node label children) result ->
  exists arguments, contract label arguments result /\ length arguments = length children /\
    Forall2 (RegisteredTyped sorts contract literals scope) children arguments.
Proof.
  intros sorts contract literals scope label children result H. inversion H; subst.
  exists arguments. split; [assumption|]. split; [|assumption].
  match goal with Hchildren : Forall2 _ children arguments |- _ =>
    symmetry; exact (Forall2_length Hchildren) end.
Qed.

Theorem registered_abstraction_extends_only_the_body_scope :
  forall sorts contract literals scope binders body function_sort,
  RegisteredTyped sorts contract literals scope (Bind binders body) function_sort ->
  exists reference domain codomain,
    binders = [reference] /\ binder_category reference = domain /\
    D.unary_view sorts function_sort 1 = Some (domain, codomain) /\
    RegisteredTyped sorts contract literals (scope ++ [reference]) body codomain.
Proof. intros. inversion H; subst. eauto 8. Qed.

Theorem registered_common_fragment_does_not_infer_multiple_binder_execution :
  forall sorts contract literals scope binders body function_sort,
  length binders <> 1 -> ~ RegisteredTyped sorts contract literals scope (Bind binders body) function_sort.
Proof.
  intros sorts contract literals scope binders body function_sort Hcount Htyped.
  apply registered_abstraction_extends_only_the_body_scope in Htyped.
  destruct Htyped as [reference [domain [codomain [-> _]]]]. contradiction.
Qed.

Theorem descriptor_multiple_flag_cannot_supply_common_abstraction_typing :
  forall sorts contract literals scope binders body function_sort domain codomain,
  NoDup (map fst sorts) -> In (function_sort, D.Function domain codomain true) sorts ->
  ~ RegisteredTyped sorts contract literals scope (Bind binders body) function_sort.
Proof.
  intros sorts contract literals scope binders body function_sort domain codomain Hunique Hrow Htyped.
  apply registered_abstraction_extends_only_the_body_scope in Htyped.
  destruct Htyped as [reference [actual_domain [actual_codomain [_ [_ [Hview _]]]]]].
  rewrite (D.multiple_function_cannot_supply_unary_binders _ _ _ _ 1 Hunique Hrow) in Hview.
  discriminate.
Qed.

Definition ConstructorNodeContract (constructors : D.Constructors) : NodeContract :=
  fun label arguments result => In (label, (arguments, result)) constructors.

Theorem existing_constructor_projection_supplies_exact_node_contract :
  forall constructors label arity arguments result,
  NoDup (map fst constructors) ->
  (D.constructor_view constructors label arity (Some result) = Some (arguments, result) <->
   ConstructorNodeContract constructors label arguments result /\ arity = length arguments).
Proof.
  intros constructors label arity arguments result Hunique.
  rewrite D.constructor_projection_is_exact; [|exact Hunique].
  unfold D.ConstructorFields, ConstructorNodeContract. intuition.
Qed.

Inductive LegacySortView (sorts : D.Sorts) : Sort -> nat -> Prop :=
| ViewCategory : forall sort,
    RegisteredSort sorts sort -> LegacySortView sorts (Category sort) sort
| ViewUnaryArrow : forall function_sort domain codomain target,
    RegisteredSort sorts domain -> RegisteredSort sorts codomain -> RegisteredSort sorts function_sort ->
    D.unary_view sorts function_sort 1 = Some (domain, codomain) ->
    LegacySortView sorts target codomain ->
    LegacySortView sorts (Arrow [domain] target) function_sort.

Theorem legacy_sort_view_preserves_a_registered_nominal_choice : forall sorts legacy nominal,
  LegacySortView sorts legacy nominal -> RegisteredSort sorts nominal.
Proof. intros. inversion H; subst; assumption. Qed.

Theorem legacy_function_view_retains_the_exact_domain_and_result : forall sorts domains target function_sort,
  LegacySortView sorts (Arrow domains target) function_sort ->
  exists domain codomain, domains = [domain] /\
    D.unary_view sorts function_sort 1 = Some (domain, codomain) /\
    LegacySortView sorts target codomain.
Proof. intros. inversion H; subst. eauto 7. Qed.

Example matching_function_shapes_do_not_determine_nominal_identity :
  let sorts := [(0, D.Syntax); (1, D.Function 0 0 false); (2, D.Function 0 0 false)] in
  LegacySortView sorts (Arrow [0] (Category 0)) 1 /\
  LegacySortView sorts (Arrow [0] (Category 0)) 2 /\ 1 <> 2.
Proof.
  simpl. repeat split; try discriminate;
    eapply ViewUnaryArrow with (codomain := 0); try reflexivity;
    try (unfold RegisteredSort; eexists; reflexivity);
    constructor; unfold RegisteredSort; eexists; reflexivity.
Qed.

Lemma injective_scope_rename_preserves_distinct_identities : forall rename scope,
  G.Injective rename -> NoDup (map binder_identity scope) ->
  NoDup (map binder_identity (map (rename_binding rename) scope)).
Proof.
  intros rename scope Hinjective Hdistinct.
  assert (Hnames : map binder_identity (map (rename_binding rename) scope) =
    map rename (map binder_identity scope)) by (rewrite !map_map; reflexivity).
  rewrite Hnames. apply G.unique_names_exact.
  rewrite G.unique_names_commutes_with_injective_rename; auto.
  now apply G.unique_names_exact.
Qed.

Lemma transform_ordered_children : forall (A B C : Type) (left : A -> B -> Prop)
  (right : C -> B -> Prop) (convert : A -> C) input sorts,
  Forall2 left input sorts ->
  (forall child sort, In child input -> left child sort -> right (convert child) sort) ->
  Forall2 right (map convert input) sorts.
Proof.
  intros A B C left right convert input sorts Htyped.
  induction Htyped; intros Hconvert; simpl; [constructor|].
  constructor.
  - apply Hconvert; [now left|assumption].
  - apply IHHtyped. intros child sort Hin Htype. apply Hconvert; [now right|exact Htype].
Qed.

Theorem registered_typing_preserves_injective_lexical_renaming :
  forall sorts contract literals rename,
  G.Injective rename -> forall value scope sort,
  RegisteredTyped sorts contract literals scope value sort ->
  RegisteredTyped sorts contract literals (map (rename_binding rename) scope) (rename_value rename value) sort.
Proof.
  intros sorts contract literals rename Hinjective value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction; intros scope sort Htyped; inversion Htyped; subst; simpl.
  - constructor; auto. now apply injective_scope_rename_preserves_distinct_identities.
  - apply (RegisteredBound sorts contract literals (map (rename_binding rename) scope)
      (rename_binding rename reference)); simpl; auto.
    + now apply injective_scope_rename_preserves_distinct_identities.
    + now apply in_map.
  - eapply RegisteredNode; eauto.
    + now apply injective_scope_rename_preserves_distinct_identities.
    + eapply transform_ordered_children; [eassumption|]. intros child child_sort Hin Hchild.
      exact (proj1 (Forall_forall _ _) IH child Hin scope child_sort Hchild).
  - eapply RegisteredBind with (domain := binder_category reference) (codomain := codomain); eauto; simpl.
    + replace (map (rename_binding rename) scope ++ [rename_binding rename reference])
        with (map (rename_binding rename) (scope ++ [reference])) by (rewrite map_app; reflexivity).
      now apply injective_scope_rename_preserves_distinct_identities.
    + replace (map (rename_binding rename) scope ++ [rename_binding rename reference])
        with (map (rename_binding rename) (scope ++ [reference])) by (rewrite map_app; reflexivity).
      apply IH. assumption.
Qed.

Inductive BinderRostersFit : list Binding -> Value -> Prop :=
| RostersAtom : forall scope literal, BinderRostersFit scope (Atom literal)
| RostersBound : forall scope reference, BinderRostersFit scope (Bound reference)
| RostersNode : forall scope label children,
    Forall (BinderRostersFit scope) children -> BinderRostersFit scope (Node label children)
| RostersBind : forall scope binders body,
    NoDup (map binder_identity (scope ++ binders)) ->
    BinderRostersFit (scope ++ binders) body -> BinderRostersFit scope (Bind binders body).

Theorem registered_typing_preserves_weakening_with_fresh_local_binders :
  forall sorts contract literals value scope sort,
  RegisteredTyped sorts contract literals scope value sort -> forall larger,
  incl scope larger -> NoDup (map binder_identity larger) -> BinderRostersFit larger value ->
  RegisteredTyped sorts contract literals larger value sort.
Proof.
  intros sorts contract literals value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction; intros scope sort Htyped larger Hincluded Hdistinct Hfits;
    inversion Htyped; subst.
  - constructor; assumption.
  - constructor; auto.
  - eapply RegisteredNode; eauto.
    assert (Hchildren_fit : Forall (BinderRostersFit larger) children) by (now inversion Hfits).
    replace children with (map (fun child => child) children) at 1 by apply map_id.
    eapply transform_ordered_children; [eassumption|]. intros child child_sort Hin Hchild.
    eapply (proj1 (Forall_forall _ _) IH child Hin); eauto.
    exact (proj1 (Forall_forall _ _) Hchildren_fit child Hin).
  - inversion Hfits; subst.
    eapply RegisteredBind with (domain := binder_category reference) (codomain := codomain); eauto.
    eapply IH; eauto. intros item Hin. apply in_app_or in Hin. apply in_or_app.
    destruct Hin as [Hin|Hin]; [left; now apply Hincluded|now right].
Qed.

Definition literal_tag literal := 2 * literal.
Definition constructor_tag label := 2 * label + 1.

Lemma literal_and_constructor_tags_are_disjoint : forall literal label,
  literal_tag literal <> constructor_tag label.
Proof. unfold literal_tag, constructor_tag. intros. lia. Qed.

Lemma literal_tag_preserves_exact_payload : forall left right,
  literal_tag left = literal_tag right <-> left = right.
Proof. unfold literal_tag. intros. lia. Qed.

Lemma constructor_tag_preserves_exact_label : forall left right,
  constructor_tag left = constructor_tag right <-> left = right.
Proof. unfold constructor_tag. intros. lia. Qed.

Fixpoint collect_objects (rows : list (option Obj)) : option (list Obj) :=
  match rows with
  | [] => Some []
  | None :: _ => None
  | Some first :: rest => option_map (cons first) (collect_objects rest)
  end.

Fixpoint encode_unary (observe : AtomDependencies) frames value : option Obj :=
  match value with
  | Atom literal =>
      match observe literal with
      | Some [] => Some (oNode (literal_tag literal) [])
      | _ => None
      end
  | Bound reference =>
      match locate_reference (binder_identity reference) frames with
      | Some (scope, 0) => Some (oBound scope)
      | Some (_, S _) => None
      | None => Some (oFree (binder_identity reference))
      end
  | Node label children => option_map (oNode (constructor_tag label))
      (collect_objects (map (encode_unary observe frames) children))
  | Bind [reference] body => option_map oLam (encode_unary observe ([reference] :: frames) body)
  | Bind _ _ => None
  end.

Inductive UnaryEncoding (observe : AtomDependencies) : list (list Binding) -> Value -> Obj -> Prop :=
| EncodeAtom : forall frames literal,
    observe literal = Some [] ->
    UnaryEncoding observe frames (Atom literal) (oNode (literal_tag literal) [])
| EncodeBound : forall frames reference scope,
    locate_reference (binder_identity reference) frames = Some (scope, 0) ->
    UnaryEncoding observe frames (Bound reference) (oBound scope)
| EncodeFree : forall frames reference,
    locate_reference (binder_identity reference) frames = None ->
    UnaryEncoding observe frames (Bound reference) (oFree (binder_identity reference))
| EncodeNode : forall frames label children objects,
    Forall2 (UnaryEncoding observe frames) children objects ->
    UnaryEncoding observe frames (Node label children) (oNode (constructor_tag label) objects)
| EncodeBind : forall frames reference body object,
    UnaryEncoding observe ([reference] :: frames) body object ->
    UnaryEncoding observe frames (Bind [reference] body) (oLam object).

Lemma collect_objects_preserves_exact_order : forall rows objects,
  collect_objects rows = Some objects <-> Forall2 (fun row object => row = Some object) rows objects.
Proof.
  induction rows as [|row rest IH]; intros objects; simpl.
  - split; [intros H; inversion H; constructor|intros H; inversion H; reflexivity].
  - destruct row as [object|].
    + split.
      * destruct (collect_objects rest) as [tail|] eqn:Hrest; [|discriminate].
        intros H. inversion H; subst. constructor; [reflexivity|]. now apply IH.
      * intros H. inversion H; subst.
        match goal with Hhead : Some _ = Some _ |- _ => inversion Hhead; subst end.
        match goal with Htail : Forall2 _ rest _ |- _ => apply IH in Htail; now rewrite Htail end.
    + split; [discriminate|]. intros H. inversion H; subst. discriminate.
Qed.

Lemma collect_objects_maps_exact_relation : forall (A : Type) (convert : A -> option Obj)
  (relation : A -> Obj -> Prop) values,
  Forall (fun value => forall object, convert value = Some object <-> relation value object) values ->
  forall objects, collect_objects (map convert values) = Some objects <-> Forall2 relation values objects.
Proof.
  intros A convert relation values H. induction H; intros objects; simpl.
  - split; [intros H; inversion H; constructor|intros H; inversion H; reflexivity].
  - split.
    + destruct (convert x) as [object|] eqn:Hhead; [|discriminate].
      destruct (collect_objects (map convert l)) as [rest|] eqn:Htail; [|discriminate].
      intros Heq. inversion Heq; subst. constructor; [now apply H|now apply IHForall].
    + intros Hobjects. inversion Hobjects; subst.
      match goal with Hhead : relation x _ |- _ => apply H in Hhead; rewrite Hhead end.
      match goal with Htail : Forall2 relation l _ |- _ => apply IHForall in Htail; now rewrite Htail end.
Qed.

Theorem unary_encoding_is_exact : forall observe value frames object,
  encode_unary observe frames value = Some object <-> UnaryEncoding observe frames value object.
Proof.
  intros observe value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction; intros frames object; simpl.
  - destruct (observe literal) as [names|] eqn:Hobserve;
      [destruct names as [|name names]|]; split; intros H; try discriminate.
    + inversion H; subst. now constructor.
    + inversion H; subst. reflexivity.
    + inversion H; congruence.
    + inversion H; congruence.
  - destruct (locate_reference (binder_identity reference) frames) as [[scope index]|] eqn:Hlookup.
    + destruct index; split; intros H; try discriminate.
      * inversion H; subst. now constructor.
      * inversion H; subst; congruence.
      * inversion H; congruence.
    + split; intros H.
      * inversion H; subst. now constructor.
      * inversion H; subst; congruence.
  - assert (Hbridge : forall objects,
      collect_objects (map (encode_unary observe frames) children) = Some objects <->
      Forall2 (UnaryEncoding observe frames) children objects).
    { apply collect_objects_maps_exact_relation.
      apply Forall_forall. intros child Hin.
      exact (proj1 (Forall_forall _ _) IH child Hin frames). }
    split.
    + destruct (collect_objects (map (encode_unary observe frames) children)) as [objects|]
        eqn:Hobjects; [|discriminate]. intros H. inversion H; subst.
      constructor. now apply Hbridge.
    + intros H. inversion H; subst.
      assert (Hobjects : collect_objects (map (encode_unary observe frames) children) = Some objects).
      { now apply Hbridge. }
      now rewrite Hobjects.
  - destruct binders as [|reference [|second rest]]; split; intros H; try discriminate.
    + inversion H.
    + destruct (encode_unary observe ([reference] :: frames) body) as [inner|] eqn:Hbody;
        [|discriminate]. inversion H; subst. constructor. now apply IH.
    + inversion H; subst. match goal with Hbody : UnaryEncoding _ _ body _ |- _ =>
        apply IH in Hbody; now rewrite Hbody end.
    + inversion H.
Qed.

Theorem unary_encoding_retains_every_child_in_order : forall observe frames label children object,
  encode_unary observe frames (Node label children) = Some object ->
  exists objects, object = oNode (constructor_tag label) objects /\
    length objects = length children /\ Forall2 (UnaryEncoding observe frames) children objects.
Proof.
  intros observe frames label children object H. apply unary_encoding_is_exact in H.
  inversion H; subst. exists objects. split; [reflexivity|]. split; [|assumption].
  symmetry. match goal with Hchildren : Forall2 _ children objects |- _ =>
    exact (Forall2_length Hchildren) end.
Qed.

Theorem unary_encoding_rejects_unobserved_or_open_literals : forall observe frames literal,
  observe literal <> Some [] -> encode_unary observe frames (Atom literal) = None.
Proof.
  intros. simpl. destruct (observe literal) as [[|name names]|]; congruence.
Qed.

Theorem unary_encoding_rejects_nonunary_binders : forall observe frames binders body,
  length binders <> 1 -> encode_unary observe frames (Bind binders body) = None.
Proof. intros. destruct binders as [|first [|second rest]]; simpl in *; congruence. Qed.

Definition remove_binding selected scope :=
  filter (fun reference => negb (binder_identity reference =? binder_identity selected)) scope.

Lemma removed_scope_has_exact_membership : forall selected scope reference,
  In reference (remove_binding selected scope) <->
  In reference scope /\ binder_identity reference <> binder_identity selected.
Proof.
  intros. unfold remove_binding. rewrite filter_In, Bool.negb_true_iff, Nat.eqb_neq. reflexivity.
Qed.

Lemma removing_a_binding_preserves_distinct_identities : forall selected scope,
  NoDup (map binder_identity scope) -> NoDup (map binder_identity (remove_binding selected scope)).
Proof.
  intros selected scope H. induction scope as [|reference scope IH]; [constructor|].
  inversion H; subst. simpl. unfold remove_binding in *. simpl.
  destruct (negb (binder_identity reference =? binder_identity selected)); simpl; auto.
  constructor; [|now apply IH]. intros Hin. apply H2.
  apply in_map_iff in Hin. destruct Hin as [item [Heq Hin]]. apply filter_In in Hin.
  apply in_map_iff. exists item. tauto.
Qed.

Lemma a_scope_identity_determines_its_typed_binding : forall scope left right,
  NoDup (map binder_identity scope) -> In left scope -> In right scope ->
  binder_identity left = binder_identity right -> left = right.
Proof.
  induction scope as [|first rest IH]; intros left right Hdistinct Hleft Hright Heq;
    [contradiction|]. inversion Hdistinct; subst. simpl in Hleft, Hright.
  destruct Hleft as [<-|Hleft], Hright as [<-|Hright]; auto.
  - exfalso. apply H1. rewrite Heq. now apply in_map.
  - exfalso. apply H1. rewrite <- Heq. now apply in_map.
Qed.

Lemma appended_binder_has_a_fresh_identity : forall scope selected reference,
  NoDup (map binder_identity (scope ++ [reference])) -> In selected scope ->
  binder_identity reference <> binder_identity selected.
Proof.
  intros scope selected reference Hdistinct Hin Heq.
  rewrite map_app in Hdistinct. simpl in Hdistinct.
  apply NoDup_remove_2 in Hdistinct. rewrite app_nil_r in Hdistinct.
  apply Hdistinct. rewrite Heq. now apply in_map.
Qed.

Lemma remove_binding_preserves_a_fresh_extension : forall selected scope reference,
  binder_identity reference <> binder_identity selected ->
  remove_binding selected (scope ++ [reference]) = remove_binding selected scope ++ [reference].
Proof.
  intros. unfold remove_binding. rewrite filter_app. simpl.
  apply Nat.eqb_neq in H. now rewrite H.
Qed.

Fixpoint replace_lexical selected argument value :=
  match value with
  | Atom literal => Atom literal
  | Bound reference => if binder_identity reference =? binder_identity selected
      then argument else Bound reference
  | Node label children => Node label (map (replace_lexical selected argument) children)
  | Bind binders body => if G.ordinary_member (binder_identity selected) (map binder_identity binders)
      then Bind binders body else Bind binders (replace_lexical selected argument body)
  end.

Inductive ReplacementRostersFit (argument : Value) : list Binding -> Value -> Prop :=
| ReplacementAtom : forall scope literal, ReplacementRostersFit argument scope (Atom literal)
| ReplacementBound : forall scope reference, ReplacementRostersFit argument scope (Bound reference)
| ReplacementNode : forall scope label children,
    Forall (ReplacementRostersFit argument scope) children ->
    ReplacementRostersFit argument scope (Node label children)
| ReplacementBind : forall scope binders body,
    BinderRostersFit (scope ++ binders) argument ->
    ReplacementRostersFit argument (scope ++ binders) body ->
    ReplacementRostersFit argument scope (Bind binders body).

Theorem registered_substitution_preserves_the_exact_result_sort :
  forall sorts contract literals value scope sort selected argument,
  RegisteredTyped sorts contract literals scope value sort -> In selected scope ->
  RegisteredTyped sorts contract literals (remove_binding selected scope) argument (binder_category selected) ->
  ReplacementRostersFit argument (remove_binding selected scope) value ->
  RegisteredTyped sorts contract literals (remove_binding selected scope)
    (replace_lexical selected argument value) sort.
Proof.
  intros sorts contract literals value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction; intros scope sort selected argument Htyped Hselected Hargument Hfits;
    inversion Htyped; subst; simpl.
  - constructor; auto. now apply removing_a_binding_preserves_distinct_identities.
  - destruct (binder_identity reference =? binder_identity selected) eqn:Heq.
    + apply Nat.eqb_eq in Heq.
      assert (reference = selected) by (eapply a_scope_identity_determines_its_typed_binding; eauto).
      now subst reference.
    + constructor; auto.
      * now apply removing_a_binding_preserves_distinct_identities.
      * apply removed_scope_has_exact_membership. split; [assumption|now apply Nat.eqb_neq].
  - eapply RegisteredNode; eauto.
    + now apply removing_a_binding_preserves_distinct_identities.
    + assert (Hchildren_fit : Forall (ReplacementRostersFit argument (remove_binding selected scope)) children)
        by (now inversion Hfits).
      eapply transform_ordered_children; [eassumption|]. intros child child_sort Hin Hchild.
      eapply (proj1 (Forall_forall _ _) IH child Hin); eauto.
      exact (proj1 (Forall_forall _ _) Hchildren_fit child Hin).
  - assert (Hfresh : binder_identity reference <> binder_identity selected)
      by (eapply appended_binder_has_a_fresh_identity; eauto).
    assert (Heq : (binder_identity selected =? binder_identity reference) = false)
      by (apply Nat.eqb_neq; congruence).
    unfold G.ordinary_member. simpl. rewrite Heq. simpl.
    assert (Hremove := remove_binding_preserves_a_fresh_extension selected scope reference Hfresh).
    assert (Hnew_scope : NoDup (map binder_identity (remove_binding selected scope ++ [reference]))).
    { rewrite <- Hremove. apply removing_a_binding_preserves_distinct_identities. assumption. }
    inversion Hfits; subst.
    eapply RegisteredBind with (domain := binder_category reference) (codomain := codomain); eauto.
    rewrite <- Hremove. eapply IH; eauto.
    + apply in_or_app. now left.
    + rewrite Hremove. eapply registered_typing_preserves_weakening_with_fresh_local_binders; eauto.
      intros item Hin. apply in_or_app. now left.
    + now rewrite Hremove.
Qed.

Lemma remove_binding_is_identity_when_absent : forall selected scope,
  ~ In (binder_identity selected) (map binder_identity scope) -> remove_binding selected scope = scope.
Proof.
  intros selected scope. induction scope as [|reference scope IH]; intros Habsent; [reflexivity|].
  unfold remove_binding in *. simpl in *.
  assert (Heq : (binder_identity reference =? binder_identity selected) = false)
    by (apply Nat.eqb_neq; intuition).
  rewrite Heq. simpl. f_equal. apply IH. intuition.
Qed.

Lemma removing_the_selected_last_binder_recovers_the_outer_scope : forall scope selected,
  NoDup (map binder_identity (scope ++ [selected])) ->
  remove_binding selected (scope ++ [selected]) = scope.
Proof.
  intros scope selected Hdistinct.
  assert (Habsent : ~ In (binder_identity selected) (map binder_identity scope)).
  { rewrite map_app in Hdistinct. simpl in Hdistinct.
    apply NoDup_remove_2 in Hdistinct. now rewrite app_nil_r in Hdistinct. }
  unfold remove_binding at 1. rewrite filter_app. simpl. rewrite Nat.eqb_refl. simpl.
  change (remove_binding selected scope ++ [] = scope).
  rewrite remove_binding_is_identity_when_absent; [apply app_nil_r|exact Habsent].
Qed.

Theorem registered_nominal_beta_preserves_the_declared_codomain :
  forall sorts contract literals scope selected body function_sort domain codomain argument,
  RegisteredTyped sorts contract literals scope (Bind [selected] body) function_sort ->
  D.unary_view sorts function_sort 1 = Some (domain, codomain) ->
  RegisteredTyped sorts contract literals scope argument domain ->
  ReplacementRostersFit argument scope body ->
  RegisteredTyped sorts contract literals scope (replace_lexical selected argument body) codomain.
Proof.
  intros sorts contract literals scope selected body function_sort domain codomain argument
    Hfunction Hview Hargument Hfits. inversion Hfunction; subst.
  match goal with Hother : D.unary_view _ _ _ = _ |- _ =>
    rewrite Hview in Hother; inversion Hother; subst end.
  assert (Hremove : remove_binding selected (scope ++ [selected]) = scope)
    by (apply removing_the_selected_last_binder_recovers_the_outer_scope; assumption).
  rewrite <- Hremove. eapply registered_substitution_preserves_the_exact_result_sort; eauto.
  - apply in_or_app. right. now left.
  - now rewrite Hremove.
  - now rewrite Hremove.
Qed.

Inductive ClosedAtoms (observe : AtomDependencies) : Value -> Prop :=
| ClosedAtom : forall literal, observe literal = Some [] -> ClosedAtoms observe (Atom literal)
| ClosedBound : forall reference, ClosedAtoms observe (Bound reference)
| ClosedNode : forall label children,
    Forall (ClosedAtoms observe) children -> ClosedAtoms observe (Node label children)
| ClosedBind : forall binders body, ClosedAtoms observe body -> ClosedAtoms observe (Bind binders body).

Lemma ordered_child_typing_supplies_each_child_type : forall (A B : Type) (relation : A -> B -> Prop)
  children sorts child,
  Forall2 relation children sorts -> In child children -> exists sort, relation child sort.
Proof.
  intros A B relation children sorts child H. induction H; intros Hin; [contradiction|].
  destruct Hin as [<-|Hin]; eauto.
Qed.

Theorem successful_unary_encoding_certifies_closed_atom_payloads : forall observe value frames object,
  encode_unary observe frames value = Some object -> ClosedAtoms observe value.
Proof.
  intros observe value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction; intros frames object H.
  apply unary_encoding_is_exact in H. inversion H; subst; constructor; assumption.
  - constructor.
  - apply unary_encoding_is_exact in H. inversion H; subst. constructor.
    apply Forall_forall. intros child Hin.
    match goal with Hchildren : Forall2 _ children _ |- _ =>
      destruct (ordered_child_typing_supplies_each_child_type _ _ _ _ _ child Hchildren Hin)
        as [child_object Hchild] end.
    exact (proj1 (Forall_forall _ _) IH child Hin frames child_object
      (proj2 (unary_encoding_is_exact _ _ _ _) Hchild)).
  - apply unary_encoding_is_exact in H. inversion H; subst. constructor.
    match goal with Hbody : UnaryEncoding observe _ body _ |- _ =>
      exact (IH _ _ (proj2 (unary_encoding_is_exact _ _ _ _) Hbody)) end.
Qed.

Theorem typed_closed_payloads_have_only_declared_dependencies :
  forall sorts contract literals observe value scope sort name,
  RegisteredTyped sorts contract literals scope value sort -> ClosedAtoms observe value ->
  FreeDependency observe name value -> In name (map binder_identity scope).
Proof.
  intros sorts contract literals observe value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction; intros scope sort name Htyped Hclosed Hfree;
    inversion Htyped; subst; inversion Hclosed; subst; inversion Hfree; subst.
  - match goal with Hempty : observe literal = Some [], Hnames : observe literal = Some _ |- _ =>
      rewrite Hempty in Hnames; inversion Hnames; subst end. contradiction.
  - now apply in_map.
  - match goal with Hchildren : Forall2 _ children _ , Hin : In child children |- _ =>
      destruct (ordered_child_typing_supplies_each_child_type _ _ _ _ _ child Hchildren Hin)
        as [child_sort Hchild] end.
    eapply (proj1 (Forall_forall _ _) IH child); eauto.
    match goal with Hclosed_children : Forall (ClosedAtoms observe) children |- _ =>
      eapply (proj1 (Forall_forall _ _) Hclosed_children); eauto end.
  - assert (Hin : In name (map binder_identity (scope ++ [reference]))) by (eapply IH; eauto).
    rewrite map_app, in_app_iff in Hin. destruct Hin; auto. contradiction.
Qed.

Theorem a_typed_argument_is_fresh_for_a_new_scope_binder :
  forall sorts contract literals observe scope argument sort reference,
  RegisteredTyped sorts contract literals scope argument sort -> ClosedAtoms observe argument ->
  NoDup (map binder_identity (scope ++ [reference])) ->
  ~ FreeDependency observe (binder_identity reference) argument.
Proof.
  intros sorts contract literals observe scope argument sort reference Htyped Hclosed Hdistinct Hfree.
  pose proof (typed_closed_payloads_have_only_declared_dependencies _ _ _ _ _ _ _ _
    Htyped Hclosed Hfree) as Hin.
  rewrite map_app in Hdistinct. simpl in Hdistinct. apply NoDup_remove_2 in Hdistinct.
  rewrite app_nil_r in Hdistinct. contradiction.
Qed.

Definition unary_frames (scope : list Binding) := map (fun reference => [reference]) scope.

Definition reference_object name scope :=
  match K.first_identity name (map binder_identity scope) with
  | Some position => oBound position
  | None => oFree name
  end.

Lemma unary_frame_lookup_retains_exact_positions : forall scope name,
  locate_reference name (unary_frames scope) =
  option_map (fun position => (position, 0)) (K.first_identity name (map binder_identity scope)).
Proof.
  induction scope as [|reference scope IH]; intros name; [reflexivity|].
  unfold unary_frames in *. simpl. unfold K.roster_lookup. simpl.
  destruct (name =? binder_identity reference); simpl; [reflexivity|].
  rewrite IH. destruct (K.first_identity name (map binder_identity scope)); reflexivity.
Qed.

Lemma unary_reference_encoding_is_exact : forall observe scope reference,
  encode_unary observe (unary_frames scope) (Bound reference) =
  Some (reference_object (binder_identity reference) scope).
Proof.
  intros. simpl. rewrite unary_frame_lookup_retains_exact_positions.
  unfold reference_object. destruct (K.first_identity _ _); reflexivity.
Qed.

Lemma identity_lookup_splits_at_a_scope_boundary : forall inner outer name,
  K.first_identity name (inner ++ outer) =
  match K.first_identity name inner with
  | Some position => Some position
  | None => option_map (fun position => length inner + position) (K.first_identity name outer)
  end.
Proof.
  induction inner as [|first inner IH]; intros outer name; simpl.
  - destruct (K.first_identity name outer); reflexivity.
  - destruct (name =? first); simpl; [reflexivity|]. rewrite IH.
    destruct (K.first_identity name inner), (K.first_identity name outer); reflexivity.
Qed.

Lemma reference_frame_insertion_is_exact_shift : forall inner added outer name,
  (In name (map binder_identity inner) \/ ~ In name (map binder_identity added)) ->
  reference_object name (inner ++ added ++ outer) =
  oshift_by (length inner) (length added) (reference_object name (inner ++ outer)).
Proof.
  intros inner added outer name Hfresh. unfold reference_object.
  rewrite !map_app, !identity_lookup_splits_at_a_scope_boundary, !length_map.
  destruct (K.first_identity name (map binder_identity inner)) as [position|] eqn:Hinner.
  - pose proof (K.first_identity_is_in_range _ _ _ Hinner) as Hbound.
    rewrite length_map in Hbound. simpl. apply Nat.ltb_lt in Hbound. now rewrite Hbound.
  - assert (Hadded : K.first_identity name (map binder_identity added) = None).
    { apply missing_identity_is_exactly_absence. destruct Hfresh as [Hinner_member|Hadded]; [|exact Hadded].
      apply missing_identity_is_exactly_absence in Hinner. contradiction. }
    rewrite Hadded. destruct (K.first_identity name (map binder_identity outer)) as [position|];
      simpl; [|reflexivity].
    assert (Hge : (length inner + position <? length inner) = false) by (apply Nat.ltb_ge; lia).
    rewrite Hge. f_equal. lia.
Qed.

Lemma collect_objects_commutes_with_mapping : forall transform rows,
  collect_objects (map (option_map transform) rows) = option_map (map transform) (collect_objects rows).
Proof.
  intros transform rows. induction rows as [|[first|] rest IH]; simpl; auto.
  rewrite IH. destruct (collect_objects rest); reflexivity.
Qed.

Theorem frame_insertion_commutes_with_whole_value_shift : forall observe value inner added outer,
  (forall name, FreeDependency observe name value ->
    In name (map binder_identity inner) \/ ~ In name (map binder_identity added)) ->
  encode_unary observe (unary_frames (inner ++ added ++ outer)) value =
  option_map (oshift_by (length inner) (length added))
    (encode_unary observe (unary_frames (inner ++ outer)) value).
Proof.
  intros observe value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction; intros inner added outer Hfresh.
  - simpl. destruct (observe literal) as [[|name names]|]; reflexivity.
  - rewrite !unary_reference_encoding_is_exact.
    cbn [option_map]. f_equal. apply reference_frame_insertion_is_exact_shift.
    apply Hfresh. now constructor.
  - simpl.
    assert (Hchildren : map (encode_unary observe (unary_frames (inner ++ added ++ outer))) children =
      map (option_map (oshift_by (length inner) (length added)))
        (map (encode_unary observe (unary_frames (inner ++ outer))) children)).
    { rewrite map_map. apply map_ext_in. intros child Hin.
      apply (proj1 (Forall_forall _ _) IH child Hin). intros name Hdependency.
      apply Hfresh. econstructor; eauto. }
    rewrite Hchildren, collect_objects_commutes_with_mapping.
    destruct (collect_objects (map (encode_unary observe (unary_frames (inner ++ outer))) children));
      reflexivity.
  - destruct binders as [|reference [|second rest]]; [reflexivity| |reflexivity].
    simpl. assert (Hbody :
      encode_unary observe (unary_frames ((reference :: inner) ++ added ++ outer)) body =
      option_map (oshift_by (length (reference :: inner)) (length added))
        (encode_unary observe (unary_frames ((reference :: inner) ++ outer)) body)).
    { apply IH. intros name Hdependency. destruct (name =? binder_identity reference) eqn:Heq.
      - apply Nat.eqb_eq in Heq. left. simpl. auto.
      - assert (Houter_dependency : FreeDependency observe name (Bind [reference] body)).
        { constructor; [simpl; apply Nat.eqb_neq in Heq; intuition|exact Hdependency]. }
        destruct (Hfresh name Houter_dependency) as [Hin|Habsent]; [left; simpl; auto|now right]. }
    simpl in Hbody. rewrite Hbody.
    destruct (encode_unary observe ([reference] :: unary_frames (inner ++ outer)) body); reflexivity.
Qed.

Lemma selected_frame_removal_has_exact_reference_behavior : forall inner outer selected name argument,
  ~ In (binder_identity selected) (map binder_identity inner) ->
  M.instantiate (length inner) argument (reference_object name (inner ++ selected :: outer)) =
  if name =? binder_identity selected then oshift_by 0 (length inner) argument
  else reference_object name (inner ++ outer).
Proof.
  intros inner outer selected name argument Hfresh. unfold reference_object.
  rewrite !map_app, !identity_lookup_splits_at_a_scope_boundary, !length_map. simpl.
  destruct (name =? binder_identity selected) eqn:Hselected.
  - apply Nat.eqb_eq in Hselected. subst name.
    apply missing_identity_is_exactly_absence in Hfresh. rewrite Hfresh. simpl.
    rewrite Nat.add_0_r. simpl. now rewrite Nat.compare_refl.
  - destruct (K.first_identity name (map binder_identity inner)) as [position|] eqn:Hinner.
    + pose proof (K.first_identity_is_in_range _ _ _ Hinner) as Hbound.
      rewrite length_map in Hbound. simpl. apply Nat.compare_lt_iff in Hbound. now rewrite Hbound.
    + destruct (K.first_identity name (map binder_identity outer)) as [position|]; simpl; [|reflexivity].
      assert (Hgreater : (length inner + S position ?= length inner) = Gt)
        by (apply Nat.compare_gt_iff; lia).
      rewrite Hgreater. f_equal. lia.
Qed.

Inductive CaptureFreeReplacement (observe : AtomDependencies) (selected : Binding) (argument : Value)
  : Value -> Prop :=
| CaptureFreeAtom : forall literal, CaptureFreeReplacement observe selected argument (Atom literal)
| CaptureFreeBound : forall reference, CaptureFreeReplacement observe selected argument (Bound reference)
| CaptureFreeNode : forall label children,
    Forall (CaptureFreeReplacement observe selected argument) children ->
    CaptureFreeReplacement observe selected argument (Node label children)
| CaptureFreeBind : forall binders body,
    Forall (fun reference => binder_identity reference <> binder_identity selected /\
      ~ FreeDependency observe (binder_identity reference) argument) binders ->
    CaptureFreeReplacement observe selected argument body ->
    CaptureFreeReplacement observe selected argument (Bind binders body).

Lemma collect_transformed_children_preserves_order : forall (A : Type) (relation : A -> Obj -> Prop)
  (convert : A -> option Obj) transform children objects,
  Forall2 relation children objects ->
  (forall child object, In child children -> relation child object -> convert child = Some (transform object)) ->
  collect_objects (map convert children) = Some (map transform objects).
Proof.
  intros A relation convert transform children objects H. induction H; intros Hconvert; [reflexivity|].
  simpl. rewrite (Hconvert x y (or_introl eq_refl) H).
  assert (Htail : collect_objects (map convert l) = Some (map transform l')).
  { apply IHForall2. intros child object Hin Hrelation. apply Hconvert; [now right|exact Hrelation]. }
  now rewrite Htail.
Qed.

Theorem nominal_replacement_commutes_with_existing_moniker_instantiation :
  forall observe value selected argument argument_object inner outer body_object,
  encode_unary observe (unary_frames outer) argument = Some argument_object ->
  ~ In (binder_identity selected) (map binder_identity inner) ->
  (forall reference, In reference inner -> ~ FreeDependency observe (binder_identity reference) argument) ->
  CaptureFreeReplacement observe selected argument value ->
  encode_unary observe (unary_frames (inner ++ selected :: outer)) value = Some body_object ->
  encode_unary observe (unary_frames (inner ++ outer)) (replace_lexical selected argument value) =
    Some (M.instantiate (length inner) argument_object body_object).
Proof.
  intros observe value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction;
    intros selected argument argument_object inner outer body_object Hargument Hselected Hfresh Hcapture Hbody.
  - apply unary_encoding_is_exact in Hbody. inversion Hbody; subst. simpl.
    match goal with Hliteral : observe literal = Some [] |- _ => now rewrite Hliteral end.
  - rewrite unary_reference_encoding_is_exact in Hbody. inversion Hbody; subst body_object.
    rewrite selected_frame_removal_has_exact_reference_behavior; [|exact Hselected]. simpl.
    destruct (binder_identity reference =? binder_identity selected).
    + pose proof (frame_insertion_commutes_with_whole_value_shift observe argument [] inner outer) as Hshift.
      simpl in Hshift. rewrite Hshift, Hargument; [reflexivity|].
      intros name Hdependency. right. intros Hin. apply in_map_iff in Hin.
      destruct Hin as [item [<- Hin]]. exact (Hfresh item Hin Hdependency).
    + apply unary_reference_encoding_is_exact.
  - apply unary_encoding_is_exact in Hbody. inversion Hbody; subst. inversion Hcapture; subst.
    simpl. rewrite map_map.
    assert (Hchildren : collect_objects
      (map (fun child => encode_unary observe (unary_frames (inner ++ outer))
        (replace_lexical selected argument child)) children) =
      Some (map (M.instantiate (length inner) argument_object) objects)).
    { eapply collect_transformed_children_preserves_order; [eassumption|].
      intros child object Hin Hchild.
      eapply (proj1 (Forall_forall _ _) IH child Hin); eauto.
      - match goal with Hrows : Forall (CaptureFreeReplacement observe selected argument) children |- _ =>
          exact (proj1 (Forall_forall _ _) Hrows child Hin) end.
      - now apply unary_encoding_is_exact. }
    now rewrite Hchildren.
  - apply unary_encoding_is_exact in Hbody. inversion Hbody; subst. inversion Hcapture; subst.
    assert (Hreference : binder_identity reference <> binder_identity selected /\
      ~ FreeDependency observe (binder_identity reference) argument).
    { match goal with Hrefs : Forall _ [reference] |- _ => now inversion Hrefs end. }
    assert (Heq : (binder_identity selected =? binder_identity reference) = false)
      by (apply Nat.eqb_neq; intuition).
    simpl. unfold G.ordinary_member. simpl. rewrite Heq. simpl.
    assert (Hinner : ~ In (binder_identity selected) (map binder_identity (reference :: inner)))
      by (simpl; intuition).
    assert (Hfresh_inner : forall item, In item (reference :: inner) ->
      ~ FreeDependency observe (binder_identity item) argument).
    { intros item [<-|Hin]; [tauto|now apply Hfresh]. }
    assert (Hresult :
      encode_unary observe (unary_frames ((reference :: inner) ++ outer))
        (replace_lexical selected argument body) =
      Some (M.instantiate (length (reference :: inner)) argument_object object)).
    { eapply IH; eauto. now apply unary_encoding_is_exact. }
    simpl in Hresult. now rewrite Hresult.
Qed.

Theorem typed_replacement_rosters_establish_capture_safety :
  forall sorts contract literals observe value scope sort selected argument,
  RegisteredTyped sorts contract literals scope value sort -> In selected scope ->
  RegisteredTyped sorts contract literals (remove_binding selected scope) argument (binder_category selected) ->
  ClosedAtoms observe argument -> ReplacementRostersFit argument (remove_binding selected scope) value ->
  CaptureFreeReplacement observe selected argument value.
Proof.
  intros sorts contract literals observe value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction;
    intros scope sort selected argument Htyped Hselected Hargument Hclosed Hfits;
    inversion Htyped; subst.
  - constructor.
  - constructor.
  - constructor. apply Forall_forall. intros child Hin.
    match goal with Hchildren : Forall2 _ children _ |- _ =>
      destruct (ordered_child_typing_supplies_each_child_type _ _ _ _ _ child Hchildren Hin)
        as [child_sort Hchild] end.
    eapply (proj1 (Forall_forall _ _) IH child Hin); eauto.
    inversion Hfits; subst.
    match goal with Hrows : Forall (ReplacementRostersFit _ _) children |- _ =>
      exact (proj1 (Forall_forall _ _) Hrows child Hin) end.
  - assert (Hfresh : binder_identity reference <> binder_identity selected)
      by (eapply appended_binder_has_a_fresh_identity; eauto).
    assert (Hremove := remove_binding_preserves_a_fresh_extension selected scope reference Hfresh).
    assert (Hnew_scope : NoDup (map binder_identity (remove_binding selected scope ++ [reference]))).
    { rewrite <- Hremove. apply removing_a_binding_preserves_distinct_identities. assumption. }
    inversion Hfits; subst. constructor.
    + constructor; [split; [exact Hfresh|]|constructor].
      eapply a_typed_argument_is_fresh_for_a_new_scope_binder; eauto.
    + eapply IH; eauto.
      * apply in_or_app. now left.
      * rewrite Hremove. eapply registered_typing_preserves_weakening_with_fresh_local_binders; eauto.
        intros item Hin. apply in_or_app. now left.
      * now rewrite Hremove.
Qed.

Theorem registered_unary_beta_refines_existing_capture_avoiding_substitution :
  forall sorts contract literals observe scope selected body function_sort domain codomain argument
    argument_object body_object,
  RegisteredTyped sorts contract literals scope (Bind [selected] body) function_sort ->
  D.unary_view sorts function_sort 1 = Some (domain, codomain) ->
  RegisteredTyped sorts contract literals scope argument domain ->
  ReplacementRostersFit argument scope body ->
  encode_unary observe (unary_frames (rev scope)) argument = Some argument_object ->
  encode_unary observe (unary_frames (selected :: rev scope)) body = Some body_object ->
  RegisteredTyped sorts contract literals scope (replace_lexical selected argument body) codomain /\
  encode_unary observe (unary_frames (rev scope)) (replace_lexical selected argument body) =
    Some (odbeta argument_object body_object).
Proof.
  intros sorts contract literals observe scope selected body function_sort domain codomain argument
    argument_object body_object Hfunction Hview Hargument Hfits Hargument_encoding Hbody_encoding.
  split.
  - eapply registered_nominal_beta_preserves_the_declared_codomain; eauto.
  - inversion Hfunction; subst.
    match goal with Hother : D.unary_view _ _ _ = _ |- _ =>
      rewrite Hview in Hother; inversion Hother; subst end.
    assert (Hremove : remove_binding selected (scope ++ [selected]) = scope)
      by (apply removing_the_selected_last_binder_recovers_the_outer_scope; assumption).
    assert (Hcapture : CaptureFreeReplacement observe selected argument body).
    { eapply typed_replacement_rosters_establish_capture_safety; eauto.
      - apply in_or_app. right. now left.
      - now rewrite Hremove.
      - eapply successful_unary_encoding_certifies_closed_atom_payloads; eauto.
      - now rewrite Hremove. }
    pose proof (nominal_replacement_commutes_with_existing_moniker_instantiation observe body selected
      argument argument_object [] (rev scope) body_object Hargument_encoding) as Hbridge.
    simpl in Hbridge. rewrite Hbridge; [|tauto|intros; contradiction|exact Hcapture|exact Hbody_encoding].
    f_equal. apply M.instantiation_is_debruijn_substitution.
Qed.

Theorem lexical_replacement_fixes_values_without_selected_dependency : forall observe value selected argument,
  ~ FreeDependency observe (binder_identity selected) value ->
  replace_lexical selected argument value = value.
Proof.
  intros observe value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction; intros selected argument Hfresh; simpl.
  - reflexivity.
  - destruct (binder_identity reference =? binder_identity selected) eqn:Heq; [|reflexivity].
    exfalso. apply Hfresh. constructor. apply Nat.eqb_eq in Heq. congruence.
  - f_equal. replace children with (map (fun child => child) children) at 2 by apply map_id.
    apply map_ext_in. intros child Hin. apply (proj1 (Forall_forall _ _) IH child Hin).
    intros Hdependency. apply Hfresh. econstructor; eauto.
  - destruct (G.ordinary_member (binder_identity selected) (map binder_identity binders)) eqn:Hmember;
      [reflexivity|]. f_equal. apply IH. intros Hdependency. apply Hfresh. constructor; [|exact Hdependency].
    intros Hin. apply G.ordinary_member_exact in Hin. congruence.
Qed.

Theorem ordered_capture_free_replacements_obey_substitution_composition :
  forall observe value first first_argument second second_argument,
  binder_identity first <> binder_identity second ->
  check_fresh observe (binder_identity first) second_argument = true ->
  CaptureFreeReplacement observe first first_argument value ->
  CaptureFreeReplacement observe second second_argument value ->
  replace_lexical second second_argument (replace_lexical first first_argument value) =
  replace_lexical first (replace_lexical second second_argument first_argument)
    (replace_lexical second second_argument value).
Proof.
  intros observe value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction;
    intros first first_argument second second_argument Hdistinct Hfresh Hfirst Hsecond; simpl.
  - reflexivity.
  - destruct (binder_identity reference =? binder_identity first) eqn:Hreference_first.
    + apply Nat.eqb_eq in Hreference_first.
      assert (Hreference_second : (binder_identity reference =? binder_identity second) = false)
        by (apply Nat.eqb_neq; congruence).
      rewrite Hreference_second. simpl. rewrite Hreference_first, Nat.eqb_refl. reflexivity.
    + destruct (binder_identity reference =? binder_identity second) eqn:Hreference_second.
      * simpl. rewrite Hreference_second. symmetry.
        apply lexical_replacement_fixes_values_without_selected_dependency with (observe := observe).
        apply checked_freshness_requires_complete_observation in Hfresh. tauto.
      * simpl. now rewrite Hreference_first, Hreference_second.
  - simpl. f_equal. rewrite !map_map. apply map_ext_in. intros child Hin.
    eapply (proj1 (Forall_forall _ _) IH child Hin); eauto.
    + inversion Hfirst; subst.
      match goal with Hrows : Forall (CaptureFreeReplacement observe first first_argument) children |- _ =>
        exact (proj1 (Forall_forall _ _) Hrows child Hin) end.
    + inversion Hsecond; subst.
      match goal with Hrows : Forall (CaptureFreeReplacement observe second second_argument) children |- _ =>
        exact (proj1 (Forall_forall _ _) Hrows child Hin) end.
  - inversion Hfirst; subst. inversion Hsecond; subst.
    assert (Hfirst_absent : G.ordinary_member (binder_identity first) (map binder_identity binders) = false).
    { destruct (G.ordinary_member (binder_identity first) (map binder_identity binders)) eqn:Hmember;
        [|reflexivity].
      apply G.ordinary_member_exact in Hmember. apply in_map_iff in Hmember.
      destruct Hmember as [reference [Heq Hin]].
      match goal with Hrows : Forall (fun _ => _ <> binder_identity first /\ _) binders |- _ =>
        pose proof (proj1 (Forall_forall _ _) Hrows reference Hin) as Hreference end.
      exfalso. exact (proj1 Hreference Heq). }
    assert (Hsecond_absent : G.ordinary_member (binder_identity second) (map binder_identity binders) = false).
    { destruct (G.ordinary_member (binder_identity second) (map binder_identity binders)) eqn:Hmember;
        [|reflexivity].
      apply G.ordinary_member_exact in Hmember. apply in_map_iff in Hmember.
      destruct Hmember as [reference [Heq Hin]].
      match goal with Hrows : Forall (fun _ => _ <> binder_identity second /\ _) binders |- _ =>
        pose proof (proj1 (Forall_forall _ _) Hrows reference Hin) as Hreference end.
      exfalso. exact (proj1 Hreference Heq). }
    rewrite Hfirst_absent, Hsecond_absent. simpl. rewrite Hfirst_absent, Hsecond_absent.
    f_equal. eapply IH; eauto.
Qed.

Lemma one_child_dependency_is_exact : forall observe name label child,
  FreeDependency observe name (Node label [child]) <-> FreeDependency observe name child.
Proof.
  intros. split.
  - intros H. inversion H; subst. simpl in H2. destruct H2 as [<-|[]]. assumption.
  - intros H. econstructor; [now left|exact H].
Qed.

Lemma two_child_dependency_is_exact : forall observe name label left right,
  FreeDependency observe name (Node label [left; right]) <->
  FreeDependency observe name left \/ FreeDependency observe name right.
Proof.
  intros. split.
  - intros H. inversion H; subst. simpl in H2. destruct H2 as [<-|[<-|[]]]; auto.
  - intros [H|H]; econstructor; [now left|exact H|right; now left|exact H].
Qed.

Lemma singleton_binder_dependency_is_exact : forall observe name reference body,
  FreeDependency observe name (Bind [reference] body) <->
  name <> binder_identity reference /\ FreeDependency observe name body.
Proof.
  intros. split.
  - intros H. inversion H; subst. simpl in *. intuition.
  - intros [Hfresh Hbody]. constructor; [simpl; intuition|exact Hbody].
Qed.

Definition extrusion_before parallel constructor reference ambient body :=
  Node parallel [ambient; Node constructor [Bind [reference] body]].

Definition extrusion_after parallel constructor reference ambient body :=
  Node constructor [Bind [reference] (Node parallel [ambient; body])].

Theorem scope_extrusion_preserves_dependencies_exactly_when_fresh :
  forall observe parallel constructor reference ambient body,
  (forall name,
    FreeDependency observe name (extrusion_before parallel constructor reference ambient body) <->
    FreeDependency observe name (extrusion_after parallel constructor reference ambient body)) <->
  ~ FreeDependency observe (binder_identity reference) ambient.
Proof.
  intros observe parallel constructor reference ambient body.
  unfold extrusion_before, extrusion_after. split.
  - intros Hequivalent Hambient.
    specialize (Hequivalent (binder_identity reference)).
    rewrite two_child_dependency_is_exact, !one_child_dependency_is_exact,
      !singleton_binder_dependency_is_exact, two_child_dependency_is_exact in Hequivalent. tauto.
  - intros Hfresh name.
    rewrite two_child_dependency_is_exact, !one_child_dependency_is_exact,
      !singleton_binder_dependency_is_exact, two_child_dependency_is_exact.
    destruct (name =? binder_identity reference) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst name. tauto.
    + apply Nat.eqb_neq in Heq. tauto.
Qed.

Theorem checked_scope_extrusion_requires_complete_freshness :
  forall observe parallel constructor reference ambient body,
  (FullyObserved observe ambient /\ FullyObserved observe body /\ forall name,
    FreeDependency observe name (extrusion_before parallel constructor reference ambient body) <->
    FreeDependency observe name (extrusion_after parallel constructor reference ambient body)) <->
  check_fresh observe (binder_identity reference) ambient = true /\ FullyObserved observe body.
Proof.
  intros. rewrite scope_extrusion_preserves_dependencies_exactly_when_fresh,
    checked_freshness_requires_complete_observation. tauto.
Qed.

Theorem context_allowance_proves_the_explicit_scope_extrusion_condition :
  forall observe entry reference ambient,
  check_dependency_bound observe entry ambient = true ->
  ~ In (binder_identity reference) (permitted_dependencies entry) ->
  check_fresh observe (binder_identity reference) ambient = true.
Proof.
  intros observe entry reference ambient Hallowed Hnew.
  apply dependency_allowance_check_is_exact in Hallowed.
  apply checked_freshness_requires_complete_observation. destruct Hallowed as [Hobserved Hallowed].
  split; [exact Hobserved|]. intros Hfree. apply Hnew. now apply Hallowed.
Qed.

Theorem a_reverse_scope_extrusion_match_cannot_capture_ambient_dependencies :
  forall observe entry reference ambient,
  ~ In (binder_identity reference) (permitted_dependencies entry) ->
  FreeDependency observe (binder_identity reference) ambient ->
  check_dependency_bound observe entry ambient = false.
Proof. intros. eapply reverse_capture_refuses_the_dependency_assignment; eauto. Qed.

Lemma bound_dependency_is_exact : forall observe name reference,
  FreeDependency observe name (Bound reference) <-> name = binder_identity reference.
Proof. intros. split; intros H; [now inversion H|now constructor]. Qed.

Lemma node_dependency_is_exact : forall observe name label children,
  FreeDependency observe name (Node label children) <->
  exists child, In child children /\ FreeDependency observe name child.
Proof. intros. split; [intros H; inversion H; subst; eauto|intros [? [? ?]]; econstructor; eauto]. Qed.

Lemma binder_dependency_is_exact : forall observe name binders body,
  FreeDependency observe name (Bind binders body) <->
  ~ In name (map binder_identity binders) /\ FreeDependency observe name body.
Proof. intros. split; [intros H; inversion H; subst; auto|intros [? ?]; constructor; assumption]. Qed.

Lemma closed_atom_has_no_dependencies : forall observe literal name,
  observe literal = Some [] -> ~ FreeDependency observe name (Atom literal).
Proof.
  intros observe literal name Hclosed Hfree. inversion Hfree; subst.
  match goal with Hnames : observe literal = Some _ |- _ =>
    rewrite Hclosed in Hnames; inversion Hnames; subst end. contradiction.
Qed.

Theorem capture_free_replacement_has_exact_dependency_support :
  forall observe value selected argument name,
  ClosedAtoms observe value -> CaptureFreeReplacement observe selected argument value ->
  (FreeDependency observe name (replace_lexical selected argument value) <->
   (name <> binder_identity selected /\ FreeDependency observe name value) \/
   (FreeDependency observe (binder_identity selected) value /\ FreeDependency observe name argument)).
Proof.
  intros observe value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction; intros selected argument name Hclosed Hcapture.
  - inversion Hclosed; subst. simpl.
    assert (Hname : ~ FreeDependency observe name (Atom literal))
      by (apply closed_atom_has_no_dependencies; assumption).
    assert (Hselected : ~ FreeDependency observe (binder_identity selected) (Atom literal))
      by (apply closed_atom_has_no_dependencies; assumption). tauto.
  - simpl. rewrite !bound_dependency_is_exact.
    destruct (binder_identity reference =? binder_identity selected) eqn:Heq.
    + apply Nat.eqb_eq in Heq. rewrite Heq. tauto.
    + apply Nat.eqb_neq in Heq. rewrite bound_dependency_is_exact. intuition congruence.
  - inversion Hclosed; subst. inversion Hcapture; subst. simpl.
    rewrite !node_dependency_is_exact.
    assert (Hchild : forall child, In child children ->
      (FreeDependency observe name (replace_lexical selected argument child) <->
      (name <> binder_identity selected /\ FreeDependency observe name child) \/
      (FreeDependency observe (binder_identity selected) child /\ FreeDependency observe name argument))).
    { intros child Hin. apply (proj1 (Forall_forall _ _) IH child Hin).
      - match goal with Hrows : Forall (ClosedAtoms observe) children |- _ =>
          exact (proj1 (Forall_forall _ _) Hrows child Hin) end.
      - match goal with Hrows : Forall (CaptureFreeReplacement observe selected argument) children |- _ =>
          exact (proj1 (Forall_forall _ _) Hrows child Hin) end. }
    split.
    + intros [changed [Hin Hfree]]. apply in_map_iff in Hin. destruct Hin as [child [<- Hin]].
      apply (Hchild child Hin) in Hfree. destruct Hfree as [[Hneq Hfree]|[Hselected Hargument]].
      * left. split; [exact Hneq|exists child; auto].
      * right. split; [exists child; auto|exact Hargument].
    + intros [[Hneq [child [Hin Hfree]]]|[[child [Hin Hselected]] Hargument]];
        exists (replace_lexical selected argument child); split; [now apply in_map| |now apply in_map|];
        apply (Hchild child Hin); auto.
  - inversion Hclosed; subst. inversion Hcapture; subst.
    assert (Hselected_absent : ~ In (binder_identity selected) (map binder_identity binders)).
    { intros Hin. apply in_map_iff in Hin. destruct Hin as [reference [Heq Hin]].
      match goal with Hrows : Forall _ binders |- _ =>
        pose proof (proj1 (Forall_forall _ _) Hrows reference Hin) as Hreference end.
      exact (proj1 Hreference Heq). }
    assert (Hargument_fresh : FreeDependency observe name argument ->
      ~ In name (map binder_identity binders)).
    { intros Hfree Hin. apply in_map_iff in Hin. destruct Hin as [reference [Heq Hin]].
      match goal with Hrows : Forall _ binders |- _ =>
        pose proof (proj1 (Forall_forall _ _) Hrows reference Hin) as Hreference end.
      apply (proj2 Hreference). now rewrite Heq. }
    assert (Hmember : G.ordinary_member (binder_identity selected) (map binder_identity binders) = false).
    { destruct (G.ordinary_member _ _) eqn:Hmember; [|reflexivity].
      apply G.ordinary_member_exact in Hmember. contradiction. }
    simpl. rewrite Hmember, !binder_dependency_is_exact.
    rewrite IH; [|assumption|assumption]. intuition.
Qed.

Lemma closed_atoms_have_complete_support_observation : forall observe value,
  ClosedAtoms observe value -> FullyObserved observe value.
Proof.
  intros observe value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction; intros Hclosed; inversion Hclosed; subst.
  - econstructor; eauto.
  - constructor.
  - constructor. apply Forall_forall. intros child Hin.
    apply (proj1 (Forall_forall _ _) IH child Hin).
    match goal with Hrows : Forall (ClosedAtoms observe) children |- _ =>
      exact (proj1 (Forall_forall _ _) Hrows child Hin) end.
  - constructor. now apply IH.
Qed.

Theorem lexical_replacement_retains_complete_support_observation : forall observe value selected argument,
  FullyObserved observe value -> FullyObserved observe argument ->
  FullyObserved observe (replace_lexical selected argument value).
Proof.
  intros observe value.
  induction value as [literal|reference|label children IH|binders body IH]
    using Value_deep_induction; intros selected argument Hvalue Hargument; simpl.
  - exact Hvalue.
  - destruct (binder_identity reference =? binder_identity selected); auto.
  - constructor. apply Forall_forall. intros result Hin. apply in_map_iff in Hin.
    destruct Hin as [child [<- Hin]]. apply (proj1 (Forall_forall _ _) IH child Hin); [|exact Hargument].
    inversion Hvalue; subst.
    match goal with Hrows : Forall (FullyObserved observe) children |- _ =>
      exact (proj1 (Forall_forall _ _) Hrows child Hin) end.
  - destruct (G.ordinary_member (binder_identity selected) (map binder_identity binders)); [exact Hvalue|].
    constructor. apply IH; [now inversion Hvalue|exact Hargument].
Qed.

Theorem checked_replacement_preserves_the_original_dependency_allowance :
  forall observe entry value selected argument,
  ClosedAtoms observe value -> CaptureFreeReplacement observe selected argument value ->
  check_dependency_bound observe entry argument = true ->
  (forall name, FreeDependency observe name value ->
    name = binder_identity selected \/ In name (permitted_dependencies entry)) ->
  check_dependency_bound observe entry (replace_lexical selected argument value) = true.
Proof.
  intros observe entry value selected argument Hclosed Hcapture Hargument Hallowed.
  apply dependency_allowance_check_is_exact in Hargument. destruct Hargument as [Hobserved Hargument].
  apply dependency_allowance_check_is_exact. split.
  - apply lexical_replacement_retains_complete_support_observation;
      [now apply closed_atoms_have_complete_support_observation|exact Hobserved].
  - intros name Hfree. apply capture_free_replacement_has_exact_dependency_support in Hfree; auto.
    destruct Hfree as [[Hdistinct Hfree]|[_ Hfree]].
    + destruct (Hallowed name Hfree); congruence.
    + now apply Hargument.
Qed.

Theorem checked_substitution_preserves_type_and_dependency_allowance :
  forall sorts contract literals observe entry scope value selected argument,
  RegisteredTyped sorts contract literals scope value (entry_sort entry) -> In selected scope ->
  RegisteredTyped sorts contract literals (remove_binding selected scope) argument (binder_category selected) ->
  ClosedAtoms observe value -> ClosedAtoms observe argument ->
  ReplacementRostersFit argument (remove_binding selected scope) value ->
  check_dependency_bound observe entry argument = true ->
  (forall name, FreeDependency observe name value ->
    name = binder_identity selected \/ In name (permitted_dependencies entry)) ->
  RegisteredTyped sorts contract literals (remove_binding selected scope)
    (replace_lexical selected argument value) (entry_sort entry) /\
  check_dependency_bound observe entry (replace_lexical selected argument value) = true.
Proof.
  intros. split.
  - eapply registered_substitution_preserves_the_exact_result_sort; eauto.
  - eapply checked_replacement_preserves_the_original_dependency_allowance; eauto.
    eapply typed_replacement_rosters_establish_capture_safety; eauto.
Qed.

End TypedRewriteContext.
