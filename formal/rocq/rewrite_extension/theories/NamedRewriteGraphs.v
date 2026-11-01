From Stdlib Require Import List Bool PeanoNat Lia Sorting.Permutation.
Import ListNotations.

Module NamedRewriteGraphs.

Record Declaration := declaration {
  graph_name : nat;
  endpoint_name : nat
}.

Definition lookup name declarations :=
  find (fun item => Nat.eqb name (graph_name item)) declarations.

Lemma lookup_has_exact_declaration : forall name declarations item,
  lookup name declarations = Some item ->
  In item declarations /\ graph_name item = name.
Proof.
  intros name declarations item H.
  apply find_some in H. destruct H as [Hin Hname].
  apply Nat.eqb_eq in Hname. auto.
Qed.

Lemma distinct_names_identify_declaration : forall declarations left right,
  NoDup (map graph_name declarations) ->
  In left declarations -> In right declarations ->
  graph_name left = graph_name right -> left = right.
Proof.
  induction declarations as [|head tail IH]; intros left right Hdistinct Hleft Hright Hname.
  - contradiction.
  - inversion Hdistinct as [|? ? Habsent Htail]; subst.
    destruct Hleft as [<-|Hleft]; destruct Hright as [<-|Hright]; auto.
    + exfalso. apply Habsent. rewrite Hname. now apply in_map.
    + exfalso. apply Habsent. rewrite <- Hname. now apply in_map.
Qed.

Lemma lookup_finds_unique_declaration : forall declarations item,
  NoDup (map graph_name declarations) -> In item declarations ->
  lookup (graph_name item) declarations = Some item.
Proof.
  intros declarations item Hdistinct Hin.
  destruct (lookup (graph_name item) declarations) as [found|] eqn:Hlookup.
  - apply lookup_has_exact_declaration in Hlookup.
    destruct Hlookup as [Hfound Hname].
    f_equal. eapply distinct_names_identify_declaration; eauto.
  - unfold lookup in Hlookup.
    apply find_none with (x := item) in Hlookup; [|exact Hin].
    now rewrite Nat.eqb_refl in Hlookup.
Qed.

Definition ordinary_member name ordinary := existsb (Nat.eqb name) ordinary.

Lemma ordinary_member_exact : forall name ordinary,
  ordinary_member name ordinary = true <-> In name ordinary.
Proof.
  intros. unfold ordinary_member. rewrite existsb_exists. split.
  - intros [other [Hin Heq]]. apply Nat.eqb_eq in Heq. now subst other.
  - intros Hin. exists name. now rewrite Nat.eqb_refl.
Qed.

Fixpoint chase fuel ordinary declarations name : option (nat * nat) :=
  match fuel with
  | 0 => None
  | S rest =>
      if ordinary_member name ordinary then Some (name, 0)
      else match lookup name declarations with
      | None => None
      | Some item =>
          option_map (fun result => (fst result, S (snd result)))
            (chase rest ordinary declarations (endpoint_name item))
      end
  end.

Inductive Rooted ordinary declarations : nat -> nat -> nat -> Prop :=
| RootedOrdinary : forall name,
    In name ordinary -> Rooted ordinary declarations name name 0
| RootedGraph : forall item root rank,
    ~ In (graph_name item) ordinary -> In item declarations ->
    Rooted ordinary declarations (endpoint_name item) root rank ->
    Rooted ordinary declarations (graph_name item) root (S rank).

Theorem chase_has_independent_rooted_meaning : forall fuel ordinary declarations name root rank,
  chase fuel ordinary declarations name = Some (root, rank) ->
  Rooted ordinary declarations name root rank.
Proof.
  induction fuel as [|fuel IH]; intros ordinary declarations name root rank Hchase;
    simpl in Hchase; [discriminate|].
  destruct (ordinary_member name ordinary) eqn:Hordinary.
  - inversion Hchase; subst. constructor. now apply ordinary_member_exact.
  - destruct (lookup name declarations) as [item|] eqn:Hlookup; [|discriminate].
    destruct (chase fuel ordinary declarations (endpoint_name item)) as [[found depth]|] eqn:Htail;
      simpl in Hchase; [|discriminate].
    inversion Hchase; subst.
    apply lookup_has_exact_declaration in Hlookup. destruct Hlookup as [Hin Hname].
    rewrite <- Hname. econstructor; [|exact Hin|eapply IH; exact Htail].
    intros Hbad. rewrite Hname in Hbad. apply ordinary_member_exact in Hbad. congruence.
Qed.

Theorem sufficient_fuel_resolves_every_rooted_declaration :
  forall ordinary declarations name root rank,
  Rooted ordinary declarations name root rank ->
  NoDup (map graph_name declarations) ->
  forall fuel, rank < fuel -> chase fuel ordinary declarations name = Some (root, rank).
Proof.
  intros ordinary declarations name root rank Hrooted.
  induction Hrooted; intros Hdistinct fuel Hfuel; destruct fuel; [lia| |lia|]; simpl.
  - apply ordinary_member_exact in H. now rewrite H.
  - assert (Hordinary : ordinary_member (graph_name item) ordinary = false).
    { destruct (ordinary_member (graph_name item) ordinary) eqn:Hmember; [|reflexivity].
      apply ordinary_member_exact in Hmember. contradiction. }
    rewrite Hordinary, (lookup_finds_unique_declaration declarations item Hdistinct H0).
    rewrite IHHrooted; [reflexivity|exact Hdistinct|lia].
Qed.

Theorem rooted_result_is_unique : forall ordinary declarations name root rank other depth,
  NoDup (map graph_name declarations) ->
  Rooted ordinary declarations name root rank ->
  Rooted ordinary declarations name other depth -> root = other /\ rank = depth.
Proof.
  intros ordinary declarations name root rank other depth Hdistinct Hleft Hright.
  pose proof (sufficient_fuel_resolves_every_rooted_declaration _ _ _ _ _ Hleft Hdistinct
    (S (rank + depth))) as Hfirst.
  pose proof (sufficient_fuel_resolves_every_rooted_declaration _ _ _ _ _ Hright Hdistinct
    (S (rank + depth))) as Hsecond.
  assert (rank < S (rank + depth)) by lia.
  assert (depth < S (rank + depth)) by lia.
  specialize (Hfirst H). specialize (Hsecond H0). rewrite Hfirst in Hsecond.
  inversion Hsecond. auto.
Qed.

Theorem closed_parent_cycle_never_resolves : forall fuel ordinary declarations cycle name,
  (forall member, In member cycle -> ~ In member ordinary) ->
  (forall item, In item declarations -> In (graph_name item) cycle -> In (endpoint_name item) cycle) ->
  In name cycle -> chase fuel ordinary declarations name = None.
Proof.
  induction fuel as [|fuel IH]; intros ordinary declarations cycle name Hdisjoint Hclosed Hin;
    simpl; [reflexivity|].
  destruct (ordinary_member name ordinary) eqn:Hordinary.
  - apply ordinary_member_exact in Hordinary. exfalso. now apply (Hdisjoint name Hin).
  - destruct (lookup name declarations) as [item|] eqn:Hlookup; [|reflexivity].
    apply lookup_has_exact_declaration in Hlookup. destruct Hlookup as [Hitem Hname].
    rewrite (IH ordinary declarations cycle (endpoint_name item)); auto.
    apply Hclosed; auto. now rewrite Hname.
Qed.

Definition alias_candidates endpoint declarations :=
  filter (fun item => Nat.eqb endpoint (endpoint_name item)) declarations.

Definition resolve_alias endpoint declarations :=
  match alias_candidates endpoint declarations with
  | [item] => Some (graph_name item)
  | _ => None
  end.

Theorem alias_requires_exactly_one_occurrence : forall endpoint declarations name,
  resolve_alias endpoint declarations = Some name <->
  exists item, alias_candidates endpoint declarations = [item] /\ graph_name item = name.
Proof.
  intros. unfold resolve_alias. destruct (alias_candidates endpoint declarations) as [|first rest];
    [split; [discriminate|intros [? [H _]]; discriminate]|].
  destruct rest as [|second tail].
  - split.
    + intros H. inversion H; subst. exists first. auto.
    + intros [item [Hlist Hname]]. inversion Hlist; subst. reflexivity.
  - split; [discriminate|intros [? [H _]]; discriminate].
Qed.

Theorem alias_keeps_the_declared_endpoint : forall endpoint declarations name,
  resolve_alias endpoint declarations = Some name ->
  exists item, In item declarations /\ graph_name item = name /\ endpoint_name item = endpoint.
Proof.
  intros endpoint declarations name H.
  apply alias_requires_exactly_one_occurrence in H. destruct H as [item [Hitems Hname]].
  assert (Hin : In item (alias_candidates endpoint declarations)) by (rewrite Hitems; simpl; auto).
  unfold alias_candidates in Hin. apply filter_In in Hin. destruct Hin as [Hin Hendpoint].
  apply Nat.eqb_eq in Hendpoint. exists item. auto.
Qed.

Theorem distinct_named_graphs_do_not_make_an_implicit_alias : forall root left right,
  left <> right ->
  resolve_alias root [declaration left root; declaration right root] = None.
Proof. intros. unfold resolve_alias, alias_candidates. simpl. now rewrite Nat.eqb_refl. Qed.

Theorem duplicate_alias_occurrences_are_not_collapsed : forall root name,
  resolve_alias root [declaration name root; declaration name root] = None.
Proof. intros. unfold resolve_alias, alias_candidates. simpl. now rewrite Nat.eqb_refl. Qed.

Lemma rooted_chain_has_distinct_declared_names : forall ordinary declarations name root rank,
  Rooted ordinary declarations name root rank ->
  NoDup (map graph_name declarations) ->
  exists names, NoDup names /\ length names = rank /\
    incl names (map graph_name declarations) /\
    (forall member, In member names -> exists depth,
      0 < depth /\ depth <= rank /\ Rooted ordinary declarations member root depth).
Proof.
  intros ordinary declarations name root rank Hrooted.
  induction Hrooted; intros Hdistinct.
  - exists []. split; [constructor|]. split; [reflexivity|]. split.
    + intros member Hin. contradiction.
    + intros member Hin. contradiction.
  - destruct (IHHrooted Hdistinct) as [names [Hnames [Hlength [Hincluded Hdepths]]]].
    assert (Hcurrent : Rooted ordinary declarations (graph_name item) root (S rank)).
    { econstructor; eauto. }
    assert (Habsent : ~ In (graph_name item) names).
    { intros Hin. destruct (Hdepths _ Hin) as [depth [Hpositive [Hbound Hmember]]].
      destruct (rooted_result_is_unique _ _ _ _ _ _ _ Hdistinct Hcurrent Hmember).
      lia. }
    exists (graph_name item :: names). split; [now constructor|]. split.
    + simpl. now rewrite Hlength.
    + split.
      * intros member Hin. destruct Hin as [<-|Hin].
        -- now apply in_map.
        -- now apply Hincluded.
      * intros member Hin. destruct Hin as [<-|Hin].
        -- exists (S rank). repeat split; try lia; assumption.
        -- destruct (Hdepths _ Hin) as [depth [Hpositive [Hbound Hmember]]].
           exists depth. repeat split; try lia; assumption.
Qed.

Theorem every_rooted_chain_fits_the_declaration_roster :
  forall ordinary declarations name root rank,
  Rooted ordinary declarations name root rank ->
  NoDup (map graph_name declarations) -> rank <= length declarations.
Proof.
  intros ordinary declarations name root rank Hrooted Hdistinct.
  destruct (rooted_chain_has_distinct_declared_names _ _ _ _ _ Hrooted Hdistinct)
    as [names [Hnames [Hlength [Hincluded _]]]].
  pose proof (NoDup_incl_length Hnames Hincluded).
  rewrite length_map in H. now rewrite Hlength in H.
Qed.

Definition resolve_root ordinary declarations name :=
  chase (S (length declarations)) ordinary declarations name.

Theorem bounded_resolution_is_exact : forall ordinary declarations name root rank,
  NoDup (map graph_name declarations) ->
  (resolve_root ordinary declarations name = Some (root, rank) <->
   Rooted ordinary declarations name root rank).
Proof.
  intros ordinary declarations name root rank Hdistinct. split.
  - apply chase_has_independent_rooted_meaning.
  - intros Hrooted. unfold resolve_root.
    eapply sufficient_fuel_resolves_every_rooted_declaration; eauto.
    pose proof (every_rooted_chain_fits_the_declaration_roster _ _ _ _ _ Hrooted Hdistinct).
    lia.
Qed.

Lemma rooted_meaning_preserves_graph_permutation : forall ordinary declarations other name root rank,
  Permutation declarations other ->
  Rooted ordinary declarations name root rank ->
  Rooted ordinary other name root rank.
Proof.
  intros ordinary declarations other name root rank Hpermutation Hrooted.
  induction Hrooted; constructor; eauto using Permutation_in.
Qed.

Theorem graph_order_does_not_change_root_or_rank : forall ordinary declarations other name,
  NoDup (map graph_name declarations) -> Permutation declarations other ->
  resolve_root ordinary declarations name = resolve_root ordinary other name.
Proof.
  intros ordinary declarations other name Hdistinct Hpermutation.
  assert (Hother : NoDup (map graph_name other)).
  { eapply Permutation_NoDup; [apply Permutation_map; exact Hpermutation|exact Hdistinct]. }
  destruct (resolve_root ordinary declarations name) as [[root rank]|] eqn:Hleft.
  - apply bounded_resolution_is_exact in Hleft; [|exact Hdistinct].
    symmetry. apply bounded_resolution_is_exact; [exact Hother|].
    eapply rooted_meaning_preserves_graph_permutation; eauto.
  - destruct (resolve_root ordinary other name) as [[root rank]|] eqn:Hright; [|reflexivity].
    apply bounded_resolution_is_exact in Hright; [|exact Hother].
    assert (Hrooted : Rooted ordinary declarations name root rank).
    { exact (rooted_meaning_preserves_graph_permutation ordinary other declarations name root rank
        (Permutation_sym Hpermutation) Hright). }
    apply bounded_resolution_is_exact in Hrooted; [|exact Hdistinct]. congruence.
Qed.

Fixpoint unique_names names :=
  match names with
  | [] => true
  | name :: rest => negb (ordinary_member name rest) && unique_names rest
  end.

Lemma unique_names_exact : forall names,
  unique_names names = true <-> NoDup names.
Proof.
  induction names as [|name rest IH]; simpl.
  - split; intros; constructor.
  - rewrite andb_true_iff, negb_true_iff, IH.
    assert (Habsent : ordinary_member name rest = false <-> ~ In name rest).
    { split.
      - intros Hmember Hin. apply ordinary_member_exact in Hin. congruence.
      - intros Hnone. destruct (ordinary_member name rest) eqn:Hmember; auto.
        apply ordinary_member_exact in Hmember. contradiction. }
    rewrite Habsent. split; [intros [Hnone Hdistinct]; now constructor|].
    intros H. now inversion H.
Qed.

Definition disjoint_names ordinary declarations :=
  forall item, In item declarations -> ~ In (graph_name item) ordinary.

Definition namespace_valid ordinary declarations :=
  unique_names ordinary && unique_names (map graph_name declarations) &&
  forallb (fun item => negb (ordinary_member (graph_name item) ordinary)) declarations.

Lemma namespace_valid_exact : forall ordinary declarations,
  namespace_valid ordinary declarations = true <->
  NoDup ordinary /\ NoDup (map graph_name declarations) /\ disjoint_names ordinary declarations.
Proof.
  intros. unfold namespace_valid, disjoint_names.
  rewrite !andb_true_iff, !unique_names_exact, forallb_forall.
  split.
  - intros [[Hordinary Hgraphs] Hdisjoint]. repeat split; auto.
    intros item Hin Hbad. specialize (Hdisjoint item Hin).
    apply ordinary_member_exact in Hbad. now rewrite Hbad in Hdisjoint.
  - intros [Hordinary [Hgraphs Hdisjoint]]. split; [auto|].
    intros item Hin. destruct (ordinary_member (graph_name item) ordinary) eqn:Hmember; auto.
    apply ordinary_member_exact in Hmember. exfalso. exact (Hdisjoint item Hin Hmember).
Qed.

Lemma rooted_endpoint_is_ordinary : forall ordinary declarations name root rank,
  Rooted ordinary declarations name root rank -> In root ordinary.
Proof. intros ordinary declarations name root rank H. induction H; assumption. Qed.

Definition all_graphs_at_root ordinary declarations root :=
  forallb (fun item =>
    match resolve_root ordinary declarations (graph_name item) with
    | Some (found, rank) => Nat.eqb found root && negb (Nat.eqb rank 0)
    | None => false
    end) declarations.

Lemma all_graphs_at_root_exact : forall ordinary declarations root,
  NoDup (map graph_name declarations) ->
  (all_graphs_at_root ordinary declarations root = true <->
   forall item, In item declarations -> exists rank,
     0 < rank /\ Rooted ordinary declarations (graph_name item) root rank).
Proof.
  intros ordinary declarations root Hdistinct. unfold all_graphs_at_root.
  rewrite forallb_forall. split.
  - intros H item Hin. specialize (H item Hin).
    destruct (resolve_root ordinary declarations (graph_name item)) as [[found rank]|] eqn:Hroot;
      [|discriminate].
    apply andb_true_iff in H. destruct H as [Heq Hpositive].
    apply Nat.eqb_eq in Heq. subst found. apply negb_true_iff in Hpositive.
    apply Nat.eqb_neq in Hpositive. exists rank. split; [lia|].
    now apply bounded_resolution_is_exact.
  - intros H item Hin. destruct (H item Hin) as [rank [Hpositive Hroot]].
    apply bounded_resolution_is_exact in Hroot; [|exact Hdistinct].
    rewrite Hroot, Nat.eqb_refl. simpl. apply negb_true_iff, Nat.eqb_neq. lia.
Qed.

Definition select_root ordinary declarations : option (option nat) :=
  match declarations with
  | [] => Some None
  | first :: _ =>
      match resolve_root ordinary declarations (graph_name first) with
      | Some (root, _) =>
          if all_graphs_at_root ordinary declarations root
          then Some (Some root) else None
      | None => None
      end
  end.

Definition CommonRoot ordinary declarations selected :=
  match selected with
  | None => declarations = []
  | Some root => declarations <> [] /\ In root ordinary /\
      forall item, In item declarations -> exists rank,
        0 < rank /\ Rooted ordinary declarations (graph_name item) root rank
  end.

Theorem selected_root_is_exact : forall ordinary declarations selected,
  NoDup (map graph_name declarations) ->
  (select_root ordinary declarations = Some selected <->
   CommonRoot ordinary declarations selected).
Proof.
  intros ordinary declarations selected Hdistinct.
  destruct declarations as [|first rest].
  - destruct selected; simpl; split; intros H; try reflexivity; try discriminate.
    destruct H as [H _]. contradiction.
  - unfold select_root. destruct selected as [root|].
    + split.
      * destruct (resolve_root ordinary (first :: rest) (graph_name first))
          as [[found rank]|] eqn:Hfirst; [|discriminate].
        destruct (all_graphs_at_root ordinary (first :: rest) found) eqn:Hall;
          [|discriminate].
        intros H. inversion H; subst found. unfold CommonRoot.
        apply bounded_resolution_is_exact in Hfirst; [|exact Hdistinct].
        pose proof (proj1 (all_graphs_at_root_exact ordinary (first :: rest) root Hdistinct) Hall)
          as Hmeaning.
        split; [discriminate|]. split; [eapply rooted_endpoint_is_ordinary; exact Hfirst|exact Hmeaning].
      * intros [Hnonempty [Hroot Hall]].
        destruct (Hall first (or_introl eq_refl)) as [rank [Hpositive Hfirst]].
        apply bounded_resolution_is_exact in Hfirst; [|exact Hdistinct].
        rewrite Hfirst.
        pose proof (proj2 (all_graphs_at_root_exact ordinary (first :: rest) root Hdistinct) Hall)
          as Hchecked.
        now rewrite Hchecked.
    + split.
      * destruct (resolve_root ordinary (first :: rest) (graph_name first))
          as [[found rank]|]; [|discriminate].
        destruct (all_graphs_at_root ordinary (first :: rest) found); discriminate.
      * unfold CommonRoot. discriminate.
Qed.

Definition RegistryMeaning ordinary declarations selected :=
  NoDup ordinary /\ NoDup (map graph_name declarations) /\
  disjoint_names ordinary declarations /\ CommonRoot ordinary declarations selected.

Definition admit_registry ordinary declarations :=
  if namespace_valid ordinary declarations then select_root ordinary declarations else None.

Theorem registry_admission_is_exact : forall ordinary declarations selected,
  admit_registry ordinary declarations = Some selected <->
  RegistryMeaning ordinary declarations selected.
Proof.
  intros ordinary declarations selected. unfold admit_registry, RegistryMeaning.
  destruct (namespace_valid ordinary declarations) eqn:Hnames.
  - apply namespace_valid_exact in Hnames. destruct Hnames as [Ho [Hg Hd]].
    rewrite selected_root_is_exact; [tauto|exact Hg].
  - split; [discriminate|]. intros [Ho [Hg [Hd Hroot]]].
    assert (namespace_valid ordinary declarations = true) by
      (apply namespace_valid_exact; auto).
    congruence.
Qed.

Theorem admitted_roster_preserves_all_names : forall ordinary declarations selected item,
  admit_registry ordinary declarations = Some selected -> In item declarations ->
  lookup (graph_name item) declarations = Some item.
Proof.
  intros ordinary declarations selected item Hadmit Hin.
  apply registry_admission_is_exact in Hadmit. destruct Hadmit as [_ [Hdistinct _]].
  now apply lookup_finds_unique_declaration.
Qed.

Theorem admitted_graph_has_the_common_positive_rank : forall ordinary declarations selected item,
  admit_registry ordinary declarations = Some selected -> In item declarations ->
  exists root rank, selected = Some root /\ 0 < rank /\
    resolve_root ordinary declarations (graph_name item) = Some (root, rank).
Proof.
  intros ordinary declarations selected item Hadmit Hin.
  apply registry_admission_is_exact in Hadmit. destruct Hadmit as [Ho [Hg [Hd Hr]]].
  destruct selected as [root|]; simpl in Hr.
  - destruct Hr as [_ [_ Hr]]. destruct (Hr item Hin) as [rank [Hpositive Hroot]].
    exists root, rank. repeat split; auto. now apply bounded_resolution_is_exact.
  - subst declarations. contradiction.
Qed.

Theorem namespace_collision_refuses_admission : forall ordinary declarations name,
  In name ordinary -> In name (map graph_name declarations) ->
  admit_registry ordinary declarations = None.
Proof.
  intros ordinary declarations name Ho Hg.
  destruct (admit_registry ordinary declarations) as [selected|] eqn:H; auto.
  apply registry_admission_is_exact in H. destruct H as [_ [_ [Hd _]]].
  apply in_map_iff in Hg. destruct Hg as [item [<- Hin]].
  exfalso. exact (Hd item Hin Ho).
Qed.

Theorem graph_name_collision_refuses_admission : forall ordinary declarations,
  ~ NoDup (map graph_name declarations) -> admit_registry ordinary declarations = None.
Proof.
  intros ordinary declarations Hbad.
  destruct (admit_registry ordinary declarations) as [selected|] eqn:H; auto.
  apply registry_admission_is_exact in H. destruct H as [_ [Hdistinct _]]. contradiction.
Qed.

Theorem empty_registry_preserves_legacy_namespace : forall ordinary,
  NoDup ordinary -> admit_registry ordinary [] = Some None.
Proof.
  intros. apply registry_admission_is_exact. repeat split; auto; try constructor.
  intros item Hin. contradiction.
Qed.

Lemma registry_meaning_preserves_graph_permutation : forall ordinary declarations other selected,
  Permutation declarations other -> RegistryMeaning ordinary declarations selected ->
  RegistryMeaning ordinary other selected.
Proof.
  intros ordinary declarations other selected Hpermutation [Ho [Hg [Hd Hr]]].
  unfold RegistryMeaning. split; [exact Ho|]. split.
  - eapply Permutation_NoDup; [apply Permutation_map; exact Hpermutation|exact Hg].
  - split.
    + intros item Hin. apply Hd. eapply Permutation_in; [apply Permutation_sym; exact Hpermutation|exact Hin].
    + destruct selected as [root|]; simpl in *.
      * destruct Hr as [Hnonempty [Hroot Hr]]. split.
        -- intros Hempty. subst other. apply Hnonempty.
           apply Permutation_nil, Permutation_sym. exact Hpermutation.
        -- split; [exact Hroot|]. intros item Hin.
           assert (Hinold : In item declarations).
           { eapply Permutation_in; [apply Permutation_sym; exact Hpermutation|exact Hin]. }
           destruct (Hr item Hinold) as [rank [Hpositive Hmeaning]].
           exists rank. split; [exact Hpositive|].
           eapply rooted_meaning_preserves_graph_permutation; eauto.
      * subst declarations. now apply Permutation_nil in Hpermutation.
Qed.

Theorem graph_order_does_not_change_registry_admission : forall ordinary declarations other,
  Permutation declarations other ->
  admit_registry ordinary declarations = admit_registry ordinary other.
Proof.
  intros ordinary declarations other Hpermutation.
  destruct (admit_registry ordinary declarations) as [selected|] eqn:Hleft.
  - symmetry. apply registry_admission_is_exact. apply registry_admission_is_exact in Hleft.
    eapply registry_meaning_preserves_graph_permutation; eauto.
  - destruct (admit_registry ordinary other) as [selected|] eqn:Hright; [|reflexivity].
    apply registry_admission_is_exact in Hright.
    pose proof (registry_meaning_preserves_graph_permutation ordinary other declarations selected
      (Permutation_sym Hpermutation) Hright) as Hmeaning.
    apply registry_admission_is_exact in Hmeaning. congruence.
Qed.

Lemma filter_preserves_permutation : forall (A : Type) (predicate : A -> bool) left right,
  Permutation left right -> Permutation (filter predicate left) (filter predicate right).
Proof.
  intros A predicate left right H. induction H; simpl.
  - constructor.
  - destruct (predicate x); auto.
  - destruct (predicate x), (predicate y); try apply perm_swap; apply Permutation_refl.
  - eapply Permutation_trans; eauto.
Qed.

Lemma singleton_selection_preserves_permutation : forall left right,
  Permutation left right ->
  (match left with [item] => Some (graph_name item) | _ => None end) =
  (match right with [item] => Some (graph_name item) | _ => None end).
Proof.
  intros left right H. pose proof (Permutation_length H) as Hlength.
  destruct left as [|a [|b tail]]; destruct right as [|c [|d rest]];
    simpl in *; try reflexivity; try lia.
  apply Permutation_length_1 in H. now subst c.
Qed.

Theorem graph_order_does_not_change_alias_resolution : forall endpoint declarations other,
  Permutation declarations other ->
  resolve_alias endpoint declarations = resolve_alias endpoint other.
Proof.
  intros. unfold resolve_alias, alias_candidates.
  apply singleton_selection_preserves_permutation, filter_preserves_permutation. assumption.
Qed.

Definition Injective (rename : nat -> nat) := forall left right,
  rename left = rename right -> left = right.

Definition rename_declaration rename item :=
  declaration (rename (graph_name item)) (rename (endpoint_name item)).

Definition rename_root (rename : nat -> nat) (result : nat * nat) :=
  (rename (fst result), snd result).

Lemma injective_names_preserve_equality_test : forall rename,
  Injective rename -> forall left right,
  Nat.eqb (rename left) (rename right) = Nat.eqb left right.
Proof.
  intros rename Hinjective left right.
  destruct (Nat.eqb left right) eqn:Horiginal.
  - apply Nat.eqb_eq in Horiginal. subst right. apply Nat.eqb_refl.
  - apply Nat.eqb_neq in Horiginal. apply Nat.eqb_neq. intros Hbad.
    apply Horiginal. now apply Hinjective.
Qed.

Lemma ordinary_membership_commutes_with_injective_rename : forall rename,
  Injective rename -> forall ordinary name,
  ordinary_member (rename name) (map rename ordinary) = ordinary_member name ordinary.
Proof.
  intros rename Hinjective ordinary name. induction ordinary as [|first rest IH]; simpl; auto.
  unfold ordinary_member in *. simpl. rewrite injective_names_preserve_equality_test; auto.
  now rewrite IH.
Qed.

Lemma declaration_lookup_commutes_with_injective_rename : forall rename,
  Injective rename -> forall declarations name,
  lookup (rename name) (map (rename_declaration rename) declarations) =
  option_map (rename_declaration rename) (lookup name declarations).
Proof.
  intros rename Hinjective declarations name. induction declarations as [|first rest IH]; simpl; auto.
  unfold lookup in *. simpl. rewrite injective_names_preserve_equality_test; auto.
  destruct (Nat.eqb name (graph_name first)); simpl; auto.
Qed.

Theorem parent_chase_commutes_with_injective_rename : forall rename,
  Injective rename -> forall fuel ordinary declarations name,
  chase fuel (map rename ordinary) (map (rename_declaration rename) declarations) (rename name) =
  option_map (rename_root rename) (chase fuel ordinary declarations name).
Proof.
  intros rename Hinjective fuel. induction fuel as [|fuel IH]; intros ordinary declarations name;
    simpl; [reflexivity|].
  rewrite ordinary_membership_commutes_with_injective_rename; [|exact Hinjective].
  destruct (ordinary_member name ordinary); [reflexivity|].
  rewrite declaration_lookup_commutes_with_injective_rename; [|exact Hinjective].
  destruct (lookup name declarations) as [item|]; simpl; [|reflexivity].
  rewrite IH. destruct (chase fuel ordinary declarations (endpoint_name item)) as [[root rank]|];
    reflexivity.
Qed.

Theorem root_resolution_commutes_with_injective_rename : forall rename,
  Injective rename -> forall ordinary declarations name,
  resolve_root (map rename ordinary) (map (rename_declaration rename) declarations) (rename name) =
  option_map (rename_root rename) (resolve_root ordinary declarations name).
Proof.
  intros. unfold resolve_root. rewrite length_map.
  now apply parent_chase_commutes_with_injective_rename.
Qed.

Lemma alias_candidates_commute_with_injective_rename : forall rename,
  Injective rename -> forall endpoint declarations,
  alias_candidates (rename endpoint) (map (rename_declaration rename) declarations) =
  map (rename_declaration rename) (alias_candidates endpoint declarations).
Proof.
  intros rename Hinjective endpoint declarations. induction declarations as [|first rest IH]; simpl; auto.
  unfold alias_candidates in *. simpl. rewrite injective_names_preserve_equality_test; auto.
  destruct (Nat.eqb endpoint (endpoint_name first)); simpl; now rewrite IH.
Qed.

Theorem alias_resolution_commutes_with_injective_rename : forall rename,
  Injective rename -> forall endpoint declarations,
  resolve_alias (rename endpoint) (map (rename_declaration rename) declarations) =
  option_map rename (resolve_alias endpoint declarations).
Proof.
  intros. unfold resolve_alias. rewrite alias_candidates_commute_with_injective_rename; auto.
  destruct (alias_candidates endpoint declarations) as [|first [|second rest]]; reflexivity.
Qed.

Lemma unique_names_commutes_with_injective_rename : forall rename,
  Injective rename -> forall names, unique_names (map rename names) = unique_names names.
Proof.
  intros rename Hinjective names. induction names as [|name rest IH]; simpl; auto.
  rewrite ordinary_membership_commutes_with_injective_rename; auto. now rewrite IH.
Qed.

Lemma namespace_admission_commutes_with_injective_rename : forall rename,
  Injective rename -> forall ordinary declarations,
  namespace_valid (map rename ordinary) (map (rename_declaration rename) declarations) =
  namespace_valid ordinary declarations.
Proof.
  intros rename Hinjective ordinary declarations. unfold namespace_valid.
  rewrite unique_names_commutes_with_injective_rename; auto.
  assert (Hnames : map graph_name (map (rename_declaration rename) declarations) =
    map rename (map graph_name declarations)).
  { rewrite !map_map. reflexivity. }
  rewrite Hnames, unique_names_commutes_with_injective_rename; auto.
  f_equal. clear Hnames. induction declarations as [|first rest IH]; simpl; auto.
  rewrite ordinary_membership_commutes_with_injective_rename; auto. now rewrite IH.
Qed.

Lemma forallb_mapped_pointwise : forall (A B : Type) (convert : A -> B)
  (left : B -> bool) (right : A -> bool) rows,
  (forall row, In row rows -> left (convert row) = right row) ->
  forallb left (map convert rows) = forallb right rows.
Proof.
  intros A B convert left right rows. induction rows as [|first rest IH]; intros H; simpl; auto.
  rewrite H; [|now left]. f_equal. apply IH. intros row Hin. apply H. now right.
Qed.

Lemma common_root_check_commutes_with_injective_rename : forall rename,
  Injective rename -> forall ordinary declarations root,
  all_graphs_at_root (map rename ordinary) (map (rename_declaration rename) declarations) (rename root) =
  all_graphs_at_root ordinary declarations root.
Proof.
  intros rename Hinjective ordinary declarations root. unfold all_graphs_at_root.
  apply forallb_mapped_pointwise. intros item Hin. cbn [rename_declaration graph_name].
  rewrite root_resolution_commutes_with_injective_rename; auto.
  destruct (resolve_root ordinary declarations (graph_name item)) as [[found rank]|];
    simpl; auto. rewrite injective_names_preserve_equality_test; auto.
Qed.

Theorem registry_admission_commutes_with_injective_rename : forall rename,
  Injective rename -> forall ordinary declarations,
  admit_registry (map rename ordinary) (map (rename_declaration rename) declarations) =
  option_map (option_map rename) (admit_registry ordinary declarations).
Proof.
  intros rename Hinjective ordinary declarations. unfold admit_registry.
  rewrite namespace_admission_commutes_with_injective_rename; auto.
  destruct (namespace_valid ordinary declarations); [|reflexivity].
  unfold select_root. destruct declarations as [|first rest]; [reflexivity|].
  change (match resolve_root (map rename ordinary) (map (rename_declaration rename) (first :: rest))
    (rename (graph_name first)) with
    | Some (root, _) =>
      if all_graphs_at_root (map rename ordinary) (map (rename_declaration rename) (first :: rest)) root
      then Some (Some root) else None
    | None => None end =
    option_map (option_map rename)
      (match resolve_root ordinary (first :: rest) (graph_name first) with
      | Some (root, _) => if all_graphs_at_root ordinary (first :: rest) root
        then Some (Some root) else None
      | None => None end)).
  rewrite root_resolution_commutes_with_injective_rename; auto.
  destruct (resolve_root ordinary (first :: rest) (graph_name first)) as [[root rank]|];
    cbn [option_map rename_root fst snd]; [|reflexivity].
  rewrite common_root_check_commutes_with_injective_rename; auto.
  destruct (all_graphs_at_root ordinary (first :: rest) root); reflexivity.
Qed.

Lemma rooted_name_is_declared : forall ordinary declarations name root rank,
  Rooted ordinary declarations name root rank ->
  In name ordinary \/ In name (map graph_name declarations).
Proof.
  intros ordinary declarations name root rank H. inversion H; subst; auto.
  right. now apply in_map.
Qed.

Lemma rooted_graph_has_rooted_parent : forall ordinary declarations item root rank,
  NoDup (map graph_name declarations) ->
  disjoint_names ordinary declarations -> In item declarations ->
  Rooted ordinary declarations (graph_name item) root rank ->
  exists depth, rank = S depth /\ Rooted ordinary declarations (endpoint_name item) root depth.
Proof.
  intros ordinary declarations item root rank Hdistinct Hdisjoint Hin Hrooted.
  inversion Hrooted as [name Hordinary|other found depth Habsent Hother Hparent]; subst.
  - exfalso. exact (Hdisjoint item Hin Hordinary).
  - assert (Hequal : other = item).
    { eapply distinct_names_identify_declaration; eauto. }
    subst other. exists depth. auto.
Qed.

Theorem missing_parent_refuses_registry_admission : forall ordinary declarations item,
  In item declarations -> ~ In (endpoint_name item) ordinary ->
  ~ In (endpoint_name item) (map graph_name declarations) ->
  admit_registry ordinary declarations = None.
Proof.
  intros ordinary declarations item Hin Hordinary Hgraph.
  destruct (admit_registry ordinary declarations) as [selected|] eqn:Hadmit; auto.
  pose proof (admitted_graph_has_the_common_positive_rank ordinary declarations selected item Hadmit Hin)
    as [root [rank [Hselected [Hpositive Hroot]]]].
  apply registry_admission_is_exact in Hadmit. destruct Hadmit as [_ [Hg [Hd _]]].
  apply bounded_resolution_is_exact in Hroot; [|exact Hg].
  destruct (rooted_graph_has_rooted_parent _ _ _ _ _ Hg Hd Hin Hroot) as [depth [_ Hparent]].
  apply rooted_name_is_declared in Hparent. tauto.
Qed.

Theorem closed_cycle_refuses_registry_admission : forall ordinary declarations cycle item,
  (forall member, In member cycle -> ~ In member ordinary) ->
  (forall row, In row declarations -> In (graph_name row) cycle -> In (endpoint_name row) cycle) ->
  In item declarations -> In (graph_name item) cycle ->
  admit_registry ordinary declarations = None.
Proof.
  intros ordinary declarations cycle item Hdisjoint Hclosed Hin Hcycle.
  destruct (admit_registry ordinary declarations) as [selected|] eqn:Hadmit; auto.
  destruct (admitted_graph_has_the_common_positive_rank ordinary declarations selected item Hadmit Hin)
    as [root [rank [_ [_ Hroot]]]].
  unfold resolve_root in Hroot.
  rewrite (closed_parent_cycle_never_resolves _ ordinary declarations cycle (graph_name item)
    Hdisjoint Hclosed Hcycle) in Hroot. discriminate.
Qed.

Theorem conflicting_roots_refuse_registry_admission : forall ordinary declarations left right
  left_root right_root left_rank right_rank,
  In left declarations -> In right declarations -> left_root <> right_root ->
  Rooted ordinary declarations (graph_name left) left_root left_rank ->
  Rooted ordinary declarations (graph_name right) right_root right_rank ->
  admit_registry ordinary declarations = None.
Proof.
  intros ordinary declarations left right left_root right_root left_rank right_rank
    Hleft Hright Hconflict Hl Hr.
  destruct (admit_registry ordinary declarations) as [selected|] eqn:Hadmit; auto.
  destruct (admitted_graph_has_the_common_positive_rank ordinary declarations selected left Hadmit Hleft)
    as [root [rank [Hselected [_ Hresolved]]]].
  destruct (admitted_graph_has_the_common_positive_rank ordinary declarations selected right Hadmit Hright)
    as [other [depth [Hselected' [_ Hresolved']]]].
  apply registry_admission_is_exact in Hadmit. destruct Hadmit as [_ [Hg _]].
  assert (Hsame : other = root) by congruence. subst other.
  apply bounded_resolution_is_exact in Hresolved; [|exact Hg].
  apply bounded_resolution_is_exact in Hresolved'; [|exact Hg].
  destruct (rooted_result_is_unique _ _ _ _ _ _ _ Hg Hl Hresolved) as [Hlr _].
  destruct (rooted_result_is_unique _ _ _ _ _ _ _ Hg Hr Hresolved') as [Hrr _].
  congruence.
Qed.

Theorem cross_module_duplicate_name_refuses_admission : forall ordinary left right name,
  In name (map graph_name left) -> In name (map graph_name right) ->
  admit_registry ordinary (left ++ right) = None.
Proof.
  intros ordinary left right name Hleft Hright.
  apply graph_name_collision_refuses_admission. rewrite map_app.
  intros Hdistinct. apply in_split in Hright. destruct Hright as [before [after Hsplit]].
  rewrite Hsplit, app_assoc in Hdistinct. apply NoDup_remove_2 in Hdistinct.
  apply Hdistinct. apply in_or_app. left. apply in_or_app. now left.
Qed.

Example named_graphs_with_the_same_endpoint_remain_admitted :
  admit_registry [10] [declaration 20 10; declaration 30 10] = Some (Some 10) /\
  resolve_alias 10 [declaration 20 10; declaration 30 10] = None.
Proof. split; reflexivity. Qed.

Inductive TypeTree :=
| NamedType (name : nat)
| GraphAlias (endpoint : TypeTree)
| StructuralType (tag : nat) (payload : list nat) (fields : TypeFields)
with TypeFields :=
| NoFields
| MoreFields (first : TypeTree) (rest : TypeFields).

Scheme type_tree_induction := Induction for TypeTree Sort Prop
with type_fields_induction := Induction for TypeFields Sort Prop.
Combined Scheme type_structure_induction from type_tree_induction, type_fields_induction.

Definition known_type_name ordinary declarations name :=
  ordinary_member name ordinary || ordinary_member name (map graph_name declarations).

Lemma known_type_name_exact : forall ordinary declarations name,
  known_type_name ordinary declarations name = true <->
  In name ordinary \/ In name (map graph_name declarations).
Proof.
  intros. unfold known_type_name. rewrite orb_true_iff, !ordinary_member_exact. reflexivity.
Qed.

Fixpoint normalize_value_type ordinary declarations input : option TypeTree :=
  match input with
  | NamedType name => if known_type_name ordinary declarations name then Some input else None
  | GraphAlias endpoint =>
      match normalize_value_type ordinary declarations endpoint with
      | Some (NamedType name) => option_map NamedType (resolve_alias name declarations)
      | _ => None
      end
  | StructuralType tag payload fields =>
      option_map (StructuralType tag payload) (normalize_value_fields ordinary declarations fields)
  end
with normalize_value_fields ordinary declarations input : option TypeFields :=
  match input with
  | NoFields => Some NoFields
  | MoreFields first rest =>
      match normalize_value_type ordinary declarations first,
            normalize_value_fields ordinary declarations rest with
      | Some head, Some tail => Some (MoreFields head tail)
      | _, _ => None
      end
  end.

Inductive TypeExpansion ordinary declarations : TypeTree -> TypeTree -> Prop :=
| ExpandName : forall name,
    In name ordinary \/ In name (map graph_name declarations) ->
    TypeExpansion ordinary declarations (NamedType name) (NamedType name)
| ExpandAlias : forall operand endpoint item,
    TypeExpansion ordinary declarations operand (NamedType endpoint) ->
    alias_candidates endpoint declarations = [item] ->
    TypeExpansion ordinary declarations (GraphAlias operand) (NamedType (graph_name item))
| ExpandStructure : forall tag payload fields expanded,
    FieldsExpansion ordinary declarations fields expanded ->
    TypeExpansion ordinary declarations (StructuralType tag payload fields)
      (StructuralType tag payload expanded)
with FieldsExpansion ordinary declarations : TypeFields -> TypeFields -> Prop :=
| ExpandNoFields : FieldsExpansion ordinary declarations NoFields NoFields
| ExpandMoreFields : forall first rest head tail,
    TypeExpansion ordinary declarations first head ->
    FieldsExpansion ordinary declarations rest tail ->
    FieldsExpansion ordinary declarations (MoreFields first rest) (MoreFields head tail).

Scheme type_expansion_induction := Induction for TypeExpansion Sort Prop
with fields_expansion_induction := Induction for FieldsExpansion Sort Prop.
Combined Scheme expansion_induction from type_expansion_induction, fields_expansion_induction.

Theorem normalized_types_have_independent_expansions : forall ordinary declarations,
  (forall input output, normalize_value_type ordinary declarations input = Some output ->
    TypeExpansion ordinary declarations input output) /\
  (forall input output, normalize_value_fields ordinary declarations input = Some output ->
    FieldsExpansion ordinary declarations input output).
Proof.
  intros ordinary declarations. apply type_structure_induction; simpl.
  - intros name output H. destruct (known_type_name ordinary declarations name) eqn:Hknown;
      [|discriminate]. inversion H; subst. constructor. now apply known_type_name_exact.
  - intros operand IH output H.
    destruct (normalize_value_type ordinary declarations operand) as [inner|] eqn:Hinner;
      [|discriminate]. destruct inner as [endpoint|alias|tag payload fields]; try discriminate.
    destruct (resolve_alias endpoint declarations) as [name|] eqn:Halias; [|discriminate].
    inversion H; subst output. apply alias_requires_exactly_one_occurrence in Halias.
    destruct Halias as [item [Hcandidates Hname]]. rewrite <- Hname.
    econstructor; eauto.
  - intros tag payload fields IH output H.
    destruct (normalize_value_fields ordinary declarations fields) as [expanded|] eqn:Hfields;
      [|discriminate]. inversion H; subst. constructor. now apply IH.
  - intros output H. inversion H; subst. constructor.
  - intros first IHfirst rest IHrest output H.
    destruct (normalize_value_type ordinary declarations first) as [head|] eqn:Hfirst;
      [|discriminate].
    destruct (normalize_value_fields ordinary declarations rest) as [tail|] eqn:Hrest;
      [|discriminate]. inversion H; subst. constructor; auto.
Qed.

Theorem every_independent_expansion_is_computed : forall ordinary declarations,
  (forall input output, TypeExpansion ordinary declarations input output ->
    normalize_value_type ordinary declarations input = Some output) /\
  (forall input output, FieldsExpansion ordinary declarations input output ->
    normalize_value_fields ordinary declarations input = Some output).
Proof.
  intros ordinary declarations. apply expansion_induction; intros; simpl.
  - apply known_type_name_exact in o. now rewrite o.
  - rewrite H. unfold resolve_alias. now rewrite e.
  - now rewrite H.
  - reflexivity.
  - now rewrite H, H0.
Qed.

Theorem recursive_type_normalization_is_exact : forall ordinary declarations input output,
  normalize_value_type ordinary declarations input = Some output <->
  TypeExpansion ordinary declarations input output.
Proof.
  intros. split.
  - apply (proj1 (normalized_types_have_independent_expansions ordinary declarations)).
  - apply (proj1 (every_independent_expansion_is_computed ordinary declarations)).
Qed.

Inductive CanonicalType ordinary declarations : TypeTree -> Prop :=
| CanonicalName : forall name,
    In name ordinary \/ In name (map graph_name declarations) ->
    CanonicalType ordinary declarations (NamedType name)
| CanonicalStructure : forall tag payload fields,
    CanonicalFields ordinary declarations fields ->
    CanonicalType ordinary declarations (StructuralType tag payload fields)
with CanonicalFields ordinary declarations : TypeFields -> Prop :=
| CanonicalNoFields : CanonicalFields ordinary declarations NoFields
| CanonicalMoreFields : forall first rest,
    CanonicalType ordinary declarations first ->
    CanonicalFields ordinary declarations rest ->
    CanonicalFields ordinary declarations (MoreFields first rest).

Scheme canonical_type_induction := Induction for CanonicalType Sort Prop
with canonical_fields_induction := Induction for CanonicalFields Sort Prop.
Combined Scheme canonical_structure_induction from canonical_type_induction, canonical_fields_induction.

Theorem expansion_eliminates_aliases_and_preserves_registered_names : forall ordinary declarations,
  (forall input output, TypeExpansion ordinary declarations input output ->
    CanonicalType ordinary declarations output) /\
  (forall input output, FieldsExpansion ordinary declarations input output ->
    CanonicalFields ordinary declarations output).
Proof.
  intros ordinary declarations. apply expansion_induction; intros.
  - now constructor.
  - constructor. right. apply in_map.
    assert (Hin : In item (alias_candidates endpoint declarations)) by (rewrite e; now left).
    unfold alias_candidates in Hin. apply filter_In in Hin. tauto.
  - now constructor.
  - constructor.
  - now constructor.
Qed.

Theorem canonical_types_are_normalization_fixed_points : forall ordinary declarations,
  (forall input, CanonicalType ordinary declarations input ->
    normalize_value_type ordinary declarations input = Some input) /\
  (forall input, CanonicalFields ordinary declarations input ->
    normalize_value_fields ordinary declarations input = Some input).
Proof.
  intros ordinary declarations. apply canonical_structure_induction; intros; simpl.
  - apply known_type_name_exact in o. now rewrite o.
  - now rewrite H.
  - reflexivity.
  - now rewrite H, H0.
Qed.

Theorem value_type_normalization_is_idempotent : forall ordinary declarations input output,
  normalize_value_type ordinary declarations input = Some output ->
  normalize_value_type ordinary declarations output = Some output.
Proof.
  intros ordinary declarations input output H.
  apply recursive_type_normalization_is_exact in H.
  apply (proj1 (canonical_types_are_normalization_fixed_points ordinary declarations)).
  exact (proj1 (expansion_eliminates_aliases_and_preserves_registered_names ordinary declarations)
    input output H).
Qed.

Definition normalize_registered_value_type ordinary declarations input :=
  match admit_registry ordinary declarations with
  | Some _ => normalize_value_type ordinary declarations input
  | None => None
  end.

Theorem registered_value_normalization_requires_the_complete_registry : forall ordinary declarations input output,
  normalize_registered_value_type ordinary declarations input = Some output <->
  (exists selected, RegistryMeaning ordinary declarations selected) /\
  TypeExpansion ordinary declarations input output.
Proof.
  intros ordinary declarations input output. unfold normalize_registered_value_type.
  destruct (admit_registry ordinary declarations) as [selected|] eqn:Hregistry.
  - apply registry_admission_is_exact in Hregistry. rewrite recursive_type_normalization_is_exact.
    split; [intros H; split; [eauto|exact H]|tauto].
  - split; [discriminate|]. intros [[selected Hmeaning] Hexpanded].
    apply registry_admission_is_exact in Hmeaning. congruence.
Qed.

Theorem invalid_composed_registry_publishes_no_normalized_type : forall ordinary declarations input,
  admit_registry ordinary declarations = None -> normalize_registered_value_type ordinary declarations input = None.
Proof. intros. unfold normalize_registered_value_type. now rewrite H. Qed.

Theorem structural_alias_operands_cannot_create_graphs : forall ordinary declarations operand tag payload fields,
  normalize_value_type ordinary declarations operand = Some (StructuralType tag payload fields) ->
  normalize_value_type ordinary declarations (GraphAlias operand) = None.
Proof. intros. simpl. now rewrite H. Qed.

Theorem structural_metadata_is_preserved_exactly : forall ordinary declarations tag payload fields output,
  normalize_value_type ordinary declarations (StructuralType tag payload fields) = Some output ->
  exists expanded, output = StructuralType tag payload expanded /\
    FieldsExpansion ordinary declarations fields expanded.
Proof.
  intros ordinary declarations tag payload fields output H.
  apply recursive_type_normalization_is_exact in H. inversion H; subst. eauto.
Qed.

Fixpoint field_count fields :=
  match fields with NoFields => 0 | MoreFields _ rest => S (field_count rest) end.

Fixpoint field_at index fields :=
  match index, fields with
  | _, NoFields => None
  | 0, MoreFields first _ => Some first
  | S rest_index, MoreFields _ rest => field_at rest_index rest
  end.

Theorem recursive_expansion_preserves_field_count : forall ordinary declarations input output,
  FieldsExpansion ordinary declarations input output -> field_count input = field_count output.
Proof. intros ordinary declarations input output H. induction H; simpl; auto. Qed.

Theorem recursive_expansion_preserves_each_field_position : forall ordinary declarations input output,
  FieldsExpansion ordinary declarations input output -> forall index,
  match field_at index input, field_at index output with
  | Some original, Some expanded => TypeExpansion ordinary declarations original expanded
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros ordinary declarations input output H. induction H; intros [|index]; simpl; auto.
  apply IHFieldsExpansion.
Qed.

Lemma known_names_preserve_graph_permutation : forall ordinary declarations other name,
  Permutation declarations other ->
  known_type_name ordinary declarations name = known_type_name ordinary other name.
Proof.
  intros ordinary declarations other name Hpermutation.
  assert (Hequiv : known_type_name ordinary declarations name = true <->
    known_type_name ordinary other name = true).
  { rewrite !known_type_name_exact. split; intros [Ho|Hg]; auto; right.
    - eapply Permutation_in; [apply Permutation_map; exact Hpermutation|exact Hg].
    - eapply Permutation_in; [apply Permutation_map, Permutation_sym; exact Hpermutation|exact Hg]. }
  destruct (known_type_name ordinary declarations name), (known_type_name ordinary other name);
    intuition congruence.
Qed.

Theorem recursive_normalization_preserves_graph_permutation : forall ordinary declarations other,
  Permutation declarations other ->
  (forall input, normalize_value_type ordinary declarations input = normalize_value_type ordinary other input) /\
  (forall input, normalize_value_fields ordinary declarations input = normalize_value_fields ordinary other input).
Proof.
  intros ordinary declarations other Hpermutation. apply type_structure_induction; intros; simpl.
  - now rewrite (known_names_preserve_graph_permutation ordinary declarations other name Hpermutation).
  - rewrite H. destruct (normalize_value_type ordinary other endpoint) as [inner|]; auto.
    destruct inner; auto. now rewrite (graph_order_does_not_change_alias_resolution _ _ _ Hpermutation).
  - now rewrite H.
  - reflexivity.
  - now rewrite H, H0.
Qed.

Theorem registered_type_normalization_preserves_graph_permutation : forall ordinary declarations other input,
  Permutation declarations other ->
  normalize_registered_value_type ordinary declarations input =
  normalize_registered_value_type ordinary other input.
Proof.
  intros ordinary declarations other input Hpermutation. unfold normalize_registered_value_type.
  rewrite (graph_order_does_not_change_registry_admission ordinary declarations other Hpermutation).
  destruct (admit_registry ordinary other); [|reflexivity].
  apply (proj1 (recursive_normalization_preserves_graph_permutation ordinary declarations other Hpermutation)).
Qed.

Fixpoint rename_type rename input :=
  match input with
  | NamedType name => NamedType (rename name)
  | GraphAlias endpoint => GraphAlias (rename_type rename endpoint)
  | StructuralType tag payload fields => StructuralType tag payload (rename_fields rename fields)
  end
with rename_fields rename input :=
  match input with
  | NoFields => NoFields
  | MoreFields first rest => MoreFields (rename_type rename first) (rename_fields rename rest)
  end.

Lemma known_names_commute_with_injective_rename : forall rename,
  Injective rename -> forall ordinary declarations name,
  known_type_name (map rename ordinary) (map (rename_declaration rename) declarations) (rename name) =
  known_type_name ordinary declarations name.
Proof.
  intros rename Hinjective ordinary declarations name. unfold known_type_name.
  assert (Hnames : map graph_name (map (rename_declaration rename) declarations) =
    map rename (map graph_name declarations)) by (rewrite !map_map; reflexivity).
  rewrite Hnames, !ordinary_membership_commutes_with_injective_rename; auto.
Qed.

Theorem recursive_type_normalization_commutes_with_injective_rename : forall rename,
  Injective rename -> forall ordinary declarations,
  (forall input,
    normalize_value_type (map rename ordinary) (map (rename_declaration rename) declarations)
      (rename_type rename input) = option_map (rename_type rename)
        (normalize_value_type ordinary declarations input)) /\
  (forall input,
    normalize_value_fields (map rename ordinary) (map (rename_declaration rename) declarations)
      (rename_fields rename input) = option_map (rename_fields rename)
        (normalize_value_fields ordinary declarations input)).
Proof.
  intros rename Hinjective ordinary declarations. apply type_structure_induction; intros; simpl.
  - rewrite known_names_commute_with_injective_rename; auto.
    destruct (known_type_name ordinary declarations name); reflexivity.
  - rewrite H. destruct (normalize_value_type ordinary declarations endpoint) as [inner|];
      [|reflexivity]. destruct inner; simpl; try reflexivity.
    rewrite alias_resolution_commutes_with_injective_rename; auto.
    destruct (resolve_alias name declarations); reflexivity.
  - rewrite H. destruct (normalize_value_fields ordinary declarations fields); reflexivity.
  - reflexivity.
  - rewrite H, H0. destruct (normalize_value_type ordinary declarations first),
      (normalize_value_fields ordinary declarations rest); reflexivity.
Qed.

Theorem registered_type_normalization_commutes_with_injective_rename : forall rename,
  Injective rename -> forall ordinary declarations input,
  normalize_registered_value_type (map rename ordinary) (map (rename_declaration rename) declarations)
    (rename_type rename input) = option_map (rename_type rename)
      (normalize_registered_value_type ordinary declarations input).
Proof.
  intros rename Hinjective ordinary declarations input. unfold normalize_registered_value_type.
  rewrite registry_admission_commutes_with_injective_rename; auto.
  destruct (admit_registry ordinary declarations); simpl; [|reflexivity].
  apply (proj1 (recursive_type_normalization_commutes_with_injective_rename rename Hinjective ordinary declarations)).
Qed.

Theorem registered_type_normalization_is_idempotent : forall ordinary declarations input output,
  normalize_registered_value_type ordinary declarations input = Some output ->
  normalize_registered_value_type ordinary declarations output = Some output.
Proof.
  intros ordinary declarations input output H. unfold normalize_registered_value_type in *.
  destruct (admit_registry ordinary declarations); [|discriminate].
  eapply value_type_normalization_is_idempotent; eauto.
Qed.

Theorem legacy_value_types_preserve_exact_payloads : forall ordinary input,
  NoDup ordinary -> CanonicalType ordinary [] input ->
  normalize_registered_value_type ordinary [] input = Some input.
Proof.
  intros ordinary input Hunique Hcanonical. unfold normalize_registered_value_type.
  rewrite empty_registry_preserves_legacy_namespace; auto.
  apply (proj1 (canonical_types_are_normalization_fixed_points ordinary [])). exact Hcanonical.
Qed.

Example nested_aliases_select_declared_higher_graphs :
  normalize_registered_value_type [10] [declaration 30 20; declaration 20 10]
    (GraphAlias (GraphAlias (NamedType 10))) = Some (NamedType 30).
Proof. reflexivity. Qed.

Example unregistered_aliases_never_create_rewrite_graphs :
  normalize_registered_value_type [10] [] (GraphAlias (NamedType 10)) = None.
Proof. reflexivity. Qed.

End NamedRewriteGraphs.
