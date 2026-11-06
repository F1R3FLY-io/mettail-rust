From Stdlib Require Import List Bool PeanoNat.
From IntegratedRewrite Require Import TypedRewriteContext.
Import ListNotations.
Module T := TypedRewriteContext.TypedRewriteContext.

Module RewriteBindingRoles.

Inductive TypeRole := Ordinary | NamedGraph (identity : nat) | LegacyFamily.
Inductive UseKind := Matched | Value | Application | Source | Target.
Record Use := use {
  use_coordinate : nat * nat * option nat;
  use_kind : UseKind
}.
Record Observation := observation {
  observed_name : nat;
  observed_bound_names : list nat;
  observed_coordinate : nat * nat * option nat;
  observed_kind : UseKind
}.

Definition observe name item :=
  if Nat.eqb name (observed_name item) &&
     negb (existsb (Nat.eqb name) (observed_bound_names item))
  then Some (use (observed_coordinate item) (observed_kind item))
  else None.

Fixpoint census name observations :=
  match observations with
  | [] => []
  | item :: rest =>
      match observe name item with
      | Some found => found :: census name rest
      | None => census name rest
      end
  end.

Definition scan_step name acc item :=
  match observe name item with Some found => found :: acc | None => acc end.

Theorem census_accumulator_retains_every_source_occurrence : forall name observations acc,
  fold_left (scan_step name) observations acc = rev (census name observations) ++ acc.
Proof.
  intros name observations. induction observations as [|item rest IH]; intros acc; simpl.
  - reflexivity.
  - rewrite IH. unfold scan_step. destruct (observe name item); simpl; auto.
    rewrite <- app_assoc. reflexivity.
Qed.

Theorem iterative_census_preserves_order_and_duplicates : forall name observations,
  rev (fold_left (scan_step name) observations []) = census name observations.
Proof.
  intros. rewrite census_accumulator_retains_every_source_occurrence, app_nil_r, rev_involutive.
  reflexivity.
Qed.

Theorem census_contains_exact_source_observations : forall name observations found,
  In found (census name observations) <->
  exists item, In item observations /\ observe name item = Some found.
Proof.
  intros name observations. induction observations as [|item rest IH]; intros found; simpl.
  - split; [contradiction|intros [item [H _]]; contradiction].
  - destruct (observe name item) as [first|] eqn:Hitem; simpl; rewrite IH.
    + split.
      * intros [Heq | [other [Hin Hread]]].
        -- subst. exists item. auto.
        -- exists other. auto.
      * intros [other [[Heq|Hin] Hread]].
        -- subst. rewrite Hitem in Hread. inversion Hread. auto.
        -- right. exists other. auto.
    + split.
      * intros [other [Hin Hread]]. exists other. auto.
      * intros [other [[Heq|Hin] Hread]].
        -- subst. rewrite Hitem in Hread. discriminate.
        -- exists other. auto.
Qed.

Theorem lexical_shadow_never_creates_an_outer_use : forall name item,
  In name (observed_bound_names item) -> observe name item = None.
Proof.
  intros name item Hin. unfold observe.
  assert (H : existsb (Nat.eqb name) (observed_bound_names item) = true).
  { apply existsb_exists. exists name. split; auto. apply Nat.eqb_refl. }
  rewrite H. destruct (Nat.eqb name (observed_name item)); reflexivity.
Qed.

Definition matched item := match use_kind item with Matched => true | _ => false end.
Definition endpoint item := match use_kind item with Source | Target => true | _ => false end.
Definition has_origin uses := existsb matched uses.
Definition has_endpoint uses := existsb endpoint uses.
Definition only_endpoints uses := forallb endpoint uses.

Definition classify ty uses : option (T.BindingRole * option nat) :=
  match ty with
  | Ordinary => Some (T.OrdinaryValue, None)
  | NamedGraph graph =>
      if has_origin uses then Some (T.OrdinaryValue, None)
      else if has_endpoint uses && only_endpoints uses
           then Some (T.EndpointFamily, Some graph) else None
  | LegacyFamily =>
      if has_endpoint uses && only_endpoints uses
      then Some (T.EndpointFamily, None) else None
  end.

Inductive Admitted : TypeRole -> list Use -> (T.BindingRole * option nat) -> Prop :=
| OrdinaryAdmission : forall uses, Admitted Ordinary uses (T.OrdinaryValue, None)
| MatchedAdmission : forall graph uses,
    has_origin uses = true -> Admitted (NamedGraph graph) uses (T.OrdinaryValue, None)
| NamedAdmission : forall graph uses,
    has_origin uses = false -> has_endpoint uses = true -> only_endpoints uses = true ->
    Admitted (NamedGraph graph) uses (T.EndpointFamily, Some graph)
| LegacyAdmission : forall uses,
    has_endpoint uses = true -> only_endpoints uses = true ->
    Admitted LegacyFamily uses (T.EndpointFamily, None).

Theorem classification_matches_the_role_contract : forall ty uses result,
  classify ty uses = Some result <-> Admitted ty uses result.
Proof.
  intros ty uses result. split.
  - destruct ty; cbn.
    + intros H. inversion H; constructor.
    + destruct (has_origin uses) eqn:Horigin.
      * intros H. inversion H; subst. now constructor.
      * destruct (has_endpoint uses && only_endpoints uses) eqn:Huses; [|discriminate].
        intros H. inversion H; subst. apply andb_true_iff in Huses. destruct Huses.
        now constructor.
    + destruct (has_endpoint uses && only_endpoints uses) eqn:Huses; [|discriminate].
      intros H. inversion H; subst. apply andb_true_iff in Huses. destruct Huses.
      now constructor.
  - intros H. destruct H; cbn; now rewrite ?H, ?H0, ?H1.
Qed.

Theorem stored_values_allow_arbitrary_additional_uses : forall graph before after,
  has_origin before = true ->
  classify (NamedGraph graph) (before ++ after) = Some (T.OrdinaryValue, None).
Proof.
  intros graph before after H. unfold classify, has_origin in *. rewrite existsb_app, H. reflexivity.
Qed.

Theorem named_family_retains_its_exact_graph : forall graph uses selected,
  classify (NamedGraph graph) uses = Some (T.EndpointFamily, selected) -> selected = Some graph.
Proof.
  intros graph uses selected H. apply classification_matches_the_role_contract in H.
  inversion H. reflexivity.
Qed.

Theorem a_context_only_value_escape_cannot_be_a_family : forall graph uses,
  has_origin uses = false -> only_endpoints uses = false -> classify (NamedGraph graph) uses = None.
Proof.
  intros. unfold classify. rewrite H, H0. destruct (has_endpoint uses); reflexivity.
Qed.

Theorem a_legacy_family_cannot_become_an_ordinary_value : forall uses graph,
  classify LegacyFamily uses <> Some (T.OrdinaryValue, graph).
Proof.
  intros uses graph H. apply classification_matches_the_role_contract in H. inversion H.
Qed.

Theorem missing_uses_never_admit_a_family : forall ty graph,
  classify ty [] <> Some (T.EndpointFamily, graph).
Proof. intros ty graph. destruct ty; discriminate. Qed.

Definition dispatch {A} (role : option (T.BindingRole * option nat)) (ordinary family : option A) :=
  match role with
  | Some (T.OrdinaryValue, _) => ordinary
  | Some (T.EndpointFamily, _) => family
  | None => None
  end.

Theorem failed_family_check_has_no_value_fallback : forall A graph (ordinary : option A),
  dispatch (Some (T.EndpointFamily, graph)) ordinary None = None.
Proof. reflexivity. Qed.

End RewriteBindingRoles.
