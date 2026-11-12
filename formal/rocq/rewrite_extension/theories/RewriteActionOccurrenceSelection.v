From Stdlib Require Import List Arith Bool Lia.
From IndexedScope Require Import RewriteScopeActionAssociation.
Import ListNotations.
Module RewriteActionOccurrenceSelection.
Module A := RewriteScopeActionAssociation.RewriteScopeActionAssociation.

Definition occurrence name index entries :=
  option_map A.action_path (nth_error (A.matches name entries) index).
Definition path_count entries path :=
  count_occ (list_eq_dec Nat.eq_dec) (map A.action_path entries) path.
Definition checked_occurrence name index entries :=
  match occurrence name index entries with
  | Some path => if Nat.eqb (path_count entries path) 1 then Some path else None
  | None => None
  end.

Theorem selection_retains_exact_named_occurrence_and_unique_path : forall name index entries path,
  checked_occurrence name index entries = Some path ->
  exists entry, nth_error (A.matches name entries) index = Some entry /\
    In entry entries /\ A.source_name entry = name /\
    A.action_path entry = path /\ path_count entries path = 1.
Proof.
  intros name index entries path H.
  unfold checked_occurrence, occurrence in H.
  destruct (nth_error (A.matches name entries) index) as [entry|] eqn:E; try discriminate.
  simpl in H. destruct (Nat.eqb (path_count entries (A.action_path entry)) 1) eqn:U; try discriminate.
  inversion H; subst. apply Nat.eqb_eq in U.
  pose proof (nth_error_In _ _ E) as Hin.
  unfold A.matches in Hin. apply filter_In in Hin. destruct Hin as [Hin Hname].
  apply Nat.eqb_eq in Hname. exists entry. repeat split; auto.
Qed.

Theorem missing_occurrence_is_refused : forall name index entries,
  nth_error (A.matches name entries) index = None ->
  checked_occurrence name index entries = None.
Proof. intros. unfold checked_occurrence, occurrence. now rewrite H. Qed.

Theorem reused_path_is_refused : forall name index entries path,
  occurrence name index entries = Some path -> path_count entries path <> 1 ->
  checked_occurrence name index entries = None.
Proof.
  intros name index entries path H Hcount. unfold checked_occurrence.
  rewrite H. apply Nat.eqb_neq in Hcount. now rewrite Hcount.
Qed.

Theorem optional_prefix_retains_occurrence_coordinate : forall name index entries prefix,
  occurrence name index (map (fun entry => A.association (A.source_name entry) (prefix :: A.action_path entry)) entries) =
  option_map (cons prefix) (occurrence name index entries).
Proof.
  intros name index entries prefix.
  assert (E : A.matches name (map (fun entry => A.association (A.source_name entry) (prefix :: A.action_path entry)) entries) =
    map (fun entry => A.association (A.source_name entry) (prefix :: A.action_path entry)) (A.matches name entries)).
  { unfold A.matches. induction entries as [|entry rest IH]; [reflexivity|].
    simpl. destruct (Nat.eqb name (A.source_name entry)); simpl; now rewrite IH. }
  unfold occurrence. rewrite E, nth_error_map.
  destruct (nth_error (A.matches name entries) index); reflexivity.
Qed.

Theorem distinct_occurrences_have_distinct_paths_when_roster_is_unique : forall name entries i j p q,
  NoDup (map A.action_path (A.matches name entries)) -> i <> j ->
  occurrence name i entries = Some p -> occurrence name j entries = Some q -> p <> q.
Proof.
  intros name entries i j p q Hunique Hindex Hp Hq Heq. subst q.
  unfold occurrence in Hp, Hq. rewrite <- nth_error_map in Hp, Hq.
  apply Hindex. apply (proj1 (NoDup_nth_error _) Hunique i j).
  - apply nth_error_Some. rewrite Hp. discriminate.
  - now rewrite Hp, Hq.
Qed.
End RewriteActionOccurrenceSelection.
