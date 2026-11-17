From Stdlib Require Import List Arith Lia.
Import ListNotations.

Module RewriteRegistrationCallDomain.

Record Declaration := {
  value_sort : option nat;
  family_premise : option nat
}.

Record StoredRow := {
  original : Declaration;
  call_position : option nat
}.

Fixpoint publish (next : nat) (source : list Declaration)
    : list StoredRow * list nat :=
  match source with
  | [] => ([], [])
  | row :: rest =>
      match value_sort row with
      | Some sort =>
          let '(rows, domain) := publish (S next) rest in
          ({| original := row; call_position := Some next |} :: rows,
           sort :: domain)
      | None =>
          let '(rows, domain) := publish next rest in
          ({| original := row; call_position := None |} :: rows, domain)
      end
  end.

Inductive ExactRoster : nat -> list Declaration -> list StoredRow -> list nat -> Prop :=
| RosterEmpty : forall next, ExactRoster next [] [] []
| RosterValue : forall next row rest rows domain sort,
    value_sort row = Some sort ->
    ExactRoster (S next) rest rows domain ->
    ExactRoster next (row :: rest)
      ({| original := row; call_position := Some next |} :: rows) (sort :: domain)
| RosterLegacy : forall next row rest rows domain,
    value_sort row = None ->
    ExactRoster next rest rows domain ->
    ExactRoster next (row :: rest)
      ({| original := row; call_position := None |} :: rows) domain.

Theorem publication_has_exact_roster : forall source next,
  ExactRoster next source (fst (publish next source)) (snd (publish next source)).
Proof.
  induction source as [|row rest IH]; intros next; simpl.
  - constructor.
  - destruct (value_sort row) as [sort|] eqn:Hsort.
    + specialize (IH (S next)).
      destruct (publish (S next) rest) as [rows domain]; simpl in *.
      econstructor; eauto.
    + specialize (IH next).
      destruct (publish next rest) as [rows domain]; simpl in *.
      econstructor; eauto.
Qed.

Theorem stored_rows_retain_the_complete_source : forall next source rows domain,
  ExactRoster next source rows domain -> map original rows = source.
Proof.
  intros next source rows domain H; induction H; simpl; congruence.
Qed.

Theorem public_domain_contains_exactly_prepared_value_sorts : forall next source rows domain,
  ExactRoster next source rows domain ->
  domain = fold_right (fun row tail =>
    match value_sort row with Some sort => sort :: tail | None => tail end) [] source.
Proof.
  intros next source rows domain H; induction H; simpl; try reflexivity;
    rewrite H, <- IHExactRoster; reflexivity.
Qed.

Theorem call_positions_select_their_exact_prepared_sorts : forall next source rows domain,
  ExactRoster next source rows domain -> forall row position,
  In row rows -> call_position row = Some position ->
  next <= position /\ nth_error domain (position - next) = value_sort (original row).
Proof.
  intros next source rows domain H; induction H; intros stored position Hin Hposition.
  - contradiction.
  - destruct Hin as [<-|Hin].
    + simpl in Hposition; inversion Hposition; subst.
      rewrite Nat.sub_diag; simpl; auto.
    + specialize (IHExactRoster stored position Hin Hposition) as [Hbound Hlookup].
      split; [lia|].
      replace (position - next) with (S (position - S next)) by lia.
      simpl; exact Hlookup.
  - destruct Hin as [<-|Hin].
    + discriminate.
    + eapply IHExactRoster; eauto.
Qed.

Theorem absent_value_sorts_have_no_call_slot : forall next source rows domain,
  ExactRoster next source rows domain -> forall row,
  In row rows -> (call_position row = None <-> value_sort (original row) = None).
Proof.
  intros next source rows domain H; induction H; intros stored Hin.
  - contradiction.
  - destruct Hin as [<-|Hin].
    + simpl; rewrite H; split; discriminate.
    + eapply IHExactRoster; eauto.
  - destruct Hin as [<-|Hin].
    + simpl; rewrite H; tauto.
    + eapply IHExactRoster; eauto.
Qed.

Definition CompleteDeclaration (row : Declaration) : Prop :=
  value_sort row = None -> exists premise, family_premise row = Some premise.

Theorem legacy_rows_retain_their_required_premise : forall next source rows domain,
  ExactRoster next source rows domain -> Forall CompleteDeclaration source ->
  forall row, In row rows -> call_position row = None ->
  exists premise, family_premise (original row) = Some premise.
Proof.
  intros next source rows domain H Hcomplete row Hin Hnone.
  pose proof (stored_rows_retain_the_complete_source _ _ _ _ H) as Hsource.
  apply Forall_forall with (x := original row) in Hcomplete.
  - apply Hcomplete. apply (absent_value_sorts_have_no_call_slot _ _ _ _ H row Hin).
    exact Hnone.
  - rewrite <- Hsource. apply in_map; exact Hin.
Qed.

End RewriteRegistrationCallDomain.
