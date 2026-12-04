From Stdlib Require Import List Bool PeanoNat.
Import ListNotations.

Module CompleteStoredHeadAdmission.

Record Field := field {
  field_slot : nat;
  field_kind : nat;
  field_optional : bool;
  field_sort : option nat;
  field_argument : option nat
}.

Record Layout := layout {
  result_sort : nat;
  fields : list Field
}.

Definition check_outer (table : list Layout) index expected width :=
  match nth_error table index with
  | Some row =>
      if Nat.eqb (result_sort row) expected && Nat.eqb (length (fields row)) width
      then Some row else None
  | None => None
  end.

Inductive Presence :=
| Direct (kind child : nat)
| Absent
| Present (kind child : nat).

Definition check_presence selected observed : option (option nat) :=
  match field_optional selected, observed with
  | false, Direct kind child
  | true, Present kind child =>
      if Nat.eqb kind (field_kind selected) then Some (Some child) else None
  | true, Absent => Some None
  | _, _ => None
  end.

Definition AdmittedPresence selected observed child :=
  match field_optional selected, observed with
  | false, Direct kind actual
  | true, Present kind actual => kind = field_kind selected /\ child = Some actual
  | true, Absent => child = None
  | _, _ => False
  end.

Record FieldStep := field_step {
  step_layout : nat;
  step_position : nat;
  step_field : Field;
  step_child : option nat;
  step_frame : option nat
}.

Definition check_field (table : list Layout) index position observed current :=
  match nth_error table index with
  | None => None
  | Some row => match nth_error (fields row) position with
    | None => None
    | Some selected =>
        if Nat.eqb (field_slot selected) position then
          match check_presence selected observed with
          | Some child => Some (field_step index position selected child current)
          | None => None
          end
        else None
    end
  end.

Theorem checked_outer_selects_exact_row : forall table index expected width row,
  check_outer table index expected width = Some row ->
  nth_error table index = Some row /\ result_sort row = expected /\
  length (fields row) = width.
Proof.
  intros table index expected width row H.
  unfold check_outer in H.
  destruct (nth_error table index) as [selected|] eqn:Hrow; try discriminate.
  destruct (Nat.eqb (result_sort selected) expected &&
    Nat.eqb (length (fields selected)) width) eqn:Hguard; try discriminate.
  inversion H; subst row. apply andb_true_iff in Hguard as [Hsort Hwidth].
  apply Nat.eqb_eq in Hsort. apply Nat.eqb_eq in Hwidth. auto.
Qed.

Theorem checked_field_retains_exact_obligation :
  forall table index position observed current result,
  check_field table index position observed current = Some result ->
  exists row selected child,
    nth_error table index = Some row /\
    nth_error (fields row) position = Some selected /\
    field_slot selected = position /\
    AdmittedPresence selected observed child /\
    result = field_step index position selected child current.
Proof.
  intros table index position observed current result H.
  unfold check_field in H.
  destruct (nth_error table index) as [row|] eqn:Hrow; try discriminate.
  destruct (nth_error (fields row) position) as [selected|] eqn:Hfield; try discriminate.
  destruct (Nat.eqb (field_slot selected) position) eqn:Hslot; try discriminate.
  apply Nat.eqb_eq in Hslot.
  destruct (check_presence selected observed) as [child|] eqn:Hpresence; try discriminate.
  inversion H; subst result. exists row, selected, child.
  repeat split; try assumption; try reflexivity.
  unfold check_presence in Hpresence. unfold AdmittedPresence.
  destruct (field_optional selected), observed; try discriminate;
    try (inversion Hpresence; reflexivity).
  all: destruct (Nat.eqb kind (field_kind selected)) eqn:Hkind; try discriminate.
  all: apply Nat.eqb_eq in Hkind; inversion Hpresence; auto.
Qed.

Section StoredDispatch.

Context {Observed Rule : Type}.

Fixpoint observe_stored_contexts (is_outer : Observed -> bool)
    (seen : bool) (checks : list Observed) : bool :=
  match checks with
  | [] => seen
  | current :: remaining =>
      observe_stored_contexts is_outer (seen || is_outer current) remaining
  end.

Inductive StoredMatchRoute :=
| StoredHorn (selected : list Rule)
| OriginalPositional (selected : list Rule).

Definition dispatch_validation (validation : option bool)
    (selected original : list Rule) : option StoredMatchRoute :=
  match validation with
  | None => None
  | Some true => Some (StoredHorn selected)
  | Some false => Some (OriginalPositional original)
  end.

Theorem completed_observation_has_exact_stored_flag :
  forall is_outer checks seen,
  observe_stored_contexts is_outer seen checks =
    (seen || existsb is_outer checks).
Proof.
  intros is_outer checks. induction checks as [|current remaining IH]; intros seen.
  - destruct seen; reflexivity.
  - cbn [observe_stored_contexts existsb]. rewrite IH.
    destruct seen, (is_outer current); reflexivity.
Qed.

Theorem checked_observation_selects_exact_dispatch :
  forall is_outer required checks selected original,
  (forall current, In current required -> In current checks) ->
  (forall current, In current required -> is_outer current = true ->
    dispatch_validation
      (Some (observe_stored_contexts is_outer false checks)) selected original =
    Some (StoredHorn selected)) /\
  ((forall current, In current checks -> is_outer current = false) ->
    dispatch_validation
      (Some (observe_stored_contexts is_outer false checks)) selected original =
    Some (OriginalPositional original)) /\
  dispatch_validation None selected original = None.
Proof.
  intros is_outer required checks selected original Covered.
  rewrite !completed_observation_has_exact_stored_flag. cbn [orb].
  split.
  - intros current Member Outer.
    assert (Found : existsb is_outer checks = true).
    { apply existsb_exists. exists current. split; [apply Covered; exact Member|exact Outer]. }
    rewrite Found. reflexivity.
  - split.
    + intros Ordinary.
      destruct (existsb is_outer checks) eqn:Found; [|reflexivity].
      apply existsb_exists in Found as [current [Member Outer]].
      rewrite (Ordinary current Member) in Outer. discriminate.
    + reflexivity.

Qed.

End StoredDispatch.

End CompleteStoredHeadAdmission.
