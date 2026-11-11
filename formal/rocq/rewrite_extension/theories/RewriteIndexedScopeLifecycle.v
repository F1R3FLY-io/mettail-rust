From Stdlib Require Import List Arith Lia.
From RhoBridge Require Import ScalarArcBindingReservation ScopeBindingReservation.
Import ListNotations.

Module RewriteIndexedScopeLifecycle.
Module S := ScalarArcBindingReservation.
Module R := ScopeBindingReservation.
Module D := S.D.

Definition optional_copy mode present : D.Counts := fun event =>
  S.optional_construction mode present event +
  if present then R.scope_shell event else 0.

Definition optional_cleanup mode present : D.Counts := fun event =>
  S.optional_cleanup mode present event +
  if present then D.atom D.NativeWork event else 0.

Definition optional_local mode present : D.Counts := fun event =>
  optional_copy mode present event + optional_cleanup mode present event.

Theorem optional_scope_adds_only_shell_and_unpack : forall mode present event,
  optional_local mode present event = S.optional_local mode present event +
    if present then R.scope_shell event + D.atom D.NativeWork event else 0.
Proof.
  intros. unfold optional_local, optional_copy, optional_cleanup, S.optional_local.
  destruct present; lia.
Qed.

Theorem optional_scope_exact_local_charge : forall mode present,
  D.weighted D.base_work_weight (optional_local mode present) =
    (if present then match mode with S.CloneMode => 9 | S.OpenCloseMode => 10 end else 5) /\
  D.weighted D.record_weight (optional_local mode present) =
    (if present then match mode with S.CloneMode => 4 | S.OpenCloseMode => 5 end else 2) /\
  D.weighted D.byte_weight (optional_local mode present) = 0.
Proof. intros [] []; repeat split; reflexivity. Qed.

Inductive FieldAction := ReserveField | CopyPattern | TakeBody | WrapScope.

Definition admissions (fields : list bool) : list FieldAction := map (fun _ => ReserveField) fields.
Definition copies (fields : list bool) : list FieldAction :=
  flat_map (fun (present : bool) => if present then [CopyPattern] else []) fields.
Definition takes mode (fields : list bool) : list FieldAction :=
  match mode with
  | S.CloneMode => []
  | S.OpenCloseMode => flat_map (fun (present : bool) => if present then [TakeBody] else []) fields
  end.
Definition wrappers (fields : list bool) : list FieldAction :=
  flat_map (fun (present : bool) => if present then [WrapScope] else []) fields.
Definition fallible_prefix mode fields := admissions fields ++ copies fields ++ takes mode fields.
Definition assembly mode fields := fallible_prefix mode fields ++ wrappers fields.

Theorem absent_scope_has_no_pattern_body_or_scope_work : forall mode,
  assembly mode [false] = [ReserveField].
Proof. intros []; reflexivity. Qed.

Theorem clone_keeps_the_existing_shallow_body_policy : forall fields,
  takes S.CloneMode fields = [].
Proof. reflexivity. Qed.

Theorem all_fallible_field_steps_precede_scope_wrapping : forall mode fields,
  ~ In WrapScope (fallible_prefix mode fields).
Proof.
  intros mode fields. unfold fallible_prefix, admissions, copies, takes.
  repeat rewrite in_app_iff. destruct mode;
    induction fields as [|present rest IH]; simpl in *; [tauto| |tauto|];
    destruct present; simpl in *; intuition discriminate.
Qed.

Theorem scope_wrapping_preserves_source_presence_order : forall fields,
  length (wrappers fields) = length (filter (fun (present : bool) => present) fields).
Proof.
  induction fields as [|present rest IH]; [reflexivity|].
  destruct present; simpl in *; now rewrite IH.
Qed.
End RewriteIndexedScopeLifecycle.
