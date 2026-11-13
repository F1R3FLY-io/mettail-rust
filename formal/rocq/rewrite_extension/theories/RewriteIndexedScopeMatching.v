From Stdlib Require Import List Arith Bool.
From RhoBridge Require Import AdmittedGeneratedHashScheduling.
Import ListNotations.
Module RewriteIndexedScopeMatching.
Module Schedule := AdmittedGeneratedHashScheduling.AdmittedGeneratedHashScheduling.
Record ScopeValue := scope_value { binder_count : nat; body : nat }.
Record BodyTask := body_task { ordinal : nat; category : nat; ground_body : nat; pattern_body : nat }.
Definition dispatch index cat multiple (ground pattern : option ScopeValue) :=
  match ground, pattern with
  | None, None => Some []
  | Some g, Some p =>
      if multiple && negb (Nat.eqb (binder_count g) (binder_count p)) then None
      else Some [body_task index cat (body g) (body p)]
  | _, _ => None
  end.

Theorem absent_pair_has_no_body_task : forall index cat multiple,
  dispatch index cat multiple None None = Some [].
Proof. reflexivity. Qed.

Theorem mixed_presence_refuses : forall index cat multiple value,
  dispatch index cat multiple None (Some value) = None /\
  dispatch index cat multiple (Some value) None = None.
Proof. intros; split; reflexivity. Qed.

Theorem single_scope_keeps_exact_bodies_and_coordinate : forall index cat ground pattern,
  dispatch index cat false (Some ground) (Some pattern) =
    Some [body_task index cat (body ground) (body pattern)].
Proof. reflexivity. Qed.

Theorem equal_multiple_arity_keeps_exact_bodies_and_coordinate :
  forall index cat ground pattern,
  binder_count ground = binder_count pattern ->
  dispatch index cat true (Some ground) (Some pattern) =
    Some [body_task index cat (body ground) (body pattern)].
Proof. intros. unfold dispatch. rewrite H, Nat.eqb_refl. reflexivity. Qed.

Theorem unequal_multiple_arity_refuses : forall index cat ground pattern,
  binder_count ground <> binder_count pattern ->
  dispatch index cat true (Some ground) (Some pattern) = None.
Proof. intros. apply Nat.eqb_neq in H. unfold dispatch. now rewrite H. Qed.

Theorem accepted_present_pair_retains_exact_body_task : forall index cat multiple ground pattern tasks,
  dispatch index cat multiple (Some ground) (Some pattern) = Some tasks ->
  tasks = [body_task index cat (body ground) (body pattern)].
Proof.
  intros. unfold dispatch in H.
  destruct (multiple && negb (Nat.eqb (binder_count ground) (binder_count pattern)));
    inversion H; reflexivity.
Qed.

Theorem field_batches_keep_occurrence_order : forall (pending : list BodyTask) fields,
  Schedule.pop_order (pending ++ Schedule.deferred_pushes fields) =
    concat fields ++ Schedule.pop_order pending.
Proof. intros. apply Schedule.reverse_fields_preserve_field_and_element_order. Qed.

Theorem field_batches_keep_complete_binding_sequence :
  forall (Binding : Type) (bindings : BodyTask -> list Binding) eager pending fields,
  eager ++ Schedule.calls_of_tasks bindings
    (Schedule.pop_order (pending ++ Schedule.deferred_pushes fields)) =
  (eager ++ Schedule.calls_of_tasks bindings (concat fields)) ++
    Schedule.calls_of_tasks bindings (Schedule.pop_order pending).
Proof. intros. apply Schedule.eager_prefix_then_deferred_suffix_is_exact. Qed.
End RewriteIndexedScopeMatching.
