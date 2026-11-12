From Stdlib Require Import List Arith Bool.
From RhoBridge Require Import AdmittedGeneratedHashScheduling.
Import ListNotations.

Module RewriteIndexedScopeObservations.
Module Schedule := AdmittedGeneratedHashScheduling.AdmittedGeneratedHashScheduling.
Record ScopeValue := scope_value { saved_pattern : nat; saved_body : nat }.
Inductive Field := Required (value : ScopeValue) | Optional (value : option ScopeValue).
Definition contents field := match field with Required value => Some value | Optional value => value end.
Record Visit := visit { source_index : nat; category : nat; role : nat; depth : nat; body : nat }.
Definition visits index category (select_role : nat -> nat) child_depth field :=
  match contents field with
  | None => []
  | Some value => [visit index category (select_role index) child_depth (saved_body value)]
  end.

Theorem absent_scope_has_no_observation_body : forall index category role depth,
  visits index category role depth (Optional None) = [].
Proof. reflexivity. Qed.

Theorem present_scope_uses_original_ordinal_category_role_and_depth :
  forall index category role depth value,
  visits index category role depth (Required value) =
    [visit index category (role index) depth (saved_body value)] /\
  visits index category role depth (Optional (Some value)) =
    visits index category role depth (Required value).
Proof. intros; split; reflexivity. Qed.

Theorem pattern_identity_cannot_change_body_observations :
  forall index category role depth left right body,
  visits index category role depth (Required (scope_value left body)) =
  visits index category role depth (Required (scope_value right body)).
Proof. reflexivity. Qed.

Inductive DebugEvent := Absent | OpenSome | CloseSome | OpenScope | CloseScope
  | Pattern (value : nat) | Body (value : nat).
Definition debug_scope value := [OpenScope; Pattern (saved_pattern value); Body (saved_body value); CloseScope].
Definition debug_field field := match field with
  | Required value => debug_scope value
  | Optional None => [Absent]
  | Optional (Some value) => OpenSome :: debug_scope value ++ [CloseSome]
  end.

Theorem optional_debug_wraps_exactly_the_existing_scope : forall value,
  debug_field (Optional (Some value)) =
    OpenSome :: debug_field (Required value) ++ [CloseSome].
Proof. reflexivity. Qed.

Theorem indexed_debug_groups_keep_forward_field_order : forall fields pending,
  Schedule.pop_order (pending ++ Schedule.deferred_pushes (map debug_field fields)) =
    concat (map debug_field fields) ++ Schedule.pop_order pending.
Proof. intros. apply Schedule.reverse_fields_preserve_field_and_element_order. Qed.

Definition source_requests field : list (nat * nat) :=
  [(2, 1)] ++ (match field with Required _ => [] | Optional _ => [(1, 0)] end) ++
  (match contents field with None => [] | Some _ => [(1, 0); (3, 1)] end).
Definition totals requests :=
  fold_right (fun charge rest => (fst charge + fst rest, snd charge + snd rest)) (0, 0) requests.

Theorem checked_source_requests_are_exact_role_presence_projection_and_job : forall field,
  totals (source_requests field) = match field with
  | Required _ => (6, 2) | Optional None => (3, 1) | Optional (Some _) => (7, 2) end.
Proof. intros [value|[value|]]; reflexivity. Qed.

Fixpoint all_granted (grants : list bool) (requests : list (nat * nat)) := match requests, grants with
  | [], _ => true
  | _ :: rest, true :: tail => all_granted tail rest
  | _, _ => false
  end.
Definition queued index category role depth field grants :=
  if all_granted grants (source_requests field)
  then visits index category role depth field else [].

Theorem checked_source_refusal_prevents_body_queue :
  forall index category role depth field grants,
  all_granted grants (source_requests field) = false ->
  queued index category role depth field grants = [].
Proof. intros. unfold queued. now rewrite H. Qed.

Theorem successful_checked_source_keeps_the_ordinary_observation :
  forall index category role depth field grants,
  all_granted grants (source_requests field) = true ->
  queued index category role depth field grants = visits index category role depth field.
Proof. intros. unfold queued. now rewrite H. Qed.
End RewriteIndexedScopeObservations.
