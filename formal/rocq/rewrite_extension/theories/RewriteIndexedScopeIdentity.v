From Stdlib Require Import List Arith Bool.
From RhoBridge Require Import AdmittedGeneratedHashScheduling GeneratedHashHandlerControl.
Import ListNotations.

Module RewriteIndexedScopeIdentity.
Module Schedule := AdmittedGeneratedHashScheduling.AdmittedGeneratedHashScheduling.
Module Control := GeneratedHashHandlerControl.GeneratedHashHandlerControl.
Module Demand := Control.D.

Record ScopeValue := scope_value { pattern : nat; binder_count : nat; body : nat }.
Inductive Field := Required (value : ScopeValue) | Optional (value : option ScopeValue).
Inductive Event := Presence (present : bool) | Pattern (value : nat)
  | Arity (value : nat) | Body (value : nat).
Definition exact_scope value := [Pattern (pattern value); Body (body value)].
Definition semantic_scope (multiple : bool) value :=
  [Arity (if multiple then binder_count value else 1); Body (body value)].
Definition field_events (observe : ScopeValue -> list Event) field :=
  match field with
  | Required value => observe value
  | Optional None => [Presence false]
  | Optional (Some value) => Presence true :: observe value
  end.
Definition exact_events := field_events exact_scope.
Definition semantic_events multiple := field_events (semantic_scope multiple).

Theorem optional_absence_has_only_its_presence_event : forall observe,
  field_events observe (Optional None) = [Presence false].
Proof. reflexivity. Qed.

Theorem present_exact_scope_keeps_its_pattern_then_body : forall value,
  exact_events (Required value) = [Pattern (pattern value); Body (body value)] /\
  exact_events (Optional (Some value)) =
    [Presence true; Pattern (pattern value); Body (body value)].
Proof. intros; split; reflexivity. Qed.

Theorem semantic_scope_retains_arity_and_body_without_pattern_identity :
  forall multiple left right,
  binder_count left = binder_count right -> body left = body right ->
  semantic_scope multiple left = semantic_scope multiple right.
Proof. intros [] [lp la lb] [rp ra rb]; simpl; intros; subst; reflexivity. Qed.

Theorem empty_multiple_scope_still_observes_its_body : forall pattern body,
  semantic_events true (Optional (Some (scope_value pattern 0 body))) =
    [Presence true; Arity 0; Body body].
Proof. reflexivity. Qed.

Theorem a_single_scope_observes_one_binder : forall pattern count body,
  semantic_events false (Required (scope_value pattern count body)) = [Arity 1; Body body].
Proof. reflexivity. Qed.

Theorem optional_presence_cannot_equal_absence : forall observe value,
  field_events observe (Optional (Some value)) <> field_events observe (Optional None).
Proof. intros observe value H. discriminate H. Qed.

Theorem indexed_scope_events_keep_existing_forward_field_order : forall observe fields pending,
  Schedule.pop_order (pending ++ Schedule.deferred_pushes (map (field_events observe) fields)) =
  concat (map (field_events observe) fields) ++ Schedule.pop_order pending.
Proof. intros. apply Schedule.reverse_fields_preserve_field_and_element_order. Qed.

Definition field_control field := match field with
  | Required _ => Control.scope_word
  | Optional None => Control.field_word true false
  | Optional (Some _) => Control.field_word true false ++ [Control.ScopeBody; Control.ScopePattern]
  end.
Definition local_work field := match field with Required _ => 3 | Optional None => 2 | Optional (Some _) => 4 end.

Theorem indexed_scope_controls_reuse_exact_required_and_optional_charges : forall field event,
  Control.counts (field_control field) event = local_work field * Demand.atom Demand.NativeWork event.
Proof. intros [value|[value|]] event; destruct event; reflexivity. Qed.

Theorem absent_scope_controls_have_no_scope_access :
  field_control (Optional None) = [Control.FieldHandoff; Control.OptionalMatch].
Proof. apply Control.absent_optional_has_no_pointer_or_payload_control. Qed.
End RewriteIndexedScopeIdentity.
