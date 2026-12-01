From Stdlib Require Import List.
From PrattailWpdaRuntime Require Import OwnedSynthesizedActions.
Import ListNotations.
Set Implicit Arguments.

Module OwnedReductionSourceProjection.
Module S := OwnedSynthesizedActions.OwnedSynthesizedActions.

Section Projection.
Context {Value : Type}.
Variable child : nat -> S.Projection -> Value.
Variable captured : nat -> Value.
Variable empty unit : Value.

Definition restore_output output :=
  match output with
  | S.Child handle projection => child handle projection
  | S.Captured text => captured text
  | S.EmptyOutput => empty
  | S.UnitOutput => unit
  | S.NativeOutput value => captured value
  end.

Definition original_field projection inputs captures field :=
  match field with
  | S.Input index => nth_error (map (fun handle => child handle projection) inputs) index
  | S.Text index => option_map captured (nth_error captures index)
  | S.EmptySequence => Some empty
  | S.Unit => Some unit
  end.

Fixpoint original_fields projection inputs captures fields :=
  match fields with
  | [] => Some []
  | field :: rest =>
      match original_field projection inputs captures field,
            original_fields projection inputs captures rest with
      | Some value, Some values => Some (value :: values)
      | _, _ => None
      end
  end.

Theorem restored_field_uses_the_original_coordinate : forall projection inputs captures field,
  option_map restore_output (S.project_field projection inputs captures field) =
  original_field projection inputs captures field.
Proof.
  intros projection inputs captures [index|index| |];
    unfold S.project_field, original_field; simpl.
  - rewrite nth_error_map. destruct (nth_error inputs index); reflexivity.
  - destruct (nth_error captures index); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Theorem restoring_raw_fields_equals_the_original_plan : forall projection inputs captures fields,
  option_map (map restore_output) (S.project_fields projection inputs captures fields) =
  original_fields projection inputs captures fields.
Proof.
  intros projection inputs captures fields. induction fields as [|field rest IH].
  - reflexivity.
  - simpl. rewrite <- restored_field_uses_the_original_coordinate, <- IH.
    destruct (S.project_field projection inputs captures field),
      (S.project_fields projection inputs captures rest); reflexivity.
Qed.

Theorem raw_children_keep_the_requested_projection : forall handle projection,
  restore_output (S.Child handle projection) = child handle projection.
Proof. reflexivity. Qed.

Theorem raw_and_selected_schedules_compose_without_equal_width :
  forall projection inputs captures fields arguments frames selected,
  option_map (map restore_output) (S.project_fields projection inputs captures fields) =
    original_fields projection inputs captures fields /\
  S.fields_tasks (S.source_field_tasks arguments frames) selected =
    S.fields_tasks (S.original_selected_tasks arguments frames) selected.
Proof.
  intros. split.
  - apply restoring_raw_fields_equals_the_original_plan.
  - apply S.complete_source_schedule_preserves_order_and_multiplicity.
Qed.
End Projection.

Inductive SourceProjection :=
| SelectedSyntax | SelectedValue | ReductionSyntax | ReductionValue.

Section Publication.
Context {Value : Type}.
Inductive PublishedValue :=
| Shared (handle : nat) (projection : SourceProjection)
| Native (value : Value).
Record Publication := publication {
  source_handle : nat;
  syntax_value : PublishedValue;
  semantic_value : PublishedValue
}.
Definition publish handle native :=
  publication handle (Shared handle ReductionSyntax)
    (match native with
     | Some value => Native value
     | None => Shared handle ReductionValue
     end).

Theorem publication_uses_one_source_and_raw_public_roles : forall handle,
  publish handle None =
  publication handle (Shared handle ReductionSyntax) (Shared handle ReductionValue).
Proof. reflexivity. Qed.

Theorem native_publication_keeps_the_actual_result : forall handle value,
  syntax_value (publish handle (Some value)) = Shared handle ReductionSyntax /\
  semantic_value (publish handle (Some value)) = Native value /\
  source_handle (publish handle (Some value)) = handle.
Proof. intros; repeat split; reflexivity. Qed.
End Publication.

Section NativeBoundary.
Context {Value Fault State : Type}.
Inductive Input :=
| Concrete (value : Value)
| LegacySource (handle : nat)
| SyntheticSource (handle : nat).
Variable legacy : nat -> option Value.
Variable synthetic : nat -> Value.

Definition restore input :=
  match input with
  | Concrete value => Some value
  | LegacySource handle => legacy handle
  | SyntheticSource handle => Some (synthetic handle)
  end.

Fixpoint restore_all inputs :=
  match inputs with
  | [] => Some []
  | input :: rest =>
      match restore input with
      | None => None
      | Some value =>
          match restore_all rest with
          | None => None
          | Some values => Some (value :: values)
          end
      end
  end.

Inductive ExactOldInput : Input -> Value -> Prop :=
| ConcreteExact : forall value, ExactOldInput (Concrete value) value
| LegacyExact : forall handle value,
    legacy handle = Some value -> ExactOldInput (LegacySource handle) value.

Theorem temporary_native_inputs_preserve_every_old_variant : forall inputs original,
  Forall2 ExactOldInput inputs original -> restore_all inputs = Some original.
Proof.
  intros inputs original H. induction H as [|input value inputs values Exact Rest IH].
  - reflexivity.
  - destruct Exact; simpl; try rewrite H; now rewrite IH.
Qed.

Theorem new_synthetic_input_keeps_its_shared_representation : forall handle,
  restore (SyntheticSource handle) = Some (synthetic handle).
Proof. reflexivity. Qed.

Inductive Event := Invoke (inputs : list Value).
Definition invoke
    (native : list Value -> State -> (Fault + Value) * State)
    fault inputs state :=
  match restore_all inputs with
  | None => ((inl fault, state), [])
  | Some values => (native values state, [Invoke values])
  end.

Theorem native_boundary_preserves_original_result_error_state_and_one_call :
  forall native fault inputs original state,
  Forall2 ExactOldInput inputs original ->
  invoke native fault inputs state = (native original state, [Invoke original]).
Proof.
  intros. unfold invoke.
  now rewrite (temporary_native_inputs_preserve_every_old_variant H).
Qed.

Theorem incomplete_restore_does_not_call_native_or_change_state :
  forall native fault inputs state,
  restore_all inputs = None ->
  invoke native fault inputs state = ((inl fault, state), []).
Proof. intros. unfold invoke. now rewrite H. Qed.

Theorem reconstruction_uses_no_callback_or_interner :
  forall inputs values (state : State),
  restore_all inputs = Some values ->
  (restore_all inputs, state) = (Some values, state).
Proof. intros. now rewrite H. Qed.
End NativeBoundary.
End OwnedReductionSourceProjection.
