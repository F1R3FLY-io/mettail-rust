From Stdlib Require Import List Arith.
Import ListNotations.
Set Implicit Arguments.

Module AuthoredActionOccurrenceRetention.

Record Cursor := cursor {
  declaration_index : nat;
  syntax_index : nat;
  action_index : nat
}.

Inductive Source :=
| ParamSource (declaration syntax : nat)
| CaptureSource (syntax : nat)
| LegacySource (item : nat).

Record Occurrence := occurrence {
  input_index : nat;
  source : Source
}.

Definition parameter_at c :=
  occurrence (action_index c) (ParamSource (declaration_index c) (syntax_index c)).
Definition capture_at c :=
  occurrence (action_index c) (CaptureSource (syntax_index c)).
Definition advance_parameter c :=
  cursor (S (declaration_index c)) (S (syntax_index c)) (S (action_index c)).
Definition advance_capture c :=
  cursor (declaration_index c) (S (syntax_index c)) (S (action_index c)).

Theorem parameter_retains_all_three_coordinates : forall c,
  input_index (parameter_at c) = action_index c /\
  source (parameter_at c) = ParamSource (declaration_index c) (syntax_index c).
Proof. intros; split; reflexivity. Qed.

Theorem token_capture_never_acquires_a_parameter : forall c,
  source (capture_at c) = CaptureSource (syntax_index c) /\
  declaration_index (advance_capture c) = declaration_index c /\
  action_index (advance_capture c) = S (action_index c).
Proof. intros; repeat split; reflexivity. Qed.

Theorem parameter_advance_preserves_exact_cursor_order : forall c,
  declaration_index (advance_parameter c) = S (declaration_index c) /\
  syntax_index (advance_parameter c) = S (syntax_index c) /\
  action_index (advance_parameter c) = S (action_index c).
Proof. intros; repeat split; reflexivity. Qed.

Section Lookup.
Context {P S : Type}.
Definition select_parameter (parameters : list P) (syntax : list S) c :=
  match nth_error parameters (declaration_index c), nth_error syntax (syntax_index c) with
  | Some parameter, Some item => Some (parameter_at c, parameter, item)
  | _, _ => None
  end.

Theorem retained_parameter_selects_exact_original_payload : forall parameters syntax c row parameter item,
  select_parameter parameters syntax c = Some (row, parameter, item) ->
  row = parameter_at c /\
  nth_error parameters (declaration_index c) = Some parameter /\
  nth_error syntax (syntax_index c) = Some item.
Proof.
  intros parameters syntax c row parameter item H.
  unfold select_parameter in H.
  destruct (nth_error parameters (declaration_index c)) eqn:P0; try discriminate.
  destruct (nth_error syntax (syntax_index c)) eqn:S0; try discriminate.
  inversion H; subst; repeat split; assumption || reflexivity.
Qed.

Theorem missing_source_coordinate_cannot_publish : forall parameters syntax c,
  nth_error parameters (declaration_index c) = None \/
  nth_error syntax (syntax_index c) = None ->
  select_parameter parameters syntax c = None.
Proof.
  intros parameters syntax c [H|H]; unfold select_parameter; rewrite H.
  - reflexivity.
  - destruct (nth_error parameters (declaration_index c)); reflexivity.
Qed.
End Lookup.

Theorem collection_and_atomic_coordinates_remain_distinct :
  parameter_at (cursor 0 0 0) <> parameter_at (cursor 0 1 0) /\
  parameter_at (cursor 0 1 0) <> parameter_at (cursor 0 2 0).
Proof. split; discriminate. Qed.

Theorem legacy_input_never_becomes_parameter_zero : forall syntax,
  occurrence 0 (LegacySource 0) <> occurrence 0 (ParamSource 0 syntax).
Proof. intros; discriminate. Qed.

Section Retention.
Context {Descriptor Witness Fault : Type}.
Definition retain (candidate : option (Descriptor * Witness))
    (admit : Witness -> Fault + unit) : Fault + option (Descriptor * Witness) :=
  match candidate with
  | None => inr None
  | Some (descriptor, witness) =>
      match admit witness with
      | inl fault => inl fault
      | inr _ => inr (Some (descriptor, witness))
      end
  end.

Theorem no_selected_candidate_publishes_no_witness : forall admit,
  retain None admit = inr None.
Proof. reflexivity. Qed.

Theorem successful_retention_erases_to_original_descriptor : forall descriptor witness admit result,
  retain (Some (descriptor, witness)) admit = inr result ->
  option_map fst result = Some descriptor /\ result = Some (descriptor, witness).
Proof.
  intros descriptor witness admit result H; unfold retain in H.
  destruct (admit witness); try discriminate. inversion H; subst; split; reflexivity.
Qed.

Theorem first_retention_refusal_has_no_partial_output : forall descriptor witness admit fault,
  admit witness = inl fault -> retain (Some (descriptor, witness)) admit = inl fault.
Proof. intros; unfold retain; now rewrite H. Qed.

Theorem full_binder_witness_is_retained_without_projection : forall descriptor witness admit,
  admit witness = inr tt ->
  retain (Some (descriptor, witness)) admit = inr (Some (descriptor, witness)).
Proof. intros; unfold retain; now rewrite H. Qed.
End Retention.

Section Origins.
Context {Rule Production : Type}.
Record Origin := origin {
  original_rule : Rule;
  normalized_rule : Rule;
  production : Production;
  roster : nat
}.

Theorem retained_origins_do_not_identify_original_and_normalized : forall original normalized owner index,
  original_rule (origin original normalized owner index) = original /\
  normalized_rule (origin original normalized owner index) = normalized /\
  production (origin original normalized owner index) = owner /\
  roster (origin original normalized owner index) = index.
Proof. intros; repeat split; reflexivity. Qed.
End Origins.

End AuthoredActionOccurrenceRetention.
