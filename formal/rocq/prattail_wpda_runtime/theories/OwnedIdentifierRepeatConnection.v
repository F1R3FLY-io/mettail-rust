From Stdlib Require Import List Bool Arith.
From PrattailWpdaRuntime Require Import OwnedBinderPatternErasure.
Import ListNotations.
Set Implicit Arguments.

Module OwnedIdentifierRepeatConnection.

Section Identifier.
Context {Payload : Type}.
Record Token := {
  token_id : nat;
  builtin_identifier : bool;
  token_payload : Payload
}.
Definition observed_identifier (rows : list (option bool)) token :=
  match nth_error rows (token_id token) with
  | Some (Some true) => true
  | _ => false
  end.
Definition retained_identifier tokens rows :=
  find (observed_identifier rows) tokens.
Definition identifier_token tokens metadata :=
  match find builtin_identifier tokens with
  | Some token => Some token
  | None =>
      match metadata with
      | Some rows =>
          if Nat.eqb (length rows) (length tokens)
          then retained_identifier tokens rows
          else None
      | None => None
      end
  end.

Theorem builtin_selection_is_unchanged : forall tokens metadata token,
  find builtin_identifier tokens = Some token ->
  identifier_token tokens metadata = Some token.
Proof. intros; unfold identifier_token; now rewrite H. Qed.

Theorem missing_metadata_is_not_a_default : forall tokens,
  find builtin_identifier tokens = None ->
  identifier_token tokens None = None.
Proof. intros; unfold identifier_token; now rewrite H. Qed.

Theorem wrong_metadata_length_refuses : forall tokens rows,
  find builtin_identifier tokens = None ->
  length rows <> length tokens ->
  identifier_token tokens (Some rows) = None.
Proof.
  intros tokens rows Hbuiltin Hlength.
  unfold identifier_token; rewrite Hbuiltin.
  destruct (Nat.eqb (length rows) (length tokens)) eqn:E; auto.
  apply Nat.eqb_eq in E; contradiction.
Qed.

Theorem retained_selection_has_exact_source_row : forall tokens rows token,
  retained_identifier tokens rows = Some token ->
  In token tokens /\ nth_error rows (token_id token) = Some (Some true).
Proof.
  intros tokens rows token H.
  unfold retained_identifier in H.
  apply find_some in H. destruct H as [Hin Hrow].
  split; auto. unfold observed_identifier in Hrow.
  destruct (nth_error rows (token_id token)) as [[b|]|] eqn:E;
    try discriminate.
  destruct b; congruence.
Qed.

Theorem missing_or_other_rows_cannot_select : forall tokens rows,
  (forall token, In token tokens ->
    nth_error rows (token_id token) <> Some (Some true)) ->
  retained_identifier tokens rows = None.
Proof.
  intros tokens rows H.
  destruct (retained_identifier tokens rows) as [token|] eqn:E; auto.
  apply retained_selection_has_exact_source_row in E.
  destruct E as [Hin Hrow]. exfalso; now apply (H token Hin).
Qed.

Theorem retained_selection_preserves_the_whole_token : forall tokens rows token,
  find builtin_identifier tokens = None ->
  length rows = length tokens ->
  retained_identifier tokens rows = Some token ->
  identifier_token tokens (Some rows) = Some token.
Proof.
  intros tokens rows token Hbuiltin Hlength Hselected.
  unfold identifier_token; rewrite Hbuiltin, Hlength, Nat.eqb_refl.
  exact Hselected.
Qed.
End Identifier.

Inductive Syntax := CaptureIdent (name : nat) | OtherSyntax.
Definition repeat_slot list_kind plain_text multiple body selected :=
  if list_kind && plain_text && multiple then
    match body with
    | [CaptureIdent name] => if Nat.eqb name selected then Some name else None
    | _ => None
    end
  else None.

Theorem exact_repeat_uses_one_original_slot : forall name,
  repeat_slot true true true [CaptureIdent name] name = Some name.
Proof. intro; cbn; now rewrite Nat.eqb_refl. Qed.

Theorem accepted_repeat_has_exact_shape : forall list_kind plain_text multiple body selected slot,
  repeat_slot list_kind plain_text multiple body selected = Some slot ->
  list_kind = true /\ plain_text = true /\ multiple = true /\
  body = [CaptureIdent selected] /\ slot = selected.
Proof.
  intros [] [] [] body selected slot H; try discriminate.
  destruct body as [|[name|] [|next rest]]; try discriminate.
  cbn in H. destruct (Nat.eqb name selected) eqn:E; try discriminate.
  apply Nat.eqb_eq in E. inversion H; subst. auto.
Qed.

Theorem unproved_decoder_or_evaluation_refuses : forall list_kind multiple body selected,
  repeat_slot list_kind false multiple body selected = None.
Proof. intros [] [] body selected; reflexivity. Qed.

Section RepeatPayload.
Context {Name Var State : Type}.
Variable intern : Name -> State -> Var * State.
Inductive RawValue := Text (name : Name) | ListValue (entries : list RawValue).
Definition original_repeat names :=
  ListValue (fold_right (fun name entries => Text name :: entries) [] names).
Definition retained_repeat names state :=
  let '(variables, final, calls) :=
    OwnedBinderPatternErasure.materialize intern names state in
  ((ListValue (map Text names), variables), final, calls).

Theorem repeat_text_list_matches_original_collection : forall names,
  ListValue (map Text names) = original_repeat names.
Proof.
  intros; unfold original_repeat. f_equal.
Qed.

Theorem repeat_keeps_original_interned_identities : forall names state variables final calls,
  OwnedBinderPatternErasure.materialize intern names state = (variables, final, calls) ->
  retained_repeat names state =
    ((original_repeat names, variables), final, calls).
Proof.
  intros; unfold retained_repeat; rewrite H.
  now rewrite repeat_text_list_matches_original_collection.
Qed.

Theorem repeat_retains_original_pattern_and_state : forall names state variables final calls,
  OwnedBinderPatternErasure.materialize intern names state = (variables, final, calls) ->
  OwnedBinderPatternErasure.original_pattern intern true names state =
    Some (OwnedBinderPatternErasure.Multiple variables, final, calls).
Proof. intros; cbn; now rewrite H. Qed.

Theorem repeat_interns_each_original_name_once : forall names state variables final calls,
  OwnedBinderPatternErasure.materialize intern names state = (variables, final, calls) ->
  calls = names /\ length variables = length names.
Proof.
  intros; split.
  - eapply OwnedBinderPatternErasure.materialization_calls_each_name_once_in_order; eauto.
  - eapply OwnedBinderPatternErasure.materialization_preserves_roster_length; eauto.
Qed.

Theorem empty_repeat_is_a_present_empty_list : forall state,
  retained_repeat [] state = ((ListValue [], []), state, []).
Proof. reflexivity. Qed.
End RepeatPayload.
End OwnedIdentifierRepeatConnection.
