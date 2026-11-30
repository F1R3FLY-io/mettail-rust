From Stdlib Require Import List Arith Bool.
Import ListNotations.
Set Implicit Arguments.

Module OwnedBinderPatternErasure.
Section Erasure.
Context {Name Var State Body : Type}.
Variable intern : Name -> State -> Var * State.

Inductive Pattern :=
| Single (variable : Var)
| Multiple (variables : list Var).

Inductive RawSlot :=
| Native (variable : Var)
| Sequence (values : list RawSlot).

Fixpoint materialize names state : list Var * State * list Name :=
  match names with
  | [] => ([], state, [])
  | name :: rest =>
      let '(variable, next) := intern name state in
      let '(variables, final, calls) := materialize rest next in
      (variable :: variables, final, name :: calls)
  end.

Definition original_pattern (multiple : bool) (names : list Name) (state : State) :=
  if multiple then
    let '(variables, final, calls) := materialize names state in
    Some (Multiple variables, final, calls)
  else
    match names with
    | [name] => let '(variable, final) := intern name state in
                Some (Single variable, final, [name])
    | _ => None
    end.

Definition raw_pattern pattern :=
  match pattern with
  | Single variable => Native variable
  | Multiple variables => Sequence (map Native variables)
  end.

Definition retained_pattern multiple names state :=
  match original_pattern multiple names state with
  | None => None
  | Some (pattern, final, calls) =>
      Some ((pattern, raw_pattern pattern), final, calls)
  end.

Definition forget_raw (observation : option ((Pattern * RawSlot) * State * list Name)) :=
  match observation with
  | None => None
  | Some ((pattern, _), final, calls) => Some (pattern, final, calls)
  end.

Theorem materialization_preserves_roster_length : forall names state variables final calls,
  materialize names state = (variables, final, calls) ->
  length variables = length names.
Proof.
  induction names as [|name rest IH]; intros state variables final calls H; simpl in H.
  - inversion H; reflexivity.
  - destruct (intern name state) as [variable next].
    destruct (materialize rest next) as [[tail finish] trace] eqn:E.
    inversion H; subst. simpl. now rewrite (IH _ _ _ _ E).
Qed.

Theorem materialization_calls_each_name_once_in_order :
  forall names state variables final calls,
  materialize names state = (variables, final, calls) -> calls = names.
Proof.
  induction names as [|name rest IH]; intros state variables final calls H; simpl in H.
  - inversion H; reflexivity.
  - destruct (intern name state) as [variable next].
    destruct (materialize rest next) as [[tail finish] trace] eqn:E.
    inversion H; subst. f_equal. now apply (IH _ _ _ _ E).
Qed.

Theorem single_erasure_preserves_the_actual_identity : forall variable,
  raw_pattern (Single variable) = Native variable.
Proof. reflexivity. Qed.

Theorem multiple_erasure_preserves_order_and_multiplicity : forall variables,
  raw_pattern (Multiple variables) = Sequence (map Native variables).
Proof. reflexivity. Qed.

Theorem every_pattern_occupies_one_raw_slot : forall pattern,
  length [raw_pattern pattern] = 1.
Proof. reflexivity. Qed.

Theorem retention_preserves_original_state_and_interner_calls : forall multiple names state,
  forget_raw (retained_pattern multiple names state) =
  original_pattern multiple names state.
Proof.
  intros. unfold forget_raw, retained_pattern.
  destruct (original_pattern multiple names state) as [[[pattern final] calls]|]; reflexivity.
Qed.

Theorem invalid_single_roster_refuses_before_interning : forall names state,
  length names <> 1 -> original_pattern false names state = None.
Proof.
  intros names state H. destruct names as [|name [|second rest]]; simpl in *; auto.
  contradiction H. reflexivity.
Qed.

Definition optional_source multiple (names : option (list Name)) (body : option Body) state :=
  match names, body with
  | None, None => Some (None, Sequence [], state, [])
  | Some names, Some body =>
      match original_pattern multiple names state with
      | None => None
      | Some (pattern, final, calls) =>
          Some (Some (pattern, body), Sequence [raw_pattern pattern], final, calls)
      end
  | _, _ => None
  end.

Theorem absent_optional_preserves_state_and_performs_no_interning :
  forall multiple state,
  optional_source multiple None None state =
  Some (None, Sequence [], state, []).
Proof. reflexivity. Qed.

Theorem optional_presence_keeps_pattern_body_and_one_wrapper :
  forall multiple names body state pattern final calls,
  original_pattern multiple names state = Some (pattern, final, calls) ->
  optional_source multiple (Some names) (Some body) state =
  Some (Some (pattern, body), Sequence [raw_pattern pattern], final, calls).
Proof. intros; unfold optional_source; now rewrite H. Qed.

Theorem mismatched_optional_presence_refuses :
  forall multiple names body state,
  optional_source multiple (Some names) None state = None /\
  optional_source multiple None (Some body) state = None.
Proof. intros; split; reflexivity. Qed.

End Erasure.
End OwnedBinderPatternErasure.
