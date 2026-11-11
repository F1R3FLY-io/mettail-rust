From Stdlib Require Import List Arith Lia.
Import ListNotations.

Module RewriteOptionalScopeCodec.
Record Payload := payload { domain : nat; arity : nat; body : nat }.

Definition encode (write : Payload -> list nat) (scope : option Payload) :=
  14 :: match scope with None => [0] | Some value => 1 :: write value end.
Definition decode (read : list nat -> option Payload) bytes :=
  match bytes with
  | [14; 0] => Some None
  | 14 :: 1 :: rest => option_map (@Some Payload) (read rest)
  | _ => None
  end.

Theorem presence_framing_preserves_the_existing_payload_round_trip : forall write read,
  (forall value, read (write value) = Some value) ->
  forall value, decode read (encode write value) = Some value.
Proof. intros write read H [value|]; simpl; [now rewrite H|reflexivity]. Qed.

Theorem present_and_absent_bytes_are_distinct : forall write value,
  encode write None <> encode write (Some value).
Proof. discriminate. Qed.

Theorem appended_tag_preserves_every_legacy_field_tag : forall write value tag rest,
  tag < 14 -> encode write value <> tag :: rest.
Proof. intros write value tag rest H E. destruct value; inversion E; lia. Qed.

Theorem invalid_presence_cannot_produce_a_scope : forall read flag rest,
  flag <> 0 -> flag <> 1 -> decode read (14 :: flag :: rest) = None.
Proof. intros read [|[|flag]] rest Hzero Hone; try contradiction; reflexivity. Qed.

Theorem absent_payload_rejects_trailing_bytes : forall read first rest,
  decode read (14 :: 0 :: first :: rest) = None.
Proof. reflexivity. Qed.

Theorem framing_has_the_exact_source_lengths : forall write,
  (forall value, length (write value) = 12) ->
  length (encode write None) = 2 /\
  forall value, length (encode write (Some value)) = 14.
Proof. intros write H. split; [reflexivity|]. intros. simpl. now rewrite H. Qed.

Definition references scope := match scope with None => [] | Some value => [body value] end.
Definition body_environment (frames : list (nat * nat)) scope :=
  match scope with None => None | Some value => Some ((domain value, arity value) :: frames) end.
Definition remap (map_body : nat -> nat) scope :=
  option_map (fun value => payload (domain value) (arity value) (map_body (body value))) scope.

Theorem absence_has_no_reference_or_frame : forall frames,
  references None = [] /\ body_environment frames None = None.
Proof. intros; split; reflexivity. Qed.

Theorem presence_retains_exact_payload_and_adds_one_frame : forall frames value,
  references (Some value) = [body value] /\
  body_environment frames (Some value) = Some ((domain value, arity value) :: frames).
Proof. intros; split; reflexivity. Qed.

Theorem remapping_changes_only_the_present_body : forall map_body value,
  remap map_body None = None /\
  remap map_body (Some value) = Some (payload (domain value) (arity value) (map_body (body value))).
Proof. intros; split; reflexivity. Qed.

Inductive ProjectedChild := Leaf (template : nat) (dynamic : list nat) | Reference (target : nat).
Definition project none arity_template scope := match scope with
  | None => [Leaf none []]
  | Some value => [Leaf arity_template [arity value]; Reference (body value)]
  end.

Theorem projection_preserves_presence_and_order : forall none arity_template value,
  project none arity_template None = [Leaf none []] /\
  project none arity_template (Some value) =
    [Leaf arity_template [arity value]; Reference (body value)].
Proof. intros; split; reflexivity. Qed.

Theorem projection_recovers_every_admitted_same_domain_scope : forall none arity_template left right,
  none <> arity_template ->
  (forall x y, left = Some x -> right = Some y -> domain x = domain y) ->
  project none arity_template left = project none arity_template right -> left = right.
Proof.
  intros none arity_template [left|] [right|] Htags Hdomain E;
    try discriminate; [|reflexivity].
  specialize (Hdomain left right eq_refl eq_refl).
  destruct left, right. simpl in *. inversion E. subst. reflexivity.
Qed.
End RewriteOptionalScopeCodec.
