From Stdlib Require Import List Arith.PeanoNat Lia Sorting.Permutation.
Import ListNotations.

Module GeneratedMapOperationCategories.

Inductive Slot (Key Value : Type) :=
| KeySlot (key : Key)
| ValueSlot (value : Value).
Arguments KeySlot {Key Value} _.
Arguments ValueSlot {Key Value} _.

Fixpoint slots {Key Value : Type} (pairs : list (Key * Value)) : list (Slot Key Value) :=
  match pairs with
  | [] => []
  | (key, value) :: rest => KeySlot key :: ValueSlot value :: slots rest
  end.

Fixpoint restore {Key Value : Type} (items : list (Slot Key Value)) : option (list (Key * Value)) :=
  match items with
  | [] => Some []
  | KeySlot key :: ValueSlot value :: rest =>
      option_map (cons (key, value)) (restore rest)
  | _ => None
  end.

Definition map_slot {Key Value NextKey NextValue : Type}
    (key_op : Key -> NextKey) (value_op : Value -> NextValue) (item : Slot Key Value)
    : Slot NextKey NextValue :=
  match item with
  | KeySlot key => KeySlot (key_op key)
  | ValueSlot value => ValueSlot (value_op value)
  end.

Lemma slots_width : forall (Key Value : Type) (pairs : list (Key * Value)),
  length (slots pairs) = 2 * length pairs.
Proof.
  intros Key Value pairs. induction pairs as [|[key value] rest IH]; simpl; lia.
Qed.

Lemma slots_at_pair : forall (Key Value : Type) (pairs : list (Key * Value)) index key value,
  nth_error pairs index = Some (key, value) ->
  nth_error (slots pairs) (2 * index) = Some (KeySlot key) /\
  nth_error (slots pairs) (S (2 * index)) = Some (ValueSlot value).
Proof.
  intros Key Value pairs. induction pairs as [|[head_key head_value] rest IH];
    intros [|index] key value Found; simpl in Found; try discriminate.
  - inversion Found; subst. split; reflexivity.
  - replace (2 * S index) with (S (S (2 * index))) by lia.
    cbn [slots nth_error]. exact (IH index key value Found).
Qed.

Lemma restored_operations : forall (Key Value NextKey NextValue : Type)
    (key_op : Key -> NextKey) (value_op : Value -> NextValue) pairs,
  restore (map (map_slot key_op value_op) (slots pairs)) =
    Some (map (fun pair => (key_op (fst pair), value_op (snd pair))) pairs).
Proof.
  intros Key Value NextKey NextValue key_op value_op pairs.
  induction pairs as [|[key value] rest IH]; simpl; [reflexivity|].
  now rewrite IH.
Qed.

Definition erase_homogeneous {Payload : Type} (item : Slot Payload Payload) :=
  match item with KeySlot payload | ValueSlot payload => payload end.

Lemma homogeneous_roster : forall (Payload : Type) (pairs : list (Payload * Payload)),
  map erase_homogeneous (slots pairs) =
    concat (map (fun pair => [fst pair; snd pair]) pairs).
Proof.
  intros Payload pairs. induction pairs as [|[key value] rest IH]; simpl; congruence.
Qed.

Inductive Role := Primary | Secondary.

Definition slot_role {Key Value : Type} (item : Slot Key Value) :=
  match item with KeySlot _ => Primary | ValueSlot _ => Secondary end.

Definition generated_visit {Key Value Outcome : Type}
    (key_op : Key -> Outcome) (value_op : Value -> Outcome)
    (role : Role) (item : Slot Key Value) :=
  match role, item with
  | Primary, KeySlot key => Some (key_op key)
  | Secondary, ValueSlot value => Some (value_op value)
  | _, _ => None
  end.

Inductive Request (Key Value : Type) :=
| PrimaryRequest (lhs rhs : Key)
| SecondaryRequest (lhs rhs : Value).
Arguments PrimaryRequest {Key Value} _ _.
Arguments SecondaryRequest {Key Value} _ _.

Definition observe_request {Key Value : Type} (request : Request Key Value)
    : (Role * Slot Key Value * Slot Key Value)%type :=
  match request with
  | PrimaryRequest lhs rhs => (Primary, KeySlot lhs, KeySlot rhs)
  | SecondaryRequest lhs rhs => (Secondary, ValueSlot lhs, ValueSlot rhs)
  end.

Definition original_callback {Key Value Outcome : Type}
    (key_op : Key -> Key -> Outcome) (value_op : Value -> Value -> Outcome)
    (request : Request Key Value) :=
  match request with
  | PrimaryRequest lhs rhs => key_op lhs rhs
  | SecondaryRequest lhs rhs => value_op lhs rhs
  end.

Definition generated_callback {Key Value Outcome : Type}
    (key_op : Key -> Key -> Outcome) (value_op : Value -> Value -> Outcome)
    (observation : Role * Slot Key Value * Slot Key Value) :=
  match observation with
  | (Primary, KeySlot lhs, KeySlot rhs) => Some (key_op lhs rhs)
  | (Secondary, ValueSlot lhs, ValueSlot rhs) => Some (value_op lhs rhs)
  | _ => None
  end.

Record Connection : Prop := {
  original_pair_slots : forall (Key Value NextKey NextValue : Type)
      (key_op : Key -> NextKey) (value_op : Value -> NextValue) pairs,
    length (slots pairs) = 2 * length pairs /\
    (forall index key value, nth_error pairs index = Some (key, value) ->
      nth_error (slots pairs) (2 * index) = Some (KeySlot key) /\
      nth_error (slots pairs) (S (2 * index)) = Some (ValueSlot value)) /\
    restore (map (map_slot key_op value_op) (slots pairs)) =
      Some (map (fun pair => (key_op (fst pair), value_op (snd pair))) pairs) /\
    Permutation (rev (slots pairs)) (slots pairs);
  original_request_and_homogeneous_erasure :
    (forall (Key Value Outcome : Type)
        (key_op : Key -> Key -> Outcome) (value_op : Value -> Value -> Outcome) request,
      generated_callback key_op value_op (observe_request request) =
        Some (original_callback key_op value_op request)) /\
    (forall (Key Value Outcome : Type)
        (key_op : Key -> Outcome) (value_op : Value -> Outcome) (item : Slot Key Value),
      generated_visit key_op value_op (slot_role item) item =
        Some (match item with KeySlot key => key_op key | ValueSlot value => value_op value end)) /\
    (forall (Payload : Type) (pairs : list (Payload * Payload)),
      map erase_homogeneous (slots pairs) =
        concat (map (fun pair => [fst pair; snd pair]) pairs))
}.

Theorem declared_map_operation_categories : Connection.
Proof.
  constructor.
  - intros Key Value NextKey NextValue key_op value_op pairs.
    split; [apply slots_width|].
    split; [intros; eapply slots_at_pair; eassumption|].
    split; [apply restored_operations|].
    apply Permutation_sym. apply Permutation_rev.
  - split.
    + intros Key Value Outcome key_op value_op request. destruct request; reflexivity.
    + split.
      * intros Key Value Outcome key_op value_op item. destruct item; reflexivity.
      * apply homogeneous_roster.
Qed.

End GeneratedMapOperationCategories.
