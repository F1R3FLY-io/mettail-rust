From Stdlib Require Import List Bool PeanoNat.
From PrattailWpdaRuntime Require Import TransitionBodyRelocation.
Import ListNotations.

Module DeclaredMapCategoryConnection.

Inductive Form := NonKeyed | MapPair.
Inductive Position := Element | Key | Value.

Record Declaration := {
  source_home : nat;
  source_occurrence : nat;
  source_form : Form;
  source_key : nat;
  source_value : nat
}.

Record Descriptor := {
  home : nat;
  occurrence : nat;
  form : Form;
  key_category : nat;
  value_category : nat
}.

Definition descriptor d k v :=
  {| home := source_home d; occurrence := source_occurrence d;
     form := source_form d; key_category := k; value_category := v |}.

Definition resolve (lookup : nat -> option nat) d :=
  match lookup (source_key d) with
  | None => None
  | Some k =>
      match source_form d with
      | NonKeyed => Some (descriptor d k k)
      | MapPair =>
          match lookup (source_value d) with
          | None => None
          | Some v => Some (descriptor d k v)
          end
      end
  end.

Definition category_at d position :=
  match form d, position with
  | MapPair, Value => value_category d
  | _, _ => key_category d
  end.

Definition positions_match d (items : list (Position * nat)) :=
  forallb (fun item => Nat.eqb (category_at d (fst item)) (snd item)) items.

Definition original_positions_match k (items : list (Position * nat)) :=
  forallb (fun item => Nat.eqb k (snd item)) items.

Definition finish_checked {Result : Type} d original_gate items
    (original_finish : list (Position * nat) -> option Result) :=
  if original_gate && positions_match d items then original_finish items else None.

Definition finish_original {Result : Type} k original_gate items
    (original_finish : list (Position * nat) -> option Result) :=
  if original_gate && original_positions_match k items
  then original_finish items else None.

Definition run {Result : Type} lookup d original_gate items
    (original_finish : list (Position * nat) -> option Result) :=
  match resolve lookup d with
  | None => None
  | Some resolved => finish_checked resolved original_gate items original_finish
  end.

Lemma homogeneous_category : forall d,
  form d = NonKeyed \/ key_category d = value_category d ->
  forall position, category_at d position = key_category d.
Proof.
  intros [h o f k v] H position.
  destruct f; destruct position; simpl in *; try reflexivity.
  destruct H as [H|H]; [discriminate|symmetry; exact H].
Qed.

Lemma homogeneous_positions : forall d,
  form d = NonKeyed \/ key_category d = value_category d ->
  forall items, positions_match d items = original_positions_match (key_category d) items.
Proof.
  intros d H items. induction items as [|[position actual] rest IH].
  - reflexivity.
  - simpl. rewrite (homogeneous_category d H position), IH. reflexivity.
Qed.

Lemma wrong_position : forall d items position actual,
  In (position, actual) items -> actual <> category_at d position ->
  positions_match d items = false.
Proof.
  intros d items position actual Member Wrong.
  destruct (positions_match d items) eqn:Check; [|reflexivity].
  unfold positions_match in Check.
  pose proof ((proj1 (@forallb_forall (Position * nat)
    (fun item => Nat.eqb (category_at d (fst item)) (snd item)) items))
    Check (position, actual) Member) as Match.
  simpl in Match. apply Nat.eqb_eq in Match. exfalso. apply Wrong. symmetry. exact Match.
Qed.

Record Connection (lookup : nat -> option nat) : Prop := {
  exact_source_adapters : forall left right d,
    left = Some d -> right = Some d ->
    option_map (resolve lookup) left = option_map (resolve lookup) right;
  complete_map_coordinates : forall d k v,
    source_form d = MapPair ->
    lookup (source_key d) = Some k -> lookup (source_value d) = Some v ->
    resolve lookup d = Some (descriptor d k v) /\
    home (descriptor d k v) = source_home d /\
    occurrence (descriptor d k v) = source_occurrence d;
  ordered_pair_positions : forall d positions,
    map (category_at d) positions =
    map (fun position =>
      match form d, position with
      | MapPair, Value => value_category d
      | _, _ => key_category d
      end) positions;
  original_consumer_body : forall (Result : Type) (body : nat -> Result) d position,
    shared_transition body (category_at d position) = body (category_at d position);
  successful_positions_keep_complete_input : forall (Result : Type) d items
      (finish : list (Position * nat) -> option Result),
    positions_match d items = true ->
    finish_checked d true items finish = finish items;
  homogeneous_or_nonkeyed_outcome : forall (Result : Type) d gate items
      (finish : list (Position * nat) -> option Result),
    form d = NonKeyed \/ key_category d = value_category d ->
    finish_checked d gate items finish =
    finish_original (key_category d) gate items finish;
  failed_key_lookup_refuses : forall (Result : Type) d gate items
      (finish : list (Position * nat) -> option Result),
    lookup (source_key d) = None -> run lookup d gate items finish = None;
  failed_value_lookup_refuses : forall (Result : Type) d gate items
      (finish : list (Position * nat) -> option Result),
    source_form d = MapPair -> lookup (source_value d) = None ->
    run lookup d gate items finish = None;
  wrong_position_refuses : forall (Result : Type) d gate items position actual
      (finish : list (Position * nat) -> option Result),
    In (position, actual) items -> actual <> category_at d position ->
    finish_checked d gate items finish = None;
  original_refusal_is_preserved : forall (Result : Type) d items
      (finish : list (Position * nat) -> option Result),
    finish_checked d false items finish = None
}.

Theorem declared_pair_category_connection : forall lookup, Connection lookup.
Proof.
  intro lookup. constructor.
  - intros left right d L R. now rewrite L, R.
  - intros d k v Form KeyFound ValueFound.
    unfold resolve. rewrite KeyFound, Form, ValueFound.
    repeat split; reflexivity.
  - intros d positions. reflexivity.
  - intros Result body d position. apply original_body_is_called_unchanged.
  - intros Result d items finish Match.
    unfold finish_checked. now rewrite Match.
  - intros Result d gate items finish Same.
    unfold finish_checked, finish_original.
    now rewrite (homogeneous_positions d Same items).
  - intros Result d gate items finish Missing.
    unfold run, resolve. now rewrite Missing.
  - intros Result d gate items finish Form Missing.
    unfold run, resolve. destruct (lookup (source_key d)); [|reflexivity].
    now rewrite Form, Missing.
  - intros Result d gate items position actual finish Member Wrong.
    unfold finish_checked. rewrite (wrong_position d items position actual Member Wrong).
    destruct gate; reflexivity.
  - intros. reflexivity.
Qed.

End DeclaredMapCategoryConnection.
