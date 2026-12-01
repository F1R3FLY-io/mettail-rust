From Coq Require Import List Bool Arith.
Import ListNotations.

Module SoleMapPairDispatch.

Inductive Carrier := ListCarrier | BagCarrier | SetCarrier | MapCarrier | PathCarrier.

Record Field := field {
  original : nat;
  category : nat;
  optional : bool;
  carrier : Carrier
}.

Inductive Route :=
| Unary : Field -> Route
| Regular : list Field -> Route.

Definition fields route := match route with
| Unary value => [value]
| Regular values => values
end.

Definition dispatch route := match route with
| Unary value => match carrier value with
  | MapCarrier => Regular [value]
  | _ => route
  end
| Regular _ => route
end.

Definition flatten_helper owner element kind :=
  Nat.eqb owner element && match kind with BagCarrier => true | _ => false end.

Definition map_sampling kind := match kind with
| MapCarrier => false
| _ => true
end.

Theorem dispatch_retains_exact_metadata : forall route,
  fields (dispatch route) = fields route.
Proof.
  intros [value | values]; [destruct value as [source category optional kind]; destruct kind |]; reflexivity.
Qed.

Theorem map_dispatch_uses_the_original_regular_field : forall source category optional,
  dispatch (Unary (field source category optional MapCarrier)) =
    Regular [field source category optional MapCarrier].
Proof. reflexivity. Qed.

Theorem non_map_dispatch_is_unchanged : forall value,
  carrier value <> MapCarrier -> dispatch (Unary value) = Unary value.
Proof.
  intros [source category optional kind] H. destruct kind; simpl in *; congruence.
Qed.

Theorem regular_dispatch_preserves_order_and_repetitions : forall values,
  dispatch (Regular values) = Regular values.
Proof. reflexivity. Qed.

Theorem reuse_preserves_each_original_field_position : forall route index value,
  nth_error (fields route) index = Some value ->
  nth_error (fields (dispatch route)) index = Some value.
Proof. intros. now rewrite dispatch_retains_exact_metadata. Qed.

Theorem existing_field_worker_receives_identical_metadata :
  forall (Result : Type) (worker : list Field -> Result) route,
  worker (fields (dispatch route)) = worker (fields route).
Proof. intros. now rewrite dispatch_retains_exact_metadata. Qed.

Theorem flatten_helper_requires_same_category_and_bag : forall owner element kind,
  flatten_helper owner element kind = true ->
  owner = element /\ kind = BagCarrier.
Proof.
  intros owner element kind H. unfold flatten_helper in H.
  apply andb_true_iff in H as [Heq Hkind]. apply Nat.eqb_eq in Heq.
  split; [exact Heq | destruct kind; congruence].
Qed.

Theorem existing_bag_helper_is_unchanged : forall owner element,
  flatten_helper owner element BagCarrier = Nat.eqb owner element.
Proof. intros. unfold flatten_helper. now rewrite andb_true_r. Qed.

Theorem maps_never_reach_the_bag_flatten_helper : forall owner element,
  flatten_helper owner element MapCarrier = false.
Proof. intros. unfold flatten_helper. now rewrite andb_false_r. Qed.

Theorem pair_sampling_remains_unavailable : map_sampling MapCarrier = false.
Proof. reflexivity. Qed.

End SoleMapPairDispatch.
