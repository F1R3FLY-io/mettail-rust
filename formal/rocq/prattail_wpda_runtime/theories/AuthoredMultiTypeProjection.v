From Stdlib Require Import List Bool Arith.
From PrattailWpdaRuntime Require Import
  AuthoredRuleStoreProjection AuthoredRuleCaptureProjection.
Import ListNotations.
Set Implicit Arguments.

Module AuthoredMultiTypeProjection.
Module A := AuthoredRuleStoreProjection.AuthoredRuleStoreProjection.
Module C := AuthoredRuleCaptureProjection.AuthoredRuleCaptureProjection.

Inductive Payload :=
| CanonicalMulti (inner : A.Handle A.TypeTag)
| MacroMultiBinder (inner : A.Handle A.TypeTag).

Definition child payload := match payload with
| CanonicalMulti inner | MacroMultiBinder inner => inner end.
Definition edges payload := [A.edge (child payload)].
Definition remap (resolve : C.Resolver) payload :=
  match resolve (A.edge (child payload)) with
  | None => None
  | Some target => Some (match payload with
    | CanonicalMulti _ => CanonicalMulti (A.Ref target)
    | MacroMultiBinder _ => MacroMultiBinder (A.Ref target)
    end)
  end.
Definition raw_observation original (_ : Payload) := A.OtherTypeObservation original.
Inductive SemanticObservation := ListDomain (inner : nat) | BinderDomain (inner : nat).
Definition semantic_observation (multiple : bool) payload := match payload with
| CanonicalMulti inner => Some (ListDomain (A.index inner))
| MacroMultiBinder inner =>
    if multiple then Some (BinderDomain (A.index inner)) else None
end.

Theorem canonical_multi_retains_one_exact_type_child : forall inner,
  edges (CanonicalMulti inner) = [(A.TypeTag, A.index inner)].
Proof. reflexivity. Qed.

Theorem macro_marker_retains_one_exact_type_child : forall inner,
  edges (MacroMultiBinder inner) = [(A.TypeTag, A.index inner)].
Proof. reflexivity. Qed.

Theorem valid_child_reuses_the_prior_typed_target : forall arena payload,
  A.reference_valid arena (A.edge (child payload)) = true ->
  exists target, nth_error arena (A.index (child payload)) = Some target /\
    A.node_tag target = A.TypeTag /\ A.index (child payload) < List.length arena.
Proof. intros arena payload H. exact (A.reference_valid_sound arena (A.edge (child payload)) H). Qed.

Theorem canonical_remap_preserves_constructor_and_child : forall resolve inner target,
  remap resolve (CanonicalMulti inner) = Some target ->
  exists mapped, resolve (A.edge inner) = Some mapped /\
    target = CanonicalMulti (A.Ref mapped).
Proof.
  intros resolve inner target H. unfold remap in H; cbn in H.
  destruct (resolve (A.edge inner)) as [mapped|] eqn:E; try discriminate.
  injection H as <-. eauto.
Qed.

Theorem macro_remap_preserves_constructor_and_child : forall resolve inner target,
  remap resolve (MacroMultiBinder inner) = Some target ->
  exists mapped, resolve (A.edge inner) = Some mapped /\
    target = MacroMultiBinder (A.Ref mapped).
Proof.
  intros resolve inner target H. unfold remap in H; cbn in H.
  destruct (resolve (A.edge inner)) as [mapped|] eqn:E; try discriminate.
  injection H as <-. eauto.
Qed.

Theorem unresolved_child_cannot_publish_a_payload : forall resolve payload,
  resolve (A.edge (child payload)) = None -> remap resolve payload = None.
Proof. intros resolve payload H. unfold remap. now rewrite H. Qed.

Theorem remap_keeps_exact_reference_count : forall resolve payload mapped,
  remap resolve payload = Some mapped -> List.length (edges mapped) = List.length (edges payload).
Proof. intros. reflexivity. Qed.

Theorem both_raw_observations_keep_original_identity : forall original inner,
  raw_observation original (CanonicalMulti inner) = A.OtherTypeObservation original /\
  raw_observation original (MacroMultiBinder inner) = A.OtherTypeObservation original.
Proof. intros; split; reflexivity. Qed.

Theorem source_payload_constructors_remain_disjoint : forall left right,
  CanonicalMulti left <> MacroMultiBinder right.
Proof. intros left right H; discriminate. Qed.

Theorem canonical_multi_keeps_list_semantics_in_both_contexts : forall multiple inner,
  semantic_observation multiple (CanonicalMulti inner) = Some (ListDomain (A.index inner)).
Proof. reflexivity. Qed.

Theorem explicit_multiple_scope_reads_the_macro_marker : forall inner,
  semantic_observation true (MacroMultiBinder inner) = Some (BinderDomain (A.index inner)).
Proof. reflexivity. Qed.

Theorem macro_marker_cannot_supply_an_ordinary_list : forall inner,
  semantic_observation false (MacroMultiBinder inner) = None /\
  forall multiple element,
    semantic_observation multiple (MacroMultiBinder inner) <> Some (ListDomain element).
Proof. intros; split; [reflexivity|]. intros [|] element H; discriminate. Qed.

End AuthoredMultiTypeProjection.
