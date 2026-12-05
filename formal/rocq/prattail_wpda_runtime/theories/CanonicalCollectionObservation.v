From Stdlib Require Import List String Bool.
From PrattailWpdaRuntime Require Import ConstructorLabelProjection SyntheticRuleProjection.
Import ListNotations.
Open Scope string_scope.

Module CanonicalCollectionObservation.
Module P := ConstructorLabelProjection.ConstructorLabelProjection.
Module S := SyntheticRuleProjection.SyntheticRuleProjection.

Section Projection.
Context {Name : Type}.

Record CollectionSource := {
  source_kind : S.CollectionKind;
  source_key : Name;
  source_value : option Name
}.

Record CollectionObservation := {
  byte_observation : bool;
  literal_observation : S.CollectionKind;
  element_observation : Name
}.

Definition project (source : CollectionSource) : CollectionObservation :=
  {| byte_observation := false;
     literal_observation := source_kind source;
     element_observation := source_key source |}.

Context {State Label Error : Type}.
Variable construct : string -> State -> (Label + Error) * State.

Definition select (observation : CollectionObservation) (state : State) :=
  if byte_observation observation then
    P.invoke construct [P.ByteProbe] "BytesLit" state
  else
    P.invoke construct [P.ByteProbe; P.NativeClassification]
      (S.collection_label (literal_observation observation)) state.

Theorem canonical_collection_preserves_original_label_and_outcome :
  forall source state result next,
    construct (S.collection_label (source_kind source)) state = (result, next) ->
    byte_observation (project source) = false /\
    literal_observation (project source) = source_kind source /\
    element_observation (project source) = source_key source /\
    select (project source) state =
      (result, next,
       [P.ByteProbe; P.NativeClassification;
        P.Construct (S.collection_label (source_kind source))]).
Proof.
  intros source state result next Built.
  repeat split; try reflexivity.
  change
    (P.invoke construct [P.ByteProbe; P.NativeClassification]
       (S.collection_label (source_kind source)) state =
     (result, next,
      [P.ByteProbe; P.NativeClassification;
       P.Construct (S.collection_label (source_kind source))])).
  apply P.selected_constructor_invoked_once.
  exact Built.
Qed.

End Projection.
End CanonicalCollectionObservation.
