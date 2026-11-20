From Stdlib Require Import List.
From PrattailWpdaRuntime Require Import AuthoredRuleStoreProjection.
Import ListNotations.
Module A := AuthoredRuleStoreProjection.AuthoredRuleStoreProjection.

Module AdmittedAuthoredReader.

Definition observe_type original payload :=
  match A.read_type original payload with
  | A.KeyedPathMapNotRepresentable _ _ => A.OtherTypeObservation original
  | observed => observed
  end.

Theorem keyed_observation_retains_exact_handle_and_edges : forall original key value,
  observe_type original (A.KeyedPathMap key value) = A.OtherTypeObservation original /\
  A.type_edges (A.KeyedPathMap key value) = [A.edge key; A.edge value].
Proof. intros; split; reflexivity. Qed.

Theorem keyed_observation_never_becomes_map : forall original key value map_key map_value,
  observe_type original (A.KeyedPathMap key value) <> A.MapObservation map_key map_value.
Proof. intros; discriminate. Qed.

Theorem nonkeyed_observations_are_unchanged : forall original payload,
  (forall key value, payload <> A.KeyedPathMap key value) ->
  observe_type original payload = A.read_type original payload.
Proof.
  intros original payload Hnonkeyed.
  destruct payload; try reflexivity.
  exfalso. eapply Hnonkeyed. reflexivity.
Qed.

End AdmittedAuthoredReader.

Print Assumptions AdmittedAuthoredReader.keyed_observation_retains_exact_handle_and_edges.
Print Assumptions AdmittedAuthoredReader.keyed_observation_never_becomes_map.
Print Assumptions AdmittedAuthoredReader.nonkeyed_observations_are_unchanged.
