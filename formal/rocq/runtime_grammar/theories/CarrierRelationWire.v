From Stdlib Require Import List.
From RuntimeGrammar Require Import CarrierProjection SemanticRelationWire SemanticReceiptWire.
Import ListNotations.

Module CarrierRelationWire.
Module C := CarrierProjection.CarrierProjectionWire.
Module L := SemanticRelationWire.SemanticRelationWire.
Module W := SemanticReceiptWire.SemanticReceiptWire.

Record Result := result {
  result_term : W.Value;
  result_relation : L.RelationReceipt;
  result_terminal_roster : list L.RelationReceipt;
  result_projection_roster : list C.ProjectionReceipt
}.

Definition encode_result r := W.Tuple [
  result_term r; L.encode_relation (result_relation r);
  W.Tuple (map L.encode_relation (result_terminal_roster r));
  W.Tuple (map C.encode_projection (result_projection_roster r))].

Definition decode_result value := match value with
  | W.Tuple [term; relation; W.Tuple terminal; W.Tuple projections] =>
      match L.decode_relation relation, W.decode_all L.decode_relation terminal,
            W.decode_all C.decode_projection projections with
      | Some r, Some ts, Some ps => Some (result term r ts ps)
      | _, _, _ => None end
  | _ => None end.

Theorem result_inverse : forall r, decode_result (encode_result r) = Some r.
Proof.
  intros [term relation terminal projections].
  cbn -[L.decode_relation L.encode_relation W.decode_all C.decode_projection C.encode_projection].
  rewrite L.relation_inverse.
  rewrite (W.decode_all_map _ _ L.encode_relation L.decode_relation L.relation_inverse).
  rewrite (W.decode_all_map _ _ C.encode_projection C.decode_projection C.projection_wire_inverse).
  reflexivity.
Qed.

Definition encode_results results := W.Tuple (map encode_result results).
Definition decode_results value := match value with
  | W.Tuple results => W.decode_all decode_result results | _ => None end.

Theorem results_inverse : forall results,
  decode_results (encode_results results) = Some results.
Proof. apply (W.decode_all_map _ _ encode_result decode_result result_inverse). Qed.

Theorem complete_results_preserve_every_field_and_occurrence : forall results decoded,
  decode_results (encode_results results) = Some decoded -> decoded = results.
Proof. intros. rewrite results_inverse in H. now inversion H. Qed.

Theorem mixed_result_encoding_is_injective : forall first second,
  encode_results first = encode_results second -> first = second.
Proof.
  intros first second H. apply (f_equal decode_results) in H.
  rewrite !results_inverse in H. now inversion H.
Qed.

Definition embed_legacy (old : L.Result) := result
  (L.result_term old) (L.result_relation old) (L.result_terminal_roster old)
  (map C.RuleReceipt (L.result_projection_roster old)).

Theorem legacy_result_encoding_is_unchanged : forall old,
  encode_result (embed_legacy old) = L.encode_result old.
Proof.
  intros [term relation terminal projections].
  unfold embed_legacy, encode_result, L.encode_result. cbn -[C.encode_projection L.encode_projection].
  rewrite map_map. reflexivity.
Qed.

Theorem legacy_result_roster_encoding_is_unchanged : forall old,
  encode_results (map embed_legacy old) = L.encode_results old.
Proof.
  intros. unfold encode_results, L.encode_results. rewrite map_map.
  f_equal. apply map_ext. apply legacy_result_encoding_is_unchanged.
Qed.

Theorem encoded_legacy_results_decode_without_changing_their_fields : forall old,
  decode_results (L.encode_results old) = Some (map embed_legacy old).
Proof.
  intros. rewrite <- legacy_result_roster_encoding_is_unchanged. apply results_inverse.
Qed.

Lemma failed_member_refuses_roster : forall A (decode : W.Value -> option A) values failed,
  In failed values -> decode failed = None -> W.decode_all decode values = None.
Proof.
  intros A decode values. induction values as [|value rest IH];
    intros failed MEMBER BAD; [contradiction|].
  destruct MEMBER as [EQUAL|MEMBER]; cbn.
  - subst value. now rewrite BAD.
  - rewrite (IH failed MEMBER BAD). now destruct (decode value).
Qed.

Theorem invalid_projection_receipt_returns_no_result :
  forall term relation terminal before bad after,
  C.decode_projection bad = None ->
  decode_result (W.Tuple [term; L.encode_relation relation;
    W.Tuple (map L.encode_relation terminal);
    W.Tuple (before ++ bad :: after)]) = None.
Proof.
  intros term relation terminal before bad after BAD.
  cbn -[L.decode_relation L.encode_relation W.decode_all C.decode_projection].
  rewrite L.relation_inverse.
  rewrite (W.decode_all_map _ _ L.encode_relation L.decode_relation L.relation_inverse).
  rewrite (failed_member_refuses_roster _ C.decode_projection (before ++ bad :: after) bad).
  - reflexivity.
  - apply in_or_app. right. now left.
  - exact BAD.
Qed.

Theorem late_invalid_result_returns_no_prefix : forall before bad after,
  decode_result bad = None ->
  decode_results (W.Tuple (before ++ bad :: after)) = None.
Proof.
  intros. apply failed_member_refuses_roster with (failed := bad).
  - apply in_or_app. right. now left.
  - assumption.
Qed.

Theorem wrong_result_arity_refuses : forall fields,
  length fields <> 4 -> decode_result (W.Tuple fields) = None.
Proof.
  intros [|a [|b [|c [|d [|e rest]]]]] H; try reflexivity.
  - destruct c; reflexivity.
  - exfalso. apply H. reflexivity.
  - destruct c, d; reflexivity.
Qed.

End CarrierRelationWire.
