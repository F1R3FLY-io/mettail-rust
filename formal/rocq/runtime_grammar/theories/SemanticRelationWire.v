(** Exact structural transport for actionless relation observations.

    This refines the v2 result shape, not semantic receipt verification or
    capability authorization. The concrete Par codec must additionally check
    canonical finite-width scalars, fingerprints, resource limits, and closure.
    All rosters retain order and multiplicity, including duplicate proofs. *)
From Stdlib Require Import List Bool PeanoNat.
From RuntimeGrammar Require Import SemanticReceiptTransport SemanticReceiptWire.
From RuntimeGrammar Require Import SemanticReplyCompletion TypedProjectionRelation.
Import ListNotations.

Module SemanticRelationWire.
Module R := SemanticReceiptTransport.SemanticReceiptTransport.
Module W := SemanticReceiptWire.SemanticReceiptWire.

Record RelationReceipt := relation_receipt {
  relation_language : R.Bytes;
  relation_theory : R.Bytes;
  relation_image : R.Bytes;
  relation_sort : nat;
  relation_input : R.Bytes;
  relation_output : R.Bytes;
  relation_hops : list R.Hop;
  relation_work : nat
}.

Inductive Direction := GuestToHost | HostToGuest.

Definition encode_direction d := W.UInt (match d with
  | GuestToHost => 0 | HostToGuest => 1 end).
Definition decode_direction v := match v with
  | W.UInt 0 => Some GuestToHost | W.UInt 1 => Some HostToGuest
  | _ => None end.
Lemma direction_inverse : forall d, decode_direction (encode_direction d) = Some d.
Proof. destruct d; reflexivity. Qed.

Record ProjectionReceipt := projection_receipt {
  projected_language : R.Bytes;
  projection_base_image : R.Bytes;
  projection_image : R.Bytes;
  projection_host_signature : R.Bytes;
  projection_host_codec : R.Bytes;
  projection_id : nat;
  projection_direction : Direction;
  projection_input_sort : nat;
  projection_output_sort : nat;
  projection_occurrence : nat;
  projection_rule : nat;
  projection_input : R.Bytes;
  projection_output : R.Bytes;
  projection_resource : R.Resource;
  projection_premises : list R.Premise;
  projection_work : nat
}.

Definition encode_relation r := W.Tuple [
  W.Blob (relation_language r); W.Blob (relation_theory r);
  W.Blob (relation_image r); W.UInt (relation_sort r);
  W.Blob (relation_input r); W.Blob (relation_output r);
  W.Tuple (map W.encode_hop (relation_hops r)); W.UInt (relation_work r)].

Definition decode_relation v := match v with
  | W.Tuple [W.Blob language; W.Blob theory; W.Blob image; W.UInt sort;
             W.Blob input; W.Blob output; W.Tuple hops; W.UInt work] =>
      option_map (fun hs => relation_receipt language theory image sort input output hs work)
        (W.decode_all W.decode_hop hops)
  | _ => None end.

Theorem relation_inverse : forall r, decode_relation (encode_relation r) = Some r.
Proof.
  intros [language theory image sort input output hops work]. cbn.
  rewrite (W.decode_all_map _ _ W.encode_hop W.decode_hop W.hop_inverse).
  reflexivity.
Qed.

Definition encode_projection p := W.Tuple [
  W.Blob (projected_language p); W.Blob (projection_base_image p);
  W.Blob (projection_image p); W.Blob (projection_host_signature p);
  W.Blob (projection_host_codec p); W.UInt (projection_id p);
  encode_direction (projection_direction p); W.UInt (projection_input_sort p);
  W.UInt (projection_output_sort p); W.UInt (projection_occurrence p);
  W.UInt (projection_rule p); W.Blob (projection_input p);
  W.Blob (projection_output p); W.encode_resource (projection_resource p);
  W.Tuple (map W.encode_premise (projection_premises p));
  W.UInt (projection_work p)].

Definition decode_projection v := match v with
  | W.Tuple [W.Blob language; W.Blob base; W.Blob image; W.Blob host;
             W.Blob codec; W.UInt id; direction; W.UInt input_sort;
             W.UInt output_sort; W.UInt occurrence; W.UInt rule;
             W.Blob input; W.Blob output; resource; W.Tuple premises;
             W.UInt work] =>
      match decode_direction direction, W.decode_resource resource,
            W.decode_all W.decode_premise premises with
      | Some d, Some grade, Some ps =>
          Some (projection_receipt language base image host codec id d
            input_sort output_sort occurrence rule input output grade ps work)
      | _, _, _ => None end
  | _ => None end.

Theorem projection_inverse : forall p,
  decode_projection (encode_projection p) = Some p.
Proof.
  intros [language base image host codec id direction input_sort output_sort
          occurrence rule input output resource premises work].
  cbn -[decode_direction encode_direction W.decode_resource W.encode_resource
         W.decode_all W.decode_premise W.encode_premise].
  rewrite direction_inverse, W.resource_inverse.
  rewrite (W.decode_all_map _ _ W.encode_premise W.decode_premise W.premise_inverse).
  reflexivity.
Qed.

Record Result := result {
  result_term : W.Value;
  result_relation : RelationReceipt;
  result_terminal_roster : list RelationReceipt;
  result_projection_roster : list ProjectionReceipt
}.

Definition encode_result r := W.Tuple [
  result_term r; encode_relation (result_relation r);
  W.Tuple (map encode_relation (result_terminal_roster r));
  W.Tuple (map encode_projection (result_projection_roster r))].

Definition decode_result v := match v with
  | W.Tuple [term; relation; W.Tuple terminal; W.Tuple projections] =>
      match decode_relation relation, W.decode_all decode_relation terminal,
            W.decode_all decode_projection projections with
      | Some root, Some ts, Some ps => Some (result term root ts ps)
      | _, _, _ => None end
  | _ => None end.

Theorem result_inverse : forall r, decode_result (encode_result r) = Some r.
Proof.
  intros [term relation terminal projections].
  cbn -[decode_relation encode_relation W.decode_all decode_projection encode_projection].
  rewrite relation_inverse.
  rewrite (W.decode_all_map _ _ encode_relation decode_relation relation_inverse).
  rewrite (W.decode_all_map _ _ encode_projection decode_projection projection_inverse).
  reflexivity.
Qed.

Definition encode_results results := W.Tuple (map encode_result results).
Definition decode_results value := match value with
  | W.Tuple results => W.decode_all decode_result results | _ => None end.

Theorem results_inverse : forall results,
  decode_results (encode_results results) = Some results.
Proof. apply (W.decode_all_map _ _ encode_result decode_result result_inverse). Qed.

Theorem results_retain_all_proof_occurrences : forall results decoded,
  decode_results (encode_results results) = Some decoded -> decoded = results.
Proof. intros. rewrite results_inverse in H. now inversion H. Qed.

Theorem results_encoding_is_injective : forall a b,
  encode_results a = encode_results b -> a = b.
Proof.
  intros a b H. apply (f_equal decode_results) in H.
  rewrite !results_inverse in H. now inversion H.
Qed.

Definition decode_v2_request value := match value with
  | W.Tuple [W.UInt 2; handle; W.Blob category; W.Blob judgment;
             W.Blob projection; input; limits; reply] =>
      Some (handle, category, judgment, projection, input, limits, reply)
  | _ => None end.

Theorem v1_request_cannot_decode_as_v2 : forall handle name input limits reply,
  decode_v2_request (W.Tuple [W.UInt 1; handle; name; input; limits; reply]) = None.
Proof. reflexivity. Qed.

Module C := SemanticReplyCompletion.SemanticReplyCompletion.
Module A := TypedProjectionRelation.InstalledProjectionAdapter.

Definition encode_projection_policy policy := W.UInt (match policy with
  | A.Relation => 0 | A.UniqueValue => 1 end).
Definition decode_projection_policy value := match value with
  | W.UInt 0 => Some A.Relation | W.UInt 1 => Some A.UniqueValue
  | _ => None end.

Theorem projection_policy_inverse : forall policy,
  decode_projection_policy (encode_projection_policy policy) = Some policy.
Proof. destruct policy; reflexivity. Qed.

Record ProjectionRequest := projection_request {
  request_handle : W.Value;
  request_name_first : nat;
  request_name_rest : R.Bytes;
  request_direction : Direction;
  request_input : W.Value;
  request_policy : A.ResultPolicy;
  request_limits : C.S.ServiceLimits;
  request_reply : W.Value
}.

Definition encode_projection_request request := W.Tuple [
  W.UInt 3; request_handle request;
  W.Blob (request_name_first request :: request_name_rest request);
  encode_direction (request_direction request); request_input request;
  encode_projection_policy (request_policy request);
  C.encode_limits (request_limits request); request_reply request].

Definition decode_projection_limits defaults value := match value with
  | W.Tuple [] => Some defaults | _ => C.decode_limits value end.

Lemma projection_explicit_limits_inverse : forall defaults limits,
  decode_projection_limits defaults (C.encode_limits limits) = Some limits.
Proof. intros defaults [[a b c d e f g h i j] k]; reflexivity. Qed.

Definition decode_projection_request defaults value := match value with
  | W.Tuple fields => if Nat.eqb (length fields) 8 then match fields with
    | [W.UInt 3; handle; W.Blob (first :: rest); direction; input;
             policy; limits; reply] =>
      match decode_direction direction, decode_projection_policy policy,
            decode_projection_limits defaults limits with
      | Some direction, Some policy, Some limits =>
          Some (projection_request handle first rest direction input policy limits reply)
      | _, _, _ => None end
    | _ => None end else None
  | _ => None end.

Theorem projection_request_inverse : forall defaults request,
  decode_projection_request defaults (encode_projection_request request) = Some request.
Proof.
  intros defaults [handle first rest direction input policy limits reply].
  cbn -[decode_direction encode_direction decode_projection_policy encode_projection_policy
         decode_projection_limits C.encode_limits].
  now rewrite direction_inverse, projection_policy_inverse, projection_explicit_limits_inverse.
Qed.

Theorem projection_request_retains_every_field : forall defaults request decoded,
  decode_projection_request defaults (encode_projection_request request) = Some decoded ->
  decoded = request.
Proof. intros. rewrite projection_request_inverse in H. now inversion H. Qed.

Theorem projection_request_encoding_is_injective : forall a b,
  encode_projection_request a = encode_projection_request b -> a = b.
Proof.
  intros a b H. apply (f_equal (decode_projection_request (request_limits a))) in H.
  rewrite !projection_request_inverse in H. now inversion H.
Qed.

Theorem projection_empty_limits_use_defaults :
  forall defaults handle first rest direction input policy reply,
  decode_projection_request defaults (W.Tuple [W.UInt 3; handle;
    W.Blob (first :: rest); encode_direction direction; input;
    encode_projection_policy policy; W.Tuple []; reply]) =
  Some (projection_request handle first rest direction input policy defaults reply).
Proof.
  intros. cbn -[decode_direction encode_direction decode_projection_policy encode_projection_policy].
  now rewrite direction_inverse, projection_policy_inverse.
Qed.

Theorem projection_empty_name_refuses : forall defaults handle direction input policy limits reply,
  decode_projection_request defaults (W.Tuple [W.UInt 3; handle; W.Blob [];
    direction; input; policy; limits; reply]) = None.
Proof. reflexivity. Qed.

Theorem projection_invalid_direction_refuses : forall defaults handle first rest direction input policy limits reply,
  decode_direction direction = None ->
  decode_projection_request defaults (W.Tuple [W.UInt 3; handle; W.Blob (first :: rest);
    direction; input; policy; limits; reply]) = None.
Proof. intros. cbn. now rewrite H. Qed.

Theorem projection_invalid_policy_refuses : forall defaults handle first rest direction input policy limits reply,
  decode_projection_policy policy = None ->
  decode_projection_request defaults (W.Tuple [W.UInt 3; handle; W.Blob (first :: rest);
    direction; input; policy; limits; reply]) = None.
Proof. intros. cbn. rewrite H. now destruct (decode_direction direction). Qed.

Theorem projection_request_arity_is_exact : forall defaults fields request,
  decode_projection_request defaults (W.Tuple fields) = Some request -> length fields = 8.
Proof.
  intros defaults fields request H. unfold decode_projection_request in H.
  destruct (Nat.eqb (length fields) 8) eqn:L; [now apply Nat.eqb_eq|discriminate].
Qed.

Definition decode_v1_request value := match value with
  | W.Tuple [W.UInt 1; handle; name; input; limits; reply] =>
      Some (handle, name, input, limits, reply)
  | _ => None end.

Theorem legacy_versions_cannot_decode_as_projection : forall defaults version fields,
  version = 1 \/ version = 2 ->
  decode_projection_request defaults (W.Tuple (W.UInt version :: fields)) = None.
Proof.
  intros defaults version fields [H|H]; subst version; unfold decode_projection_request;
    destruct (Nat.eqb (length (W.UInt 1 :: fields)) 8);
    destruct (Nat.eqb (length (W.UInt 2 :: fields)) 8); reflexivity.
Qed.

Theorem projection_request_cannot_decode_as_legacy : forall request,
  decode_v1_request (encode_projection_request request) = None /\
  decode_v2_request (encode_projection_request request) = None.
Proof. intros; split; reflexivity. Qed.

Definition ProjectionRow := (W.Value * ProjectionReceipt)%type.
Definition encode_projection_row (row : ProjectionRow) :=
  W.Tuple [fst row; encode_projection (snd row)].
Definition decode_projection_row value := match value with
  | W.Tuple [term; receipt] => option_map (fun r => (term, r)) (decode_projection receipt)
  | _ => None end.

Theorem projection_row_inverse : forall row,
  decode_projection_row (encode_projection_row row) = Some row.
Proof. intros [term receipt]. cbn -[encode_projection decode_projection]. now rewrite projection_inverse. Qed.

Definition encode_selected_option policy := match policy with
  | A.Relation => W.Tuple [W.UInt 0]
  | A.UniqueValue => W.Tuple [W.UInt 1; W.UInt 0] end.
Definition decode_selected_option value := match value with
  | W.Tuple [W.UInt 0] => Some A.Relation
  | W.Tuple [W.UInt 1; W.UInt 0] => Some A.UniqueValue
  | _ => None end.

Lemma selected_option_inverse : forall policy,
  decode_selected_option (encode_selected_option policy) = Some policy.
Proof. destruct policy; reflexivity. Qed.

Theorem nonzero_selected_index_refuses : forall index,
  index <> 0 -> decode_selected_option (W.Tuple [W.UInt 1; W.UInt index]) = None.
Proof. intros [|index] H; [contradiction|reflexivity]. Qed.

Inductive ProjectionResult :=
  | ProjectionUnmapped
  | ProjectionAmbiguous
  | ProjectionSelected (first : ProjectionRow) (rest : list ProjectionRow) (policy : A.ResultPolicy).

Definition encode_projection_result result := match result with
  | ProjectionUnmapped => W.Tuple [W.UInt 0]
  | ProjectionAmbiguous => W.Tuple [W.UInt 1]
  | ProjectionSelected first rest policy => W.Tuple [W.UInt 2;
      W.Tuple (map encode_projection_row (first :: rest)); encode_selected_option policy] end.

Definition decode_projection_result value := match value with
  | W.Tuple [W.UInt 0] => Some ProjectionUnmapped
  | W.Tuple [W.UInt 1] => Some ProjectionAmbiguous
  | W.Tuple [W.UInt 2; W.Tuple rows; selected] =>
      match W.decode_all decode_projection_row rows, decode_selected_option selected with
      | Some (first :: rest), Some policy => Some (ProjectionSelected first rest policy)
      | _, _ => None end
  | _ => None end.

Theorem projection_result_inverse : forall result,
  decode_projection_result (encode_projection_result result) = Some result.
Proof.
  intros [| |first rest policy]; try reflexivity.
  change (match W.decode_all decode_projection_row (map encode_projection_row (first :: rest)),
    decode_selected_option (encode_selected_option policy) with
    | Some (f :: r), Some p => Some (ProjectionSelected f r p) | _, _ => None end =
      Some (ProjectionSelected first rest policy)).
  rewrite (W.decode_all_map _ _ encode_projection_row decode_projection_row projection_row_inverse).
  now rewrite selected_option_inverse.
Qed.

Theorem projection_result_encoding_is_injective : forall a b,
  encode_projection_result a = encode_projection_result b -> a = b.
Proof. intros a b H. apply (f_equal decode_projection_result) in H. rewrite !projection_result_inverse in H. now inversion H. Qed.

Theorem projection_rows_preserve_pairing_order_and_duplicates : forall first rest policy first2 rest2 policy2,
  decode_projection_result (encode_projection_result (ProjectionSelected first rest policy)) =
    Some (ProjectionSelected first2 rest2 policy2) ->
  first2 :: rest2 = first :: rest /\ policy2 = policy.
Proof. intros. rewrite projection_result_inverse in H. inversion H; auto. Qed.

Theorem projection_empty_selection_refuses : forall selected,
  decode_projection_result (W.Tuple [W.UInt 2; W.Tuple []; selected]) = None.
Proof. reflexivity. Qed.

Lemma invalid_row_prevents_complete_decoding : forall prefix bad suffix,
  decode_projection_row bad = None ->
  W.decode_all decode_projection_row (prefix ++ bad :: suffix) = None.
Proof.
  induction prefix as [|row prefix IH]; intros bad suffix H; cbn.
  - now rewrite H.
  - destruct (decode_projection_row row); [now rewrite IH|reflexivity]; assumption.
Qed.

Theorem invalid_late_row_returns_no_prefix : forall prefix bad suffix selected,
  decode_projection_row bad = None ->
  decode_projection_result (W.Tuple [W.UInt 2; W.Tuple (prefix ++ bad :: suffix); selected]) = None.
Proof.
  intros. change (match W.decode_all decode_projection_row (prefix ++ bad :: suffix),
    decode_selected_option selected with
    | Some (f :: r), Some p => Some (ProjectionSelected f r p) | _, _ => None end = None).
  now rewrite invalid_row_prevents_complete_decoding.
Qed.

Section AdapterCorrespondence.
Variables Value Receipt : Type.
Variable value_eq_dec : forall x y : Value, {x = y} + {x <> y}.
Variable encode_row : (Value * Receipt) -> ProjectionRow.

Definition wire_selected_family (family : A.SelectedFamily Value Receipt) :=
  match map encode_row (A.retained_outputs _ _ family) with
  | [] => None
  | first :: rest => Some (ProjectionSelected first rest
      (match A.selected_value _ _ family with None => A.Relation | Some _ => A.UniqueValue end)) end.

Theorem adapter_selection_transports_the_complete_roster : forall policy outputs family,
  A.select_outputs Value Receipt value_eq_dec policy outputs = Some family ->
  exists first rest wire_policy,
    wire_selected_family family = Some (ProjectionSelected first rest wire_policy) /\
    first :: rest = map encode_row outputs.
Proof.
  intros policy outputs family Selected.
  pose proof (A.successful_selection_is_nonempty _ _ _ _ _ _ Selected) as Nonempty.
  pose proof (A.result_selection_never_discards_evidence _ _ _ _ _ _ Selected) as Retained.
  unfold wire_selected_family. rewrite Retained.
  destruct outputs as [|first rest]; [contradiction|].
  eexists; eexists; eexists; split; reflexivity.
Qed.

Theorem relation_wire_keeps_all_rows_and_has_no_selected_index : forall first rest,
  wire_selected_family (A.selected_family Value Receipt (first :: rest) None) =
    Some (ProjectionSelected (encode_row first) (map encode_row rest) A.Relation).
Proof. reflexivity. Qed.

Theorem unique_wire_selects_first_only_after_complete_agreement : forall outputs family value,
  A.select_outputs Value Receipt value_eq_dec A.UniqueValue outputs = Some family ->
  A.selected_value _ _ family = Some value ->
  outputs <> [] /\ Forall (fun output => fst output = value) outputs /\
  exists first rest,
    wire_selected_family family = Some (ProjectionSelected first rest A.UniqueValue) /\
    first :: rest = map encode_row outputs.
Proof.
  intros outputs family value Selected Chosen.
  pose proof (A.unique_result_requires_all_admitted_values _ _ _ _ _ _ Selected Chosen) as [Nonempty Uniform].
  split; [exact Nonempty|]. split; [exact Uniform|].
  unfold wire_selected_family. rewrite Chosen.
  rewrite (A.result_selection_never_discards_evidence _ _ _ _ _ _ Selected).
  destruct outputs as [|first rest]; [contradiction|].
  eexists; eexists; split; reflexivity.
Qed.

End AdapterCorrespondence.

End SemanticRelationWire.

Print Assumptions SemanticRelationWire.relation_inverse.
Print Assumptions SemanticRelationWire.projection_inverse.
Print Assumptions SemanticRelationWire.result_inverse.
Print Assumptions SemanticRelationWire.results_inverse.
Print Assumptions SemanticRelationWire.results_retain_all_proof_occurrences.
Print Assumptions SemanticRelationWire.results_encoding_is_injective.
Print Assumptions SemanticRelationWire.v1_request_cannot_decode_as_v2.
