From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From RuntimeGrammar Require Import TypedProjectionRelation HostProfileLifecycle
  SemanticReceiptTransport SemanticRelationWire SemanticReceiptWire.
Import ListNotations.

Module CarrierProjection.
Module P := RuntimeGrammar.TypedProjectionRelation.TypedProjectionRelation.
Module A := RuntimeGrammar.TypedProjectionRelation.InstalledProjectionAdapter.
Module H := HostProfileLifecycle.HostProfileLifecycle.
Module R := SemanticReceiptTransport.SemanticReceiptTransport.

Record Descriptor := descriptor {
  descriptor_kind : nat;
  descriptor_native_type : nat;
  descriptor_domain : nat;
  descriptor_codec : H.CodecIdentity
}.

Record Binding := binding {
  binding_signature : P.Signature;
  binding_projection : nat;
  binding_direction : P.Direction;
  binding_guest_kind : nat;
  binding_host_kind : nat;
  binding_descriptor : Descriptor;
  binding_commitments : list nat
}.

Inductive NativeBody :=
| Literal (kind : nat) (bytes : list nat)
| Constructor (tag : nat)
| PrivateName (identity : nat)
| OpenVariable (index : nat).

Record NativeTerm := native_term {
  native_endpoint : P.Endpoint;
  native_body : NativeBody
}.

Definition signature_eq_dec : forall x y : P.Signature, {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition descriptor_eq_dec : forall x y : Descriptor, {x = y} + {x <> y}.
Proof. decide equality; try apply H.codec_identity_eq_dec; apply Nat.eq_dec. Defined.

Definition binding_eq_dec : forall x y : Binding, {x = y} + {x <> y}.
Proof.
  decide equality; try apply signature_eq_dec; try apply A.direction_eq_dec;
    try apply descriptor_eq_dec; try apply Nat.eq_dec.
  apply list_eq_dec; apply Nat.eq_dec.
Defined.

Definition input_endpoint (b : Binding) :=
  let sig := binding_signature b in
  match binding_direction b with
  | P.GuestToHost => P.Guest (P.guest_owner sig) (P.guest_sort sig)
  | P.HostToGuest => P.Host (P.host_profile sig) (P.host_sort sig)
  end.

Definition output_endpoint (b : Binding) :=
  let sig := binding_signature b in
  match binding_direction b with
  | P.GuestToHost => P.Host (P.host_profile sig) (P.host_sort sig)
  | P.HostToGuest => P.Guest (P.guest_owner sig) (P.guest_sort sig)
  end.

Definition reverse_binding (b : Binding) :=
  binding (binding_signature b) (binding_projection b)
    (match binding_direction b with
     | P.GuestToHost => P.HostToGuest | P.HostToGuest => P.GuestToHost end)
    (binding_guest_kind b) (binding_host_kind b) (binding_descriptor b)
    (binding_commitments b).

Lemma reverse_input_is_output : forall b,
  input_endpoint (reverse_binding b) = output_endpoint b.
Proof. intros [sig id dir guest host codec commitments]; destruct dir; reflexivity. Qed.

Lemma reverse_output_is_input : forall b,
  output_endpoint (reverse_binding b) = input_endpoint b.
Proof. intros [sig id dir guest host codec commitments]; destruct dir; reflexivity. Qed.

Definition carrier_kinds_match (b : Binding) : bool :=
  Nat.eqb (binding_guest_kind b) (descriptor_kind (binding_descriptor b)) &&
  Nat.eqb (binding_host_kind b) (descriptor_kind (binding_descriptor b)).

Lemma carrier_kinds_match_exact : forall b,
  carrier_kinds_match b = true <->
  binding_guest_kind b = descriptor_kind (binding_descriptor b) /\
  binding_host_kind b = descriptor_kind (binding_descriptor b).
Proof. intros b; unfold carrier_kinds_match; now rewrite andb_true_iff, !Nat.eqb_eq. Qed.

Section NativeTransport.
Variable in_domain : Descriptor -> list nat -> bool.

Definition transport (expected supplied : Binding) (input : NativeTerm)
    : option NativeTerm :=
  if binding_eq_dec supplied expected then
    if carrier_kinds_match expected then
      if A.endpoint_eq_dec (native_endpoint input) (input_endpoint expected) then
        match native_body input with
        | Literal kind bytes =>
            if Nat.eq_dec kind (descriptor_kind (binding_descriptor expected)) then
              if in_domain (binding_descriptor expected) bytes then
                Some (native_term (output_endpoint expected) (Literal kind bytes))
              else None
            else None
        | _ => None
        end
      else None
    else None
  else None.

Theorem transport_exact : forall expected supplied input output,
  transport expected supplied input = Some output <->
  supplied = expected /\ carrier_kinds_match expected = true /\
  exists bytes,
    input = native_term (input_endpoint expected)
      (Literal (descriptor_kind (binding_descriptor expected)) bytes) /\
    in_domain (binding_descriptor expected) bytes = true /\
    output = native_term (output_endpoint expected)
      (Literal (descriptor_kind (binding_descriptor expected)) bytes).
Proof.
  intros expected supplied [ep body] output; unfold transport; cbn.
  destruct (binding_eq_dec supplied expected) as [Bound|Unbound].
  - destruct (carrier_kinds_match expected) eqn:Kinds.
    + destruct (A.endpoint_eq_dec ep (input_endpoint expected)) as [Endpoint|Wrong].
      * destruct body as [kind bytes|tag|identity|index].
        -- destruct (Nat.eq_dec kind (descriptor_kind (binding_descriptor expected)))
             as [Kind|WrongKind].
           ++ destruct (in_domain (binding_descriptor expected) bytes) eqn:Domain.
              ** split.
                 --- intros Equal; inversion Equal; subst. repeat split; eauto.
                 --- intros [_ [_ [bs [Input [_ Output]]]]].
                     inversion Input; subst. reflexivity.
              ** split; [discriminate|].
                 intros [_ [_ [bs [Input [Valid _]]]]].
                 inversion Input; subst. congruence.
           ++ split; [discriminate|]. intros [_ [_ [bs [Input _]]]].
              inversion Input; contradiction.
        -- split; [discriminate|]. intros [_ [_ [bs [Input _]]]]; discriminate.
        -- split; [discriminate|]. intros [_ [_ [bs [Input _]]]]; discriminate.
        -- split; [discriminate|]. intros [_ [_ [bs [Input _]]]]; discriminate.
      * split; [discriminate|]. intros [_ [_ [bs [Input _]]]].
        inversion Input; contradiction.
    + split; [discriminate|]. intros [_ [Kinds' _]]; congruence.
  - split; [discriminate|]. intros [Bound _]; contradiction.
Qed.

Theorem admitted_literal_transport : forall b bytes,
  carrier_kinds_match b = true -> in_domain (binding_descriptor b) bytes = true ->
  transport b b (native_term (input_endpoint b)
    (Literal (descriptor_kind (binding_descriptor b)) bytes)) =
  Some (native_term (output_endpoint b)
    (Literal (descriptor_kind (binding_descriptor b)) bytes)).
Proof. intros; apply transport_exact; repeat split; eauto. Qed.

Theorem transport_preserves_literal_payload : forall expected supplied input output,
  transport expected supplied input = Some output -> native_body output = native_body input.
Proof.
  intros expected supplied input output Success.
  apply transport_exact in Success as [_ [_ [bytes [Input [_ Output]]]]].
  now subst.
Qed.

Theorem transport_has_exact_endpoints : forall expected supplied input output,
  transport expected supplied input = Some output ->
  native_endpoint input = input_endpoint expected /\
  native_endpoint output = output_endpoint expected.
Proof.
  intros expected supplied input output Success.
  apply transport_exact in Success as [_ [_ [bytes [Input [_ Output]]]]].
  subst; now split.
Qed.

Theorem different_binding_refuses : forall expected supplied input,
  supplied <> expected -> transport expected supplied input = None.
Proof.
  intros expected supplied input Different; unfold transport.
  destruct (binding_eq_dec supplied expected); congruence.
Qed.

Theorem different_provider_epoch_refuses : forall expected supplied input,
  H.provider_epoch (descriptor_codec (binding_descriptor supplied)) <>
  H.provider_epoch (descriptor_codec (binding_descriptor expected)) ->
  transport expected supplied input = None.
Proof. intros; apply different_binding_refuses; congruence. Qed.

Theorem unsupported_body_refuses : forall expected supplied input,
  (forall kind bytes, native_body input <> Literal kind bytes) ->
  transport expected supplied input = None.
Proof.
  intros expected supplied input Unsupported.
  destruct (transport expected supplied input) as [output|] eqn:Run; [|reflexivity].
  apply transport_exact in Run as [_ [_ [bytes [Input _]]]].
  subst; exfalso; eapply Unsupported; reflexivity.
Qed.

Theorem rejected_domain_refuses : forall expected supplied ep kind bytes,
  in_domain (binding_descriptor expected) bytes = false ->
  transport expected supplied (native_term ep (Literal kind bytes)) = None.
Proof.
  intros expected supplied ep kind bytes Rejected.
  destruct (transport expected supplied (native_term ep (Literal kind bytes)))
    as [output|] eqn:Run; [|reflexivity].
  apply transport_exact in Run as [_ [_ [bs [Input [Accepted _]]]]].
  inversion Input; subst; congruence.
Qed.

Theorem admitted_domain_round_trip : forall expected supplied input output,
  transport expected supplied input = Some output ->
  transport (reverse_binding expected) (reverse_binding expected) output = Some input.
Proof.
  intros expected supplied input output Run.
  apply transport_exact in Run as [_ [Kinds [bytes [Input [Domain Output]]]]].
  subst input output. apply transport_exact.
  split; [reflexivity|]. split; [exact Kinds|].
  exists bytes. cbn [reverse_binding binding_descriptor].
  rewrite reverse_input_is_output, reverse_output_is_input.
  repeat split; assumption.
Qed.

Record MeteredResult := metered_result {
  metered_output : NativeTerm;
  metered_work : nat;
  metered_payload : nat
}.

Definition execute_carrier expected supplied input events wl bl used_work used_payload
    (cancelled : bool) : option MeteredResult :=
  if cancelled then None else
  match R.charge_events events wl bl used_work used_payload with
  | None => None
  | Some (work, payload) =>
      option_map (fun output => metered_result output work payload)
        (transport expected supplied input)
  end.

Theorem carrier_execution_preserves_prefixes_and_limits :
  forall expected supplied input events wl bl used_work used_payload cancelled result,
  execute_carrier expected supplied input events wl bl used_work used_payload cancelled = Some result ->
  transport expected supplied input = Some (metered_output result) /\
  cancelled = false /\
  metered_work result = used_work + R.work_sum events /\
  metered_payload result = used_payload + R.payload_sum events /\
  metered_work result <= wl /\ metered_payload result <= bl.
Proof.
  intros expected supplied input events wl bl used_work used_payload cancelled result Run.
  unfold execute_carrier in Run. destruct cancelled; [discriminate|].
  destruct (R.charge_events events wl bl used_work used_payload) as [[work payload]|]
    eqn:Charged; [|discriminate].
  destruct (transport expected supplied input) as [output|] eqn:Projected; [|discriminate].
  inversion Run; subst; cbn. apply R.successful_walk_preserves_both_prefixes_and_ceilings in Charged.
  tauto.
Qed.

Theorem cancelled_carrier_has_no_result :
  forall expected supplied input events wl bl used_work used_payload,
  execute_carrier expected supplied input events wl bl used_work used_payload true = None.
Proof. reflexivity. Qed.

Theorem uncharged_carrier_has_no_result :
  forall expected supplied input events wl bl used_work used_payload cancelled,
  R.charge_events events wl bl used_work used_payload = None ->
  execute_carrier expected supplied input events wl bl used_work used_payload cancelled = None.
Proof. intros; unfold execute_carrier; destruct cancelled; [reflexivity|now rewrite H]. Qed.

End NativeTransport.

Record CarrierReceipt := carrier_receipt {
  carrier_header : A.ReceiptHeader;
  carrier_kind : nat
}.

Inductive ProjectionEvidence :=
| RuleEvidence (receipt : A.OutputReceipt)
| CarrierEvidence (receipt : CarrierReceipt).

Inductive ReceiptSelection :=
| SelectedRules (context : A.ReceiptContext)
| SelectedCarrier (header : A.ReceiptHeader) (kind : nat).

Definition check_carrier_receipt header kind sort root_key receipt :=
  if A.receipt_header_eq_dec (carrier_header receipt) (A.header_for_output header root_key) then
    if Nat.eq_dec sort (A.receipt_output_sort header) then
      if Nat.eq_dec (carrier_kind receipt) kind then Some receipt else None
    else None
  else None.

Definition check_projection_evidence selection sort root_key evidence :=
  match selection, evidence with
  | SelectedRules context, RuleEvidence receipt =>
      option_map RuleEvidence (A.check_occurrence_receipt context sort root_key receipt)
  | SelectedCarrier header kind, CarrierEvidence receipt =>
      option_map CarrierEvidence (check_carrier_receipt header kind sort root_key receipt)
  | _, _ => None
  end.

Theorem checked_carrier_has_exact_header_kind_and_own_root :
  forall header kind sort root_key receipt checked,
  check_carrier_receipt header kind sort root_key receipt = Some checked ->
  carrier_header receipt = A.header_for_output header root_key /\
  sort = A.receipt_output_sort header /\ carrier_kind receipt = kind /\ checked = receipt.
Proof.
  intros header kind sort root_key receipt checked Checked.
  unfold check_carrier_receipt in Checked.
  destruct (A.receipt_header_eq_dec _ _) as [Header|]; [|discriminate].
  destruct (Nat.eq_dec _ _) as [Sort|]; [|discriminate].
  destruct (Nat.eq_dec _ _) as [Kind|]; [|discriminate].
  inversion Checked; subst; auto.
Qed.

Theorem rule_and_carrier_evidence_are_disjoint : forall context header kind sort key rule carrier,
  check_projection_evidence (SelectedRules context) sort key (CarrierEvidence carrier) = None /\
  check_projection_evidence (SelectedCarrier header kind) sort key (RuleEvidence rule) = None.
Proof. intros; split; reflexivity. Qed.

Theorem rule_evidence_admission_is_unchanged : forall context sort key receipt,
  check_projection_evidence (SelectedRules context) sort key (RuleEvidence receipt) =
  option_map RuleEvidence (A.check_occurrence_receipt context sort key receipt).
Proof. reflexivity. Qed.

Theorem changed_carrier_header_refuses : forall header kind sort key receipt,
  carrier_header receipt <> A.header_for_output header key ->
  check_carrier_receipt header kind sort key receipt = None.
Proof.
  intros; unfold check_carrier_receipt.
  destruct (A.receipt_header_eq_dec _ _); congruence.
Qed.

Definition select_descriptor (sort : nat) (entries : list (nat * Descriptor)) :=
  match filter (fun entry => Nat.eqb (fst entry) sort) entries with
  | [entry] => Some (snd entry)
  | _ => None
  end.

Theorem selected_descriptor_has_exact_singleton_roster : forall sort entries selected,
  select_descriptor sort entries = Some selected ->
  filter (fun entry => Nat.eqb (fst entry) sort) entries = [(sort, selected)].
Proof.
  intros sort entries selected Found. unfold select_descriptor in Found.
  destruct (filter (fun entry => Nat.eqb (fst entry) sort) entries)
    as [|[entry_sort entry_descriptor] [|second rest]] eqn:Roster; try discriminate.
  inversion Found; subst entry_descriptor.
  assert (Member : In (entry_sort, selected)
    (filter (fun entry => Nat.eqb (fst entry) sort) entries)).
  { rewrite Roster; now left. }
  apply filter_In in Member as [_ Equal]. apply Nat.eqb_eq in Equal; cbn in Equal.
  now subst entry_sort.
Qed.

Theorem duplicate_descriptor_entries_refuse : forall sort first second rest,
  select_descriptor sort ((sort, first) :: (sort, second) :: rest) = None.
Proof. intros; unfold select_descriptor; cbn; now rewrite Nat.eqb_refl. Qed.

Theorem selected_descriptor_is_registered : forall sort entries selected,
  select_descriptor sort entries = Some selected -> In (sort, selected) entries.
Proof.
  intros sort entries selected Found.
  apply selected_descriptor_has_exact_singleton_roster in Found.
  assert (Member : In (sort, selected)
    (filter (fun entry => Nat.eqb (fst entry) sort) entries)).
  { rewrite Found; now left. }
  apply filter_In in Member; tauto.
Qed.

Section CompleteCarrierFamily.
Variables Candidate Value : Type.
Variable source_receipts : Candidate -> list nat.
Variable projection_receipt : Candidate -> ProjectionEvidence.
(* Named admit_candidate, not admit: the zero-admission scanner of formal/Makefile
   reads a term `admit` before a full stop as the admit tactic. *)
Variable admit_candidate : Candidate -> option Value.

Definition receipt_pair candidate := (source_receipts candidate, projection_receipt candidate).

Definition admit_carrier_family := A.admit_kernel_family Candidate Value
  (list nat * ProjectionEvidence) receipt_pair admit_candidate.

Theorem complete_carrier_family_preserves_both_receipt_rosters : forall candidates outputs,
  admit_carrier_family (A.CompleteFamily Candidate candidates) = Some outputs ->
  map snd outputs = map receipt_pair candidates /\ length outputs = length candidates.
Proof.
  intros candidates outputs Admitted; split.
  - eapply A.admitted_receipts_preserve_order_and_multiplicity; exact Admitted.
  - eapply A.admitted_family_has_every_occurrence; exact Admitted.
Qed.

Theorem incomplete_carrier_family_returns_no_prefix :
  admit_carrier_family (A.IncompleteFamily Candidate) = None.
Proof. reflexivity. Qed.

Theorem invalid_carrier_member_refuses_whole_family : forall candidates failed,
  In failed candidates -> admit_candidate failed = None ->
  admit_carrier_family (A.CompleteFamily Candidate candidates) = None.
Proof. intros; eapply A.any_failed_occurrence_refuses_the_whole_family; eassumption. Qed.

End CompleteCarrierFamily.
End CarrierProjection.

Module CarrierProjectionWire.
Module W := SemanticReceiptWire.SemanticReceiptWire.
Module L := SemanticRelationWire.SemanticRelationWire.
Module R := SemanticReceiptTransport.SemanticReceiptTransport.

Inductive CarrierKind := BooleanCarrier | StringCarrier.

Definition encode_kind kind := W.UInt (match kind with
  | BooleanCarrier => 0 | StringCarrier => 5 end).

Definition decode_kind value := match value with
  | W.UInt 0 => Some BooleanCarrier | W.UInt 5 => Some StringCarrier | _ => None end.

Lemma kind_inverse : forall kind, decode_kind (encode_kind kind) = Some kind.
Proof. destruct kind; reflexivity. Qed.

Record CarrierReceipt := carrier_receipt {
  carrier_language : R.Bytes;
  carrier_base_image : R.Bytes;
  carrier_image : R.Bytes;
  carrier_host_signature : R.Bytes;
  carrier_host_codec : R.Bytes;
  carrier_projection : nat;
  carrier_direction : L.Direction;
  carrier_input_sort : nat;
  carrier_output_sort : nat;
  carrier_kind : CarrierKind;
  carrier_input : R.Bytes;
  carrier_output : R.Bytes;
  carrier_work : nat
}.

Inductive ProjectionReceipt :=
| RuleReceipt (receipt : L.ProjectionReceipt)
| NativeReceipt (receipt : CarrierReceipt).

Definition encode_carrier r := W.Tuple [
  W.UInt 1; W.Blob (carrier_language r); W.Blob (carrier_base_image r);
  W.Blob (carrier_image r); W.Blob (carrier_host_signature r); W.Blob (carrier_host_codec r);
  W.UInt (carrier_projection r); L.encode_direction (carrier_direction r);
  W.UInt (carrier_input_sort r); W.UInt (carrier_output_sort r); encode_kind (carrier_kind r);
  W.Blob (carrier_input r); W.Blob (carrier_output r); W.UInt (carrier_work r)].

Definition decode_carrier value := match value with
  | W.Tuple [W.UInt 1; W.Blob language; W.Blob base; W.Blob image;
      W.Blob signature; W.Blob codec; W.UInt projection; direction;
      W.UInt input_sort; W.UInt output_sort; kind; W.Blob input; W.Blob output; W.UInt work] =>
      match L.decode_direction direction, decode_kind kind with
      | Some d, Some k => Some (carrier_receipt language base image signature codec
          projection d input_sort output_sort k input output work)
      | _, _ => None end
  | _ => None end.

Theorem carrier_wire_inverse : forall receipt,
  decode_carrier (encode_carrier receipt) = Some receipt.
Proof.
  intros [language base image signature codec projection direction input_sort output_sort
    kind input output work].
  cbn -[L.decode_direction L.encode_direction decode_kind encode_kind].
  now rewrite L.direction_inverse, kind_inverse.
Qed.

Definition encode_projection receipt := match receipt with
  | RuleReceipt r => L.encode_projection r | NativeReceipt r => encode_carrier r end.

Definition decode_projection value := match decode_carrier value with
  | Some r => Some (NativeReceipt r)
  | None => option_map RuleReceipt (L.decode_projection value) end.

Theorem legacy_rule_wire_is_unchanged : forall receipt,
  encode_projection (RuleReceipt receipt) = L.encode_projection receipt.
Proof. reflexivity. Qed.

Theorem carrier_and_rule_wire_are_disjoint : forall carrier rule,
  encode_carrier carrier <> L.encode_projection rule.
Proof. intros carrier rule Equal; discriminate Equal. Qed.

Theorem carrier_is_not_a_legacy_rule : forall receipt,
  L.decode_projection (encode_carrier receipt) = None.
Proof. reflexivity. Qed.

Theorem legacy_rule_is_not_a_carrier : forall receipt,
  decode_carrier (L.encode_projection receipt) = None.
Proof. reflexivity. Qed.

Theorem projection_wire_inverse : forall receipt,
  decode_projection (encode_projection receipt) = Some receipt.
Proof.
  intros [rule|carrier]; unfold encode_projection, decode_projection.
  - rewrite legacy_rule_is_not_a_carrier, L.projection_inverse; reflexivity.
  - now rewrite carrier_wire_inverse.
Qed.

Theorem projection_wire_is_injective : forall first second,
  encode_projection first = encode_projection second -> first = second.
Proof.
  intros first second Equal; apply (f_equal decode_projection) in Equal.
  rewrite !projection_wire_inverse in Equal; now inversion Equal.
Qed.

Definition encode_row (row : W.Value * ProjectionReceipt) :=
  W.Tuple [fst row; encode_projection (snd row)].

Definition decode_row value := match value with
  | W.Tuple [term; receipt] => option_map (fun r => (term, r)) (decode_projection receipt)
  | _ => None end.

Lemma row_inverse : forall row, decode_row (encode_row row) = Some row.
Proof.
  intros [term receipt]; cbn [encode_row decode_row fst snd].
  now rewrite projection_wire_inverse.
Qed.

Definition encode_rows rows := W.Tuple (map encode_row rows).
Definition decode_rows value := match value with
  | W.Tuple rows => W.decode_all decode_row rows | _ => None end.

Theorem rows_inverse : forall rows, decode_rows (encode_rows rows) = Some rows.
Proof. apply (W.decode_all_map _ _ encode_row decode_row row_inverse). Qed.

Theorem mixed_rows_preserve_pairing_order_and_duplicates : forall rows decoded,
  decode_rows (encode_rows rows) = Some decoded -> decoded = rows.
Proof. intros; rewrite rows_inverse in H; now inversion H. Qed.

Lemma failed_row_refuses_all : forall rows failed,
  In failed rows -> decode_row failed = None -> W.decode_all decode_row rows = None.
Proof.
  induction rows as [|row rest IH]; intros failed Member Invalid; [contradiction|].
  destruct Member as [Equal|Member]; cbn.
  - subst row; now rewrite Invalid.
  - rewrite (IH failed Member Invalid). now destruct (decode_row row).
Qed.

Theorem late_invalid_row_returns_no_prefix : forall before bad after,
  decode_row bad = None -> decode_rows (W.Tuple (before ++ bad :: after)) = None.
Proof.
  intros; apply failed_row_refuses_all with (failed := bad); [apply in_or_app; right; now left|assumption].
Qed.

End CarrierProjectionWire.
