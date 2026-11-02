From Stdlib Require Import List Bool PeanoNat Lia NArith ZArith Strings.String.
From RuntimeGrammar Require Import SemanticReceiptTransport.
From IntegratedRewrite Require Import RewriteReflectedNativeRoutes.
Import ListNotations.
Module Routes := RewriteReflectedNativeRoutes.RewriteReflectedNativeRoutes.
Module Receipt := SemanticReceiptTransport.SemanticReceiptTransport.
Module J := Receipt.J.
Module Codec := RewriteReflectedNativeRoutes.Codec.
Module Native := RewriteReflectedNativeRoutes.Native.
Module Payload := RewriteReflectedNativeRoutes.Payload.
Module S := RewriteReflectedNativeRoutes.S.

Module RewriteReflectedNativeSourceCalls.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Record Limits := limits { usize_max : nat; u64_max : nat; work_limit : nat }.
Record Balance := balance { work_used : nat; remaining_bytes : nat }.
Definition StateFits bounds state :=
  work_used state <= u64_max bounds /\ remaining_bytes state <= usize_max bounds.
Definition ChargeInputsFit bounds state event := StateFits bounds state /\
  fst event <= usize_max bounds /\ snd event <= usize_max bounds /\ work_limit bounds <= u64_max bounds.

Inductive Failure := Cancelled | WorkLimit | PayloadLimit | AllocationFailed | InvalidNativeLiteral.
Inductive Site := EncoderCanonicality | EncoderLength | EncoderOutput | DecoderScan |
  TextHex | TextBuffer | TextUtf8 | IntegerReservation | IntegerParse | IntegerCanonicality |
  BigIntHex | BigIntCanonicality | BigRatSplit | BigRatNumerator | BigRatDenominator |
  BigRatCanonicality | FixedPointSplit | FixedPointScale | FixedPointUnscaled | FixedPointCanonicality.

Inductive ChargeDecision bounds : bool -> Balance -> Receipt.Event -> Balance -> option Failure -> Prop :=
| charge_cancelled : forall before event,
    ChargeDecision bounds true before event before (Some Cancelled)
| charge_units_overflow : forall before units bytes,
    u64_max bounds < units ->
    ChargeDecision bounds false before (units, bytes) before (Some WorkLimit)
| charge_total_overflow : forall before units bytes,
    units <= u64_max bounds ->
    (u64_max bounds < work_used before + units \/ work_limit bounds < work_used before + units) ->
    ChargeDecision bounds false before (units, bytes) before (Some WorkLimit)
| charge_payload_short : forall before units bytes,
    units <= u64_max bounds -> work_used before + units <= u64_max bounds ->
    work_used before + units <= work_limit bounds -> remaining_bytes before < bytes ->
    ChargeDecision bounds false before (units, bytes) before (Some PayloadLimit)
| charge_accepted : forall before units bytes,
    units <= u64_max bounds -> work_used before + units <= u64_max bounds ->
    work_used before + units <= work_limit bounds -> bytes <= remaining_bytes before ->
    ChargeDecision bounds false before (units, bytes)
      (balance (work_used before + units) (remaining_bytes before - bytes)) None.

Definition ChargeObserved bounds cancelled before event after outcome :=
  ChargeInputsFit bounds before event /\ ChargeDecision bounds cancelled before event after outcome.

Theorem a_failed_charge_preserves_both_incoming_balances : forall bounds cancelled before event after failure,
  ChargeObserved bounds cancelled before event after (Some failure) -> after = before.
Proof. intros bounds cancelled before event after failure [_ Hcharge]. inversion Hcharge; reflexivity. Qed.

Theorem an_accepted_charge_retains_exact_work_and_payload_cost : forall bounds cancelled before units bytes after,
  ChargeObserved bounds cancelled before (units, bytes) after None ->
  cancelled = false /\ work_used after = work_used before + units /\
  remaining_bytes before = remaining_bytes after + bytes /\
  work_used after <= work_limit bounds /\ StateFits bounds after.
Proof.
  intros bounds cancelled before units bytes after [Hfits Hcharge].
  unfold ChargeInputsFit, StateFits in Hfits. inversion Hcharge; subst.
  cbn. unfold StateFits. cbn. repeat split; try reflexivity; lia.
Qed.

Theorem cancellation_precedes_all_arithmetic_and_allowance_checks : forall bounds before event after outcome,
  ChargeObserved bounds true before event after outcome -> after = before /\ outcome = Some Cancelled.
Proof. intros bounds before event after outcome [_ Hcharge]. inversion Hcharge; auto. Qed.

Theorem zero_work_charge_still_refuses_an_overdrawn_counter : forall bounds before bytes after outcome,
  work_limit bounds < work_used before ->
  ChargeObserved bounds false before (0, bytes) after outcome ->
  outcome = Some WorkLimit /\ after = before.
Proof. intros bounds before bytes after outcome Hoverdrawn [_ Hcharge]. inversion Hcharge; subst; cbn in *; intuition lia. Qed.

Inductive Attempt :=
| ChargeCall (site : Site) (cancelled : bool) (event : Receipt.Event) (outcome : option Failure)
| ReserveCall (site : Site) (bytes : nat) (succeeded : bool)
| CheckCall (site : Site) (accepted : bool)
| ParseIntegerCall (text : string) (parsed : option Z)
| FormatIntegerCall (value : Z).

Fixpoint accepted_events attempts := match attempts with
  | [] => []
  | ChargeCall _ _ event None :: rest => event :: accepted_events rest
  | _ :: rest => accepted_events rest
  end.

Inductive Reply (A : Type) := Value (value : A) | Error (failure : Failure).
Arguments Value {A} _.
Arguments Error {A} _.

Inductive BufferObserved bounds site bytes before : list Attempt -> Balance -> Reply unit -> Prop :=
| buffer_charge_refused : forall cancelled after failure,
    ChargeObserved bounds cancelled before (bytes, bytes) after (Some failure) ->
    BufferObserved bounds site bytes before
      [ChargeCall site cancelled (bytes, bytes) (Some failure)] after (Error failure)
| buffer_reservation_refused : forall cancelled after,
    ChargeObserved bounds cancelled before (bytes, bytes) after None -> 0 < bytes ->
    BufferObserved bounds site bytes before
      [ChargeCall site cancelled (bytes, bytes) None; ReserveCall site bytes false] after (Error AllocationFailed)
| buffer_reserved : forall cancelled after,
    ChargeObserved bounds cancelled before (bytes, bytes) after None ->
    BufferObserved bounds site bytes before
      [ChargeCall site cancelled (bytes, bytes) None; ReserveCall site bytes true] after (Value tt).

Theorem every_buffer_reservation_follows_its_accepted_charge : forall bounds site bytes before attempts after result,
  BufferObserved bounds site bytes before attempts after result ->
  (exists cancelled failure, attempts = [ChargeCall site cancelled (bytes, bytes) (Some failure)] /\
    result = Error failure /\ after = before) \/
  (exists succeeded, attempts = [ChargeCall site false (bytes, bytes) None; ReserveCall site bytes succeeded] /\
    accepted_events attempts = [(bytes, bytes)] /\
    work_used after = work_used before + bytes /\ remaining_bytes before = remaining_bytes after + bytes).
Proof.
  intros bounds site bytes before attempts after result Hbuffer. destruct Hbuffer.
  - left. exists cancelled, failure. repeat split; try reflexivity.
    eapply a_failed_charge_preserves_both_incoming_balances; exact H.
  - right. exists false. apply an_accepted_charge_retains_exact_work_and_payload_cost in H.
    destruct H as [-> [Hwork [Hbytes _]]]. auto.
  - right. exists true. apply an_accepted_charge_retains_exact_work_and_payload_cost in H.
    destruct H as [-> [Hwork [Hbytes _]]]. auto.
Qed.

Theorem a_zero_sized_fresh_buffer_has_no_allocator_refusal : forall bounds site before attempts after,
  ~ BufferObserved bounds site 0 before attempts after (Error AllocationFailed).
Proof.
  intros bounds site before attempts after Hbuffer. inversion Hbuffer; subst; try lia.
  match goal with H : ChargeObserved _ _ _ _ _ _ |- _ =>
    destruct H as [_ Hcharge]; inversion Hcharge end.
Qed.

Inductive ExactHexObserved bounds site text before : list Attempt -> Balance -> Reply (option (list nat)) -> Prop :=
| exact_hex_invalid :
    (Routes.decode_bytes text = None \/ Routes.decode_bytes text = Some []) ->
    ExactHexObserved bounds site text before [CheckCall site false] before (Value None)
| exact_hex_buffer_refused : forall bytes attempts after failure,
    Routes.decode_bytes text = Some bytes -> bytes <> [] ->
    BufferObserved bounds site (List.length bytes) before attempts after (Error failure) ->
    ExactHexObserved bounds site text before (CheckCall site true :: attempts) after (Error failure)
| exact_hex_decoded : forall bytes attempts after,
    Routes.decode_bytes text = Some bytes -> bytes <> [] ->
    BufferObserved bounds site (List.length bytes) before attempts after (Value tt) ->
    ExactHexObserved bounds site text before (CheckCall site true :: attempts) after (Value (Some bytes)).

Theorem exact_hex_success_retains_the_source_payload_and_nonempty_requirement :
  forall bounds site text before attempts after bytes,
  ExactHexObserved bounds site text before attempts after (Value (Some bytes)) ->
  Routes.decode_bytes text = Some bytes /\ bytes <> [] /\
  accepted_events attempts = [(List.length bytes, List.length bytes)].
Proof.
  intros bounds site text before attempts after bytes Hhex. inversion Hhex; subst.
  repeat split; try assumption.
  match goal with H : BufferObserved _ _ _ _ _ _ _ |- _ => inversion H; subst end. reflexivity.
Qed.

Record I128ParseObserved (text : string) (parsed : option Z) : Prop := {
  parsed_integer_has_machine_bounds : forall value, parsed = Some value -> Codec.in_i128 value = true;
  parsed_integer_canonical_projection :
    (match parsed with Some value =>
      if String.eqb (Codec.encode_integer value) text then Some value else None
      | None => None end) = Codec.decode_integer text
}.

Theorem canonical_integer_projection_keeps_raw_parsing_separate :
  I128ParseObserved "+1" (Some 1%Z) /\ I128ParseObserved "01" (Some 1%Z) /\
  I128ParseObserved "-0" (Some 0%Z).
Proof.
  repeat split; try reflexivity; intros value Hequal; injection Hequal as <-; reflexivity.
Qed.

Inductive BranchResult := BranchValue (literal : option S.Literal) | BranchError (site : Site) (failure : Failure).
Definition literal_if (accepted : bool) (literal : S.Literal) := if accepted then Some literal else None.
Definition LabelAt route payload label := label = Routes.route_prefix route ++ payload.
Definition NoSplit payload := forall first second, ~ Routes.SplitAtColon payload first second.

Inductive BranchObserved bounds (utf8 : list nat -> bool) (raw_parse : string -> option Z)
    label before : list Attempt -> Balance -> BranchResult -> Prop :=
| branch_unknown :
    (forall route payload, ~ LabelAt route payload label) ->
    BranchObserved bounds utf8 raw_parse label before [] before (BranchValue None)
| branch_text_invalid_hex : forall text,
    LabelAt Routes.TextRoute text label -> Routes.decode_bytes text = None ->
    BranchObserved bounds utf8 raw_parse label before [CheckCall TextHex false] before (BranchValue None)
| branch_text_buffer_error : forall text bytes attempts after failure,
    LabelAt Routes.TextRoute text label -> Routes.decode_bytes text = Some bytes ->
    BufferObserved bounds TextBuffer (List.length bytes) before attempts after (Error failure) ->
    BranchObserved bounds utf8 raw_parse label before (CheckCall TextHex true :: attempts)
      after (BranchError TextBuffer failure)
| branch_text_value : forall text bytes attempts after,
    LabelAt Routes.TextRoute text label -> Routes.decode_bytes text = Some bytes ->
    BufferObserved bounds TextBuffer (List.length bytes) before attempts after (Value tt) ->
    BranchObserved bounds utf8 raw_parse label before
      (CheckCall TextHex true :: (attempts ++ [CheckCall TextUtf8 (utf8 bytes)])%list)
      after (BranchValue (literal_if (utf8 bytes) (S.StringLiteral bytes)))
| branch_integer_charge_error : forall text cancelled after failure,
    LabelAt Routes.IntegerRoute text label ->
    ChargeObserved bounds cancelled before (40, 40) after (Some failure) ->
    BranchObserved bounds utf8 raw_parse label before
      [ChargeCall IntegerReservation cancelled (40, 40) (Some failure)] after
      (BranchError IntegerReservation failure)
| branch_integer_parse_error : forall text cancelled after,
    LabelAt Routes.IntegerRoute text label -> ChargeObserved bounds cancelled before (40, 40) after None ->
    raw_parse text = None -> I128ParseObserved text (raw_parse text) ->
    BranchObserved bounds utf8 raw_parse label before
      [ChargeCall IntegerReservation cancelled (40, 40) None; ParseIntegerCall text None]
      after (BranchValue None)
| branch_integer_value : forall text cancelled after value,
    LabelAt Routes.IntegerRoute text label -> ChargeObserved bounds cancelled before (40, 40) after None ->
    raw_parse text = Some value -> I128ParseObserved text (raw_parse text) ->
    BranchObserved bounds utf8 raw_parse label before
      [ChargeCall IntegerReservation cancelled (40, 40) None; ParseIntegerCall text (Some value);
       FormatIntegerCall value; CheckCall IntegerCanonicality (String.eqb (Codec.encode_integer value) text)]
      after (BranchValue (literal_if (String.eqb (Codec.encode_integer value) text) (S.IntegerLiteral value)))
| branch_boolean : forall text,
    LabelAt Routes.BooleanRoute text label ->
    BranchObserved bounds utf8 raw_parse label before [] before
      (BranchValue (option_map S.BooleanLiteral (Codec.decode_boolean text)))
| branch_bigint_error : forall text attempts after failure,
    LabelAt Routes.BigIntRoute text label -> ExactHexObserved bounds BigIntHex text before attempts after (Error failure) ->
    BranchObserved bounds utf8 raw_parse label before attempts after (BranchError BigIntHex failure)
| branch_bigint_invalid : forall text attempts after,
    LabelAt Routes.BigIntRoute text label -> ExactHexObserved bounds BigIntHex text before attempts after (Value None) ->
    BranchObserved bounds utf8 raw_parse label before attempts after (BranchValue None)
| branch_bigint_value : forall text attempts after bytes,
    LabelAt Routes.BigIntRoute text label -> ExactHexObserved bounds BigIntHex text before attempts after (Value (Some bytes)) ->
    BranchObserved bounds utf8 raw_parse label before
      (attempts ++ [CheckCall BigIntCanonicality (Native.canonical_signed_bytes bytes)])%list
      after (BranchValue (literal_if (Native.canonical_signed_bytes bytes) (S.BigIntegerLiteral bytes)))
| branch_bigrat_no_split : forall payload,
    LabelAt Routes.BigRatRoute payload label -> NoSplit payload ->
    BranchObserved bounds utf8 raw_parse label before [CheckCall BigRatSplit false] before (BranchValue None)
| branch_bigrat_numerator_error : forall payload numerator_hex denominator_hex attempts after failure,
    LabelAt Routes.BigRatRoute payload label -> Routes.SplitAtColon payload numerator_hex denominator_hex ->
    ExactHexObserved bounds BigRatNumerator numerator_hex before attempts after (Error failure) ->
    BranchObserved bounds utf8 raw_parse label before (CheckCall BigRatSplit true :: attempts)
      after (BranchError BigRatNumerator failure)
| branch_bigrat_numerator_invalid : forall payload numerator_hex denominator_hex attempts after,
    LabelAt Routes.BigRatRoute payload label -> Routes.SplitAtColon payload numerator_hex denominator_hex ->
    ExactHexObserved bounds BigRatNumerator numerator_hex before attempts after (Value None) ->
    BranchObserved bounds utf8 raw_parse label before (CheckCall BigRatSplit true :: attempts) after (BranchValue None)
| branch_bigrat_denominator_error : forall payload numerator_hex denominator_hex numerator first middle second after failure,
    LabelAt Routes.BigRatRoute payload label -> Routes.SplitAtColon payload numerator_hex denominator_hex ->
    ExactHexObserved bounds BigRatNumerator numerator_hex before first middle (Value (Some numerator)) ->
    ExactHexObserved bounds BigRatDenominator denominator_hex middle second after (Error failure) ->
    BranchObserved bounds utf8 raw_parse label before (CheckCall BigRatSplit true :: (first ++ second)%list)
      after (BranchError BigRatDenominator failure)
| branch_bigrat_denominator_invalid : forall payload numerator_hex denominator_hex numerator first middle second after,
    LabelAt Routes.BigRatRoute payload label -> Routes.SplitAtColon payload numerator_hex denominator_hex ->
    ExactHexObserved bounds BigRatNumerator numerator_hex before first middle (Value (Some numerator)) ->
    ExactHexObserved bounds BigRatDenominator denominator_hex middle second after (Value None) ->
    BranchObserved bounds utf8 raw_parse label before (CheckCall BigRatSplit true :: (first ++ second)%list)
      after (BranchValue None)
| branch_bigrat_value : forall payload numerator_hex denominator_hex numerator denominator first middle second after,
    LabelAt Routes.BigRatRoute payload label -> Routes.SplitAtColon payload numerator_hex denominator_hex ->
    ExactHexObserved bounds BigRatNumerator numerator_hex before first middle (Value (Some numerator)) ->
    ExactHexObserved bounds BigRatDenominator denominator_hex middle second after (Value (Some denominator)) ->
    BranchObserved bounds utf8 raw_parse label before
      (CheckCall BigRatSplit true :: (first ++ second ++
        [CheckCall BigRatCanonicality (Native.canonical_rational_bytes numerator denominator)])%list)
      after (BranchValue (literal_if (Native.canonical_rational_bytes numerator denominator)
        (S.BigRationalLiteral numerator denominator)))
| branch_fixedpoint_no_split : forall payload,
    LabelAt Routes.FixedPointRoute payload label -> NoSplit payload ->
    BranchObserved bounds utf8 raw_parse label before [CheckCall FixedPointSplit false] before (BranchValue None)
| branch_fixedpoint_scale_invalid : forall payload scale_hex unscaled_hex,
    LabelAt Routes.FixedPointRoute payload label -> Routes.SplitAtColon payload scale_hex unscaled_hex ->
    Routes.decode_scale scale_hex = None ->
    BranchObserved bounds utf8 raw_parse label before
      [CheckCall FixedPointSplit true; CheckCall FixedPointScale false] before (BranchValue None)
| branch_fixedpoint_error : forall payload scale_hex unscaled_hex scale attempts after failure,
    LabelAt Routes.FixedPointRoute payload label -> Routes.SplitAtColon payload scale_hex unscaled_hex ->
    Routes.decode_scale scale_hex = Some scale ->
    ExactHexObserved bounds FixedPointUnscaled unscaled_hex before attempts after (Error failure) ->
    BranchObserved bounds utf8 raw_parse label before
      (CheckCall FixedPointSplit true :: CheckCall FixedPointScale true :: attempts)
      after (BranchError FixedPointUnscaled failure)
| branch_fixedpoint_invalid : forall payload scale_hex unscaled_hex scale attempts after,
    LabelAt Routes.FixedPointRoute payload label -> Routes.SplitAtColon payload scale_hex unscaled_hex ->
    Routes.decode_scale scale_hex = Some scale ->
    ExactHexObserved bounds FixedPointUnscaled unscaled_hex before attempts after (Value None) ->
    BranchObserved bounds utf8 raw_parse label before
      (CheckCall FixedPointSplit true :: CheckCall FixedPointScale true :: attempts) after (BranchValue None)
| branch_fixedpoint_value : forall payload scale_hex unscaled_hex scale unscaled attempts after,
    LabelAt Routes.FixedPointRoute payload label -> Routes.SplitAtColon payload scale_hex unscaled_hex ->
    Routes.decode_scale scale_hex = Some scale ->
    ExactHexObserved bounds FixedPointUnscaled unscaled_hex before attempts after (Value (Some unscaled)) ->
    BranchObserved bounds utf8 raw_parse label before
      (CheckCall FixedPointSplit true :: CheckCall FixedPointScale true ::
        (attempts ++ [CheckCall FixedPointCanonicality (Native.canonical_signed_bytes unscaled)])%list)
      after (BranchValue (literal_if (Native.canonical_signed_bytes unscaled) (S.FixedPointLiteral unscaled scale))).

Inductive NativeInput := Encode (literal : S.Literal) | Decode (label : string).
Inductive NativeResult := Encoded (label : string) | Decoded (literal : option S.Literal) |
  NativeError (site : Site) (failure : Failure).
Definition finish_decode result := match result with
  | BranchValue literal => Decoded literal
  | BranchError site failure => NativeError site failure
  end.
Definition canonical_checks literal := match literal with
  | S.BigIntegerLiteral _ | S.BigRationalLiteral _ _ | S.FixedPointLiteral _ _ =>
      [CheckCall EncoderCanonicality (Native.canonical_literal literal)]
  | _ => []
  end.
Definition InputFits bounds utf8 input := work_limit bounds <= u64_max bounds /\ match input with
  | Encode literal => Routes.SupportedRoute literal /\ Payload.PayloadRepresentable utf8 (usize_max bounds) literal
  | Decode label => String.length label <= usize_max bounds /\ utf8 (Routes.string_bytes label) = true
  end.

Inductive NativeSteps bounds utf8 raw_parse : NativeInput -> Balance -> list Attempt -> Balance -> NativeResult -> Prop :=
| encode_canonical_refusal : forall literal before,
    Native.canonical_literal literal = false ->
    NativeSteps bounds utf8 raw_parse (Encode literal) before (canonical_checks literal) before
      (NativeError EncoderCanonicality InvalidNativeLiteral)
| encode_length_refusal : forall literal before,
    Native.canonical_literal literal = true -> usize_max bounds < Routes.reservation literal ->
    NativeSteps bounds utf8 raw_parse (Encode literal) before
      (canonical_checks literal ++ [CheckCall EncoderLength false])%list before
      (NativeError EncoderLength PayloadLimit)
| encode_output_refusal : forall literal before attempts after failure,
    Native.canonical_literal literal = true -> Routes.reservation literal <= usize_max bounds ->
    BufferObserved bounds EncoderOutput (Routes.reservation literal) before attempts after (Error failure) ->
    NativeSteps bounds utf8 raw_parse (Encode literal) before
      (canonical_checks literal ++ CheckCall EncoderLength true :: attempts)%list after
      (NativeError EncoderOutput failure)
| encode_output_success : forall literal route before attempts after,
    Native.canonical_literal literal = true -> Routes.reservation literal <= usize_max bounds ->
    Routes.literal_route literal = Some route ->
    BufferObserved bounds EncoderOutput (Routes.reservation literal) before attempts after (Value tt) ->
    NativeSteps bounds utf8 raw_parse (Encode literal) before
      (canonical_checks literal ++ CheckCall EncoderLength true :: attempts)%list after
      (Encoded (Routes.route_prefix route ++ Routes.label_payload literal))
| decode_scan_refusal : forall label before cancelled after failure,
    ChargeObserved bounds cancelled before (String.length label, 0) after (Some failure) ->
    NativeSteps bounds utf8 raw_parse (Decode label) before
      [ChargeCall DecoderScan cancelled (String.length label, 0) (Some failure)] after
      (NativeError DecoderScan failure)
| decode_after_scan : forall label before cancelled middle attempts after result,
    ChargeObserved bounds cancelled before (String.length label, 0) middle None ->
    BranchObserved bounds utf8 raw_parse label middle attempts after result ->
    NativeSteps bounds utf8 raw_parse (Decode label) before
      (ChargeCall DecoderScan cancelled (String.length label, 0) None :: attempts) after (finish_decode result).

Definition NativeCallObserved bounds utf8 raw_parse input before attempts after result :=
  InputFits bounds utf8 input /\ StateFits bounds before /\ NativeSteps bounds utf8 raw_parse input before attempts after result.

Theorem a_successful_branch_derives_the_complete_existing_label_relation :
  forall bounds utf8 raw_parse label before attempts after result,
  BranchObserved bounds utf8 raw_parse label before attempts after result ->
  forall literal, result = BranchValue (Some literal) -> Routes.DecodedLabelAt utf8 literal label.
Proof.
  intros bounds utf8 raw_parse label before attempts after result Hbranch.
  destruct Hbranch; intros literal Hresult; try discriminate.
  - unfold literal_if in Hresult. destruct (utf8 bytes) eqn:Hutf8; inversion Hresult; subst.
    exists Routes.TextRoute, text. split; [exact H|]. now constructor.
  - unfold literal_if in Hresult.
    destruct (String.eqb (Codec.encode_integer value) text) eqn:Hcanonical; inversion Hresult; subst.
    exists Routes.IntegerRoute, text. split; [exact H|]. constructor.
    destruct H2 as [Hbound Hprojection]. rewrite H1, Hcanonical in Hprojection. symmetry. exact Hprojection.
  - destruct (Codec.decode_boolean text) as [value|] eqn:Hboolean; inversion Hresult; subst.
    exists Routes.BooleanRoute, text. split; [exact H|]. now constructor.
  - unfold literal_if in Hresult. destruct (Native.canonical_signed_bytes bytes) eqn:Hcanonical;
      inversion Hresult; subst.
    apply exact_hex_success_retains_the_source_payload_and_nonempty_requirement in H0.
    destruct H0 as [Hbytes _]. exists Routes.BigIntRoute, text. split; [exact H|]. now constructor.
  - unfold literal_if in Hresult. destruct (Native.canonical_rational_bytes numerator denominator) eqn:Hcanonical;
      inversion Hresult; subst.
    apply exact_hex_success_retains_the_source_payload_and_nonempty_requirement in H1, H2.
    destruct H1 as [Hnum _], H2 as [Hden _]. exists Routes.BigRatRoute, payload.
    split; [exact H|]. econstructor; eassumption.
  - unfold literal_if in Hresult. destruct (Native.canonical_signed_bytes unscaled) eqn:Hcanonical;
      inversion Hresult; subst.
    apply exact_hex_success_retains_the_source_payload_and_nonempty_requirement in H2.
    destruct H2 as [Hbytes _]. exists Routes.FixedPointRoute, payload.
    split; [exact H|]. econstructor; eassumption.
Qed.

Theorem successful_native_encoding_derives_value_identity_and_a_sufficient_reservation :
  forall bounds utf8 raw_parse literal before attempts after label,
  NativeCallObserved bounds utf8 raw_parse (Encode literal) before attempts after (Encoded label) ->
  Routes.EncodedLabelAt utf8 literal label /\ String.length label <= Routes.reservation literal /\
  Routes.reservation literal <= usize_max bounds.
Proof.
  intros bounds utf8 raw_parse literal before attempts after label [Hinput [Hstate Hsteps]].
  inversion Hsteps; subst.
  assert (Hlabel : Routes.EncodedLabelAt utf8 literal (Routes.route_prefix route ++ Routes.label_payload literal)).
  { destruct Hinput as [Hlimit [Hroute Hfinite]]. split.
    - split; [exact Hroute|]. split; [exists (usize_max bounds); exact Hfinite|assumption].
    - exists route. auto. }
  split; [exact Hlabel|]. split; [|assumption].
  eapply Routes.every_encoded_label_fits_its_exact_or_conservative_reservation; exact Hlabel.
Qed.

Theorem successful_native_decoding_derives_the_exact_six_route_value :
  forall bounds utf8 raw_parse label before attempts after literal,
  NativeCallObserved bounds utf8 raw_parse (Decode label) before attempts after (Decoded (Some literal)) ->
  Routes.DecodedLabelAt utf8 literal label.
Proof.
  intros bounds utf8 raw_parse label before attempts after literal [_ [_ Hsteps]].
  inversion Hsteps; subst. destruct result; try discriminate.
  match goal with H : finish_decode _ = _ |- _ => inversion H; subst end.
  eapply a_successful_branch_derives_the_complete_existing_label_relation; [eassumption|reflexivity].
Qed.

Lemma accepted_call_projection_preserves_concatenation : forall first second,
  accepted_events (first ++ second)%list = (accepted_events first ++ accepted_events second)%list.
Proof.
  induction first as [|attempt rest IH]; intros second; [reflexivity|].
  destruct attempt; cbn; try destruct outcome; cbn; now rewrite IH.
Qed.

Lemma event_sums_preserve_ordered_concatenation : forall first second,
  Receipt.work_sum (first ++ second) = Receipt.work_sum first + Receipt.work_sum second /\
  Receipt.payload_sum (first ++ second) = Receipt.payload_sum first + Receipt.payload_sum second.
Proof.
  induction first as [|[units bytes] rest IH]; intros second; unfold Receipt.work_sum, Receipt.payload_sum in *;
    cbn; [auto|]. specialize (IH second). lia.
Qed.

Definition Accounted bounds before events after :=
  work_used after = work_used before + Receipt.work_sum events /\
  remaining_bytes before = remaining_bytes after + Receipt.payload_sum events /\
  (StateFits bounds before -> StateFits bounds after) /\
  (events <> [] -> work_used after <= work_limit bounds).

Lemma an_empty_accepted_prefix_keeps_balances_without_a_ceiling_check : forall bounds before,
  Accounted bounds before [] before.
Proof.
  intros. unfold Accounted, Receipt.work_sum, Receipt.payload_sum. cbn.
  split; [lia|]. split; [lia|]. split; [auto|]. intros H. exfalso. apply H. reflexivity.
Qed.

Lemma accepted_prefix_accounting_composes_at_the_actual_intermediate_balance :
  forall bounds before middle after first second,
  Accounted bounds before first middle -> Accounted bounds middle second after ->
  Accounted bounds before (first ++ second) after.
Proof.
  intros bounds before middle after first second [Hw1 [Hb1 [Hs1 Hl1]]] [Hw2 [Hb2 [Hs2 Hl2]]].
  destruct (event_sums_preserve_ordered_concatenation first second) as [Hwork Hpayload].
  unfold Accounted. split; [lia|]. split; [lia|]. split.
  - intros Hstate. apply Hs2, Hs1, Hstate.
  - intros Hnonempty. destruct second as [|event rest].
    + rewrite app_nil_r in Hnonempty. specialize (Hl1 Hnonempty).
      unfold Receipt.work_sum in Hw2. cbn in Hw2. lia.
    + apply Hl2. discriminate.
Qed.

Theorem each_charge_observation_accounts_only_its_successful_event :
  forall bounds cancelled before event after outcome,
  ChargeObserved bounds cancelled before event after outcome ->
  Accounted bounds before (match outcome with None => [event] | Some _ => [] end) after.
Proof.
  intros bounds cancelled before event after outcome [Hfits Hcharge].
  destruct Hcharge; try apply an_empty_accepted_prefix_keeps_balances_without_a_ceiling_check.
  unfold Accounted, Receipt.work_sum, Receipt.payload_sum, StateFits. cbn.
  unfold ChargeInputsFit, StateFits in Hfits. repeat split; auto; intros; lia.
Qed.

Theorem buffer_observations_retain_successful_charges_on_allocator_failure :
  forall bounds site bytes before attempts after result,
  BufferObserved bounds site bytes before attempts after result ->
  Accounted bounds before (accepted_events attempts) after.
Proof.
  intros bounds site bytes before attempts after result Hbuffer. destruct Hbuffer; cbn [accepted_events];
    apply each_charge_observation_accounts_only_its_successful_event in H; exact H.
Qed.

Theorem exact_hex_observations_keep_the_exact_accepted_prefix :
  forall bounds site text before attempts after result,
  ExactHexObserved bounds site text before attempts after result ->
  Accounted bounds before (accepted_events attempts) after.
Proof.
  intros bounds site text before attempts after result Hhex. destruct Hhex; cbn [accepted_events].
  - apply an_empty_accepted_prefix_keeps_balances_without_a_ceiling_check.
  - eapply buffer_observations_retain_successful_charges_on_allocator_failure; eassumption.
  - eapply buffer_observations_retain_successful_charges_on_allocator_failure; eassumption.
Qed.

Theorem every_native_branch_preserves_its_exact_accepted_charge_prefix :
  forall bounds utf8 raw_parse label before attempts after result,
  BranchObserved bounds utf8 raw_parse label before attempts after result ->
  Accounted bounds before (accepted_events attempts) after.
Proof.
  intros bounds utf8 raw_parse label before attempts after result Hbranch. destruct Hbranch;
    repeat first [rewrite accepted_call_projection_preserves_concatenation |
      progress cbn [accepted_events] | rewrite List.app_nil_r];
    try apply an_empty_accepted_prefix_keeps_balances_without_a_ceiling_check.
  all: repeat match goal with
    | H : BufferObserved _ _ _ _ _ _ _ |- _ =>
        apply buffer_observations_retain_successful_charges_on_allocator_failure in H
    | H : ExactHexObserved _ _ _ _ _ _ _ |- _ =>
        apply exact_hex_observations_keep_the_exact_accepted_prefix in H
    | H : ChargeObserved _ _ _ _ _ _ |- _ =>
        apply each_charge_observation_accounts_only_its_successful_event in H
    end.
  all: try assumption.
  all: eapply accepted_prefix_accounting_composes_at_the_actual_intermediate_balance; eassumption.
Qed.

Lemma canonicality_checks_never_charge : forall literal, accepted_events (canonical_checks literal) = [].
Proof. intros []; reflexivity. Qed.

Theorem every_native_call_preserves_the_actual_charge_prefix_on_every_outcome :
  forall bounds utf8 raw_parse input before attempts after result,
  NativeCallObserved bounds utf8 raw_parse input before attempts after result ->
  Accounted bounds before (accepted_events attempts) after /\ StateFits bounds after.
Proof.
  intros bounds utf8 raw_parse input before attempts after result [_ [Hstate Hsteps]].
  assert (Haccount : Accounted bounds before (accepted_events attempts) after).
  { destruct Hsteps; repeat rewrite accepted_call_projection_preserves_concatenation;
      try rewrite canonicality_checks_never_charge; cbn [accepted_events app];
      try apply an_empty_accepted_prefix_keeps_balances_without_a_ceiling_check.
    - eapply buffer_observations_retain_successful_charges_on_allocator_failure; eassumption.
    - eapply buffer_observations_retain_successful_charges_on_allocator_failure; eassumption.
    - apply each_charge_observation_accounts_only_its_successful_event in H. exact H.
    - change (Accounted bounds before ([(String.length label, 0)] ++ accepted_events attempts)%list after).
      eapply accepted_prefix_accounting_composes_at_the_actual_intermediate_balance.
      + apply each_charge_observation_accounts_only_its_successful_event in H. exact H.
      + eapply every_native_branch_preserves_its_exact_accepted_charge_prefix; eassumption. }
  split; [exact Haccount|]. destruct Haccount as [_ [_ [Hpreserves _]]]. auto.
Qed.

Lemma receipt_charges_accept_exact_totals_within_both_limits :
  forall events wl bl w b,
  w + Receipt.work_sum events <= wl -> b + Receipt.payload_sum events <= bl ->
  Receipt.charge_events events wl bl w b =
    Some (w + Receipt.work_sum events, b + Receipt.payload_sum events).
Proof.
  induction events as [|[units bytes] rest IH]; intros wl bl w b Hwork Hbytes;
    unfold Receipt.work_sum, Receipt.payload_sum in *; cbn in *.
  - unfold J.charge_work.
    assert (Hw : Nat.leb (w + 0) wl = true) by (apply Nat.leb_le; lia).
    assert (Hb : Nat.leb (b + 0) bl = true) by (apply Nat.leb_le; lia).
    now rewrite Hw, Hb.
  - unfold J.charge_work.
    assert (Hw : Nat.leb (w + units) wl = true) by (apply Nat.leb_le; lia).
    assert (Hb : Nat.leb (b + bytes) bl = true) by (apply Nat.leb_le; lia).
    rewrite Hw, Hb. rewrite IH; try lia.
    f_equal. f_equal; lia.
Qed.

Theorem native_accepted_prefixes_reuse_the_existing_receipt_accounting :
  forall bounds utf8 raw_parse input before attempts after result,
  NativeCallObserved bounds utf8 raw_parse input before attempts after result ->
  (accepted_events attempts = [] -> after = before) /\
  (accepted_events attempts <> [] ->
    Receipt.charge_events (accepted_events attempts) (work_limit bounds)
      (remaining_bytes before) (work_used before) 0 =
      Some (work_used after, remaining_bytes before - remaining_bytes after)).
Proof.
  intros bounds utf8 raw_parse input before attempts after result Hcall.
  apply every_native_call_preserves_the_actual_charge_prefix_on_every_outcome in Hcall.
  destruct Hcall as [[Hwork [Hbytes [_ Hlimit]]] _]. split.
  - intros Hempty. rewrite Hempty in Hwork, Hbytes.
    unfold Receipt.work_sum, Receipt.payload_sum in Hwork, Hbytes. cbn in Hwork, Hbytes.
    destruct before, after. cbn in *. f_equal; lia.
  - intros Hnonempty. specialize (Hlimit Hnonempty).
    rewrite receipt_charges_accept_exact_totals_within_both_limits; try lia.
    f_equal. f_equal; lia.
Qed.

Definition refused_attempt attempt := match attempt with
  | ChargeCall _ _ _ (Some _) | ReserveCall _ _ false | CheckCall _ false | ParseIntegerCall _ None => true
  | _ => false
  end.

Fixpoint stops_at_refusal attempts := match attempts with
  | [] => true
  | attempt :: rest => if refused_attempt attempt then
      match rest with [] => true | _ => false end
      else stops_at_refusal rest
  end.

Definition no_refusal attempts := Forall (fun attempt => refused_attempt attempt = false) attempts.

Lemma a_successful_prefix_preserves_the_suffix_stop_condition : forall prefix suffix,
  no_refusal prefix -> stops_at_refusal (prefix ++ suffix) = stops_at_refusal suffix.
Proof.
  intros prefix suffix Hprefix. induction Hprefix; cbn [stops_at_refusal app]; [reflexivity|].
  now rewrite H, IHHprefix.
Qed.

Lemma concatenating_successful_prefixes_keeps_every_attempt_successful : forall prefix suffix,
  no_refusal prefix -> no_refusal suffix -> no_refusal (prefix ++ suffix).
Proof. intros. now apply Forall_app. Qed.

Lemma a_trace_without_refusal_satisfies_the_stop_condition : forall attempts,
  no_refusal attempts -> stops_at_refusal attempts = true.
Proof.
  intros attempts H. induction H; cbn [stops_at_refusal]; [reflexivity|]. now rewrite H, IHForall.
Qed.

Theorem buffer_calls_stop_after_the_first_refusal : forall bounds site bytes before attempts after result,
  BufferObserved bounds site bytes before attempts after result ->
  stops_at_refusal attempts = true /\ (result = Value tt -> no_refusal attempts).
Proof.
  intros bounds site bytes before attempts after result Hbuffer. destruct Hbuffer;
    cbn [stops_at_refusal refused_attempt]; split; try reflexivity; intros Hresult;
    try discriminate; repeat constructor.
Qed.

Theorem exact_hex_calls_stop_after_the_first_refusal : forall bounds site text before attempts after result,
  ExactHexObserved bounds site text before attempts after result ->
  stops_at_refusal attempts = true /\ (forall bytes, result = Value (Some bytes) -> no_refusal attempts).
Proof.
  intros bounds site text before attempts after result Hhex. destruct Hhex;
    cbn [stops_at_refusal refused_attempt].
  - split; [reflexivity|]. discriminate.
  - match goal with H : BufferObserved _ _ _ _ _ _ _ |- _ =>
      apply buffer_calls_stop_after_the_first_refusal in H; destruct H as [Hstop _] end.
    split; [exact Hstop|]. discriminate.
  - match goal with H : BufferObserved _ _ _ _ _ _ _ |- _ =>
      apply buffer_calls_stop_after_the_first_refusal in H; destruct H as [Hstop Hsuccess] end.
    split; [exact Hstop|]. intros. constructor; [reflexivity|]. now apply Hsuccess.
Qed.

Lemma final_checks_stop_and_successful_checks_have_no_refusal : forall site accepted,
  stops_at_refusal [CheckCall site accepted] = true /\
  (accepted = true -> no_refusal [CheckCall site accepted]).
Proof. intros site []; split; cbn; intros; try discriminate; repeat constructor. Qed.

Theorem all_native_branch_traces_stop_at_the_first_refusal :
  forall bounds utf8 raw_parse label before attempts after result,
  BranchObserved bounds utf8 raw_parse label before attempts after result ->
  stops_at_refusal attempts = true.
Proof.
  intros bounds utf8 raw_parse label before attempts after result Hbranch. destruct Hbranch;
    cbn [stops_at_refusal refused_attempt]; try reflexivity.
  all: repeat match goal with
    | H : BufferObserved _ _ _ _ _ _ (Value tt) |- _ =>
        let Hsuccess := fresh "Hsuccess" in
        apply buffer_calls_stop_after_the_first_refusal in H; destruct H as [? Hsuccess];
        specialize (Hsuccess eq_refl)
    | H : BufferObserved _ _ _ _ _ _ _ |- _ =>
        apply buffer_calls_stop_after_the_first_refusal in H; destruct H as [? _]
    | H : ExactHexObserved _ _ _ _ _ _ (Value (Some _)) |- _ =>
        let Hsuccess := fresh "Hsuccess" in
        apply exact_hex_calls_stop_after_the_first_refusal in H; destruct H as [? Hsuccess];
        specialize (Hsuccess _ eq_refl)
    | H : ExactHexObserved _ _ _ _ _ _ _ |- _ =>
        apply exact_hex_calls_stop_after_the_first_refusal in H; destruct H as [? _]
    end.
  all: repeat rewrite a_successful_prefix_preserves_the_suffix_stop_condition by assumption.
  all: try assumption; cbn [stops_at_refusal refused_attempt];
    repeat match goal with |- context [if ?test then _ else _] => destruct test end; reflexivity.
Qed.

Lemma canonicality_checks_stop_at_refusal : forall literal,
  stops_at_refusal (canonical_checks literal) = true.
Proof.
  intros []; cbn [canonical_checks stops_at_refusal refused_attempt];
    repeat match goal with |- context [if ?test then _ else _] => destruct test end; reflexivity.
Qed.

Lemma accepted_canonicality_checks_have_no_refusal : forall literal,
  Native.canonical_literal literal = true -> no_refusal (canonical_checks literal).
Proof.
  intros [] H; cbn [canonical_checks]; unfold no_refusal; repeat constructor;
    unfold refused_attempt; rewrite H; reflexivity.
Qed.

Theorem all_native_calls_stop_at_the_first_refusal :
  forall bounds utf8 raw_parse input before attempts after result,
  NativeCallObserved bounds utf8 raw_parse input before attempts after result ->
  stops_at_refusal attempts = true.
Proof.
  intros bounds utf8 raw_parse input before attempts after result [_ [_ Hsteps]]. destruct Hsteps.
  - apply canonicality_checks_stop_at_refusal.
  - rewrite a_successful_prefix_preserves_the_suffix_stop_condition;
      [reflexivity|now apply accepted_canonicality_checks_have_no_refusal].
  - rewrite a_successful_prefix_preserves_the_suffix_stop_condition;
      [cbn [stops_at_refusal refused_attempt]|now apply accepted_canonicality_checks_have_no_refusal].
    match goal with Hbuffer : BufferObserved _ _ _ _ _ _ _ |- _ =>
      exact (proj1 (buffer_calls_stop_after_the_first_refusal _ _ _ _ _ _ _ Hbuffer)) end.
  - rewrite a_successful_prefix_preserves_the_suffix_stop_condition;
      [cbn [stops_at_refusal refused_attempt]|now apply accepted_canonicality_checks_have_no_refusal].
    match goal with Hbuffer : BufferObserved _ _ _ _ _ _ _ |- _ =>
      exact (proj1 (buffer_calls_stop_after_the_first_refusal _ _ _ _ _ _ _ Hbuffer)) end.
  - reflexivity.
  - cbn [stops_at_refusal refused_attempt]. eapply all_native_branch_traces_stop_at_the_first_refusal; eassumption.
Qed.

Theorem refused_calls_cannot_have_later_attempts : forall attempts prefix refused suffix,
  stops_at_refusal attempts = true -> attempts = (prefix ++ refused :: suffix)%list ->
  refused_attempt refused = true -> suffix = [].
Proof.
  intros attempts prefix. revert attempts. induction prefix as [|first rest IH];
    intros attempts refused suffix Hstop -> Hrefused; cbn [stops_at_refusal app] in Hstop.
  - rewrite Hrefused in Hstop. destruct suffix; [reflexivity|discriminate].
  - destruct (refused_attempt first); [destruct rest; discriminate|].
    eapply IH; eauto.
Qed.

Theorem preflight_refusals_keep_the_incoming_state_without_charges :
  forall bounds utf8 raw_parse literal before attempts after site failure,
  NativeCallObserved bounds utf8 raw_parse (Encode literal) before attempts after (NativeError site failure) ->
  (site = EncoderCanonicality \/ site = EncoderLength) ->
  after = before /\ accepted_events attempts = [] /\
  Forall (fun attempt => match attempt with CheckCall _ _ => True | _ => False end) attempts.
Proof.
  intros bounds utf8 raw_parse literal before attempts after site failure [_ [_ Hsteps]] Hsite.
  inversion Hsteps; subst; try (destruct Hsite; discriminate).
  - split; [reflexivity|]. split; [apply canonicality_checks_never_charge|]. destruct literal; repeat constructor.
  - split; [reflexivity|]. split.
    + rewrite accepted_call_projection_preserves_concatenation, canonicality_checks_never_charge. reflexivity.
    + apply Forall_app. split; [destruct literal|]; repeat constructor.
Qed.

End RewriteReflectedNativeSourceCalls.
