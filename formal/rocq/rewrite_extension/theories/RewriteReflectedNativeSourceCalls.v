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
Module Bytes := RewriteReflectedNativeRoutes.Bytes.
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

Theorem successful_native_branches_have_no_refused_attempt :
  forall bounds utf8 raw_parse label before attempts after result,
  BranchObserved bounds utf8 raw_parse label before attempts after result ->
  forall literal, result = BranchValue (Some literal) -> no_refusal attempts.
Proof.
  intros bounds utf8 raw_parse label before attempts after result Hbranch.
  destruct Hbranch; intros literal Hresult; try discriminate.
  - unfold literal_if in Hresult. destruct (utf8 bytes) eqn:Hutf8; try discriminate.
    match goal with Hbuffer : BufferObserved _ _ _ _ _ _ _ |- _ =>
      apply buffer_calls_stop_after_the_first_refusal in Hbuffer;
      destruct Hbuffer as [_ Hbuffer]; specialize (Hbuffer eq_refl) end.
    constructor; [reflexivity|]. apply concatenating_successful_prefixes_keeps_every_attempt_successful;
      [assumption|repeat constructor].
  - unfold literal_if in Hresult.
    destruct (String.eqb (Codec.encode_integer value) text) eqn:Hcanonical; try discriminate.
    repeat constructor.
  - constructor.
  - unfold literal_if in Hresult. destruct (Native.canonical_signed_bytes bytes) eqn:Hcanonical; try discriminate.
    match goal with Hhex : ExactHexObserved _ _ _ _ _ _ _ |- _ =>
      apply exact_hex_calls_stop_after_the_first_refusal in Hhex;
      destruct Hhex as [_ Hhex]; specialize (Hhex _ eq_refl) end.
    apply concatenating_successful_prefixes_keeps_every_attempt_successful; [assumption|repeat constructor].
  - unfold literal_if in Hresult.
    destruct (Native.canonical_rational_bytes numerator denominator) eqn:Hcanonical; try discriminate.
    repeat match goal with Hhex : ExactHexObserved _ _ _ _ _ _ _ |- _ =>
      apply exact_hex_calls_stop_after_the_first_refusal in Hhex;
      destruct Hhex as [_ Hhex]; specialize (Hhex _ eq_refl) end.
    constructor; [reflexivity|]. apply concatenating_successful_prefixes_keeps_every_attempt_successful;
      [assumption|]. apply concatenating_successful_prefixes_keeps_every_attempt_successful;
      [assumption|repeat constructor].
  - unfold literal_if in Hresult. destruct (Native.canonical_signed_bytes unscaled) eqn:Hcanonical; try discriminate.
    match goal with Hhex : ExactHexObserved _ _ _ _ _ _ _ |- _ =>
      apply exact_hex_calls_stop_after_the_first_refusal in Hhex;
      destruct Hhex as [_ Hhex]; specialize (Hhex _ eq_refl) end.
    constructor; [reflexivity|]. constructor; [reflexivity|].
    apply concatenating_successful_prefixes_keeps_every_attempt_successful; [assumption|repeat constructor].
Qed.

Definition published_value result := match result with
  | Encoded _ | Decoded (Some _) => true
  | _ => false
  end.

Theorem a_native_call_returns_a_value_only_after_successful_attempts :
  forall bounds utf8 raw_parse input before attempts after result,
  NativeCallObserved bounds utf8 raw_parse input before attempts after result ->
  published_value result = true -> no_refusal attempts.
Proof.
  intros bounds utf8 raw_parse input before attempts after result [_ [_ Hsteps]] Hpublished.
  destruct Hsteps; try discriminate.
  - apply concatenating_successful_prefixes_keeps_every_attempt_successful.
    + now apply accepted_canonicality_checks_have_no_refusal.
    + constructor; [reflexivity|].
      match goal with Hbuffer : BufferObserved _ _ _ _ _ _ _ |- _ =>
        apply buffer_calls_stop_after_the_first_refusal in Hbuffer; now apply Hbuffer end.
  - destruct result as [[literal|]|site failure]; try discriminate.
    constructor; [reflexivity|]. eapply successful_native_branches_have_no_refused_attempt; eauto.
Qed.

Theorem any_refused_attempt_prevents_a_returned_value :
  forall bounds utf8 raw_parse input before attempts after result refused,
  NativeCallObserved bounds utf8 raw_parse input before attempts after result ->
  In refused attempts -> refused_attempt refused = true -> published_value result = false.
Proof.
  intros bounds utf8 raw_parse input before attempts after result refused Hcall Hin Hrefused.
  destruct (published_value result) eqn:Hpublished; [|reflexivity].
  apply a_native_call_returns_a_value_only_after_successful_attempts in Hcall; [|exact Hpublished].
  apply Forall_forall with (x := refused) in Hcall; [congruence|exact Hin].
Qed.

Definition reserved_trace site bytes :=
  [ChargeCall site false (bytes, bytes) None; ReserveCall site bytes true].
Definition exact_hex_trace site bytes := CheckCall site true :: reserved_trace site bytes.

Lemma a_charge_with_sufficient_source_bounds_succeeds : forall bounds before units bytes,
  StateFits bounds before -> work_limit bounds <= u64_max bounds -> units <= usize_max bounds ->
  work_used before + units <= work_limit bounds -> bytes <= remaining_bytes before ->
  ChargeObserved bounds false before (units, bytes)
    (balance (work_used before + units) (remaining_bytes before - bytes)) None.
Proof.
  intros bounds before units bytes Hstate Hlimit Hunits Hwork Hbytes.
  split.
  - unfold ChargeInputsFit. cbn. unfold StateFits in *. repeat split; intuition lia.
  - constructor; lia.
Qed.

Lemma a_sufficient_buffer_has_the_exact_successful_trace : forall bounds site before bytes,
  StateFits bounds before -> work_limit bounds <= u64_max bounds ->
  work_used before + bytes <= work_limit bounds -> bytes <= remaining_bytes before ->
  BufferObserved bounds site bytes before (reserved_trace site bytes)
    (balance (work_used before + bytes) (remaining_bytes before - bytes)) (Value tt).
Proof.
  intros bounds site before bytes Hstate Hlimit Hwork Hbytes. constructor.
  apply a_charge_with_sufficient_source_bounds_succeeds; try assumption.
  unfold StateFits in Hstate. lia.
Qed.

Lemma successful_encoding_has_exact_source_calls :
  forall bounds utf8 raw_parse literal route before,
  InputFits bounds utf8 (Encode literal) -> StateFits bounds before ->
  Native.canonical_literal literal = true -> Routes.literal_route literal = Some route ->
  work_used before + Routes.reservation literal <= work_limit bounds ->
  Routes.reservation literal <= remaining_bytes before ->
  NativeCallObserved bounds utf8 raw_parse (Encode literal) before
    (canonical_checks literal ++ CheckCall EncoderLength true ::
      reserved_trace EncoderOutput (Routes.reservation literal))%list
    (balance (work_used before + Routes.reservation literal)
      (remaining_bytes before - Routes.reservation literal))
    (Encoded (Routes.route_prefix route ++ Routes.label_payload literal)).
Proof.
  intros bounds utf8 raw_parse literal route before Hinput Hstate Hcanonical Hroute Hwork Hbytes.
  split; [exact Hinput|]. split; [exact Hstate|]. apply encode_output_success with (route := route); try assumption.
  - unfold StateFits in Hstate. lia.
  - apply a_sufficient_buffer_has_the_exact_successful_trace; try assumption. exact (proj1 Hinput).
Qed.

Lemma a_scanned_branch_forms_a_complete_native_call :
  forall bounds utf8 raw_parse label before branch after result,
  InputFits bounds utf8 (Decode label) -> StateFits bounds before ->
  work_used before + String.length label <= work_limit bounds ->
  BranchObserved bounds utf8 raw_parse label
    (balance (work_used before + String.length label) (remaining_bytes before)) branch after result ->
  NativeCallObserved bounds utf8 raw_parse (Decode label) before
    (ChargeCall DecoderScan false (String.length label, 0) None :: branch) after (finish_decode result).
Proof.
  intros bounds utf8 raw_parse label before branch after result Hinput Hstate Hwork Hbranch.
  split; [exact Hinput|]. split; [exact Hstate|].
  eapply decode_after_scan; [|exact Hbranch].
  replace (remaining_bytes before) with (remaining_bytes before - 0) at 1 by lia.
  apply a_charge_with_sufficient_source_bounds_succeeds; try assumption; try lia.
  - exact (proj1 Hinput).
  - exact (proj1 (proj2 Hinput)).
Qed.

Record DecodeControl := decode_control {
  control_literal : S.Literal;
  control_label : string;
  control_attempts : list Attempt;
  control_payload : nat
}.

Definition positive_decode_controls := [
  decode_control (S.StringLiteral [195; 169; 0]) "^dynamic-text:c3a900"
    (CheckCall TextHex true :: reserved_trace TextBuffer 3 ++ [CheckCall TextUtf8 true])%list 3;
  decode_control (S.IntegerLiteral 1%Z) "^dynamic-integer:1"
    [ChargeCall IntegerReservation false (40, 40) None; ParseIntegerCall "1" (Some 1%Z);
     FormatIntegerCall 1%Z; CheckCall IntegerCanonicality true] 40;
  decode_control (S.BooleanLiteral true) "^dynamic-boolean:true" [] 0;
  decode_control (S.BooleanLiteral false) "^dynamic-boolean:false" [] 0;
  decode_control (S.BigIntegerLiteral [1]) "^dynamic-bigint:01"
    (exact_hex_trace BigIntHex 1 ++ [CheckCall BigIntCanonicality true])%list 1;
  decode_control (S.BigRationalLiteral [1] [1]) "^dynamic-bigrat:01:01"
    (CheckCall BigRatSplit true :: exact_hex_trace BigRatNumerator 1 ++
      exact_hex_trace BigRatDenominator 1 ++ [CheckCall BigRatCanonicality true])%list 2;
  decode_control (S.FixedPointLiteral [1] 0) "^dynamic-fixed-point:00000000:01"
    (CheckCall FixedPointSplit true :: CheckCall FixedPointScale true ::
      exact_hex_trace FixedPointUnscaled 1 ++ [CheckCall FixedPointCanonicality true])%list 1
].

Section FiniteControls.
Variables usize u64 : nat.
Hypotheses (usize_has_fixture_room : 128 <= usize) (u64_has_fixture_room : 128 <= u64).
Variable utf8 : list nat -> bool.
Variable raw_parse : string -> option Z.
Definition fixture_limits ceiling := limits usize u64 ceiling.

Lemma fixture_successful_buffer : forall site work remaining bytes ceiling,
  work + bytes <= ceiling -> ceiling <= u64 -> remaining <= usize -> bytes <= remaining ->
  BufferObserved (fixture_limits ceiling) site bytes (balance work remaining)
    (reserved_trace site bytes) (balance (work + bytes) (remaining - bytes)) (Value tt).
Proof.
  intros site work remaining bytes ceiling Hwork Hceiling Hremaining Hbytes.
  apply a_sufficient_buffer_has_the_exact_successful_trace; cbn; try assumption.
  unfold StateFits, fixture_limits. cbn. split; lia.
Qed.

Lemma fixture_exact_hex_success : forall site text bytes work remaining ceiling,
  Routes.decode_bytes text = Some bytes -> bytes <> [] -> work + List.length bytes <= ceiling ->
  ceiling <= u64 -> remaining <= usize -> List.length bytes <= remaining ->
  ExactHexObserved (fixture_limits ceiling) site text (balance work remaining)
    (exact_hex_trace site (List.length bytes))
    (balance (work + List.length bytes) (remaining - List.length bytes)) (Value (Some bytes)).
Proof.
  intros. apply exact_hex_decoded; try assumption. now apply fixture_successful_buffer.
Qed.

Theorem positive_controls_inhabit_every_source_branch :
  utf8 [195; 169; 0] = true -> raw_parse "1" = Some 1%Z ->
  Forall (fun control => BranchObserved (fixture_limits 128) utf8 raw_parse (control_label control)
    (balance (3 + String.length (control_label control)) 64) (control_attempts control)
    (balance (3 + String.length (control_label control) + control_payload control)
      (64 - control_payload control)) (BranchValue (Some (control_literal control)))) positive_decode_controls.
Proof.
  intros Hutf8 Hparse. unfold positive_decode_controls. repeat (apply Forall_cons); [| | | | | | |constructor].
  - cbn [control_label control_literal control_payload control_attempts].
    assert (Hbuffer : BufferObserved (fixture_limits 128) TextBuffer 3 (balance 23 64)
      (reserved_trace TextBuffer 3) (balance 26 61) (Value tt)).
    { apply fixture_successful_buffer; cbn; lia. }
    pose proof (branch_text_value (fixture_limits 128) utf8 raw_parse "^dynamic-text:c3a900"
      (balance 23 64) "c3a900" [195; 169; 0] (reserved_trace TextBuffer 3)
      (balance 26 61) eq_refl eq_refl Hbuffer) as Hbranch.
    rewrite Hutf8 in Hbranch. exact Hbranch.
  - cbn [control_label control_literal control_payload control_attempts].
    apply branch_integer_value with (text := "1") (value := 1%Z); try reflexivity; try assumption.
    + apply a_charge_with_sufficient_source_bounds_succeeds; unfold StateFits, fixture_limits; cbn; lia.
    + rewrite Hparse. constructor; [intros value H; injection H as <-; reflexivity|reflexivity].
  - cbn [control_label control_literal control_payload control_attempts].
    apply branch_boolean with (text := "true"). reflexivity.
  - cbn [control_label control_literal control_payload control_attempts].
    apply branch_boolean with (text := "false"). reflexivity.
  - cbn [control_label control_literal control_payload control_attempts].
    apply branch_bigint_value with (text := "01") (bytes := [1]); try reflexivity.
    apply fixture_exact_hex_success with (bytes := [1]); try reflexivity; try discriminate; cbn; lia.
  - cbn [control_label control_literal control_payload control_attempts].
    apply branch_bigrat_value with (payload := "01:01") (numerator_hex := "01")
      (denominator_hex := "01") (numerator := [1]) (denominator := [1]) (middle := balance 25 63);
      try reflexivity.
    + unfold Routes.SplitAtColon, Routes.NoColon. cbn. repeat split; intuition discriminate.
    + apply fixture_exact_hex_success with (bytes := [1]); try reflexivity; try discriminate; cbn; lia.
    + apply fixture_exact_hex_success with (bytes := [1]); try reflexivity; try discriminate; cbn; lia.
  - cbn [control_label control_literal control_payload control_attempts].
    apply branch_fixedpoint_value with (payload := "00000000:01") (scale_hex := "00000000")
      (unscaled_hex := "01") (scale := 0) (unscaled := [1]); try reflexivity.
    + unfold Routes.SplitAtColon, Routes.NoColon. cbn. repeat split; intuition discriminate.
    + apply fixture_exact_hex_success with (bytes := [1]); try reflexivity; try discriminate; cbn; lia.
Qed.

Theorem all_six_native_decode_routes_have_complete_source_calls :
  utf8 [195; 169; 0] = true -> raw_parse "1" = Some 1%Z ->
  Forall (fun control => utf8 (Routes.string_bytes (control_label control)) = true) positive_decode_controls ->
  Forall (fun control => NativeCallObserved (fixture_limits 128) utf8 raw_parse
    (Decode (control_label control)) (balance 3 64)
    (ChargeCall DecoderScan false (String.length (control_label control), 0) None :: control_attempts control)
    (balance (3 + String.length (control_label control) + control_payload control)
      (64 - control_payload control)) (Decoded (Some (control_literal control)))) positive_decode_controls.
Proof.
  intros Hutf8 Hparse Hlabels.
  pose proof (positive_controls_inhabit_every_source_branch Hutf8 Hparse) as Hbranches.
  apply Forall_forall. intros control Hin.
  apply Forall_forall with (x := control) in Hlabels, Hbranches; try assumption.
  assert (Hlength : String.length (control_label control) <= 32).
  { unfold positive_decode_controls in Hin. cbn in Hin.
    repeat destruct Hin as [<-|Hin]; cbn; intuition lia. }
  eapply a_scanned_branch_forms_a_complete_native_call with
    (result := BranchValue (Some (control_literal control))); [| | |exact Hbranches].
  - unfold InputFits, fixture_limits. cbn. repeat split; try assumption; lia.
  - unfold StateFits, fixture_limits. cbn. split; lia.
  - cbn [fixture_limits work_limit work_used]. lia.
Qed.

Lemma fixture_scan_call : forall label ceiling remaining attempts after result,
  utf8 (Routes.string_bytes label) = true -> String.length label <= ceiling -> ceiling <= 128 ->
  remaining <= usize ->
  BranchObserved (fixture_limits ceiling) utf8 raw_parse label (balance (String.length label) remaining)
    attempts after result ->
  NativeCallObserved (fixture_limits ceiling) utf8 raw_parse (Decode label) (balance 0 remaining)
    (ChargeCall DecoderScan false (String.length label, 0) None :: attempts) after (finish_decode result).
Proof.
  intros label ceiling remaining attempts after result Hutf8 Hlength Hceiling Hremaining Hbranch.
  eapply a_scanned_branch_forms_a_complete_native_call with (result := result); [| | |exact Hbranch].
  - unfold InputFits, fixture_limits. cbn. repeat split; try assumption; lia.
  - unfold StateFits, fixture_limits. cbn. split; lia.
  - exact Hlength.
Qed.

Record BufferRefusalControl := buffer_refusal_control {
  refusal_ceiling : nat;
  refusal_remaining : nat;
  refusal_attempts : list Attempt;
  refusal_after : Balance;
  refusal_failure : Failure
}.

Definition text_buffer_refusal_controls := [
  buffer_refusal_control 16 1 [ChargeCall TextBuffer false (1, 1) (Some WorkLimit)] (balance 16 1) WorkLimit;
  buffer_refusal_control 17 0 [ChargeCall TextBuffer false (1, 1) (Some PayloadLimit)] (balance 16 0) PayloadLimit;
  buffer_refusal_control 16 0 [ChargeCall TextBuffer false (1, 1) (Some WorkLimit)] (balance 16 0) WorkLimit;
  buffer_refusal_control 17 1 [ChargeCall TextBuffer true (1, 1) (Some Cancelled)] (balance 16 1) Cancelled;
  buffer_refusal_control 17 1 [ChargeCall TextBuffer false (1, 1) None; ReserveCall TextBuffer 1 false]
    (balance 17 0) AllocationFailed
].

Lemma every_buffer_refusal_control_retains_its_actual_balance :
  Forall (fun control => BufferObserved (fixture_limits (refusal_ceiling control)) TextBuffer 1
    (balance 16 (refusal_remaining control)) (refusal_attempts control)
    (refusal_after control) (Error (refusal_failure control))) text_buffer_refusal_controls.
Proof.
  unfold text_buffer_refusal_controls. repeat (apply Forall_cons); [| | | | |constructor];
    cbn [refusal_ceiling refusal_remaining refusal_attempts refusal_after refusal_failure].
  - apply buffer_charge_refused. split.
    + unfold ChargeInputsFit, StateFits, fixture_limits. cbn. repeat split; lia.
    + apply charge_total_overflow; cbn [fixture_limits u64_max work_limit work_used]; intuition lia.
  - apply buffer_charge_refused. split.
    + unfold ChargeInputsFit, StateFits, fixture_limits. cbn. repeat split; lia.
    + apply charge_payload_short; cbn [fixture_limits u64_max work_limit work_used remaining_bytes]; lia.
  - apply buffer_charge_refused. split.
    + unfold ChargeInputsFit, StateFits, fixture_limits. cbn. repeat split; lia.
    + apply charge_total_overflow; cbn [fixture_limits u64_max work_limit work_used]; intuition lia.
  - apply buffer_charge_refused. split.
    + unfold ChargeInputsFit, StateFits, fixture_limits. cbn. repeat split; lia.
    + constructor.
  - apply buffer_reservation_refused; [|lia].
    apply a_charge_with_sufficient_source_bounds_succeeds; unfold StateFits, fixture_limits; cbn; intuition lia.
Qed.

Theorem one_short_limits_late_cancellation_and_allocation_refusal_are_full_calls :
  utf8 (Routes.string_bytes "^dynamic-text:00") = true ->
  Forall (fun control => NativeCallObserved (fixture_limits (refusal_ceiling control)) utf8 raw_parse
    (Decode "^dynamic-text:00") (balance 0 (refusal_remaining control))
    (ChargeCall DecoderScan false (16, 0) None :: CheckCall TextHex true :: refusal_attempts control)
    (refusal_after control) (NativeError TextBuffer (refusal_failure control))) text_buffer_refusal_controls.
Proof.
  intros Hutf8. apply Forall_forall. intros control Hin.
  pose proof every_buffer_refusal_control_retains_its_actual_balance as Hbuffers.
  apply Forall_forall with (x := control) in Hbuffers; [|exact Hin].
  assert (Hbounds : 16 <= refusal_ceiling control /\ refusal_ceiling control <= 128 /\ refusal_remaining control <= usize).
  { unfold text_buffer_refusal_controls in Hin. cbn in Hin.
    repeat destruct Hin as [<-|Hin]; cbn; intuition lia. }
  apply fixture_scan_call with (result := BranchError TextBuffer (refusal_failure control)); try assumption; try tauto.
  apply branch_text_buffer_error with (text := "00") (bytes := [0]); try reflexivity. exact Hbuffers.
Qed.

Theorem initial_scan_cancellation_precedes_work_and_byte_limits :
  utf8 (Routes.string_bytes "^dynamic-text:00") = true ->
  NativeCallObserved (fixture_limits 0) utf8 raw_parse (Decode "^dynamic-text:00") (balance 7 0)
    [ChargeCall DecoderScan true (16, 0) (Some Cancelled)] (balance 7 0) (NativeError DecoderScan Cancelled).
Proof.
  intros Hutf8. split.
  - unfold InputFits, fixture_limits. cbn [work_limit u64_max usize_max String.length]. repeat split; try assumption; lia.
  - split.
    + unfold StateFits, fixture_limits. cbn. split; lia.
    + apply decode_scan_refusal. split; [|constructor].
      unfold ChargeInputsFit, StateFits, fixture_limits. cbn. repeat split; lia.
Qed.

Theorem checked_add_overflow_refuses_a_small_scan_without_mutation :
  utf8 (Routes.string_bytes "^dynamic-text:00") = true ->
  NativeCallObserved (fixture_limits u64) utf8 raw_parse (Decode "^dynamic-text:00") (balance u64 1)
    [ChargeCall DecoderScan false (16, 0) (Some WorkLimit)] (balance u64 1) (NativeError DecoderScan WorkLimit).
Proof.
  intros Hutf8. split.
  - unfold InputFits, fixture_limits. cbn [work_limit u64_max usize_max String.length]. repeat split; try assumption; lia.
  - split.
    + unfold StateFits, fixture_limits. cbn. split; lia.
    + apply decode_scan_refusal. split.
      * unfold ChargeInputsFit, StateFits, fixture_limits. cbn. repeat split; lia.
      * apply charge_total_overflow.
        -- change (16 <= u64). lia.
        -- left. change (u64 < u64 + 16). lia.
Qed.

Theorem encoder_canonicality_refusal_precedes_an_overdrawn_work_check :
  NativeCallObserved (fixture_limits 0) utf8 raw_parse (Encode (S.BigIntegerLiteral [0; 1])) (balance 7 0)
    [CheckCall EncoderCanonicality false] (balance 7 0) (NativeError EncoderCanonicality InvalidNativeLiteral).
Proof.
  split.
  - unfold InputFits, fixture_limits. cbn [work_limit u64_max usize_max]. split; [lia|]. split.
    + exists Routes.BigIntRoute. reflexivity.
    + unfold Payload.PayloadRepresentable, Payload.ByteSequenceFits, Bytes.Octets.
      cbn. split; [repeat constructor|]; lia.
  - split.
    + unfold StateFits, fixture_limits. cbn. split; lia.
    + apply encode_canonical_refusal. reflexivity.
Qed.

Theorem symbolic_encoder_length_refusal_does_not_sample_cancellation : forall bytes,
  Payload.ByteSequenceFits usize bytes -> utf8 bytes = true ->
  usize < Routes.reservation (S.StringLiteral bytes) ->
  NativeCallObserved (fixture_limits 0) utf8 raw_parse (Encode (S.StringLiteral bytes)) (balance 7 0)
    [CheckCall EncoderLength false] (balance 7 0) (NativeError EncoderLength PayloadLimit).
Proof.
  intros bytes Hbytes Hutf8 Hlength. split.
  - unfold InputFits, fixture_limits. cbn [work_limit u64_max usize_max]. split; [lia|]. split.
    + exists Routes.TextRoute. reflexivity.
    + split; assumption.
  - split.
    + unfold StateFits, fixture_limits. cbn. split; lia.
    + apply encode_length_refusal; [reflexivity|exact Hlength].
Qed.

Theorem positive_controls_have_complete_encoding_inputs :
  utf8 [195; 169; 0] = true ->
  Forall (fun control => exists route,
    Routes.literal_route (control_literal control) = Some route /\
    Native.canonical_literal (control_literal control) = true /\
    Routes.reservation (control_literal control) <= 64 /\
    Payload.PayloadRepresentable utf8 usize (control_literal control) /\
    control_label control = Routes.route_prefix route ++ Routes.label_payload (control_literal control))
    positive_decode_controls.
Proof.
  intros Hutf8. unfold positive_decode_controls. repeat (apply Forall_cons);
    [exists Routes.TextRoute | exists Routes.IntegerRoute | exists Routes.BooleanRoute |
     exists Routes.BooleanRoute | exists Routes.BigIntRoute | exists Routes.BigRatRoute |
     exists Routes.FixedPointRoute | constructor].
  all: cbn [control_literal control_label Payload.PayloadRepresentable Payload.ByteSequenceFits];
    repeat split; try reflexivity; try assumption.
  all: try (unfold Bytes.Octets; repeat constructor; lia).
  all: try (unfold Bytes.U32Fits, Bytes.WordFits; reflexivity).
  all: cbn; lia.
Qed.

Theorem all_six_native_encode_routes_have_complete_source_calls :
  utf8 [195; 169; 0] = true ->
  Forall (fun control => NativeCallObserved (fixture_limits 128) utf8 raw_parse
    (Encode (control_literal control)) (balance 3 64)
    (canonical_checks (control_literal control) ++ CheckCall EncoderLength true ::
      reserved_trace EncoderOutput (Routes.reservation (control_literal control)))%list
    (balance (3 + Routes.reservation (control_literal control))
      (64 - Routes.reservation (control_literal control))) (Encoded (control_label control))) positive_decode_controls.
Proof.
  intros Hutf8. pose proof (positive_controls_have_complete_encoding_inputs Hutf8) as Hcontrols.
  apply Forall_forall. intros control Hin. apply Forall_forall with (x := control) in Hcontrols; [|exact Hin].
  destruct Hcontrols as [route [Hroute [Hcanonical [Hsize [Hpayload Hlabel]]]]]. rewrite Hlabel.
  apply successful_encoding_has_exact_source_calls; try assumption.
  - split; [cbn [fixture_limits work_limit u64_max]; lia|]. split; [now exists route|exact Hpayload].
  - unfold StateFits, fixture_limits. cbn. split; lia.
  - cbn [fixture_limits work_limit work_used]. lia.
Qed.

Lemma text_at_exact_limits_has_a_complete_call : forall text bytes,
  Routes.decode_bytes text = Some bytes ->
  utf8 (Routes.string_bytes (Routes.route_prefix Routes.TextRoute ++ text)) = true ->
  String.length (Routes.route_prefix Routes.TextRoute ++ text) + List.length bytes <= 128 ->
  NativeCallObserved
    (fixture_limits (String.length (Routes.route_prefix Routes.TextRoute ++ text) + List.length bytes))
    utf8 raw_parse (Decode (Routes.route_prefix Routes.TextRoute ++ text)) (balance 0 (List.length bytes))
    (ChargeCall DecoderScan false (String.length (Routes.route_prefix Routes.TextRoute ++ text), 0) None ::
      CheckCall TextHex true :: reserved_trace TextBuffer (List.length bytes) ++ [CheckCall TextUtf8 (utf8 bytes)])%list
    (balance (String.length (Routes.route_prefix Routes.TextRoute ++ text) + List.length bytes) 0)
    (Decoded (literal_if (utf8 bytes) (S.StringLiteral bytes))).
Proof.
  intros text bytes Hdecode Hlabel Hsize.
  apply fixture_scan_call with (result := BranchValue (literal_if (utf8 bytes) (S.StringLiteral bytes)));
    try assumption; try lia.
  apply branch_text_value with (text := text); try assumption; try reflexivity.
  replace (balance (String.length (Routes.route_prefix Routes.TextRoute ++ text) + List.length bytes) 0)
    with (balance (String.length (Routes.route_prefix Routes.TextRoute ++ text) + List.length bytes)
      (List.length bytes - List.length bytes)) by (f_equal; lia).
  apply fixture_successful_buffer; lia.
Qed.

Theorem empty_text_performs_its_zero_sized_buffer_call :
  utf8 [] = true -> utf8 (Routes.string_bytes "^dynamic-text:") = true ->
  NativeCallObserved (fixture_limits 14) utf8 raw_parse (Decode "^dynamic-text:") (balance 0 0)
    [ChargeCall DecoderScan false (14, 0) None; CheckCall TextHex true;
     ChargeCall TextBuffer false (0, 0) None; ReserveCall TextBuffer 0 true; CheckCall TextUtf8 true]
    (balance 14 0) (Decoded (Some (S.StringLiteral []))).
Proof.
  intros Hempty Hlabel. pose proof (text_at_exact_limits_has_a_complete_call "" [] eq_refl Hlabel ltac:(cbn; lia)) as H.
  rewrite Hempty in H. exact H.
Qed.

Theorem one_byte_text_succeeds_at_both_exact_limits :
  utf8 [0] = true -> utf8 (Routes.string_bytes "^dynamic-text:00") = true ->
  NativeCallObserved (fixture_limits 17) utf8 raw_parse (Decode "^dynamic-text:00") (balance 0 1)
    [ChargeCall DecoderScan false (16, 0) None; CheckCall TextHex true;
     ChargeCall TextBuffer false (1, 1) None; ReserveCall TextBuffer 1 true; CheckCall TextUtf8 true]
    (balance 17 0) (Decoded (Some (S.StringLiteral [0]))).
Proof.
  intros Hbyte Hlabel. pose proof (text_at_exact_limits_has_a_complete_call "00" [0] eq_refl Hlabel ltac:(cbn; lia)) as H.
  rewrite Hbyte in H. exact H.
Qed.

Theorem invalid_utf8_refuses_after_its_byte_charge_and_reservation :
  utf8 [255] = false -> utf8 (Routes.string_bytes "^dynamic-text:ff") = true ->
  NativeCallObserved (fixture_limits 17) utf8 raw_parse (Decode "^dynamic-text:ff") (balance 0 1)
    [ChargeCall DecoderScan false (16, 0) None; CheckCall TextHex true;
     ChargeCall TextBuffer false (1, 1) None; ReserveCall TextBuffer 1 true; CheckCall TextUtf8 false]
    (balance 17 0) (Decoded None).
Proof.
  intros Hbyte Hlabel. pose proof (text_at_exact_limits_has_a_complete_call "ff" [255] eq_refl Hlabel ltac:(cbn; lia)) as H.
  rewrite Hbyte in H. exact H.
Qed.

Theorem malformed_text_hex_refuses_before_any_buffer_call : forall text,
  In text ["a"; "4A"] -> utf8 (Routes.string_bytes (Routes.route_prefix Routes.TextRoute ++ text)) = true ->
  NativeCallObserved (fixture_limits 128) utf8 raw_parse
    (Decode (Routes.route_prefix Routes.TextRoute ++ text)) (balance 0 1)
    [ChargeCall DecoderScan false (String.length (Routes.route_prefix Routes.TextRoute ++ text), 0) None;
     CheckCall TextHex false]
    (balance (String.length (Routes.route_prefix Routes.TextRoute ++ text)) 1) (Decoded None).
Proof.
  intros text Hin Hlabel. apply fixture_scan_call with (result := BranchValue None); try assumption; try lia.
  - destruct Hin as [<-|[<-|[]]]; cbn; lia.
  - apply branch_text_invalid_hex with (text := text); [reflexivity|].
    destruct Hin as [<-|[<-|[]]]; reflexivity.
Qed.

Lemma the_empty_payload_has_no_split : NoSplit "".
Proof.
  intros first second [Hsplit _]. apply (f_equal String.length) in Hsplit.
  repeat rewrite Routes.string_append_length in Hsplit. cbn in Hsplit. lia.
Qed.

Theorem missing_rational_separator_stops_before_either_buffer :
  utf8 (Routes.string_bytes "^dynamic-bigrat:") = true ->
  NativeCallObserved (fixture_limits 128) utf8 raw_parse (Decode "^dynamic-bigrat:") (balance 0 2)
    [ChargeCall DecoderScan false (16, 0) None; CheckCall BigRatSplit false]
    (balance 16 2) (Decoded None).
Proof.
  intros Hlabel. apply fixture_scan_call with (result := BranchValue None); try assumption; try (cbn; lia).
  apply branch_bigrat_no_split with (payload := ""); [reflexivity|exact the_empty_payload_has_no_split].
Qed.

Theorem invalid_rational_numerator_never_reaches_the_denominator :
  utf8 (Routes.string_bytes "^dynamic-bigrat:zz:01") = true ->
  NativeCallObserved (fixture_limits 128) utf8 raw_parse (Decode "^dynamic-bigrat:zz:01") (balance 0 2)
    [ChargeCall DecoderScan false (21, 0) None; CheckCall BigRatSplit true; CheckCall BigRatNumerator false]
    (balance 21 2) (Decoded None).
Proof.
  intros Hlabel. apply fixture_scan_call with (result := BranchValue None); try assumption; try (cbn; lia).
  apply branch_bigrat_numerator_invalid with (payload := "zz:01") (numerator_hex := "zz") (denominator_hex := "01");
    try reflexivity.
  - unfold Routes.SplitAtColon, Routes.NoColon. cbn. intuition discriminate.
  - apply exact_hex_invalid. left. reflexivity.
Qed.

Theorem malformed_denominator_retains_the_successful_numerator : forall text,
  In text ["zz"; "01:01"] ->
  utf8 (Routes.string_bytes ("^dynamic-bigrat:01:" ++ text)) = true ->
  NativeCallObserved (fixture_limits 128) utf8 raw_parse (Decode ("^dynamic-bigrat:01:" ++ text)) (balance 0 2)
    (ChargeCall DecoderScan false (String.length ("^dynamic-bigrat:01:" ++ text), 0) None ::
      CheckCall BigRatSplit true :: exact_hex_trace BigRatNumerator 1 ++ [CheckCall BigRatDenominator false])%list
    (balance (String.length ("^dynamic-bigrat:01:" ++ text) + 1) 1) (Decoded None).
Proof.
  intros text Hin Hlabel. apply fixture_scan_call with (result := BranchValue None); try assumption; try lia.
  - destruct Hin as [<-|[<-|[]]]; cbn; lia.
  - apply branch_bigrat_denominator_invalid with (payload := "01:" ++ text) (numerator_hex := "01")
      (denominator_hex := text) (numerator := [1])
      (middle := balance (String.length ("^dynamic-bigrat:01:" ++ text) + 1) 1); try reflexivity.
    + unfold Routes.SplitAtColon, Routes.NoColon. cbn. intuition discriminate.
    + apply fixture_exact_hex_success with (bytes := [1]); try reflexivity; try discriminate; try lia.
      all: destruct Hin as [<-|[<-|[]]]; cbn; lia.
    + apply exact_hex_invalid. left. destruct Hin as [<-|[<-|[]]]; reflexivity.
Qed.

Definition denominator_refusal_controls := [
  buffer_refusal_control 22 1 [ChargeCall BigRatDenominator false (1, 1) (Some WorkLimit)] (balance 22 1) WorkLimit;
  buffer_refusal_control 23 0 [ChargeCall BigRatDenominator false (1, 1) (Some PayloadLimit)] (balance 22 0) PayloadLimit;
  buffer_refusal_control 23 1 [ChargeCall BigRatDenominator true (1, 1) (Some Cancelled)] (balance 22 1) Cancelled
].

Lemma denominator_buffer_refusals_retain_the_numerator_balance :
  Forall (fun control => BufferObserved (fixture_limits (refusal_ceiling control)) BigRatDenominator 1
    (balance 22 (refusal_remaining control)) (refusal_attempts control)
    (refusal_after control) (Error (refusal_failure control))) denominator_refusal_controls.
Proof.
  unfold denominator_refusal_controls. repeat (apply Forall_cons); [| | |constructor];
    cbn [refusal_ceiling refusal_remaining refusal_attempts refusal_after refusal_failure].
  - apply buffer_charge_refused. split.
    + unfold ChargeInputsFit, StateFits, fixture_limits. cbn. repeat split; lia.
    + apply charge_total_overflow; cbn [fixture_limits u64_max work_limit work_used]; intuition lia.
  - apply buffer_charge_refused. split.
    + unfold ChargeInputsFit, StateFits, fixture_limits. cbn. repeat split; lia.
    + apply charge_payload_short; cbn [fixture_limits u64_max work_limit work_used remaining_bytes]; lia.
  - apply buffer_charge_refused. split.
    + unfold ChargeInputsFit, StateFits, fixture_limits. cbn. repeat split; lia.
    + constructor.
Qed.

Theorem denominator_resource_refusals_follow_successful_numerator_calls :
  utf8 (Routes.string_bytes "^dynamic-bigrat:01:01") = true ->
  Forall (fun control => NativeCallObserved (fixture_limits (refusal_ceiling control)) utf8 raw_parse
    (Decode "^dynamic-bigrat:01:01") (balance 0 (Datatypes.S (refusal_remaining control)))
    (ChargeCall DecoderScan false (21, 0) None :: CheckCall BigRatSplit true ::
      exact_hex_trace BigRatNumerator 1 ++ CheckCall BigRatDenominator true :: refusal_attempts control)%list
    (refusal_after control) (NativeError BigRatDenominator (refusal_failure control))) denominator_refusal_controls.
Proof.
  intros Hlabel. apply Forall_forall. intros control Hin.
  pose proof denominator_buffer_refusals_retain_the_numerator_balance as Hbuffer.
  apply Forall_forall with (x := control) in Hbuffer; [|exact Hin].
  assert (Hbounds : 22 <= refusal_ceiling control /\ refusal_ceiling control <= 128 /\
    Datatypes.S (refusal_remaining control) <= usize).
  { unfold denominator_refusal_controls in Hin. cbn in Hin.
    repeat destruct Hin as [<-|Hin]; cbn; intuition lia. }
  apply fixture_scan_call with (result := BranchError BigRatDenominator (refusal_failure control));
    try assumption; try tauto; try (cbn; lia).
  apply branch_bigrat_denominator_error with (payload := "01:01") (numerator_hex := "01")
    (denominator_hex := "01") (numerator := [1]) (middle := balance 22 (refusal_remaining control));
    try reflexivity.
  - unfold Routes.SplitAtColon, Routes.NoColon. cbn. intuition discriminate.
  - replace (balance 22 (refusal_remaining control))
      with (balance (21 + 1) (Datatypes.S (refusal_remaining control) - 1)) by (f_equal; lia).
    apply fixture_exact_hex_success with (bytes := [1]); try reflexivity; try discriminate; cbn; lia.
  - apply exact_hex_buffer_refused with (bytes := [1]); try reflexivity; try discriminate. exact Hbuffer.
Qed.

Theorem zero_denominator_refuses_only_after_both_buffers :
  utf8 (Routes.string_bytes "^dynamic-bigrat:01:00") = true ->
  NativeCallObserved (fixture_limits 23) utf8 raw_parse (Decode "^dynamic-bigrat:01:00") (balance 0 2)
    (ChargeCall DecoderScan false (21, 0) None :: CheckCall BigRatSplit true ::
      exact_hex_trace BigRatNumerator 1 ++ exact_hex_trace BigRatDenominator 1 ++
      [CheckCall BigRatCanonicality false])%list (balance 23 0) (Decoded None).
Proof.
  intros Hlabel. apply fixture_scan_call with (result := BranchValue None); try assumption; try (cbn; lia).
  apply branch_bigrat_value with (payload := "01:00") (numerator_hex := "01") (denominator_hex := "00")
    (numerator := [1]) (denominator := [0]) (middle := balance 22 1); try reflexivity.
  - unfold Routes.SplitAtColon, Routes.NoColon. cbn. intuition discriminate.
  - apply fixture_exact_hex_success with (bytes := [1]); try reflexivity; try discriminate; cbn; lia.
  - apply fixture_exact_hex_success with (bytes := [0]); try reflexivity; try discriminate; cbn; lia.
Qed.

Theorem missing_fixedpoint_separator_stops_before_scale_and_buffer :
  utf8 (Routes.string_bytes "^dynamic-fixed-point:") = true ->
  NativeCallObserved (fixture_limits 128) utf8 raw_parse (Decode "^dynamic-fixed-point:") (balance 0 1)
    [ChargeCall DecoderScan false (21, 0) None; CheckCall FixedPointSplit false]
    (balance 21 1) (Decoded None).
Proof.
  intros Hlabel. apply fixture_scan_call with (result := BranchValue None); try assumption; try (cbn; lia).
  apply branch_fixedpoint_no_split with (payload := ""); [reflexivity|exact the_empty_payload_has_no_split].
Qed.

Theorem malformed_fixedpoint_scales_prevent_the_unscaled_buffer : forall scale,
  In scale ["0000000"; "000000000"; "0000000A"] ->
  utf8 (Routes.string_bytes ("^dynamic-fixed-point:" ++ scale ++ ":01")) = true ->
  NativeCallObserved (fixture_limits 128) utf8 raw_parse
    (Decode ("^dynamic-fixed-point:" ++ scale ++ ":01")) (balance 0 1)
    [ChargeCall DecoderScan false (String.length ("^dynamic-fixed-point:" ++ scale ++ ":01"), 0) None;
     CheckCall FixedPointSplit true; CheckCall FixedPointScale false]
    (balance (String.length ("^dynamic-fixed-point:" ++ scale ++ ":01")) 1) (Decoded None).
Proof.
  intros scale Hin Hlabel. apply fixture_scan_call with (result := BranchValue None); try assumption; try lia.
  - destruct Hin as [<-|[<-|[<-|[]]]]; cbn; lia.
  - apply branch_fixedpoint_scale_invalid with (payload := scale ++ ":01") (scale_hex := scale)
      (unscaled_hex := "01"); try reflexivity.
    + destruct Hin as [<-|[<-|[<-|[]]]]; unfold Routes.SplitAtColon, Routes.NoColon; cbn; intuition discriminate.
    + destruct Hin as [<-|[<-|[<-|[]]]]; reflexivity.
Qed.

Theorem an_extra_unscaled_separator_refuses_after_a_valid_scale :
  utf8 (Routes.string_bytes "^dynamic-fixed-point:00000000:01:01") = true ->
  NativeCallObserved (fixture_limits 128) utf8 raw_parse
    (Decode "^dynamic-fixed-point:00000000:01:01") (balance 0 1)
    [ChargeCall DecoderScan false (35, 0) None; CheckCall FixedPointSplit true;
     CheckCall FixedPointScale true; CheckCall FixedPointUnscaled false]
    (balance 35 1) (Decoded None).
Proof.
  intros Hlabel. apply fixture_scan_call with (result := BranchValue None); try assumption; try (cbn; lia).
  apply branch_fixedpoint_invalid with (payload := "00000000:01:01") (scale_hex := "00000000")
    (unscaled_hex := "01:01") (scale := 0); try reflexivity.
  - unfold Routes.SplitAtColon, Routes.NoColon. cbn. intuition discriminate.
  - apply exact_hex_invalid. left. reflexivity.
Qed.

Definition noncanonical_integer_controls := [("+1", 1%Z); ("01", 1%Z); ("-0", 0%Z)].

Lemma finite_noncanonical_integer_observations_keep_the_successful_raw_parse : forall text value,
  In (text, value) noncanonical_integer_controls -> raw_parse text = Some value ->
  I128ParseObserved text (raw_parse text) /\ String.eqb (Codec.encode_integer value) text = false.
Proof.
  intros text value Hin Hparse. unfold noncanonical_integer_controls in Hin.
  destruct Hin as [H|[H|[H|[]]]]; injection H as <- <-; rewrite Hparse.
  all: split; [constructor; [intros parsed H; injection H as <-; reflexivity|reflexivity]|reflexivity].
Qed.

Theorem noncanonical_integer_spellings_format_only_after_raw_parse_success : forall text value,
  In (text, value) noncanonical_integer_controls -> raw_parse text = Some value ->
  utf8 (Routes.string_bytes (Routes.route_prefix Routes.IntegerRoute ++ text)) = true ->
  NativeCallObserved (fixture_limits 128) utf8 raw_parse
    (Decode (Routes.route_prefix Routes.IntegerRoute ++ text)) (balance 0 40)
    [ChargeCall DecoderScan false (String.length (Routes.route_prefix Routes.IntegerRoute ++ text), 0) None;
     ChargeCall IntegerReservation false (40, 40) None; ParseIntegerCall text (Some value);
     FormatIntegerCall value; CheckCall IntegerCanonicality false]
    (balance (String.length (Routes.route_prefix Routes.IntegerRoute ++ text) + 40) 0) (Decoded None).
Proof.
  intros text value Hin Hparse Hlabel.
  destruct (finite_noncanonical_integer_observations_keep_the_successful_raw_parse text value Hin Hparse)
    as [Hparsed Hcanonical].
  assert (Hlength : String.length (Routes.route_prefix Routes.IntegerRoute ++ text) <= 20).
  { unfold noncanonical_integer_controls in Hin. destruct Hin as [H|[H|[H|[]]]]; injection H as <- <-; cbn; lia. }
  apply fixture_scan_call with (result := BranchValue None); try assumption; try lia.
  assert (Hcharge : ChargeObserved (fixture_limits 128) false
    (balance (String.length (Routes.route_prefix Routes.IntegerRoute ++ text)) 40) (40, 40)
    (balance (String.length (Routes.route_prefix Routes.IntegerRoute ++ text) + 40) 0) None).
  { apply a_charge_with_sufficient_source_bounds_succeeds; unfold StateFits, fixture_limits;
      cbn [work_used remaining_bytes usize_max u64_max work_limit]; intuition lia. }
  pose proof (branch_integer_value (fixture_limits 128) utf8 raw_parse
    (Routes.route_prefix Routes.IntegerRoute ++ text)
    (balance (String.length (Routes.route_prefix Routes.IntegerRoute ++ text)) 40)
    text false (balance (String.length (Routes.route_prefix Routes.IntegerRoute ++ text) + 40) 0)
    value eq_refl Hcharge Hparse Hparsed) as Hbranch.
  rewrite Hcanonical in Hbranch. exact Hbranch.
Qed.

Theorem an_overflowing_integer_is_charged_but_never_formatted :
  raw_parse "170141183460469231731687303715884105728" = None ->
  utf8 (Routes.string_bytes "^dynamic-integer:170141183460469231731687303715884105728") = true ->
  NativeCallObserved (fixture_limits 128) utf8 raw_parse
    (Decode "^dynamic-integer:170141183460469231731687303715884105728") (balance 0 40)
    [ChargeCall DecoderScan false (56, 0) None; ChargeCall IntegerReservation false (40, 40) None;
     ParseIntegerCall "170141183460469231731687303715884105728" None]
    (balance 96 0) (Decoded None).
Proof.
  intros Hparse Hlabel. apply fixture_scan_call with (result := BranchValue None); try assumption; try (cbn; lia).
  apply branch_integer_parse_error with (text := "170141183460469231731687303715884105728");
    try reflexivity; try assumption.
  - apply a_charge_with_sufficient_source_bounds_succeeds; unfold StateFits, fixture_limits; cbn; intuition lia.
  - rewrite Hparse. constructor; [intros value H; discriminate|reflexivity].
Qed.

Theorem invalid_boolean_spelling_keeps_only_the_scan_charge :
  utf8 (Routes.string_bytes "^dynamic-boolean:True") = true ->
  NativeCallObserved (fixture_limits 128) utf8 raw_parse (Decode "^dynamic-boolean:True") (balance 0 0)
    [ChargeCall DecoderScan false (21, 0) None] (balance 21 0) (Decoded None).
Proof.
  intros Hlabel. apply fixture_scan_call with (result := BranchValue None); try assumption; try (cbn; lia).
  apply branch_boolean with (text := "True"). reflexivity.
Qed.

Theorem the_empty_unknown_label_has_no_recorded_refusal_after_its_scan :
  utf8 [] = true ->
  NativeCallObserved (fixture_limits 0) utf8 raw_parse (Decode "") (balance 0 0)
    [ChargeCall DecoderScan false (0, 0) None] (balance 0 0) (Decoded None) /\
  no_refusal [ChargeCall DecoderScan false (0, 0) None].
Proof.
  intros Hutf8. split; [|repeat constructor].
  apply fixture_scan_call with (result := BranchValue None); try assumption; try (cbn; lia).
  apply branch_unknown. intros route payload Hlabel. destruct route; discriminate Hlabel.
Qed.

End FiniteControls.
End RewriteReflectedNativeSourceCalls.
