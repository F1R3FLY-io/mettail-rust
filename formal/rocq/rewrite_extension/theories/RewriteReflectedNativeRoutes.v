From Stdlib Require Import List Bool PeanoNat Lia NArith ZArith Strings.Ascii Strings.String.
From Stdlib Require Numbers.DecimalPos Numbers.DecimalN Numbers.DecimalFacts.
From RuntimeGrammar Require Import NativeReflectionCodec SemanticWireScalar.
From IntegratedRewrite Require Import RewriteKernelNativePayloads RewriteCanonicalAtomPayloads.
Import ListNotations.
Module Codec := NativeReflectionCodec.NativeReflectionCodec.
Module Wire := SemanticWireScalar.SemanticWireScalar.
Module Payload := RewriteKernelNativePayloads.RewriteKernelNativePayloads.
Module Atom := RewriteCanonicalAtomPayloads.RewriteCanonicalAtomPayloads.
Module Native := RewriteKernelNativePayloads.Native.
Module Bytes := RewriteKernelNativePayloads.Bytes.
Module S := RewriteKernelNativePayloads.S.

Module RewriteReflectedNativeRoutes.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Definition byte_string bytes := string_of_list_ascii (Bytes.octet_bytes bytes).
Definition string_bytes text := map nat_of_ascii (list_ascii_of_string text).
Definition encode_bytes bytes := Codec.encode_hex (byte_string bytes).
Definition decode_bytes text := option_map string_bytes (Codec.decode_hex text).

Lemma byte_strings_recover_every_octet : forall bytes,
  Bytes.Octets bytes -> string_bytes (byte_string bytes) = bytes.
Proof.
  intros bytes Hbytes. unfold string_bytes, byte_string.
  rewrite list_ascii_of_string_of_list_ascii. now apply Bytes.admitted_octet_bytes_recover_every_identity_element.
Qed.

Lemma string_bytes_are_octets : forall text, Bytes.Octets (string_bytes text).
Proof.
  intros text. unfold string_bytes, Bytes.Octets. apply Forall_map.
  apply Forall_forall. intros byte _. apply nat_ascii_bounded.
Qed.

Lemma strings_recover_every_byte : forall text, byte_string (string_bytes text) = text.
Proof.
  intros text. unfold byte_string, string_bytes, Bytes.octet_bytes.
  rewrite map_map. rewrite (map_ext _ (fun x => x)) by (intros; apply ascii_nat_embedding).
  rewrite map_id. apply string_of_list_ascii_of_string.
Qed.

Theorem hexadecimal_round_trip_retains_all_payload_bytes : forall bytes,
  Bytes.Octets bytes -> decode_bytes (encode_bytes bytes) = Some bytes.
Proof.
  intros bytes Hbytes. unfold decode_bytes, encode_bytes.
  rewrite Codec.decode_encoded_bytes. cbn [option_map].
  now rewrite byte_strings_recover_every_octet.
Qed.

Theorem successful_hexadecimal_decoding_recovers_its_exact_text : forall text bytes,
  decode_bytes text = Some bytes -> Bytes.Octets bytes /\ encode_bytes bytes = text.
Proof.
  intros text bytes Hdecode. unfold decode_bytes in Hdecode.
  destruct (Codec.decode_hex text) as [decoded|] eqn:Hcodec; try discriminate.
  injection Hdecode as <-. split; [apply string_bytes_are_octets|].
  unfold encode_bytes. rewrite strings_recover_every_byte. now apply Codec.encode_decoded_bytes.
Qed.

Lemma string_append_length : forall first second,
  String.length (first ++ second) = String.length first + String.length second.
Proof. induction first; intros second; cbn; [reflexivity|]. now rewrite IHfirst. Qed.

Lemma byte_string_length : forall bytes, String.length (byte_string bytes) = List.length bytes.
Proof. unfold byte_string, Bytes.octet_bytes. induction bytes; cbn; congruence. Qed.

Lemma hexadecimal_string_length : forall text, String.length (Codec.encode_hex text) = 2 * String.length text.
Proof. induction text as [|[a b c d e f g h] rest IH]; cbn; lia. Qed.

Theorem hexadecimal_payload_length_is_twice_the_byte_count : forall bytes,
  String.length (encode_bytes bytes) = 2 * List.length bytes.
Proof. intros. unfold encode_bytes. rewrite hexadecimal_string_length, byte_string_length. reflexivity. Qed.

Definition NoColon text := ~ In ":"%char (list_ascii_of_string text).

Lemma hexadecimal_digits_are_not_separators : forall nibble, Codec.hex_digit nibble <> ":"%char.
Proof. intros [a b c d]. destruct a, b, c, d; discriminate. Qed.

Theorem hexadecimal_payloads_have_no_separator : forall text, NoColon (Codec.encode_hex text).
Proof.
  induction text as [|[a b c d e f g h] rest IH]; unfold NoColon in *; [cbn; tauto|].
  change (~ (Codec.hex_digit (Codec.nibble e f g h) = ":"%char \/
    Codec.hex_digit (Codec.nibble a b c d) = ":"%char \/
    In ":"%char (list_ascii_of_string (Codec.encode_hex rest)))).
  intros [Hfirst|[Hsecond|Htail]].
  - eapply hexadecimal_digits_are_not_separators; exact Hfirst.
  - eapply hexadecimal_digits_are_not_separators; exact Hsecond.
  - exact (IH Htail).
Qed.

Definition SplitAtColon text first second := text = first ++ ":" ++ second /\ NoColon first.

Theorem the_first_separator_determines_both_ordered_parts : forall text first second other_first other_second,
  SplitAtColon text first second -> SplitAtColon text other_first other_second ->
  first = other_first /\ second = other_second.
Proof.
  intros text first. revert text. induction first as [|head tail IH];
    intros text second other_first other_second [Htext Hfirst] [Hother Hsecond].
  - destruct other_first as [|other rest].
    + cbn in *. split; [reflexivity|congruence].
    + cbn in Htext, Hother. subst text. injection Hother as Hhead _.
      exfalso. apply Hsecond. cbn. left. symmetry. exact Hhead.
  - destruct other_first as [|other rest].
    + cbn in Htext, Hother. subst text. injection Hother as Hhead _.
      exfalso. apply Hfirst. cbn. left. exact Hhead.
    + cbn in Htext, Hother. subst text. injection Hother as Hhead Htail. subst other.
      assert (Hrest : NoColon rest) by (intro Hin; apply Hsecond; cbn; auto).
      assert (Htailcolon : NoColon tail) by (intro Hin; apply Hfirst; cbn; auto).
      destruct (IH (tail ++ ":" ++ second) second rest other_second)
        as [Efirst Esecond]; try (split; assumption || reflexivity).
      subst. auto.
Qed.

Definition scale_bytes scale := map N.to_nat (Wire.encode_be 4 (N.of_nat scale)).
Definition encode_scale scale := encode_bytes (scale_bytes scale).
Definition decode_scale text :=
  match decode_bytes text with
  | Some bytes =>
      match Wire.decode_be 4 (map N.of_nat bytes) with
      | Some (value, []) => Some (N.to_nat value)
      | _ => None
      end
  | None => None
  end.

Lemma scale_bytes_are_four_octets : forall scale,
  Bytes.Octets (scale_bytes scale) /\ List.length (scale_bytes scale) = 4.
Proof.
  intros scale. unfold scale_bytes. split.
  - unfold Bytes.Octets. apply Forall_map.
    apply Forall_impl with (P := fun byte => (byte < 256)%N).
    + intros byte Hbyte. lia.
    + apply Atom.encoded_binary_bytes_are_octets.
  - rewrite length_map. apply Wire.encoded_width.
Qed.

Theorem every_scale_has_exactly_eight_hexadecimal_digits : forall scale,
  String.length (encode_scale scale) = 8.
Proof.
  intros. unfold encode_scale. rewrite hexadecimal_payload_length_is_twice_the_byte_count.
  rewrite (proj2 (scale_bytes_are_four_octets scale)). reflexivity.
Qed.

Theorem bounded_scale_decoding_recovers_the_complete_u32 : forall scale,
  Bytes.U32Fits scale -> decode_scale (encode_scale scale) = Some scale.
Proof.
  intros scale Hscale. unfold decode_scale, encode_scale.
  rewrite hexadecimal_round_trip_retains_all_payload_bytes by apply scale_bytes_are_four_octets.
  unfold scale_bytes. rewrite Atom.natural_byte_transport_recovers_every_binary_value.
  rewrite <- (app_nil_r (Wire.encode_be 4 (N.of_nat scale))).
  rewrite Wire.decode_encode_be by exact Hscale. now rewrite Nat2N.id.
Qed.

Theorem successful_scale_decoding_keeps_the_exact_width_value_and_text : forall text scale,
  decode_scale text = Some scale ->
  Bytes.U32Fits scale /\ encode_scale scale = text /\ String.length text = 8.
Proof.
  intros text scale Hscale. unfold decode_scale in Hscale.
  destruct (decode_bytes text) as [bytes|] eqn:Hbytes; try discriminate.
  destruct (Wire.decode_be 4 (map N.of_nat bytes)) as [[value rest]|] eqn:Hwire; try discriminate.
  destruct rest; try discriminate. injection Hscale as <-.
  apply Wire.encode_decode_be in Hwire. destruct Hwire as [Hbound Hwire].
  rewrite app_nil_r in Hwire.
  destruct (successful_hexadecimal_decoding_recovers_its_exact_text text bytes Hbytes) as [_ Htext].
  assert (Hencoded : encode_scale (N.to_nat value) = text).
  { unfold encode_scale, scale_bytes. rewrite N2Nat.id, Hwire.
    rewrite Atom.binary_byte_transport_recovers_every_natural_value. exact Htext. }
  split.
  - unfold Bytes.U32Fits, Bytes.WordFits. rewrite N2Nat.id. exact Hbound.
  - split; [exact Hencoded|]. rewrite <- Hencoded. apply every_scale_has_exactly_eight_hexadecimal_digits.
Qed.

Theorem scale_identity_preserves_every_bit : forall first second,
  Bytes.U32Fits first -> Bytes.U32Fits second ->
  encode_scale first = encode_scale second -> first = second.
Proof.
  intros first second Hfirst Hsecond Hequal. apply (f_equal decode_scale) in Hequal.
  rewrite !bounded_scale_decoding_recovers_the_complete_u32 in Hequal by assumption. congruence.
Qed.

Inductive Route := TextRoute | IntegerRoute | BooleanRoute | BigIntRoute | BigRatRoute | FixedPointRoute.
Definition route_prefix route := match route with
  | TextRoute => "^dynamic-text:"
  | IntegerRoute => "^dynamic-integer:"
  | BooleanRoute => "^dynamic-boolean:"
  | BigIntRoute => "^dynamic-bigint:"
  | BigRatRoute => "^dynamic-bigrat:"
  | FixedPointRoute => "^dynamic-fixed-point:"
  end.
Definition literal_route literal := match literal with
  | S.StringLiteral _ => Some TextRoute
  | S.IntegerLiteral _ => Some IntegerRoute
  | S.BooleanLiteral _ => Some BooleanRoute
  | S.BigIntegerLiteral _ => Some BigIntRoute
  | S.BigRationalLiteral _ _ => Some BigRatRoute
  | S.FixedPointLiteral _ _ => Some FixedPointRoute
  | _ => None
  end.
Definition SupportedRoute literal := exists route, literal_route literal = Some route.
Definition label_payload literal := match literal with
  | S.StringLiteral bytes | S.BigIntegerLiteral bytes => encode_bytes bytes
  | S.IntegerLiteral value => Codec.encode_integer value
  | S.BooleanLiteral value => Codec.encode_boolean value
  | S.BigRationalLiteral numerator denominator => encode_bytes numerator ++ ":" ++ encode_bytes denominator
  | S.FixedPointLiteral unscaled scale => encode_scale scale ++ ":" ++ encode_bytes unscaled
  | _ => EmptyString
  end.
Definition LabelDomain utf8 literal :=
  SupportedRoute literal /\ (exists limit, Payload.PayloadRepresentable utf8 limit literal) /\
  Native.canonical_literal literal = true.
Definition EncodedLabelAt utf8 literal label :=
  LabelDomain utf8 literal /\ exists route,
    literal_route literal = Some route /\ label = route_prefix route ++ label_payload literal.

Inductive DecodedPayloadAt (utf8 : list nat -> bool) : Route -> string -> S.Literal -> Prop :=
| decoded_text : forall text bytes,
    decode_bytes text = Some bytes -> utf8 bytes = true ->
    DecodedPayloadAt utf8 TextRoute text (S.StringLiteral bytes)
| decoded_integer : forall text value,
    Codec.decode_integer text = Some value ->
    DecodedPayloadAt utf8 IntegerRoute text (S.IntegerLiteral value)
| decoded_boolean : forall text value,
    Codec.decode_boolean text = Some value ->
    DecodedPayloadAt utf8 BooleanRoute text (S.BooleanLiteral value)
| decoded_bigint : forall text bytes,
    decode_bytes text = Some bytes -> Native.canonical_signed_bytes bytes = true ->
    DecodedPayloadAt utf8 BigIntRoute text (S.BigIntegerLiteral bytes)
| decoded_bigrat : forall text numerator_hex denominator_hex numerator denominator,
    SplitAtColon text numerator_hex denominator_hex ->
    decode_bytes numerator_hex = Some numerator -> decode_bytes denominator_hex = Some denominator ->
    Native.canonical_rational_bytes numerator denominator = true ->
    DecodedPayloadAt utf8 BigRatRoute text (S.BigRationalLiteral numerator denominator)
| decoded_fixedpoint : forall text scale_hex unscaled_hex unscaled scale,
    SplitAtColon text scale_hex unscaled_hex -> decode_scale scale_hex = Some scale ->
    decode_bytes unscaled_hex = Some unscaled -> Native.canonical_signed_bytes unscaled = true ->
    DecodedPayloadAt utf8 FixedPointRoute text (S.FixedPointLiteral unscaled scale).

Definition DecodedLabelAt utf8 literal label := exists route payload,
  label = route_prefix route ++ payload /\ DecodedPayloadAt utf8 route payload literal.

Theorem fixed_route_prefixes_determine_the_route_and_payload : forall first second left right,
  route_prefix first ++ left = route_prefix second ++ right -> first = second /\ left = right.
Proof. intros first second left right Hequal. destruct first, second; cbn in Hequal; inversion Hequal; auto. Qed.

Theorem every_successful_payload_decode_retains_the_full_canonical_value : forall utf8 route text literal,
  DecodedPayloadAt utf8 route text literal ->
  LabelDomain utf8 literal /\ literal_route literal = Some route /\ label_payload literal = text.
Proof.
  intros utf8 route text literal Hdecode. destruct Hdecode.
  - destruct (successful_hexadecimal_decoding_recovers_its_exact_text _ _ H) as [Hoctets Htext].
    repeat split; try assumption; try reflexivity.
    + exists TextRoute. reflexivity.
    + exists (List.length bytes). cbn [Payload.PayloadRepresentable]. unfold Payload.ByteSequenceFits. auto.
  - destruct (Codec.encode_decoded_integer _ _ H) as [Htext Hbound].
    repeat split; try assumption; try reflexivity.
    + exists IntegerRoute. reflexivity.
    + exists 0. exact Hbound.
  - pose proof (Codec.encode_decoded_boolean _ _ H) as Htext.
    repeat split; try assumption; try reflexivity.
    + exists BooleanRoute. reflexivity.
    + exists 0. exact I.
  - destruct (successful_hexadecimal_decoding_recovers_its_exact_text _ _ H) as [Hoctets Htext].
    repeat split; try assumption; try reflexivity.
    + exists BigIntRoute. reflexivity.
    + exists (List.length bytes). unfold Payload.PayloadRepresentable, Payload.ByteSequenceFits. auto.
  - destruct (successful_hexadecimal_decoding_recovers_its_exact_text _ _ H0) as [Hnum Enum].
    destruct (successful_hexadecimal_decoding_recovers_its_exact_text _ _ H1) as [Hden Eden].
    destruct H as [Hsplit Hcolon].
    repeat split; try assumption; try reflexivity.
    + exists BigRatRoute. reflexivity.
    + exists (List.length numerator + List.length denominator).
      unfold Payload.PayloadRepresentable, Payload.ByteSequenceFits. repeat split; auto; lia.
    + cbn [label_payload]. now rewrite Enum, Eden.
  - destruct (successful_hexadecimal_decoding_recovers_its_exact_text _ _ H1) as [Hbytes Ebytes].
    destruct (successful_scale_decoding_keeps_the_exact_width_value_and_text _ _ H0) as [Hscale [Escale _]].
    destruct H as [Hsplit Hcolon].
    repeat split; try assumption; try reflexivity.
    + exists FixedPointRoute. reflexivity.
    + exists (List.length unscaled). unfold Payload.PayloadRepresentable, Payload.ByteSequenceFits. auto.
    + cbn [label_payload]. now rewrite Escale, Ebytes.
Qed.

Theorem every_admitted_payload_decodes_to_its_original_value : forall utf8 literal route,
  LabelDomain utf8 literal -> literal_route literal = Some route ->
  DecodedPayloadAt utf8 route (label_payload literal) literal.
Proof.
  intros utf8 literal route [_ [[limit Hfinite] Hcanonical]] Hroute.
  destruct literal; cbn [literal_route] in Hroute; try discriminate; injection Hroute as <-;
    cbn [Payload.PayloadRepresentable] in Hfinite; cbn [Native.canonical_literal] in Hcanonical;
    cbn [label_payload].
  - destruct Hfinite as [[Hoctets Hlength] Hutf8]. constructor; [|assumption].
    now apply hexadecimal_round_trip_retains_all_payload_bytes.
  - constructor. now apply Codec.decode_encoded_integer.
  - constructor. apply Codec.decode_encoded_boolean.
  - destruct Hfinite as [Hoctets Hlength]. constructor; [|assumption].
    now apply hexadecimal_round_trip_retains_all_payload_bytes.
  - destruct Hfinite as [[Hnum Hn] [Hden Hd]]. econstructor.
    + split; [reflexivity|apply hexadecimal_payloads_have_no_separator].
    + now apply hexadecimal_round_trip_retains_all_payload_bytes.
    + now apply hexadecimal_round_trip_retains_all_payload_bytes.
    + exact Hcanonical.
  - destruct Hfinite as [[Hbytes Hlength] Hscale]. econstructor.
    + split; [reflexivity|apply hexadecimal_payloads_have_no_separator].
    + now apply bounded_scale_decoding_recovers_the_complete_u32.
    + now apply hexadecimal_round_trip_retains_all_payload_bytes.
    + exact Hcanonical.
Qed.

Theorem encoded_and_decoded_labels_have_the_same_complete_value : forall utf8 literal label,
  EncodedLabelAt utf8 literal label <-> DecodedLabelAt utf8 literal label.
Proof.
  intros utf8 literal label. split.
  - intros [Hdomain [route [Hroute Hlabel]]]. exists route, (label_payload literal).
    split; [exact Hlabel|]. now apply every_admitted_payload_decodes_to_its_original_value.
  - intros [route [payload [Hlabel Hdecode]]].
    destruct (every_successful_payload_decode_retains_the_full_canonical_value _ _ _ _ Hdecode)
      as [Hdomain [Hroute Hpayload]]. split; [exact Hdomain|]. exists route. split; [exact Hroute|congruence].
Qed.

Theorem supported_finite_canonical_values_have_an_exact_label : forall utf8 limit literal,
  SupportedRoute literal -> Payload.PayloadRepresentable utf8 limit literal ->
  Native.canonical_literal literal = true ->
  exists label, EncodedLabelAt utf8 literal label /\ DecodedLabelAt utf8 literal label.
Proof.
  intros utf8 limit literal Hsupported Hfinite Hcanonical.
  destruct Hsupported as [route Hroute]. exists (route_prefix route ++ label_payload literal).
  assert (Hencoded : EncodedLabelAt utf8 literal (route_prefix route ++ label_payload literal)).
  { split.
    - split; [exists route; exact Hroute|]. split; [exists limit; exact Hfinite|exact Hcanonical].
    - exists route. auto. }
  split; [exact Hencoded|]. now apply encoded_and_decoded_labels_have_the_same_complete_value.
Qed.

Theorem payload_decoding_determines_the_complete_literal : forall utf8 route text first second,
  DecodedPayloadAt utf8 route text first -> DecodedPayloadAt utf8 route text second -> first = second.
Proof.
  intros utf8 route text first second Hfirst Hsecond.
  destruct Hfirst; inversion Hsecond; subst; try congruence.
  - match goal with Hsplit : SplitAtColon _ _ _ |- _ => idtac end.
    match goal with A : SplitAtColon ?t ?a ?b, B : SplitAtColon ?t ?c ?d |- _ =>
      destruct (the_first_separator_determines_both_ordered_parts t a b c d A B); subst end. congruence.
  - match goal with A : SplitAtColon ?t ?a ?b, B : SplitAtColon ?t ?c ?d |- _ =>
      destruct (the_first_separator_determines_both_ordered_parts t a b c d A B); subst end. congruence.
Qed.

Theorem successful_label_decoding_is_unique : forall utf8 label first second,
  DecodedLabelAt utf8 first label -> DecodedLabelAt utf8 second label -> first = second.
Proof.
  intros utf8 label first second [r1 [p1 [E1 D1]]] [r2 [p2 [E2 D2]]].
  assert (route_prefix r1 ++ p1 = route_prefix r2 ++ p2) by congruence.
  apply fixed_route_prefixes_determine_the_route_and_payload in H. destruct H; subst.
  eapply payload_decoding_determines_the_complete_literal; eassumption.
Qed.

Theorem label_encoding_is_injective_on_complete_literals : forall utf8 label first second,
  EncodedLabelAt utf8 first label -> EncodedLabelAt utf8 second label -> first = second.
Proof.
  intros utf8 label first second Hfirst Hsecond.
  apply encoded_and_decoded_labels_have_the_same_complete_value in Hfirst, Hsecond.
  eapply successful_label_decoding_is_unique; eassumption.
Qed.

Theorem bytes_float_and_unit_have_no_standalone_native_route : forall utf8 label bytes word,
  ~ DecodedLabelAt utf8 (S.BytesLiteral bytes) label /\
  ~ DecodedLabelAt utf8 (S.FloatLiteral word) label /\
  ~ DecodedLabelAt utf8 S.UnitLiteral label.
Proof.
  intros. repeat split; intros H; apply encoded_and_decoded_labels_have_the_same_complete_value in H;
    destruct H as [[[route Hroute] _] _]; discriminate.
Qed.

Lemma unsigned_decimal_length_is_the_binary_digit_count : forall digits,
  N.of_nat (String.length (DecimalString.NilEmpty.string_of_uint digits)) = DecimalPos.Unsigned.usize digits.
Proof.
  induction digits; cbn [DecimalString.NilEmpty.string_of_uint String.length DecimalPos.Unsigned.usize];
    try rewrite Nat2N.inj_succ, IHdigits; reflexivity.
Qed.

Lemma normalized_decimal_values_below_ten_to_39_have_at_most_39_digits : forall digits,
  (N.of_uint (Decimal.unorm digits) < 10 ^ 39)%N ->
  (DecimalPos.Unsigned.usize (Decimal.unorm digits) <= 39)%N.
Proof.
  intros digits. unfold Decimal.unorm.
  destruct (Decimal.nzhead digits) as [|tail|tail|tail|tail|tail|tail|tail|tail|tail|tail] eqn:Hhead.
  1: { intros _. change (1 <= 39)%N. discriminate. }
  1: { exfalso. exact (DecimalFacts.nzhead_nonzero _ _ Hhead). }
  all: intros Hvalue; cbn [N.of_uint Pos.of_uint] in Hvalue;
    rewrite DecimalPos.Unsigned.of_uint_acc_rev in Hvalue;
    assert (Hpower : (10 ^ DecimalPos.Unsigned.usize tail < 10 ^ 39)%N) by nia;
    apply (proj2 (N.pow_lt_mono_r_iff 10 _ 39 ltac:(lia))) in Hpower;
    cbn [DecimalPos.Unsigned.usize]; lia.
Qed.

Lemma bounded_positive_decimal_rendering_has_at_most_39_digits : forall value,
  (N.pos value < 10 ^ 39)%N ->
  String.length (DecimalString.NilEmpty.string_of_uint (Pos.to_uint value)) <= 39.
Proof.
  intros value Hbound.
  pose proof (DecimalN.Unsigned.to_of (Pos.to_uint value)) as Hnormal.
  rewrite DecimalPos.Unsigned.of_to in Hnormal. cbn [N.to_uint] in Hnormal.
  assert (Hvalue : (N.of_uint (Decimal.unorm (Pos.to_uint value)) < 10 ^ 39)%N).
  { rewrite <- Hnormal. rewrite DecimalPos.Unsigned.of_to. exact Hbound. }
  apply normalized_decimal_values_below_ten_to_39_have_at_most_39_digits in Hvalue.
  rewrite <- Hnormal, <- unsigned_decimal_length_is_the_binary_digit_count in Hvalue. lia.
Qed.

Theorem signed_i128_decimal_rendering_fits_the_existing_40_byte_reservation : forall value,
  Codec.in_i128 value = true -> String.length (Codec.encode_integer value) <= 40.
Proof.
  intros value Hbound. unfold Codec.in_i128 in Hbound. apply andb_true_iff in Hbound.
  destruct Hbound as [Hlower Hupper]. apply Z.leb_le in Hlower. apply Z.ltb_lt in Hupper.
  assert (Hdecimal : (2 ^ 127 < 10 ^ 39)%N) by (vm_compute; reflexivity).
  destruct value as [|value|value]; [cbn; lia| |];
    assert (Hmagnitude : (N.pos value <= 2 ^ 127)%N) by lia;
    assert (Hvalue : (N.pos value < 10 ^ 39)%N) by lia;
    pose proof (bounded_positive_decimal_rendering_has_at_most_39_digits value Hvalue) as Hlength;
    unfold Codec.encode_integer; cbn [Z.to_int DecimalString.NilEmpty.string_of_int String.length]; lia.
Qed.

Definition reservation literal := match literal with
  | S.StringLiteral bytes => String.length (route_prefix TextRoute) + 2 * List.length bytes
  | S.IntegerLiteral _ => String.length (route_prefix IntegerRoute) + 40
  | S.BooleanLiteral value => String.length (route_prefix BooleanRoute) + if value then 4 else 5
  | S.BigIntegerLiteral bytes => String.length (route_prefix BigIntRoute) + 2 * List.length bytes
  | S.BigRationalLiteral numerator denominator =>
      String.length (route_prefix BigRatRoute) + 1 + 2 * (List.length numerator + List.length denominator)
  | S.FixedPointLiteral unscaled _ => String.length (route_prefix FixedPointRoute) + 9 + 2 * List.length unscaled
  | _ => 0
  end.

Definition length_checks literal := match literal with
  | S.StringLiteral bytes | S.BigIntegerLiteral bytes | S.FixedPointLiteral bytes _ =>
      [2 * List.length bytes; reservation literal]
  | S.BigRationalLiteral numerator denominator =>
      [List.length numerator + List.length denominator;
       2 * (List.length numerator + List.length denominator); reservation literal]
  | _ => [reservation literal]
  end.

Theorem the_checked_length_chain_preserves_every_intermediate_bound : forall maximum literal,
  Forall (fun size => size <= maximum) (length_checks literal) <-> reservation literal <= maximum.
Proof.
  intros maximum literal. destruct literal; cbn [length_checks reservation route_prefix String.length];
    repeat rewrite Forall_cons_iff; rewrite Forall_nil_iff; try destruct value; cbn; lia.
Qed.

Theorem every_non_integer_reservation_is_the_exact_output_length : forall utf8 literal label,
  EncodedLabelAt utf8 literal label ->
  (forall value, literal <> S.IntegerLiteral value) -> String.length label = reservation literal.
Proof.
  intros utf8 literal label [_ [route [Hroute Hlabel]]] Hnotint. subst label.
  destruct literal; cbn [literal_route] in Hroute; try discriminate; injection Hroute as <-;
    try solve [exfalso; eapply Hnotint; reflexivity];
    cbn [label_payload reservation]; rewrite !string_append_length;
    try rewrite !hexadecimal_payload_length_is_twice_the_byte_count;
    try rewrite every_scale_has_exactly_eight_hexadecimal_digits;
    try destruct value; try reflexivity; try (cbn; lia).
  destruct boolean; reflexivity.
Qed.

Theorem every_encoded_label_fits_its_exact_or_conservative_reservation : forall utf8 literal label,
  EncodedLabelAt utf8 literal label -> String.length label <= reservation literal.
Proof.
  intros utf8 literal label Hlabel. destruct literal;
    try (rewrite (every_non_integer_reservation_is_the_exact_output_length _ _ _ Hlabel)
      by (intros; discriminate); lia).
  destruct Hlabel as [[_ [[limit Hbound] _]] [route [Hroute Hlabel]]].
  cbn [literal_route] in Hroute. injection Hroute as <-. subst label.
  rewrite string_append_length. cbn [reservation label_payload].
  pose proof (signed_i128_decimal_rendering_fits_the_existing_40_byte_reservation _ Hbound). lia.
Qed.

Theorem finite_label_admission_keeps_the_callers_exact_payload_limit : forall utf8 limit carriers sort literal label,
  DecodedLabelAt utf8 literal label -> Payload.PayloadRepresentable utf8 limit literal ->
  carriers sort = Some (Native.literal_carrier literal) ->
  Payload.FiniteNativeAdmission utf8 limit carriers sort literal.
Proof.
  intros utf8 limit carriers sort literal label Hdecode Hfinite Hcarrier.
  apply encoded_and_decoded_labels_have_the_same_complete_value in Hdecode.
  destruct Hdecode as [[_ [_ Hcanonical]] _].
  apply Payload.finite_admission_retains_the_exact_carrier_canonicality_and_bounds. auto.
Qed.

Example empty_text_and_non_ascii_nul_payloads_preserve_all_bytes :
  encode_bytes [] = "" /\ decode_bytes "" = Some [] /\
  encode_bytes [195; 169; 0] = "c3a900" /\ decode_bytes "c3a900" = Some [195; 169; 0].
Proof. repeat split; reflexivity. Qed.

Example malformed_hexadecimal_payloads_are_refused :
  decode_bytes "a" = None /\ decode_bytes "4A" = None /\ decode_bytes "00:01" = None.
Proof. repeat split; reflexivity. Qed.

Theorem invalid_utf8_is_refused_after_byte_decoding : forall utf8 text bytes,
  decode_bytes text = Some bytes -> utf8 bytes = false ->
  ~ DecodedPayloadAt utf8 TextRoute text (S.StringLiteral bytes).
Proof. intros utf8 text bytes Hbytes Hutf8 Hdecode. inversion Hdecode; subst. congruence. Qed.

Example both_signed_i128_endpoints_round_trip :
  Codec.decode_integer "-170141183460469231731687303715884105728" = Some (-(2 ^ 127))%Z /\
  Codec.decode_integer "170141183460469231731687303715884105727" = Some (2 ^ 127 - 1)%Z.
Proof. vm_compute. split; reflexivity. Qed.

Example decimal_overflow_and_noncanonical_spellings_are_refused :
  Codec.decode_integer "-170141183460469231731687303715884105729" = None /\
  Codec.decode_integer "170141183460469231731687303715884105728" = None /\
  Codec.decode_integer "+1" = None /\ Codec.decode_integer "01" = None /\ Codec.decode_integer "-0" = None.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example both_boolean_spellings_are_exact :
  Codec.decode_boolean "true" = Some true /\ Codec.decode_boolean "false" = Some false /\
  Codec.decode_boolean "True" = None /\ Codec.decode_boolean "false0" = None.
Proof. repeat split; reflexivity. Qed.

Example signed_big_integer_payloads_keep_zero_negative_and_sign_extension :
  Native.canonical_signed_bytes [0] = true /\ Native.canonical_signed_bytes [255] = true /\
  Native.canonical_signed_bytes [0; 128] = true /\ Native.canonical_signed_bytes [] = false /\
  Native.canonical_signed_bytes [0; 1] = false /\ Native.canonical_signed_bytes [255; 255] = false.
Proof. repeat split; reflexivity. Qed.

Example rational_payloads_require_reduction_and_a_positive_denominator :
  Native.canonical_rational_bytes [255] [2] = true /\
  Native.canonical_rational_bytes [0] [1] = true /\
  Native.canonical_rational_bytes [1] [0] = false /\
  Native.canonical_rational_bytes [1] [255] = false /\
  Native.canonical_rational_bytes [2] [4] = false.
Proof. repeat split; reflexivity. Qed.

Example fixedpoint_scale_zero_and_maximum_have_exact_eight_digit_forms :
  decode_scale "00000000" = Some 0 /\
  Wire.decode_be 4 [255%N; 255%N; 255%N; 255%N] = Some (4294967295%N, []) /\
  decode_scale "0000000" = None /\ decode_scale "000000000" = None /\ decode_scale "0000000A" = None.
Proof. repeat split; reflexivity. Qed.

Example the_same_unscaled_payload_keeps_distinct_fixedpoint_scales :
  label_payload (S.FixedPointLiteral [1] 0) = "00000000:01" /\
  label_payload (S.FixedPointLiteral [1] 1) = "00000001:01".
Proof. split; reflexivity. Qed.

Example maximum_u32_scale_keeps_all_eight_hexadecimal_digits :
  encode_scale (N.to_nat 4294967295%N) = "ffffffff" /\
  decode_scale "ffffffff" = Some (N.to_nat 4294967295%N).
Proof.
  split; [unfold encode_scale, scale_bytes; rewrite N2Nat.id|]; reflexivity.
Qed.

Theorem unknown_prefixes_cannot_decode_as_native_literals : forall utf8 label literal,
  (forall route payload, label <> route_prefix route ++ payload) ->
  ~ DecodedLabelAt utf8 literal label.
Proof. intros utf8 label literal Hprefix [route [payload [Hlabel _]]]. eapply Hprefix; exact Hlabel. Qed.

Definition fixture_utf8 bytes := match bytes with [] | [195; 169; 0] => true | _ => false end.
Definition route_controls := [S.StringLiteral []; S.StringLiteral [195; 169; 0];
  S.IntegerLiteral (-1)%Z; S.BooleanLiteral true; S.BooleanLiteral false;
  S.BigIntegerLiteral [0]; S.BigIntegerLiteral [255]; S.BigIntegerLiteral [0; 128];
  S.BigRationalLiteral [255] [2]; S.BigRationalLiteral [0] [1];
  S.FixedPointLiteral [1] 0; S.FixedPointLiteral [1] 1].

Example all_six_routes_have_complete_inhabited_round_trips :
  Forall (fun literal => exists label,
    EncodedLabelAt fixture_utf8 literal label /\ DecodedLabelAt fixture_utf8 literal label) route_controls.
Proof.
  unfold route_controls. repeat (apply Forall_cons); [| | | | | | | | | | | |constructor];
    eapply supported_finite_canonical_values_have_an_exact_label with (limit := 3).
  all: try (eexists; reflexivity).
  all: try reflexivity.
  all: cbn [Payload.PayloadRepresentable Payload.ByteSequenceFits fixture_utf8 Bytes.Octets Bytes.U32Fits Bytes.WordFits];
    repeat split; repeat constructor; try lia.
Qed.

End RewriteReflectedNativeRoutes.
