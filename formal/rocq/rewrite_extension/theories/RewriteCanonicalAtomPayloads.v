From Stdlib Require Import List Bool PeanoNat Lia NArith ZArith.
From RuntimeGrammar Require Import SemanticWireScalar.
From IntegratedRewrite Require Import RewriteNativeLiteralTyping RewriteProjectionBytes.
Import ListNotations.
Module Wire := SemanticWireScalar.SemanticWireScalar.
Module Bytes := RewriteProjectionBytes.RewriteProjectionBytes.
Module C := RewriteNativeLiteralTyping.C.
Module G := RewriteNativeLiteralTyping.G.

Module RewriteCanonicalAtomPayloads.
Local Open Scope nat_scope.

Definition le_bytes width value := map N.to_nat (rev (Wire.encode_be width value)).
Definition read_le width bytes :=
  match Wire.decode_be width (rev (map N.of_nat bytes)) with
  | Some (value, []) => Some value
  | _ => None
  end.

Lemma natural_byte_transport_recovers_every_binary_value : forall values,
  map N.of_nat (map N.to_nat values) = values.
Proof. intros values. induction values; cbn; [reflexivity|]. now rewrite N2Nat.id, IHvalues. Qed.

Lemma binary_byte_transport_recovers_every_natural_value : forall values,
  map N.to_nat (map N.of_nat values) = values.
Proof. intros values. induction values; cbn; [reflexivity|]. now rewrite Nat2N.id, IHvalues. Qed.

Theorem little_endian_bytes_have_the_exact_declared_width : forall width value,
  length (le_bytes width value) = width.
Proof. intros. unfold le_bytes. rewrite length_map, length_rev. apply Wire.encoded_width. Qed.

Theorem bounded_little_endian_bytes_decode_to_the_original_value : forall width value,
  (value < Wire.width_bound width)%N -> read_le width (le_bytes width value) = Some value.
Proof.
  intros width value Hbound. unfold read_le, le_bytes.
  rewrite natural_byte_transport_recovers_every_binary_value, rev_involutive.
  rewrite <- (app_nil_r (Wire.encode_be width value)).
  rewrite Wire.decode_encode_be by exact Hbound. reflexivity.
Qed.

Theorem every_successful_little_endian_read_recovers_its_complete_input : forall width bytes value,
  read_le width bytes = Some value ->
  (value < Wire.width_bound width)%N /\ le_bytes width value = bytes.
Proof.
  intros width bytes value Hread. unfold read_le in Hread.
  destruct (Wire.decode_be width (rev (map N.of_nat bytes))) as [[decoded rest]|] eqn:Hdecode;
    try discriminate. destruct rest; try discriminate. injection Hread as <-.
  apply Wire.encode_decode_be in Hdecode. destruct Hdecode as [Hbound Hbytes].
  rewrite app_nil_r in Hbytes. split; [exact Hbound|].
  unfold le_bytes. rewrite Hbytes, rev_involutive.
  apply binary_byte_transport_recovers_every_natural_value.
Qed.

Theorem bounded_little_endian_payload_identity_is_exact_value_identity : forall width first second,
  (first < Wire.width_bound width)%N -> (second < Wire.width_bound width)%N ->
  (le_bytes width first = le_bytes width second <-> first = second).
Proof.
  intros width first second Hfirst Hsecond. split; [|intros; now subst].
  intros Hbytes. apply (f_equal (read_le width)) in Hbytes.
  rewrite !bounded_little_endian_bytes_decode_to_the_original_value in Hbytes by assumption. congruence.
Qed.

Lemma encoded_binary_bytes_are_octets : forall width value,
  Forall (fun byte => (byte < 256)%N) (Wire.encode_be width value).
Proof.
  induction width; intros value; cbn [Wire.encode_be]; [constructor|].
  apply Forall_app. split; [apply IHwidth|]. constructor; [apply N.mod_upper_bound; discriminate|constructor].
Qed.

Theorem every_little_endian_writer_produces_only_octets : forall width value,
  Bytes.Octets (le_bytes width value).
Proof.
  intros. unfold le_bytes, Bytes.Octets. apply Forall_map.
  apply Forall_impl with (P := fun byte => (byte < 256)%N).
  - intros byte Hbyte. lia.
  - apply Forall_rev. apply encoded_binary_bytes_are_octets.
Qed.

Definition signed_half width := (128 * Z.of_N (Wire.width_bound width))%Z.
Definition signed_word width value :=
  Z.to_N (if (value <? 0)%Z then (value + 2 * signed_half width)%Z else value).
Definition signed_value width word :=
  if (Z.of_N word <? signed_half width)%Z then Z.of_N word
  else (Z.of_N word - 2 * signed_half width)%Z.
Definition SignedFits width value := (- signed_half width <= value < signed_half width)%Z.

Lemma the_signed_half_matches_the_full_next_byte_modulus : forall width,
  Z.of_N (Wire.width_bound (Datatypes.S width)) = (2 * signed_half width)%Z.
Proof. intros. cbn [Wire.width_bound]. rewrite N2Z.inj_mul. unfold signed_half. ring. Qed.

Lemma byte_width_moduli_are_positive : forall width, (0 < Wire.width_bound width)%N.
Proof. induction width; cbn [Wire.width_bound]; [reflexivity|nia]. Qed.

Theorem signed_word_conversion_preserves_exact_bounds_and_value : forall width value,
  SignedFits width value ->
  (signed_word width value < Wire.width_bound (Datatypes.S width))%N /\
  signed_value width (signed_word width value) = value.
Proof.
  intros width value Hfit. unfold SignedFits in Hfit.
  assert (Hhalf : (0 < signed_half width)%Z).
  { unfold signed_half. pose proof (byte_width_moduli_are_positive width) as Hpositive.
    apply N2Z.inj_lt in Hpositive. nia. }
  unfold signed_word. destruct (value <? 0)%Z eqn:Hnegative.
  - apply Z.ltb_lt in Hnegative. split.
    + apply N2Z.inj_lt. rewrite Z2N.id by lia.
      rewrite the_signed_half_matches_the_full_next_byte_modulus. lia.
    + unfold signed_value. rewrite Z2N.id by lia.
      destruct (_ <? _)%Z eqn:Htest; [apply Z.ltb_lt in Htest|apply Z.ltb_ge in Htest]; lia.
  - apply Z.ltb_ge in Hnegative. split.
    + apply N2Z.inj_lt. rewrite Z2N.id by lia.
      rewrite the_signed_half_matches_the_full_next_byte_modulus. lia.
    + unfold signed_value. rewrite Z2N.id by lia.
      destruct (_ <? _)%Z eqn:Htest; [reflexivity|apply Z.ltb_ge in Htest; lia].
Qed.

Theorem signed_little_endian_payloads_round_trip_without_loss : forall width value,
  SignedFits width value ->
  read_le (Datatypes.S width) (le_bytes (Datatypes.S width) (signed_word width value)) = Some (signed_word width value) /\
  signed_value width (signed_word width value) = value.
Proof.
  intros width value Hfit. apply signed_word_conversion_preserves_exact_bounds_and_value in Hfit.
  destruct Hfit as [Hbound Hvalue]. split; [now apply bounded_little_endian_bytes_decode_to_the_original_value|exact Hvalue].
Qed.

Theorem signed_payload_identity_preserves_the_complete_integer : forall width first second,
  SignedFits width first -> SignedFits width second ->
  (le_bytes (Datatypes.S width) (signed_word width first) =
   le_bytes (Datatypes.S width) (signed_word width second) <-> first = second).
Proof.
  intros width first second Hfirst Hsecond. split; [|intros; now subst].
  destruct (signed_word_conversion_preserves_exact_bounds_and_value width first Hfirst) as [Hbfirst Hvfirst].
  destruct (signed_word_conversion_preserves_exact_bounds_and_value width second Hsecond) as [Hbsecond Hvsecond].
  intros Hbytes. apply (proj1 (bounded_little_endian_payload_identity_is_exact_value_identity _ _ _ Hbfirst Hbsecond)) in Hbytes.
  congruence.
Qed.

Theorem every_signed_width_admits_its_endpoints_and_refuses_adjacent_overflows : forall width,
  SignedFits width (- signed_half width) /\ SignedFits width (signed_half width - 1) /\
  ~ SignedFits width (- signed_half width - 1) /\ ~ SignedFits width (signed_half width).
Proof.
  intros. unfold SignedFits, signed_half.
  pose proof (byte_width_moduli_are_positive width) as Hpositive. apply N2Z.inj_lt in Hpositive. lia.
Qed.

Theorem every_unsigned_width_admits_its_maximum_and_refuses_overflow : forall width,
  (Wire.width_bound width - 1 < Wire.width_bound width)%N /\
  ~ (Wire.width_bound width < Wire.width_bound width)%N.
Proof. intros. pose proof (byte_width_moduli_are_positive width). nia. Qed.

Example the_five_primitive_widths_have_the_exact_signed_and_unsigned_moduli :
  Forall (fun width => Z.of_N (Wire.width_bound (Datatypes.S width)) =
    (2 ^ Z.of_nat (8 * Datatypes.S width))%Z /\
    signed_half width = (2 ^ Z.of_nat (8 * Datatypes.S width - 1))%Z) [0; 1; 3; 7; 15].
Proof. vm_compute. repeat constructor. Qed.

Inductive FloatFormat := Binary32 | Binary64.
Definition float_width format := match format with Binary32 => 4 | Binary64 => 8 end.
Definition exponent_mask format := match format with Binary32 => 2139095040%N | Binary64 => 9218868437227405312%N end.
Definition fraction_mask format := match format with Binary32 => 8388607%N | Binary64 => 4503599627370495%N end.
Definition fixture_nan format := match format with Binary32 => 2143289344%N | Binary64 => 9221120237041090560%N end.
Definition negative_zero format := match format with Binary32 => 2147483648%N | Binary64 => 9223372036854775808%N end.
Definition is_nan format raw :=
  N.eqb (N.land raw (exponent_mask format)) (exponent_mask format) &&
  negb (N.eqb (N.land raw (fraction_mask format)) 0).
Definition NaNObservation observed := forall format,
  is_nan format (observed format) = true /\
  (observed format < Wire.width_bound (float_width format))%N.

Section ObservedNaN.
Variable canonical_nan : FloatFormat -> N.
Hypothesis observed_nan : NaNObservation canonical_nan.

Definition accepted_float_word format raw := negb (is_nan format raw) || N.eqb raw (canonical_nan format).
Definition normalized_float_word format raw :=
  if is_nan format raw then canonical_nan format
  else if N.eqb raw (negative_zero format) then 0%N else raw.

Lemma source_float_constants_have_their_exact_classification_and_bounds : forall format,
  is_nan format (canonical_nan format) = true /\ is_nan format 0 = false /\
  is_nan format (negative_zero format) = false /\ N.eqb 0 (negative_zero format) = false /\
  (canonical_nan format < Wire.width_bound (float_width format))%N /\
  (negative_zero format < Wire.width_bound (float_width format))%N.
Proof.
  intros format. destruct (observed_nan format) as [Hnan Hbound].
  split; [exact Hnan|]. destruct format; repeat split; try reflexivity; exact Hbound.
Qed.

Theorem normalized_float_words_keep_the_source_width_bound : forall format raw,
  (raw < Wire.width_bound (float_width format))%N ->
  (normalized_float_word format raw < Wire.width_bound (float_width format))%N.
Proof.
  intros format raw Hbound. unfold normalized_float_word.
  destruct (is_nan format raw); [exact (proj2 (observed_nan format))|].
  destruct (N.eqb raw (negative_zero format)); [apply byte_width_moduli_are_positive|exact Hbound].
Qed.

Lemma normalizing_the_canonical_nan_or_zero_preserves_it : forall format,
  normalized_float_word format (canonical_nan format) = canonical_nan format /\
  normalized_float_word format 0 = 0%N.
Proof.
  intros format. split.
  - unfold normalized_float_word. now rewrite (proj1 (observed_nan format)).
  - destruct format; reflexivity.
Qed.

Theorem float_wrapper_normalization_is_idempotent : forall format raw,
  normalized_float_word format (normalized_float_word format raw) = normalized_float_word format raw.
Proof.
  intros format raw. unfold normalized_float_word at 2 3.
  destruct (is_nan format raw) eqn:Hnan.
  - apply normalizing_the_canonical_nan_or_zero_preserves_it.
  - destruct (N.eqb raw (negative_zero format)) eqn:Hzero.
    + apply normalizing_the_canonical_nan_or_zero_preserves_it.
    + unfold normalized_float_word. now rewrite Hnan, Hzero.
Qed.

Theorem normalized_float_words_pass_the_existing_atom_nan_condition : forall format raw,
  accepted_float_word format (normalized_float_word format raw) = true.
Proof.
  intros format raw. unfold normalized_float_word.
  destruct (is_nan format raw) eqn:Hnan.
  - unfold accepted_float_word. rewrite N.eqb_refl. apply orb_true_r.
  - destruct (N.eqb raw (negative_zero format)).
    + destruct format; reflexivity.
    + unfold accepted_float_word. now rewrite Hnan.
Qed.

Theorem normalized_float_byte_identity_is_exact_normalized_value_identity : forall format first second,
  (first < Wire.width_bound (float_width format))%N ->
  (second < Wire.width_bound (float_width format))%N ->
  (le_bytes (float_width format) (normalized_float_word format first) =
   le_bytes (float_width format) (normalized_float_word format second) <->
   normalized_float_word format first = normalized_float_word format second).
Proof.
  intros. apply bounded_little_endian_payload_identity_is_exact_value_identity;
    now apply normalized_float_words_keep_the_source_width_bound.
Qed.

Example atom_zero_acceptance_and_wrapper_zero_normalization_are_distinct : forall format,
  accepted_float_word format 0 = true /\ accepted_float_word format (negative_zero format) = true /\
  normalized_float_word format 0 = normalized_float_word format (negative_zero format) /\
  0%N <> negative_zero format.
Proof. intros []; repeat split; try reflexivity; discriminate. Qed.

Inductive BuiltinSchema :=
| BooleanSchema
| SignedSchema (bits : option nat)
| UnsignedSchema (bits : option nat)
| FloatSchema (bits : nat)
| Utf8Schema | BytesSchema | UnitSchema.

Definition SchemaRepresentable schema :=
  match schema with
  | SignedSchema (Some bits) | UnsignedSchema (Some bits) | FloatSchema bits => (N.of_nat bits < 65536)%N
  | _ => True
  end.

Definition SchemaValid schema : Prop :=
  match schema with
  | SignedSchema (Some bits) | UnsignedSchema (Some bits) => 0 < bits /\ bits mod 8 = 0
  | FloatSchema bits => bits = 32 \/ bits = 64
  | _ => True
  end.

Definition SignedMagnitude bytes : Prop :=
  match bytes with
  | sign :: magnitude => (sign = 0 \/ sign = 1) /\
      match magnitude with [] => False | [0] => sign = 0 | first :: _ => first <> 0 end
  | [] => False
  end.

Definition UnsignedMagnitude bytes : Prop :=
  match bytes with [] => False | [_] => True | first :: _ => first <> 0 end.

Definition FloatPayload format bytes :=
  exists raw, read_le (float_width format) bytes = Some raw /\ accepted_float_word format raw = true.

Definition PayloadValid (utf8 : list nat -> bool) schema bytes : Prop :=
  match schema with
  | BooleanSchema => bytes = [0] \/ bytes = [1]
  | SignedSchema (Some bits) | UnsignedSchema (Some bits) => length bytes = bits / 8
  | SignedSchema None => SignedMagnitude bytes
  | UnsignedSchema None => UnsignedMagnitude bytes
  | FloatSchema 32 => FloatPayload Binary32 bytes
  | FloatSchema 64 => FloatPayload Binary64 bytes
  | FloatSchema _ => False
  | Utf8Schema => utf8 bytes = true
  | BytesSchema => True
  | UnitSchema => bytes = []
  end.

Definition AtomAdmission schemas utf8 scalar :=
  exists schema, schemas (C.scalar_tag scalar) = Some schema /\
  SchemaRepresentable schema /\ SchemaValid schema /\
  Bytes.Octets (C.scalar_bytes scalar) /\ PayloadValid utf8 schema (C.scalar_bytes scalar).

Theorem selected_schema_and_exact_payload_observations_supply_atom_admission :
  forall schemas utf8 tag schema bytes,
  schemas tag = Some schema -> SchemaRepresentable schema -> SchemaValid schema ->
  Bytes.Octets bytes -> PayloadValid utf8 schema bytes ->
  AtomAdmission schemas utf8 (C.scalar tag bytes).
Proof. intros. exists schema. auto. Qed.

Theorem admitted_atoms_retain_the_exact_selected_schema_and_complete_bytes : forall schemas utf8 scalar,
  AtomAdmission schemas utf8 scalar -> exists schema,
  schemas (C.scalar_tag scalar) = Some schema /\ SchemaRepresentable schema /\ SchemaValid schema /\
  Bytes.Octets (C.scalar_bytes scalar) /\ PayloadValid utf8 schema (C.scalar_bytes scalar).
Proof. intros schemas utf8 scalar Hadmission. exact Hadmission. Qed.

Theorem coefficient_decode_and_reencode_preserve_the_admitted_scalar_exactly :
  forall schemas utf8 codecs expected scalar coefficient,
  AtomAdmission schemas utf8 scalar ->
  G.decode_coefficient codecs expected (Some scalar) = Some coefficient ->
  G.encode_coefficient codecs expected coefficient = Some (Some scalar) /\
  AtomAdmission schemas utf8 scalar.
Proof. intros. split; [now apply G.encode_decode_coefficient|assumption]. Qed.

Theorem explicit_payload_encoding_supplies_the_exact_coefficient_round_trip :
  forall schemas utf8 codecs expected coefficient scalar,
  AtomAdmission schemas utf8 scalar ->
  G.encode_coefficient codecs expected coefficient = Some (Some scalar) ->
  G.decode_coefficient codecs expected (Some scalar) = Some coefficient.
Proof. intros. now apply G.decode_encode_coefficient. Qed.

Theorem generated_fixed_width_payloads_satisfy_the_existing_length_branch : forall utf8 width value,
  PayloadValid utf8 (SignedSchema (Some (8 * width))) (le_bytes width value) /\
  PayloadValid utf8 (UnsignedSchema (Some (8 * width))) (le_bytes width value).
Proof.
  intros. cbn [PayloadValid]. rewrite little_endian_bytes_have_the_exact_declared_width.
  replace (8 * width) with (width * 8) by lia. rewrite Nat.div_mul by lia. auto.
Qed.

Theorem normalized_primitive_float_payloads_pass_exact_atom_validation : forall utf8 format raw,
  (raw < Wire.width_bound (float_width format))%N ->
  PayloadValid utf8 (FloatSchema (8 * float_width format))
    (le_bytes (float_width format) (normalized_float_word format raw)).
Proof.
  intros utf8 format raw Hbound.
  assert (Hpayload : FloatPayload format
    (le_bytes (float_width format) (normalized_float_word format raw))).
  { exists (normalized_float_word format raw). split.
    - apply bounded_little_endian_bytes_decode_to_the_original_value.
      now apply normalized_float_words_keep_the_source_width_bound.
    - apply normalized_float_words_pass_the_existing_atom_nan_condition. }
  destruct format; exact Hpayload.
Qed.

Theorem float_payload_admission_requires_the_exact_width : forall format bytes,
  FloatPayload format bytes -> length bytes = float_width format.
Proof.
  intros format bytes [raw [Hread _]]. apply every_successful_little_endian_read_recovers_its_complete_input in Hread.
  destruct Hread as [_ <-]. apply little_endian_bytes_have_the_exact_declared_width.
Qed.

Example zero_width_payload_success_does_not_admit_an_invalid_schema : forall utf8,
  PayloadValid utf8 (SignedSchema (Some 0)) [] /\
  PayloadValid utf8 (UnsignedSchema (Some 0)) [] /\
  ~ SchemaValid (SignedSchema (Some 0)) /\ ~ SchemaValid (UnsignedSchema (Some 0)).
Proof. intros. vm_compute. intuition lia. Qed.

Example boolean_unit_and_arbitrary_bytes_keep_their_exact_domains : forall utf8,
  PayloadValid utf8 BooleanSchema [0] /\ PayloadValid utf8 BooleanSchema [1] /\
  ~ PayloadValid utf8 BooleanSchema [2] /\
  PayloadValid utf8 UnitSchema [] /\ ~ PayloadValid utf8 UnitSchema [0] /\
  PayloadValid utf8 BytesSchema [255; 0; 128].
Proof. intros. cbn [PayloadValid]. intuition discriminate. Qed.

Example string_admission_preserves_the_observed_utf8_result_for_the_same_bytes : forall utf8,
  utf8 [] = true -> utf8 [195; 169] = true -> utf8 [255] = false ->
  PayloadValid utf8 Utf8Schema [] /\ PayloadValid utf8 Utf8Schema [195; 169] /\
  ~ PayloadValid utf8 Utf8Schema [255] /\ PayloadValid utf8 BytesSchema [255].
Proof. intros. cbn [PayloadValid]. intuition congruence. Qed.

Example signed_and_unsigned_magnitudes_keep_the_source_zero_and_prefix_rules :
  SignedMagnitude [0; 0] /\ SignedMagnitude [0; 1] /\ SignedMagnitude [1; 1] /\
  ~ SignedMagnitude [1; 0] /\ ~ SignedMagnitude [0; 0; 1] /\ ~ SignedMagnitude [2; 1] /\
  UnsignedMagnitude [0] /\ UnsignedMagnitude [1; 0] /\
  ~ UnsignedMagnitude [] /\ ~ UnsignedMagnitude [0; 1].
Proof. cbn [SignedMagnitude UnsignedMagnitude]. intuition discriminate. Qed.

Example typed_signed_little_endian_bytes_are_not_sign_magnitude_atom_bytes :
  ~ SignedMagnitude [0] /\ ~ SignedMagnitude [1] /\ ~ SignedMagnitude [255] /\
  SignedMagnitude [0; 0] /\ SignedMagnitude [0; 1] /\ SignedMagnitude [1; 1].
Proof. cbn [SignedMagnitude]. intuition discriminate. Qed.

Theorem exact_bounded_float_bytes_preserve_the_source_nan_admission_result : forall format raw,
  (raw < Wire.width_bound (float_width format))%N ->
  (FloatPayload format (le_bytes (float_width format) raw) <-> accepted_float_word format raw = true).
Proof.
  intros format raw Hbound. split.
  - intros [decoded [Hread Hnan]]. rewrite bounded_little_endian_bytes_decode_to_the_original_value in Hread by exact Hbound.
    injection Hread as <-. exact Hnan.
  - intros Hnan. exists raw. split; [now apply bounded_little_endian_bytes_decode_to_the_original_value|exact Hnan].
Qed.

Theorem selected_unsigned_schema_and_finite_source_value_supply_exact_atom_admission :
  forall schemas utf8 tag width value,
  schemas tag = Some (UnsignedSchema (Some (8 * width))) ->
  0 < width -> (N.of_nat (8 * width) < 65536)%N -> (value < Wire.width_bound width)%N ->
  AtomAdmission schemas utf8 (C.scalar tag (le_bytes width value)) /\
  read_le width (le_bytes width value) = Some value.
Proof.
  intros schemas utf8 tag width value Hschema Hwidth Hbits Hvalue. split.
  - eapply selected_schema_and_exact_payload_observations_supply_atom_admission; [exact Hschema|exact Hbits| | |].
    + cbn [SchemaValid]. split; [lia|]. replace (8 * width) with (width * 8) by lia.
      apply Nat.mod_mul. lia.
    + apply every_little_endian_writer_produces_only_octets.
    + exact (proj2 (generated_fixed_width_payloads_satisfy_the_existing_length_branch utf8 width value)).
  - now apply bounded_little_endian_bytes_decode_to_the_original_value.
Qed.

Theorem selected_signed_schema_and_finite_source_value_supply_exact_atom_admission :
  forall schemas utf8 tag width value,
  schemas tag = Some (SignedSchema (Some (8 * Datatypes.S width))) ->
  (N.of_nat (8 * Datatypes.S width) < 65536)%N -> SignedFits width value ->
  AtomAdmission schemas utf8 (C.scalar tag (le_bytes (Datatypes.S width) (signed_word width value))) /\
  signed_value width (signed_word width value) = value.
Proof.
  intros schemas utf8 tag width value Hschema Hbits Hvalue. split.
  - eapply selected_schema_and_exact_payload_observations_supply_atom_admission; [exact Hschema|exact Hbits| | |].
    + cbn [SchemaValid]. split; [lia|]. replace (8 * Datatypes.S width) with (Datatypes.S width * 8) by lia.
      apply Nat.mod_mul. lia.
    + apply every_little_endian_writer_produces_only_octets.
    + exact (proj1 (generated_fixed_width_payloads_satisfy_the_existing_length_branch
        utf8 (Datatypes.S width) (signed_word width value))).
  - exact (proj2 (signed_word_conversion_preserves_exact_bounds_and_value width value Hvalue)).
Qed.

Theorem selected_primitive_float_schema_supplies_the_exact_normalized_atom :
  forall schemas utf8 tag format raw,
  schemas tag = Some (FloatSchema (8 * float_width format)) ->
  (raw < Wire.width_bound (float_width format))%N ->
  AtomAdmission schemas utf8
    (C.scalar tag (le_bytes (float_width format) (normalized_float_word format raw))).
Proof.
  intros schemas utf8 tag format raw Hschema Hbound.
  eapply selected_schema_and_exact_payload_observations_supply_atom_admission; [exact Hschema| | | |].
  - destruct format; reflexivity.
  - destruct format; [left|right]; reflexivity.
  - apply every_little_endian_writer_produces_only_octets.
  - now apply normalized_primitive_float_payloads_pass_exact_atom_validation.
Qed.

Example float_payloads_refuse_truncated_bytes_and_unsupported_widths : forall utf8 format,
  ~ FloatPayload format [] /\ ~ FloatPayload format [0] /\
  ~ PayloadValid utf8 (FloatSchema 16) [0; 0].
Proof.
  intros. split.
  - intros H. apply float_payload_admission_requires_the_exact_width in H. destruct format; discriminate.
  - split.
    + intros H. apply float_payload_admission_requires_the_exact_width in H. destruct format; discriminate.
    + exact (fun H => H).
Qed.

Example source_schema_widths_remain_finite_and_independent_from_payload_checks :
  SchemaRepresentable (UnsignedSchema (Some (N.to_nat 65535))) /\
  ~ SchemaRepresentable (UnsignedSchema (Some (N.to_nat 65536))) /\
  ~ SchemaValid (UnsignedSchema (Some 7)).
Proof.
  unfold SchemaRepresentable. rewrite !N2Nat.id. split; [reflexivity|].
  split; [exact (N.lt_irrefl _)|]. intros [_ H]. discriminate.
Qed.

End ObservedNaN.

Example fixture_nan_words_supply_the_required_source_observation : NaNObservation fixture_nan.
Proof. intros []; split; reflexivity. Qed.

Definition float_control_words format :=
  [match format with Binary32 => 1065353216%N | Binary64 => 4607182418800017408%N end;
   exponent_mask format; N.lor (negative_zero format) (exponent_mask format);
   fixture_nan format; (fixture_nan format + 1)%N; 0%N; negative_zero format].

Example both_float_widths_cover_finite_infinite_nan_and_signed_zero_words : forall format,
  map (accepted_float_word fixture_nan format) (float_control_words format) = [true; true; true; true; false; true; true] /\
  Forall (fun raw => (raw < Wire.width_bound (float_width format))%N) (float_control_words format).
Proof.
  intros []; split.
  - reflexivity.
  - repeat (apply Forall_cons; [reflexivity|]). apply Forall_nil.
  - reflexivity.
  - repeat (apply Forall_cons; [reflexivity|]). apply Forall_nil.
Qed.

End RewriteCanonicalAtomPayloads.
