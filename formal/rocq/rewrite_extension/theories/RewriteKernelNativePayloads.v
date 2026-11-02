From Stdlib Require Import List Bool PeanoNat Lia NArith ZArith.
From IntegratedRewrite Require Import RewriteNativeLiteralTyping RewriteProjectionBytes.
Import ListNotations.
Module Native := RewriteNativeLiteralTyping.RewriteNativeLiteralTyping.
Module Bytes := RewriteProjectionBytes.RewriteProjectionBytes.
Module Codec := NativeReflectionCodec.NativeReflectionCodec.
Module S := RewriteNativeLiteralTyping.S.
Module P := RewriteNativeLiteralTyping.P.
Module K := RewriteNativeLiteralTyping.K.
Module View := RewriteNativeLiteralTyping.View.
Module T := RewriteNativeLiteralTyping.T.
Module F := RewriteNativeLiteralTyping.F.

Module RewriteKernelNativePayloads.

Definition ByteSequenceFits limit bytes := Bytes.Octets bytes /\ length bytes <= limit.

Definition PayloadRepresentable (utf8 : list nat -> bool) limit literal : Prop :=
  match literal with
  | S.StringLiteral bytes => ByteSequenceFits limit bytes /\ utf8 bytes = true
  | S.BytesLiteral bytes | S.BigIntegerLiteral bytes => ByteSequenceFits limit bytes
  | S.IntegerLiteral value => Codec.in_i128 value = true
  | S.FloatLiteral word => Bytes.WordFits 8 (N.of_nat word)
  | S.BooleanLiteral _ | S.UnitLiteral => True
  | S.BigRationalLiteral numerator denominator =>
      ByteSequenceFits limit numerator /\ ByteSequenceFits limit denominator
  | S.FixedPointLiteral unscaled scale => ByteSequenceFits limit unscaled /\ Bytes.U32Fits scale
  end.

Definition FiniteNativeAdmission utf8 limit carriers sort literal :=
  PayloadRepresentable utf8 limit literal /\ Native.NativeAdmission carriers sort literal.

Theorem finite_admission_retains_the_exact_carrier_canonicality_and_bounds :
  forall utf8 limit carriers sort literal,
  FiniteNativeAdmission utf8 limit carriers sort literal <->
  PayloadRepresentable utf8 limit literal /\
  carriers sort = Some (Native.literal_carrier literal) /\ Native.canonical_literal literal = true.
Proof.
  intros. split.
  - intros [Hfinite Hadmitted]. split; [exact Hfinite|].
    now apply Native.native_admission_preserves_the_exact_declared_carrier.
  - intros [Hfinite [Hcarrier Hcanonical]]. split; [exact Hfinite|].
    exists (Native.literal_carrier literal). split; [exact Hcarrier|].
    split; [reflexivity|exact Hcanonical].
Qed.

Theorem finite_admission_refuses_any_unrepresentable_payload : forall utf8 limit carriers sort literal,
  ~ PayloadRepresentable utf8 limit literal -> ~ FiniteNativeAdmission utf8 limit carriers sort literal.
Proof. intros utf8 limit carriers sort literal Hbad [Hfinite _]. contradiction. Qed.

Theorem finite_admission_refuses_unknown_or_wrong_carriers : forall utf8 limit carriers sort literal,
  carriers sort <> Some (Native.literal_carrier literal) ->
  ~ FiniteNativeAdmission utf8 limit carriers sort literal.
Proof.
  intros utf8 limit carriers sort literal Hwrong Hfinite.
  apply finite_admission_retains_the_exact_carrier_canonicality_and_bounds in Hfinite. tauto.
Qed.

Theorem string_and_byte_bounds_keep_utf8_admission_separate : forall utf8 limit bytes,
  PayloadRepresentable utf8 limit (S.StringLiteral bytes) <->
  PayloadRepresentable utf8 limit (S.BytesLiteral bytes) /\ utf8 bytes = true.
Proof. reflexivity. Qed.

Theorem every_byte_sequence_refuses_a_non_octet : forall limit bytes byte,
  In byte bytes -> 256 <= byte -> ~ ByteSequenceFits limit bytes.
Proof.
  intros limit bytes byte Hin Hlarge [Hoctets _].
  apply Forall_forall with (x := byte) in Hoctets; [lia|exact Hin].
Qed.

Theorem observed_sequence_limits_remain_separate_from_canonicality : forall limit bytes,
  limit < length bytes -> ~ ByteSequenceFits limit bytes.
Proof. intros limit bytes Hlarge [_ Hlength]. lia. Qed.

Definition MinimalSigned bytes : Prop :=
  match bytes with
  | [] => False
  | [_] => True
  | first :: second :: _ =>
      (first = 0 -> Nat.testbit second 7 = true) /\
      (first = 255 -> Nat.testbit second 7 = false)
  end.

Theorem the_existing_signed_byte_predicate_has_exact_minimal_sign_conditions : forall bytes,
  Native.canonical_signed_bytes bytes = true <-> MinimalSigned bytes.
Proof.
  intros [|first [|second rest]]; cbn [Native.canonical_signed_bytes MinimalSigned].
  - split; intros; [discriminate|contradiction].
  - tauto.
  - rewrite negb_true_iff, orb_false_iff.
    repeat rewrite andb_false_iff. rewrite negb_false_iff.
    repeat rewrite Nat.eqb_neq.
    destruct (Nat.eq_dec first 0), (Nat.eq_dec first 255); intuition congruence.
Qed.

Definition unsigned_fold bytes initial :=
  fold_left (fun value byte => (256 * value + Z.of_nat byte)%Z) bytes initial.

Lemma octet_folds_keep_exact_finite_bounds : forall bytes,
  Bytes.Octets bytes -> forall initial, (0 <= initial)%Z ->
  (0 <= unsigned_fold bytes initial < (initial + 1) * 256 ^ Z.of_nat (length bytes))%Z.
Proof.
  intros bytes Hoctets. induction Hoctets as [|byte bytes Hbyte Hbytes IH]; intros initial Hinitial.
  - change (0 <= initial < (initial + 1) * 1)%Z. lia.
  - unfold unsigned_fold in *. cbn [fold_left length].
    specialize (IH (256 * initial + Z.of_nat byte)%Z ltac:(lia)).
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    pose proof (Z.pow_pos_nonneg 256 (Z.of_nat (length bytes)) ltac:(lia) ltac:(lia)).
    nia.
Qed.

Lemma a_positive_octet_prefix_stays_positive : forall bytes,
  Bytes.Octets bytes -> forall initial, (0 < initial)%Z -> (0 < unsigned_fold bytes initial)%Z.
Proof.
  intros bytes Hoctets. induction Hoctets; intros initial Hpositive.
  - exact Hpositive.
  - apply IHHoctets. lia.
Qed.

Lemma an_octet_high_bit_is_exactly_its_unsigned_threshold : forall byte,
  byte < 256 -> (Nat.testbit byte 7 = false <-> byte < 128).
Proof.
  assert (Htable : Forall (fun byte => Nat.testbit byte 7 = Nat.leb 128 byte) (seq 0 256)).
  { vm_compute. repeat constructor. }
  intros byte Hbyte. apply Forall_forall with (x := byte) in Htable.
  - rewrite Htable. apply Nat.leb_gt.
  - apply in_seq. lia.
Qed.

Definition PositiveSign bytes :=
  match bytes with
  | [] => false
  | first :: _ => negb (Nat.testbit first 7) && negb (match bytes with [0] => true | _ => false end)
  end.

Lemma minimal_positive_sign_has_a_positive_unsigned_value : forall bytes,
  Bytes.Octets bytes -> Native.canonical_signed_bytes bytes = true ->
  PositiveSign bytes = true -> (0 < unsigned_fold bytes 0)%Z.
Proof.
  intros [|first [|second rest]] Hoctets Hcanonical Hpositive; try discriminate.
  - destruct first; cbn [PositiveSign] in Hpositive; try discriminate.
    change (0 < Z.of_nat (Datatypes.S first))%Z. lia.
  - inversion Hoctets as [|? ? Hfirst Htail]; subst.
    inversion Htail as [|? ? Hsecond Hrest]; subst.
    apply the_existing_signed_byte_predicate_has_exact_minimal_sign_conditions in Hcanonical.
    cbn [MinimalSigned] in Hcanonical.
    unfold unsigned_fold. cbn [fold_left].
    apply a_positive_octet_prefix_stays_positive; [exact Hrest|].
    destruct first as [|first]; [|lia].
    destruct Hcanonical as [Hzero _]. specialize (Hzero eq_refl).
    assert (128 <= second).
    { destruct (Nat.lt_ge_cases second 128); [|assumption].
      apply (proj2 (an_octet_high_bit_is_exactly_its_unsigned_threshold second Hsecond)) in H.
      congruence. }
    lia.
Qed.

Theorem canonical_denominator_sign_matches_a_strictly_positive_value : forall bytes,
  Bytes.Octets bytes -> Native.canonical_signed_bytes bytes = true ->
  (PositiveSign bytes = true <-> (0 < Native.signed_bytes_value bytes)%Z).
Proof.
  intros bytes Hoctets Hcanonical. split.
  - intros Hpositive.
    pose proof (minimal_positive_sign_has_a_positive_unsigned_value bytes Hoctets Hcanonical Hpositive) as Hvalue.
    destruct bytes as [|first rest]; [discriminate|].
    unfold PositiveSign in Hpositive. apply andb_true_iff in Hpositive.
    destruct Hpositive as [Hsign _]. apply negb_true_iff in Hsign.
    unfold Native.signed_bytes_value. rewrite Hsign. exact Hvalue.
  - intros Hvalue. destruct bytes as [|first rest]; [discriminate|].
    unfold Native.signed_bytes_value in Hvalue.
    destruct (Nat.testbit first 7) eqn:Hsign.
    + pose proof (octet_folds_keep_exact_finite_bounds (first :: rest) Hoctets 0 ltac:(lia)) as Hbound.
      unfold unsigned_fold in Hbound. lia.
    + unfold PositiveSign. rewrite Hsign. cbn [negb andb].
      destruct first as [|first], rest; cbn; try reflexivity.
      cbn in Hvalue. lia.
Qed.

Theorem rational_canonicality_retains_both_minimal_values_and_positive_reduced_denominator :
  forall numerator denominator,
  Bytes.Octets numerator -> Bytes.Octets denominator ->
  (Native.canonical_rational_bytes numerator denominator = true <->
   MinimalSigned numerator /\ MinimalSigned denominator /\
   (0 < Native.signed_bytes_value denominator)%Z /\
   Z.gcd (Native.signed_bytes_value numerator) (Native.signed_bytes_value denominator) = 1%Z).
Proof.
  intros numerator denominator Hnumerator Hdenominator.
  unfold Native.canonical_rational_bytes.
  fold (PositiveSign denominator).
  repeat rewrite andb_true_iff. rewrite Z.eqb_eq. split.
  - intros [[[Hnum Hden] Hpositive] Hgcd].
    pose proof (proj1 (canonical_denominator_sign_matches_a_strictly_positive_value
      denominator Hdenominator Hden) Hpositive) as Hvalue.
    apply the_existing_signed_byte_predicate_has_exact_minimal_sign_conditions in Hnum, Hden.
    auto.
  - intros [Hnum [Hden [Hvalue Hgcd]]].
    apply the_existing_signed_byte_predicate_has_exact_minimal_sign_conditions in Hnum, Hden.
    repeat split; try assumption.
    now apply (proj2 (canonical_denominator_sign_matches_a_strictly_positive_value
      denominator Hdenominator Hden)).
Qed.

Theorem finite_native_literals_supply_the_existing_closed_support :
  forall utf8 limit carriers operators identity sort literal,
  operators identity = Some (P.LiteralOperator sort literal) ->
  FiniteNativeAdmission utf8 limit carriers sort literal ->
  Native.native_literal_support carriers operators identity = Some [].
Proof.
  intros utf8 limit carriers operators identity sort literal Hoperator [_ Hadmitted].
  eapply Native.admitted_primitive_literals_have_closed_lexical_support; eassumption.
Qed.

Theorem exact_finite_literal_lookup_supplies_registered_typing_and_closed_support :
  forall utf8 limit carriers context environment scope identity sort literal,
  View.CheckedRegistry context -> NoDup (map F.binder_identity scope) ->
  View.context_operators context identity = Some (P.LiteralOperator sort literal) ->
  T.RegisteredSort (View.context_sorts context) sort ->
  (forall selected payload, View.context_literal_admitted context selected payload <->
    FiniteNativeAdmission utf8 limit carriers selected payload) ->
  FiniteNativeAdmission utf8 limit carriers sort literal ->
  View.ValueView context environment (K.LogicApplication identity []) (F.Atom identity) sort /\
  T.RegisteredTyped (View.context_sorts context) (View.node_contract context)
    (View.literal_sorts context) scope (F.Atom identity) sort /\
  Native.native_literal_support carriers (View.context_operators context) identity = Some [].
Proof.
  intros utf8 limit carriers context environment scope identity sort literal Hregistry Hscope
    Hoperator Hsort Hadmission Hfinite.
  assert (Hview : View.ValueView context environment (K.LogicApplication identity []) (F.Atom identity) sort).
  { eapply View.view_literal; [exact Hoperator|exact Hsort|]. now apply Hadmission. }
  split; [exact Hview|]. split.
  - eapply (proj1 (View.checked_value_view_derives_registered_typing
      context environment scope Hregistry Hscope)); exact Hview.
  - eapply finite_native_literals_supply_the_existing_closed_support; eassumption.
Qed.

Theorem exact_byte_transport_preserves_every_octet_payload : forall bytes,
  Bytes.Octets bytes ->
  map Ascii.nat_of_ascii (Bytes.octet_bytes bytes) = bytes.
Proof. apply Bytes.admitted_octet_bytes_recover_every_identity_element. Qed.

Theorem complete_literal_equality_retains_all_native_payload_fields :
  (forall first second, S.StringLiteral first = S.StringLiteral second -> first = second) /\
  (forall first second, S.BytesLiteral first = S.BytesLiteral second -> first = second) /\
  (forall first second, S.IntegerLiteral first = S.IntegerLiteral second -> first = second) /\
  (forall first second, S.BooleanLiteral first = S.BooleanLiteral second -> first = second) /\
  (forall first second, S.BigIntegerLiteral first = S.BigIntegerLiteral second -> first = second) /\
  (forall first second, S.FloatLiteral first = S.FloatLiteral second -> first = second) /\
  (forall n d n' d', S.BigRationalLiteral n d = S.BigRationalLiteral n' d' -> n = n' /\ d = d') /\
  (forall value scale value' scale', S.FixedPointLiteral value scale = S.FixedPointLiteral value' scale' ->
     value = value' /\ scale = scale').
Proof. repeat split; intros; congruence. Qed.

Theorem i128_representation_keeps_the_exact_signed_endpoints : forall utf8 limit value,
  PayloadRepresentable utf8 limit (S.IntegerLiteral value) <-> (-(2 ^ 127) <= value < 2 ^ 127)%Z.
Proof. intros. cbn [PayloadRepresentable]. unfold Codec.in_i128. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. tauto. Qed.

Example i128_endpoints_are_admitted_and_adjacent_overflows_are_refused : forall utf8 limit,
  PayloadRepresentable utf8 limit (S.IntegerLiteral (-(2 ^ 127))) /\
  PayloadRepresentable utf8 limit (S.IntegerLiteral (2 ^ 127 - 1)) /\
  ~ PayloadRepresentable utf8 limit (S.IntegerLiteral (-(2 ^ 127) - 1)) /\
  ~ PayloadRepresentable utf8 limit (S.IntegerLiteral (2 ^ 127)).
Proof. intros. cbn [PayloadRepresentable]. vm_compute. intuition discriminate. Qed.

Theorem raw_float_words_have_exact_u64_bounds_without_normalization : forall utf8 limit bits,
  PayloadRepresentable utf8 limit (S.FloatLiteral (N.to_nat bits)) <-> (bits < 18446744073709551616)%N.
Proof.
  intros. cbn [PayloadRepresentable]. unfold Bytes.WordFits.
  rewrite N2Nat.id. reflexivity.
Qed.

Theorem distinct_representable_raw_float_words_retain_distinct_payloads : forall utf8 limit first second,
  (first < 18446744073709551616)%N -> (second < 18446744073709551616)%N -> first <> second ->
  PayloadRepresentable utf8 limit (S.FloatLiteral (N.to_nat first)) /\
  PayloadRepresentable utf8 limit (S.FloatLiteral (N.to_nat second)) /\
  S.FloatLiteral (N.to_nat first) <> S.FloatLiteral (N.to_nat second).
Proof.
  intros. split; [now apply raw_float_words_have_exact_u64_bounds_without_normalization|].
  split; [now apply raw_float_words_have_exact_u64_bounds_without_normalization|].
  intros Hequal. injection Hequal as Hnat. apply H1. now apply N2Nat.inj.
Qed.

Example kernel_float_zero_signs_and_nan_payloads_remain_distinct : forall utf8 limit,
  S.FloatLiteral (N.to_nat 0) <> S.FloatLiteral (N.to_nat 9223372036854775808) /\
  S.FloatLiteral (N.to_nat 9221120237041090560) <> S.FloatLiteral (N.to_nat 9221120237041090561) /\
  PayloadRepresentable utf8 limit (S.FloatLiteral (N.to_nat 18446744073709551615)) /\
  ~ PayloadRepresentable utf8 limit (S.FloatLiteral (N.to_nat 18446744073709551616)).
Proof.
  intros. split.
  - exact (proj2 (proj2 (distinct_representable_raw_float_words_retain_distinct_payloads
      utf8 limit 0 9223372036854775808 ltac:(reflexivity) ltac:(reflexivity) ltac:(discriminate)))).
  - split.
    + exact (proj2 (proj2 (distinct_representable_raw_float_words_retain_distinct_payloads
        utf8 limit 9221120237041090560 9221120237041090561
        ltac:(reflexivity) ltac:(reflexivity) ltac:(discriminate)))).
    + split; rewrite raw_float_words_have_exact_u64_bounds_without_normalization.
      * reflexivity.
      * intros H. exact (N.lt_irrefl _ H).
Qed.

Theorem fixed_point_scale_bounds_are_independent_of_minimal_unscaled_bytes : forall utf8 limit bytes scale,
  PayloadRepresentable utf8 limit (S.FixedPointLiteral bytes (N.to_nat scale)) <->
  ByteSequenceFits limit bytes /\ (scale < 4294967296)%N.
Proof.
  intros. cbn [PayloadRepresentable]. unfold Bytes.U32Fits, Bytes.WordFits.
  rewrite N2Nat.id. reflexivity.
Qed.

Example fixed_point_scale_accepts_u32_maximum_and_refuses_the_next_value : forall utf8,
  PayloadRepresentable utf8 1 (S.FixedPointLiteral [1] (N.to_nat 4294967295)) /\
  ~ PayloadRepresentable utf8 1 (S.FixedPointLiteral [1] (N.to_nat 4294967296)).
Proof.
  intros. split; rewrite fixed_point_scale_bounds_are_independent_of_minimal_unscaled_bytes.
  - split; [split; [repeat constructor; lia|reflexivity]|reflexivity].
  - intros [_ H]. exact (N.lt_irrefl _ H).
Qed.

Definition fixture_utf8 bytes :=
  match bytes with [] | [195; 169] => true | _ => false end.

Definition fixture_carriers sort :=
  match sort with
  | 0 => Some Native.StringCarrier
  | 1 => Some Native.BytesCarrier
  | 2 => Some Native.IntegerCarrier
  | 3 => Some Native.FloatCarrier
  | 4 => Some Native.BooleanCarrier
  | 5 => Some Native.UnitCarrier
  | 6 => Some Native.RationalCarrier
  | 7 => Some Native.FixedPointCarrier
  | _ => None
  end.

Definition fixture_literals : list (nat * S.Literal) :=
  [(0, S.StringLiteral []); (0, S.StringLiteral [195; 169]);
   (1, S.BytesLiteral [255]); (2, S.IntegerLiteral 0); (3, S.FloatLiteral 0);
   (4, S.BooleanLiteral false); (4, S.BooleanLiteral true); (5, S.UnitLiteral);
   (2, S.BigIntegerLiteral [255]); (6, S.BigRationalLiteral [1] [2]);
   (7, S.FixedPointLiteral [1] 2)].

Example all_nine_kernel_variants_have_inhabited_finite_native_admission :
  Forall (fun row => FiniteNativeAdmission fixture_utf8 2 fixture_carriers (fst row) (snd row)) fixture_literals.
Proof.
  repeat (constructor; [apply finite_admission_retains_the_exact_carrier_canonicality_and_bounds|]);
    cbn [PayloadRepresentable ByteSequenceFits fixture_carriers Native.literal_carrier Native.canonical_literal];
    repeat split; try reflexivity; try (repeat constructor; lia).
Qed.

Example bytes_admission_does_not_grant_string_utf8_admission :
  PayloadRepresentable fixture_utf8 1 (S.BytesLiteral [255]) /\
  ~ PayloadRepresentable fixture_utf8 1 (S.StringLiteral [255]).
Proof. split; [split; [repeat constructor; lia|reflexivity]|intros [_ H]; discriminate]. Qed.

Example canonicality_does_not_supply_missing_octet_or_machine_bounds :
  Native.canonical_literal (S.BigIntegerLiteral [256]) = true /\
  ~ PayloadRepresentable fixture_utf8 1 (S.BigIntegerLiteral [256]) /\
  Native.canonical_literal (S.IntegerLiteral (2 ^ 127)) = true /\
  ~ PayloadRepresentable fixture_utf8 1 (S.IntegerLiteral (2 ^ 127)).
Proof.
  split; [reflexivity|]. split.
  - intros [H _]. inversion H; lia.
  - split; [reflexivity|]. rewrite i128_representation_keeps_the_exact_signed_endpoints. lia.
Qed.

Example minimal_signed_bytes_preserve_sign_extension_boundaries :
  map Native.canonical_signed_bytes [[0]; [127]; [0; 128]; [128]; [255]; [0; 1]; [255; 255]; []] =
  [true; true; true; true; true; false; false; false].
Proof. reflexivity. Qed.

Example rational_controls_preserve_order_reduction_and_positive_denominators :
  Native.canonical_rational_bytes [1] [2] = true /\
  Native.canonical_rational_bytes [2] [4] = false /\
  Native.canonical_rational_bytes [1] [0] = false /\
  Native.canonical_rational_bytes [1] [255] = false /\
  Native.canonical_rational_bytes [0] [1] = true /\
  S.BigRationalLiteral [1] [2] <> S.BigRationalLiteral [2] [1].
Proof. repeat split; try reflexivity; discriminate. Qed.

Example equal_carriers_do_not_collapse_distinct_literal_representations :
  Native.literal_carrier (S.IntegerLiteral 1) = Native.literal_carrier (S.BigIntegerLiteral [1]) /\
  S.IntegerLiteral 1 <> S.BigIntegerLiteral [1] /\
  Native.literal_carrier (S.StringLiteral []) = Native.literal_carrier (S.StringLiteral [195; 169]) /\
  S.StringLiteral [] <> S.StringLiteral [195; 169] /\
  S.StringLiteral [] <> S.BytesLiteral [] /\
  S.BytesLiteral [0] <> S.BytesLiteral [1] /\
  S.FixedPointLiteral [1] 0 <> S.FixedPointLiteral [1] 1.
Proof. repeat split; try reflexivity; discriminate. Qed.

Example the_old_support_observer_does_not_establish_finite_payload_bounds :
  Native.native_literal_support fixture_carriers (fun _ => Some (P.LiteralOperator 2 (S.BigIntegerLiteral [256]))) 0 = Some [] /\
  ~ FiniteNativeAdmission fixture_utf8 1 fixture_carriers 2 (S.BigIntegerLiteral [256]).
Proof.
  split; [reflexivity|]. intros [[Hoctets _] _]. inversion Hoctets; lia.
Qed.

Definition local_context owner utf8 limit carriers sort literal : View.SourceContext :=
  {| View.context_owner := owner;
     View.context_sorts := [(sort, RewriteNativeLiteralTyping.D.Syntax)];
     View.context_constructors := [];
     View.context_operators := fun identity =>
       if Nat.eqb identity 0 then Some (P.LiteralOperator sort literal) else None;
     View.context_literal_admitted := FiniteNativeAdmission utf8 limit carriers |}.

Theorem every_finite_native_payload_has_an_inhabited_local_typed_value_contract :
  forall owner utf8 limit carriers sort literal environment,
  FiniteNativeAdmission utf8 limit carriers sort literal ->
  let context := local_context owner utf8 limit carriers sort literal in
  View.ValueView context environment (K.LogicApplication 0 []) (F.Atom 0) sort /\
  T.RegisteredTyped (View.context_sorts context) (View.node_contract context)
    (View.literal_sorts context) [] (F.Atom 0) sort /\
  Native.native_literal_support carriers (View.context_operators context) 0 = Some [].
Proof.
  intros owner utf8 limit carriers sort literal environment Hfinite context.
  eapply (exact_finite_literal_lookup_supplies_registered_typing_and_closed_support
    utf8 limit carriers context environment [] 0 sort literal).
  - split; cbn; repeat constructor; intuition.
  - constructor.
  - reflexivity.
  - exists RewriteNativeLiteralTyping.D.Syntax.
    change (RewriteNativeLiteralTyping.D.lookup sort [(sort, RewriteNativeLiteralTyping.D.Syntax)] =
      Some RewriteNativeLiteralTyping.D.Syntax).
    unfold RewriteNativeLiteralTyping.D.lookup. cbn. now rewrite Nat.eqb_refl.
  - intros. reflexivity.
  - exact Hfinite.
Qed.

Example all_nine_finite_routes_inhabit_the_existing_value_view_and_typing_contract : forall owner environment,
  Forall (fun row =>
    let context := local_context owner fixture_utf8 2 fixture_carriers (fst row) (snd row) in
    View.ValueView context environment (K.LogicApplication 0 []) (F.Atom 0) (fst row) /\
    T.RegisteredTyped (View.context_sorts context) (View.node_contract context)
      (View.literal_sorts context) [] (F.Atom 0) (fst row) /\
    Native.native_literal_support fixture_carriers (View.context_operators context) 0 = Some []) fixture_literals.
Proof.
  intros. eapply Forall_impl; [|exact all_nine_kernel_variants_have_inhabited_finite_native_admission].
  intros [sort literal] Hfinite.
  now apply every_finite_native_payload_has_an_inhabited_local_typed_value_contract.
Qed.

End RewriteKernelNativePayloads.
