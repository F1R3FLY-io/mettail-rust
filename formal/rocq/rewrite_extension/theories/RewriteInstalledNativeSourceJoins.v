From Stdlib Require Import List Bool PeanoNat Lia Strings.String ZArith NArith.
From IntegratedRewrite Require Import RewriteGeneratedNativeDispatch RewriteCanonicalAtomPayloads
  RewriteKernelNativePayloads RewriteReflectedNativeSourceCalls.
Import ListNotations.
Module Native := RewriteNativeLiteralTyping.RewriteNativeLiteralTyping.
Module Dispatch := RewriteGeneratedNativeDispatch.RewriteGeneratedNativeDispatch.
Module Atom := RewriteCanonicalAtomPayloads.RewriteCanonicalAtomPayloads.
Module Payload := RewriteKernelNativePayloads.RewriteKernelNativePayloads.
Module Routes := RewriteReflectedNativeRoutes.RewriteReflectedNativeRoutes.
Module Calls := RewriteReflectedNativeSourceCalls.RewriteReflectedNativeSourceCalls.
Module Codec := NativeReflectionCodec.NativeReflectionCodec.
Module B := RewriteNativeLiteralTyping.B.
Module Q := RewriteNativeLiteralTyping.Q.
Module O := RewriteNativeLiteralTyping.O.
Module G := RewriteNativeLiteralTyping.G.
Module C := RewriteNativeLiteralTyping.C.
Module F := RewriteNativeLiteralTyping.F.
Module D := RewriteNativeLiteralTyping.D.
Module T := RewriteNativeLiteralTyping.T.
Module View := RewriteNativeLiteralTyping.View.
Module P := RewriteNativeLiteralTyping.P.
Module S := RewriteNativeLiteralTyping.S.
Module K := RewriteNativeLiteralTyping.K.
Module E := RewriteNativeLiteralTyping.E.

Module RewriteInstalledNativeSourceJoins.

Definition input_supported carrier literal :=
  match carrier, literal with
  | Native.StringCarrier, S.StringLiteral _
  | Native.IntegerCarrier, S.IntegerLiteral _
  | Native.BooleanCarrier, S.BooleanLiteral _ => true
  | _, _ => false
  end.

Inductive InputSelection :=
| ConstructorSelected (identity : nat)
| NativeSelected (literal : S.Literal)
| NativeRefused.

Definition select_input constructor (children : list nat) carrier decoded :=
  match constructor with
  | Some identity => ConstructorSelected identity
  | None => match children, carrier, decoded with
    | [], Some declared, Some literal =>
        if input_supported declared literal then NativeSelected literal else NativeRefused
    | _, _, _ => NativeRefused
    end
  end.

Theorem a_constructor_binding_precedes_every_native_input : forall identity children carrier decoded,
  select_input (Some identity) children carrier decoded = ConstructorSelected identity.
Proof. reflexivity. Qed.

Theorem a_native_input_selection_retains_the_exact_nullary_branch : forall constructor children carrier decoded literal,
  select_input constructor children carrier decoded = NativeSelected literal <->
  constructor = None /\ children = [] /\ decoded = Some literal /\
  exists declared, carrier = Some declared /\ input_supported declared literal = true.
Proof.
  intros constructor children carrier decoded literal. destruct constructor as [identity|].
  - cbn. split; [discriminate|intros [H _]; discriminate].
  - destruct children as [|child children], carrier as [declared|], decoded as [value|];
      cbn; try (split; [discriminate|intros [? [? [? [? [? ?]]]]]]; discriminate).
    destruct (input_supported declared value) eqn:Hsupported.
    + split; [intros H; injection H as <-; repeat split; eauto|].
      intros [_ [_ [H _]]]. injection H as <-. reflexivity.
    + split; [discriminate|]. intros [_ [_ [H [other [Hcarrier Hinput]]]]].
      injection H as <-. injection Hcarrier as <-. congruence.
Qed.

Theorem the_installed_input_match_has_exactly_three_payload_families : forall carrier literal,
  input_supported carrier literal = true ->
  carrier = Native.literal_carrier literal /\
  (exists bytes, literal = S.StringLiteral bytes) \/
  carrier = Native.literal_carrier literal /\
  ((exists value, literal = S.IntegerLiteral value) \/ (exists value, literal = S.BooleanLiteral value)).
Proof. intros carrier literal. destruct carrier, literal; cbn; intros H; try discriminate; eauto. Qed.

Theorem a_standalone_big_number_is_not_an_installed_input : forall carrier bytes numerator denominator scale,
  input_supported carrier (S.BigIntegerLiteral bytes) = false /\
  input_supported carrier (S.BigRationalLiteral numerator denominator) = false /\
  input_supported carrier (S.FixedPointLiteral bytes scale) = false.
Proof. intros []; repeat split; reflexivity. Qed.

Theorem i128_observation_is_the_exact_sixteen_byte_signed_bound : forall value,
  Codec.in_i128 value = true <-> Atom.SignedFits 15 value.
Proof.
  intros value. unfold Codec.in_i128, Atom.SignedFits.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. reflexivity.
Qed.

Definition projected_native_carrier := Native.projected_native_carrier.

Section Source.
Context {Source Category Variant Entry Grammar Bindings : Type}.
Variable categories : Source -> list Category.
Variable category_name : Category -> string.
Variable category_tag : Category -> nat.
Variable roster : Source -> Category -> list Variant.
Variable layout : Source -> Category -> list Entry.
Variable source_kind : Variant -> B.SourceKind.
Variable variant_label : Variant -> string.
Variable entry_variant : Entry -> Variant.
Variable constructor_tag : Entry -> nat.
Variable accepted_discriminant : Entry -> option nat.
Variable grammar_category : Source -> string -> option nat.
Variable production_lookup : Source -> string -> string -> option (nat * nat).
Variable generated_constructor : Source -> Category -> Entry -> option nat.
Variable qualified_label : Source -> Category -> Variant -> RewriteProducerBinding.B.Bytes.
Variable artifact_fields : Source -> Category -> Entry -> option (list Q.SchemaView).
Variable artifact_payload : Source -> Category -> Entry -> option (option nat).
Variable signature : Source -> list Q.SignatureRow.
Variable context : Source -> Q.ProjectionContext Grammar Bindings.
Variable nodes : Source -> list Q.SourceNode.
Variable codecs : Source -> G.CodecEnvironment.
Variable category_sort : Source -> O.CategorySorts.
Variable source_boolean : Source -> nat -> option bool.
Variable reflected_label : Source -> nat -> option string.
Variable reflected_children : Source -> nat -> list nat.
Variable reflected_owner : Source -> nat -> option S.SourceOwner.
Variable reflected_category : Source -> nat -> option nat.
Variable reflected_constructor : Source -> nat -> string -> option nat.
Variable installed_fingerprint : Source -> string.
Variable reflected_fingerprint : Source -> nat -> option string.
Variable value_context : Source -> View.SourceContext.
Variable installed_sort : Source -> nat -> option (string * E.AdmittedSortShape).
Variable carrier_view : Source -> nat -> option Native.LiteralCarrier.

Definition sort_carrier source := projected_native_carrier (installed_sort source) (carrier_view source).

Definition SelectedLiteralRow := @B.BoundRow Source Category Variant Entry
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload signature.


Context {NativeHandle : Type}.
Variable native_type_handle : Source -> Category -> option NativeHandle.
Variable collection_kind : Source -> Category -> option nat.
Variable native_ast : NativeHandle -> RewriteGeneratedNativeDispatch.Native.SourceType.
Variable compact_terminal : NativeHandle -> string.
Variable atom_schemas : Source -> nat -> option Atom.BuiltinSchema.
Variable source_string : Source -> nat -> option (list nat).
Variable source_integer : Source -> nat -> option Z.
Variable utf8 : list nat -> bool.
Variable payload_limit : nat.
Variable canonical_nan : Atom.FloatFormat -> N.

Definition SourceDispatch source category schema writer :=
  collection_kind source category = None /\
  exists handle, native_type_handle source category = Some handle /\
    Dispatch.schema_from_terminal (compact_terminal handle) = Some schema /\
    Dispatch.writer_from_source_type (native_ast handle) = writer.

Inductive SourcePayload source category root : S.Literal -> list nat -> Atom.BuiltinSchema -> Prop :=
| source_boolean_payload : forall value,
    SourceDispatch source category Dispatch.BooleanAtom Dispatch.BooleanByteWriter ->
    source_boolean source root = Some value ->
    SourcePayload source category root (S.BooleanLiteral value) (Native.boolean_bytes value) Atom.BooleanSchema
| source_string_payload : forall bytes,
    SourceDispatch source category Dispatch.Utf8Atom Dispatch.Utf8Writer ->
    source_string source root = Some bytes ->
    Payload.ByteSequenceFits payload_limit bytes -> utf8 bytes = true ->
    SourcePayload source category root (S.StringLiteral bytes) bytes Atom.Utf8Schema
| source_integer_payload : forall value,
    SourceDispatch source category (Dispatch.SignedAtom (Some 128)) (Dispatch.FixedIntegerWriter true 128) ->
    source_integer source root = Some value -> Codec.in_i128 value = true ->
    SourcePayload source category root (S.IntegerLiteral value)
      (Atom.le_bytes 16 (Atom.signed_word 15 value)) (Atom.SignedSchema (Some 128)).

Theorem source_dispatch_retains_one_actual_declaration_handle : forall source category schema writer,
  SourceDispatch source category schema writer ->
  Dispatch.source_schema (native_type_handle source) compact_terminal category = Some schema /\
  Dispatch.scalar_writer_observation (native_type_handle source) (collection_kind source) native_ast category = Some writer.
Proof.
  intros source category schema writer [Hscalar Hhandle].
  apply (proj2 (Dispatch.one_native_handle_supplies_both_exact_dispatch_observations
    (native_type_handle source) (collection_kind source) native_ast compact_terminal category schema writer Hscalar)).
  exact Hhandle.
Qed.

Theorem each_source_payload_has_exact_finite_native_representation : forall source category root literal bytes schema,
  SourcePayload source category root literal bytes schema ->
  Payload.PayloadRepresentable utf8 payload_limit literal /\
  Native.canonical_literal literal = true /\ input_supported (Native.literal_carrier literal) literal = true.
Proof. intros source category root literal bytes schema Hsource. destruct Hsource; cbn; auto. Qed.

Theorem each_source_payload_supplies_the_exact_atom_admission : forall source category root literal bytes schema tag,
  SourcePayload source category root literal bytes schema -> atom_schemas source tag = Some schema ->
  Atom.AtomAdmission canonical_nan (atom_schemas source) utf8 (C.scalar tag bytes).
Proof.
  intros source category root literal bytes schema tag Hsource Hschema.
  destruct Hsource as [value Hd Hv|bytes Hd Hv Hfits Hutf8|value Hd Hv Hrange].
  - eapply Atom.selected_schema_and_exact_payload_observations_supply_atom_admission;
      try exact Hschema; cbn; try exact I; destruct value; cbn; auto; repeat constructor; lia.
  - eapply Atom.selected_schema_and_exact_payload_observations_supply_atom_admission;
      [exact Hschema|exact I|exact I|exact (proj1 Hfits)|exact Hutf8].
  - exact (proj1 (Atom.selected_signed_schema_and_finite_source_value_supply_exact_atom_admission
      canonical_nan (atom_schemas source) utf8 tag 15 value Hschema ltac:(vm_compute; reflexivity)
      (proj1 (i128_observation_is_the_exact_sixteen_byte_signed_bound value) Hrange))).
Qed.

Record NativeSourceAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected : Prop := {
  native_source_row : SelectedLiteralRow source ci ordinal ri category variant entry row;
  native_same_signature : Q.context_signature (context source) = signature source;
  native_raw_role : source_kind variant = B.Literal;
  native_source_payload : SourcePayload source category root literal bytes schema;
  native_selected_schema : atom_schemas source tag = Some schema;
  native_schema_payload : Q.signature_payload_schema row = Some tag;
  native_complete_schema : Q.signature_fields row = [];
  native_source_node : nth_error (nodes source) root = Some canonical_source;
  native_source_index : fst canonical_source = ri;
  native_selected_row : Q.SelectedProjectionRow (context source) ri row projection;
  native_header : Q.HeaderMatches row (C.node_op (snd canonical_source));
  native_exact_payload : C.core_payload (C.node_op (snd canonical_source)) = Some (C.scalar tag bytes);
  native_complete_fields : C.node_fields (snd canonical_source) = [];
  native_installed_codec : exists codec, codecs source tag = Some codec /\ G.codec_encode codec coefficient = Some bytes;
  native_whole_decode : G.decode_typed_node (codecs source) (RewriteFieldOccurrences.Readback.selected_layout row)
    (snd canonical_source) = Some (G.typed_node (G.typed_op (G.layout_category (Q.signature_layout row))
      (G.layout_constructor (Q.signature_layout row)) (G.layout_discriminant (Q.signature_layout row))
      (Some coefficient)) []);
  native_reflected_label : reflected_label source root = Some label;
  native_reflected_nullary : reflected_children source root = [];
  native_reflected_owner : reflected_owner source root = Some owner;
  native_reflected_category : reflected_category source root = Some (G.layout_category (Q.signature_layout row));
  native_branch : reflected_constructor source expected label = None;
  native_reflected_fingerprint : reflected_fingerprint source root = Some (installed_fingerprint source);
  native_owner : owner = View.context_owner (value_context source);
  native_registry : View.CheckedRegistry (value_context source);
  native_nominal_sort : category_sort source (G.layout_category (Q.signature_layout row)) = Some expected;
  native_syntax_sort : D.lookup expected (View.context_sorts (value_context source)) = Some D.Syntax;
  native_named_installed_sort : exists carrier_tag,
    installed_sort source expected = Some (category_name category, E.SyntaxShape (Some carrier_tag)) /\
    carrier_view source carrier_tag = Some (Native.literal_carrier literal);
  native_context_admission : forall sort payload,
    View.context_literal_admitted (value_context source) sort payload <-> Native.NativeAdmission (sort_carrier source) sort payload;
  native_exact_operator : View.context_operators (value_context source) operator = Some (P.LiteralOperator expected literal)
}.

Definition NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected :=
  NativeSourceAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected /\ Routes.DecodedLabelAt utf8 literal label.

Theorem the_actual_decoder_call_supplies_the_exact_reflected_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected bounds raw_parse before attempts after,
  NativeSourceAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected ->
  Calls.NativeCallObserved bounds utf8 raw_parse (Calls.Decode label) before attempts after (Calls.Decoded (Some literal)) ->
  NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros. split; [assumption|].
  eapply Calls.successful_native_decoding_derives_the_exact_six_route_value; eassumption.
Qed.

Theorem the_same_installed_sort_row_derives_finite_native_admission :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected ->
  Payload.FiniteNativeAdmission utf8 payload_limit (sort_carrier source) expected literal.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hjoin.
  destruct Hjoin as [Hjoin Hdecoded]. destruct Hjoin. destruct native_named_installed_sort0 as [carrier_tag [Hsort Hcarrier]].
  destruct (each_source_payload_has_exact_finite_native_representation _ _ _ _ _ _ native_source_payload0)
    as [Hfinite [Hcanonical Hinput]].
  split; [exact Hfinite|]. exists (Native.literal_carrier literal). split.
  - unfold sort_carrier, projected_native_carrier, Native.projected_native_carrier. now rewrite Hsort.
  - split; [reflexivity|exact Hcanonical].
Qed.

Theorem the_exact_source_join_derives_its_owner_bound_literal_view :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected environment,
  NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected ->
  View.SourceValueView (value_context source) owner environment (K.LogicApplication operator []) (F.Atom operator) expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected environment Hjoin.
  pose proof (the_same_installed_sort_row_derives_finite_native_admission _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hjoin)
    as [_ Hadmission].
  destruct Hjoin as [Hjoin Hdecoded]. destruct Hjoin. split; [assumption|]. split; [assumption|].
  eapply View.view_literal; [eassumption|exists D.Syntax; eassumption|].
  now apply native_context_admission0.
Qed.

Theorem the_exact_source_join_derives_registered_typing_and_closed_support :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected (environment : S.Environment) scope,
  NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected ->
  NoDup (map F.binder_identity scope) ->
  T.RegisteredTyped (View.context_sorts (value_context source)) (View.node_contract (value_context source))
    (View.literal_sorts (value_context source)) scope (F.Atom operator) expected /\
  Native.native_literal_support (sort_carrier source) (View.context_operators (value_context source)) operator = Some [].
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected environment scope Hjoin Hscope.
  pose proof (the_exact_source_join_derives_its_owner_bound_literal_view _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ environment Hjoin) as Hview.
  pose proof (the_same_installed_sort_row_derives_finite_native_admission _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hjoin) as Hfinite.
  split.
  - exact (View.owner_checked_value_view_has_one_registered_result _ _ _ _ _ _ _ Hview Hscope).
  - destruct Hjoin as [Hjoin Hdecoded]. destruct Hjoin. eapply Payload.finite_native_literals_supply_the_existing_closed_support; eassumption.
Qed.

Theorem the_source_join_keeps_the_full_scalar_reflected_value_and_operator :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected ->
  C.core_payload (C.node_op (snd canonical_source)) = Some (C.scalar tag bytes) /\
  Atom.AtomAdmission canonical_nan (atom_schemas source) utf8 (C.scalar tag bytes) /\
  Routes.DecodedLabelAt utf8 literal label /\
  View.context_operators (value_context source) operator = Some (P.LiteralOperator expected literal).
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hjoin.
  destruct Hjoin as [Hjoin Hdecoded]. destruct Hjoin. repeat split; try assumption.
  eapply each_source_payload_supplies_the_exact_atom_admission; eassumption.
Qed.


Theorem the_source_codec_retains_its_arbitrary_coefficient_and_exact_tag :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected ->
  G.decode_coefficient (codecs source) (Some tag) (Some (C.scalar tag bytes)) = Some (Some coefficient).
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected [Hjoin Hdecoded].
  destruct Hjoin. destruct native_installed_codec0 as [codec [Hcodec Hencode]].
  cbn. rewrite Nat.eqb_refl, Hcodec. cbn.
  now rewrite (G.codec_decode_encode codec coefficient Hencode).
Qed.


Theorem the_exact_source_join_selects_the_actual_installed_native_branch :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected ->
  select_input (reflected_constructor source expected label) (reflected_children source root)
    (sort_carrier source expected) (Some literal) = NativeSelected literal.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hjoin.
  pose proof (the_same_installed_sort_row_derives_finite_native_admission _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hjoin) as Hfinite.
  apply Payload.finite_admission_retains_the_exact_carrier_canonicality_and_bounds in Hfinite.
  destruct Hfinite as [_ [Hcarrier _]].
  destruct Hjoin as [Hjoin Hdecoded]. destruct Hjoin.
  destruct (each_source_payload_has_exact_finite_native_representation _ _ _ _ _ _ native_source_payload0) as [_ [_ Hinput]].
  unfold select_input. rewrite native_branch0, native_reflected_nullary0, Hcarrier. now rewrite Hinput.
Qed.


Theorem one_owner_operator_retains_the_complete_literal :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected other_sort other,
  NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected ->
  View.context_operators (value_context source) operator = Some (P.LiteralOperator other_sort other) ->
  other_sort = expected /\ other = literal.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected other_sort other [Hjoin Hdecoded] Hother.
  destruct Hjoin. split; congruence.
Qed.


Theorem a_literal_source_view_has_no_semantic_children :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected environment children viewed result,
  NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected ->
  View.ValueView (value_context source) environment (K.LogicApplication operator children) viewed result ->
  children = [] /\ viewed = F.Atom operator /\ result = expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected environment children viewed result [Hjoin Hdecoded] Hview.
  destruct Hjoin.
  pose proof (View.a_literal_view_retains_the_exact_carrier_payload_and_empty_children
    (value_context source) environment operator expected literal children viewed result native_exact_operator0 Hview) as Hexact.
  tauto.
Qed.


Theorem a_changed_source_root_observation_refuses_the_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  nth_error (nodes source) root <> Some canonical_source -> ~ NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hbad [Hjoin Hdecoded]. destruct Hjoin.  congruence.
Qed.


Theorem a_changed_source_row_index_refuses_the_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  fst canonical_source <> ri -> ~ NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hbad [Hjoin Hdecoded]. destruct Hjoin.  congruence.
Qed.


Theorem an_ordinary_source_role_cannot_supply_the_native_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  source_kind variant <> B.Literal -> ~ NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hbad [Hjoin Hdecoded]. destruct Hjoin.  congruence.
Qed.


Theorem a_changed_full_scalar_payload_refuses_the_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  C.core_payload (C.node_op (snd canonical_source)) <> Some (C.scalar tag bytes) -> ~ NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hbad [Hjoin Hdecoded]. destruct Hjoin.  congruence.
Qed.


Theorem a_changed_scalar_schema_refuses_the_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  atom_schemas source tag <> Some schema -> ~ NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hbad [Hjoin Hdecoded]. destruct Hjoin.  congruence.
Qed.


Theorem a_changed_reflected_category_refuses_the_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  reflected_category source root <> Some (G.layout_category (Q.signature_layout row)) -> ~ NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hbad [Hjoin Hdecoded]. destruct Hjoin.  congruence.
Qed.


Theorem a_foreign_reflected_fingerprint_refuses_the_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  reflected_fingerprint source root <> Some (installed_fingerprint source) -> ~ NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hbad [Hjoin Hdecoded]. destruct Hjoin.  congruence.
Qed.


Theorem a_foreign_reflected_owner_refuses_the_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  reflected_owner source root <> Some (View.context_owner (value_context source)) -> ~ NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hbad [Hjoin Hdecoded]. destruct Hjoin.  congruence.
Qed.


Theorem a_changed_nominal_sort_refuses_the_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  category_sort source (G.layout_category (Q.signature_layout row)) <> Some expected -> ~ NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hbad [Hjoin Hdecoded]. destruct Hjoin.  congruence.
Qed.


Theorem nonempty_reflected_children_refuse_the_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  reflected_children source root <> [] -> ~ NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hbad [Hjoin Hdecoded]. destruct Hjoin.  congruence.
Qed.


Theorem a_missing_scalar_codec_refuses_the_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  codecs source tag = None -> ~ NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hbad [Hjoin Hdecoded]. destruct Hjoin. destruct native_installed_codec0 as [codec [Hcodec Hencode]]. congruence.
Qed.


Theorem a_present_constructor_binding_refuses_the_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  reflected_constructor source expected label <> None -> ~ NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hbad [Hjoin Hdecoded]. destruct Hjoin.  congruence.
Qed.


Theorem a_wrong_native_carrier_refuses_the_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  sort_carrier source expected <> Some (Native.literal_carrier literal) -> ~ NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hbad Hjoin.
  pose proof (the_same_installed_sort_row_derives_finite_native_admission _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hjoin) as Hfinite.
  apply Payload.finite_admission_retains_the_exact_carrier_canonicality_and_bounds in Hfinite. tauto.
Qed.


Theorem an_unrepresentable_full_payload_refuses_the_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected,
  ~ Payload.PayloadRepresentable utf8 payload_limit literal -> ~ NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected Hbad Hjoin.
  pose proof (the_same_installed_sort_row_derives_finite_native_admission _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hjoin) as [Hfinite _].
  contradiction.
Qed.


Theorem one_source_root_cannot_change_its_full_literal_or_owner :
  forall source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected other_tag other_coefficient other_literal other_bytes other_schema other_label other_owner other_operator,
  NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected ->
  NativeLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    other_tag other_coefficient other_literal other_bytes other_schema other_label other_owner other_operator expected ->
  literal = other_literal /\ owner = other_owner /\ bytes = other_bytes.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source
    tag coefficient literal bytes schema label owner operator expected other_tag other_coefficient other_literal other_bytes other_schema other_label other_owner other_operator [Hjoin Hdecoded] [Hother Hother_decoded].
  destruct Hjoin. destruct Hother.
  assert (label = other_label) by congruence. subst other_label.
  split.
  - eapply Routes.successful_label_decoding_is_unique; eassumption.
  - split; congruence.
Qed.

End Source.


Definition output_supported literal :=
  match Routes.literal_route literal with Some _ => true | None => false end.

Theorem the_installed_output_has_exactly_the_six_native_codec_routes : forall literal,
  output_supported literal = true <-> Routes.SupportedRoute literal.
Proof.
  intros literal. unfold output_supported, Routes.SupportedRoute.
  destruct (Routes.literal_route literal) as [route|] eqn:Hroute.
  - split; intros; [eauto|reflexivity].
  - split; [discriminate|intros [route H]; discriminate].
Qed.

Definition kernel_literal_controls :=
  [S.StringLiteral []; S.BytesLiteral []; S.IntegerLiteral 0;
   S.BigIntegerLiteral [0]; S.BigRationalLiteral [0] [1]; S.FixedPointLiteral [0] 0;
   S.FloatLiteral 0; S.BooleanLiteral false; S.UnitLiteral].

Example all_nine_kernel_literal_families_keep_their_actual_input_and_output_routes :
  map (fun literal => (input_supported (Native.literal_carrier literal) literal, output_supported literal))
    kernel_literal_controls =
  [(true, true); (false, false); (true, true); (false, true); (false, true);
   (false, true); (false, false); (true, true); (false, false)].
Proof. reflexivity. Qed.

Theorem all_generated_schema_spellings_keep_the_existing_writer_matrix :
  map (fun row => Dispatch.writer_from_path_terminal (fst row)) Dispatch.schema_rows = Dispatch.expected_writer_rows.
Proof. apply Dispatch.all_generated_schema_names_retain_their_actual_writer_dispatch. Qed.

Example both_boolean_values_take_the_same_native_input_route :
  forall value, select_input None [] (Some Native.BooleanCarrier) (Some (S.BooleanLiteral value)) =
    NativeSelected (S.BooleanLiteral value).
Proof. reflexivity. Qed.

Example constructor_precedence_and_nonnullary_refusal_are_distinct :
  select_input (Some 99) [0] (Some Native.StringCarrier) (Some (S.StringLiteral [])) = ConstructorSelected 99 /\
  select_input None [0] (Some Native.StringCarrier) (Some (S.StringLiteral [])) = NativeRefused.
Proof. split; reflexivity. Qed.

Example bigint_carrier_agreement_does_not_enable_an_installed_input :
  Native.literal_carrier (S.BigIntegerLiteral [1]) = Native.IntegerCarrier /\
  select_input None [] (Some Native.IntegerCarrier) (Some (S.BigIntegerLiteral [1])) = NativeRefused.
Proof. split; reflexivity. Qed.

Theorem i128_controls_cover_negative_one_zero_both_endpoints_and_adjacent_overflows :
  Forall (fun value => Codec.in_i128 value = true)
    [(-1)%Z; 0%Z; (-170141183460469231731687303715884105728)%Z; 170141183460469231731687303715884105727%Z] /\
  Codec.in_i128 (-170141183460469231731687303715884105729)%Z = false /\
  Codec.in_i128 170141183460469231731687303715884105728%Z = false.
Proof.
  split.
  - constructor; [reflexivity|]. constructor; [reflexivity|].
    constructor; [reflexivity|]. constructor; [reflexivity|constructor].
  - split; reflexivity.
Qed.

Theorem exact_i128_source_payloads_retain_all_sixteen_bytes_and_the_complete_value : forall value,
  Codec.in_i128 value = true ->
  List.length (Atom.le_bytes 16 (Atom.signed_word 15 value)) = 16 /\
  Atom.read_le 16 (Atom.le_bytes 16 (Atom.signed_word 15 value)) = Some (Atom.signed_word 15 value) /\
  Atom.signed_value 15 (Atom.signed_word 15 value) = value.
Proof.
  intros value Hvalue. apply i128_observation_is_the_exact_sixteen_byte_signed_bound in Hvalue.
  split; [apply Atom.little_endian_bytes_have_the_exact_declared_width|].
  now apply Atom.signed_little_endian_payloads_round_trip_without_loss.
Qed.

Theorem generated_i128_payload_equality_retains_full_signed_value : forall first second,
  Codec.in_i128 first = true -> Codec.in_i128 second = true ->
  Atom.le_bytes 16 (Atom.signed_word 15 first) = Atom.le_bytes 16 (Atom.signed_word 15 second) ->
  first = second.
Proof.
  intros first second Hfirst Hsecond Hbytes.
  apply i128_observation_is_the_exact_sixteen_byte_signed_bound in Hfirst, Hsecond.
  eapply Atom.signed_payload_identity_preserves_the_complete_integer; eassumption.
Qed.


Module Args := RewriteConstructorArguments.RewriteConstructorArguments.
Module U := RewriteConstructorArguments.U.
Module NativeType := RewriteGeneratedNativeDispatch.Native.
Import Args.

Definition fixture_encode (payload : list nat) coefficient selected :=
  if Nat.eqb selected coefficient then Some payload else None.
Definition fixture_decode payload (coefficient : nat) selected :=
  if list_eq_dec Nat.eq_dec selected payload then Some coefficient else None.

Lemma fixture_codec_recovers_every_encoded_coefficient : forall payload coefficient selected bytes,
  fixture_encode payload coefficient selected = Some bytes ->
  fixture_decode payload coefficient bytes = Some selected.
Proof.
  intros payload coefficient selected bytes H. unfold fixture_encode in H.
  destruct (Nat.eqb selected coefficient) eqn:Hequal; [|discriminate].
  apply Nat.eqb_eq in Hequal. subst selected. injection H as <-.
  unfold fixture_decode. destruct (list_eq_dec Nat.eq_dec payload payload); congruence.
Qed.

Lemma fixture_codec_reencodes_every_decoded_payload : forall payload coefficient selected value,
  fixture_decode payload coefficient selected = Some value ->
  fixture_encode payload coefficient value = Some selected.
Proof.
  intros payload coefficient selected value H. unfold fixture_decode in H.
  destruct (list_eq_dec Nat.eq_dec selected payload); [subst selected|discriminate].
  injection H as <-. unfold fixture_encode. now rewrite Nat.eqb_refl.
Qed.

Definition fixture_codec payload coefficient := G.exact_codec
  (fixture_encode payload coefficient) (fixture_decode payload coefficient)
  (fixture_codec_recovers_every_encoded_coefficient payload coefficient)
  (fixture_codec_reencodes_every_decoded_payload payload coefficient).

Definition fixture_codecs payload coefficient schema :=
  if Nat.eqb schema 0 then Some (fixture_codec payload coefficient) else None.
Definition fixture_boolean literal (_ : unit) root :=
  if Nat.eqb root 1 then match literal with S.BooleanLiteral value => Some value | _ => None end else None.
Definition fixture_string literal (_ : unit) root :=
  if Nat.eqb root 1 then match literal with S.StringLiteral bytes => Some bytes | _ => None end else None.
Definition fixture_integer literal (_ : unit) root :=
  if Nat.eqb root 1 then match literal with S.IntegerLiteral value => Some value | _ => None end else None.
Definition fixture_label literal :=
  match Routes.literal_route literal with
  | Some route => String.append (Routes.route_prefix route) (Routes.label_payload literal)
  | None => EmptyString
  end.
Definition fixture_ast terminal (_ : unit) := NativeType.SourcePath None false
  [{| NativeType.ident_spelling := terminal; NativeType.unobserved_arguments := 0 |}].
Definition fixture_handle (_ : unit) category := if Nat.eqb category 0 then Some tt else None.
Definition fixture_carrier_view literal tag :=
  if Nat.eqb tag 0 then Some (Native.literal_carrier literal) else None.
Definition fixture_carriers literal := Native.projected_native_carrier Native.native_fixture_installed_sort (fixture_carrier_view literal).
Definition fixture_context literal := View.Build_SourceContext Native.native_fixture_owner composed_sorts
  [(99, ([20; 30], 10))]
  (fun operator => if Nat.eqb operator 61 then Some (P.LiteralOperator 10 literal) else None)
  (Native.NativeAdmission (fixture_carriers literal)).

Definition FixturePayload utf8 limit literal payload schema terminal :=
  @SourcePayload unit nat (fixture_boolean literal) unit fixture_handle (fun _ _ => None)
    (fixture_ast terminal) (fun _ => terminal) (fixture_string literal) (fixture_integer literal)
    utf8 limit tt 0 1 literal payload schema.

Definition FixtureAt utf8 limit literal payload schema terminal coefficient :=
  @NativeLiteralAt unit nat nat nat unit unit
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => composed_signature) (fun _ => composed_context)
  (fun _ => Native.literal_body_nodes payload) (fun _ => fixture_codecs payload coefficient)
  composed_category_sort (fixture_boolean literal)
  (fun _ root => if Nat.eqb root 1 then Some (fixture_label literal) else None)
  (fun _ _ => []) (fun _ root => if Nat.eqb root 1 then Some Native.native_fixture_owner else None)
  (fun _ root => if Nat.eqb root 1 then Some 7 else None) Native.native_fixture_constructor
  (fun _ => "fixture"%string) (fun _ root => if Nat.eqb root 1 then Some "fixture"%string else None)
  (fun _ => fixture_context literal) (fun _ => Native.native_fixture_installed_sort)
  (fun _ => fixture_carrier_view literal)
  unit fixture_handle (fun _ _ => None) (fixture_ast terminal) (fun _ => terminal)
  (fun _ tag => if Nat.eqb tag 0 then Some schema else None)
  (fixture_string literal) (fixture_integer literal) utf8 limit
  tt 0 3 2 0 3 3 (B.fixture_row 3) (U.fixture_projection 3)
  1 (2, Native.literal_body_node payload) 0 coefficient literal payload schema (fixture_label literal)
  Native.native_fixture_owner 61 10.

Lemma a_fixture_native_label_has_no_ordinary_constructor_binding : forall literal,
  Native.native_fixture_constructor tt 10 (fixture_label literal) = None.
Proof. intros literal. destruct literal; reflexivity. Qed.

Theorem the_complete_fixture_retains_an_arbitrary_exact_codec_coefficient :
  forall utf8 limit literal payload schema terminal coefficient,
  FixturePayload utf8 limit literal payload schema terminal ->
  Routes.DecodedLabelAt utf8 literal (fixture_label literal) ->
  FixtureAt utf8 limit literal payload schema terminal coefficient.
Proof.
  intros utf8 limit literal payload schema terminal coefficient Hpayload Hdecoded.
  split; [|exact Hdecoded]. constructor; try reflexivity.
  - constructor; try reflexivity; try discriminate. split; reflexivity.
  - exact Hpayload.
  - apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ composed_rows_are_completely_checked)).
    reflexivity.
  - repeat split; reflexivity.
  - exists (fixture_codec payload coefficient). split; [reflexivity|].
    unfold fixture_codec, fixture_encode. cbn. now rewrite Nat.eqb_refl.
  - apply G.typed_node_round_trip.
    unfold G.encode_typed_node, G.adapt_typed_node. cbn.
    unfold fixture_encode. rewrite Nat.eqb_refl. reflexivity.
  - apply a_fixture_native_label_has_no_ordinary_constructor_binding.
  - split; cbn; repeat constructor; cbn; intuition discriminate.
  - exists 0. split; reflexivity.
Qed.

Theorem every_finite_canonical_native_fixture_has_its_exact_reflected_label : forall utf8 limit literal,
  Routes.SupportedRoute literal -> Payload.PayloadRepresentable utf8 limit literal ->
  Native.canonical_literal literal = true -> Routes.DecodedLabelAt utf8 literal (fixture_label literal).
Proof.
  intros utf8 limit literal [route Hroute] Hfinite Hcanonical.
  apply Routes.encoded_and_decoded_labels_have_the_same_complete_value. split.
  - split; [exists route; exact Hroute|]. split; [exists limit; exact Hfinite|exact Hcanonical].
  - exists route. split; [exact Hroute|]. unfold fixture_label. now rewrite Hroute.
Qed.

Theorem the_actual_string_source_supplies_complete_empty_and_nonempty_joins : forall utf8 limit bytes coefficient,
  Payload.ByteSequenceFits limit bytes -> utf8 bytes = true ->
  FixtureAt utf8 limit (S.StringLiteral bytes) bytes Atom.Utf8Schema "String"%string coefficient.
Proof.
  intros utf8 limit bytes coefficient Hfits Hutf8.
  apply the_complete_fixture_retains_an_arbitrary_exact_codec_coefficient.
  - constructor.
    + split; [reflexivity|]. exists tt. repeat split; reflexivity.
    + reflexivity.
    + exact Hfits.
    + exact Hutf8.
  - eapply every_finite_canonical_native_fixture_has_its_exact_reflected_label with (limit := limit).
    + exists Routes.TextRoute. reflexivity.
    + split; assumption.
    + reflexivity.
Qed.

Theorem the_actual_i128_source_supplies_complete_finite_joins : forall utf8 limit value coefficient,
  Codec.in_i128 value = true ->
  FixtureAt utf8 limit (S.IntegerLiteral value) (Atom.le_bytes 16 (Atom.signed_word 15 value))
    (Atom.SignedSchema (Some 128)) "i128"%string coefficient.
Proof.
  intros utf8 limit value coefficient Hvalue.
  apply the_complete_fixture_retains_an_arbitrary_exact_codec_coefficient.
  - constructor.
    + split; [reflexivity|]. exists tt. repeat split; reflexivity.
    + reflexivity.
    + exact Hvalue.
  - eapply every_finite_canonical_native_fixture_has_its_exact_reflected_label with (limit := limit).
    + exists Routes.IntegerRoute. reflexivity.
    + exact Hvalue.
    + reflexivity.
Qed.

Theorem the_actual_boolean_source_supplies_both_complete_joins : forall utf8 limit value coefficient,
  FixtureAt utf8 limit (S.BooleanLiteral value) (Native.boolean_bytes value)
    Atom.BooleanSchema "bool"%string coefficient.
Proof.
  intros utf8 limit value coefficient.
  apply the_complete_fixture_retains_an_arbitrary_exact_codec_coefficient.
  - constructor.
    + split; [reflexivity|]. exists tt. repeat split; reflexivity.
    + reflexivity.
  - eapply every_finite_canonical_native_fixture_has_its_exact_reflected_label with (limit := limit).
    + exists Routes.BooleanRoute. reflexivity.
    + exact I.
    + reflexivity.
Qed.


Inductive StringFixtureInterpretation utf8 limit bytes coefficient : list O.Frame -> nat -> F.Value -> nat -> Prop :=
| string_fixture_name :
    Native.LiteralBodyVariableAt bytes (fixture_codecs bytes coefficient) tt 1 0 7 1 2 102
      composed_name_row composed_name_projection 0 (7, composed_name_node)
      (C.BoundVariable 0 0) (F.binding 20 20) 20 (O.scope_limits 8 8) 8 composed_frames [] (fun _ => None) ->
    StringFixtureInterpretation utf8 limit bytes coefficient composed_frames 0 (F.Bound (F.binding 20 20)) 20
| string_fixture_literal : forall frames,
    FixtureAt utf8 limit (S.StringLiteral bytes) bytes Atom.Utf8Schema "String"%string coefficient ->
    NoDup (map F.binder_identity (O.lexical_scope frames [])) ->
    StringFixtureInterpretation utf8 limit bytes coefficient frames 1 (F.Atom 61) 10.

Lemma the_actual_string_fixture_children_derive_registered_typing :
  forall utf8 limit bytes coefficient frames root value expected,
  StringFixtureInterpretation utf8 limit bytes coefficient frames root value expected ->
  T.RegisteredTyped composed_sorts (View.node_contract (fixture_context (S.StringLiteral bytes)))
    (View.literal_sorts (fixture_context (S.StringLiteral bytes))) (O.lexical_scope frames []) value expected.
Proof.
  intros utf8 limit bytes coefficient frames root value expected Hinterpreted. destruct Hinterpreted.
  - eapply U.a_source_variable_retains_its_actual_reference_field_and_registered_sort in H.
    exact (proj2 (proj2 H)).
  - eapply the_exact_source_join_derives_registered_typing_and_closed_support
      with (scope := O.lexical_scope frames []) in H; [exact (proj1 H)|exact []|exact H0].
Qed.

Theorem the_complete_source_constructor_accepts_its_actual_string_body : forall utf8 limit bytes coefficient,
  Payload.ByteSequenceFits limit bytes -> utf8 bytes = true ->
  Native.LiteralBodyConstructorAt bytes (fixture_codecs bytes coefficient)
    tt 0 0 0 0 0 0 (B.fixture_row 0) (U.fixture_projection 0) B.fixture_installed_binding
    2 (0, composed_ordinary_node) composed_leaves composed_slots Native.native_fixture_values
    (map (@Some F.Value) Native.native_fixture_values) (G.typed_op 7 41 0 None)
    [G.TypedChild 0; G.TypedScope 8 1 1] (O.scope_limits 8 8) composed_frames []
    (StringFixtureInterpretation utf8 limit bytes coefficient).
Proof.
  intros utf8 limit bytes coefficient Hfits Hutf8.
  apply Native.the_complete_constructor_accepts_exact_literal_body_observations.
  - apply string_fixture_name. apply Native.literal_body_name_uses_the_actual_name_producer.
  - apply string_fixture_literal.
    + apply the_actual_string_source_supplies_complete_empty_and_nonempty_joins; assumption.
    + change (NoDup [30; 20; 10]). repeat constructor; cbn; intuition discriminate.
Qed.

Theorem the_actual_parent_derives_typing_and_complete_readback_from_the_string_children :
  forall utf8 limit bytes coefficient,
  Payload.ByteSequenceFits limit bytes -> utf8 bytes = true ->
  T.RegisteredTyped composed_sorts (T.ConstructorNodeContract [(99, ([20; 30], 10))])
    (View.literal_sorts (fixture_context (S.StringLiteral bytes)))
    (O.lexical_scope composed_frames []) (F.Node 99 Native.native_fixture_values) 10 /\
  G.decode_typed_node (fixture_codecs bytes coefficient)
    (RewriteFieldOccurrences.Readback.selected_layout (B.fixture_row 0)) composed_ordinary_node =
    Some (G.typed_node (G.typed_op 7 41 0 None) [G.TypedChild 0; G.TypedScope 8 1 1]).
Proof.
  intros utf8 limit bytes coefficient Hfits Hutf8.
  pose proof (the_complete_source_constructor_accepts_its_actual_string_body utf8 limit bytes coefficient Hfits Hutf8) as Hconstructor.
  eapply Args.the_actual_source_constructor_has_registered_typing_and_retains_its_complete_decoded_node
    with (literals := View.literal_sorts (fixture_context (S.StringLiteral bytes))) in Hconstructor.
  - exact Hconstructor.
  - intros child_frames child value expected Hbefore Hinterpreted.
    eapply the_actual_string_fixture_children_derive_registered_typing. exact Hinterpreted.
Qed.

Example empty_and_non_ascii_string_controls_have_complete_native_joins : forall utf8 limit,
  3 <= limit -> utf8 [] = true -> utf8 [195; 169; 0] = true ->
  FixtureAt utf8 limit (S.StringLiteral []) [] Atom.Utf8Schema "String"%string 17 /\
  FixtureAt utf8 limit (S.StringLiteral [195; 169; 0]) [195; 169; 0] Atom.Utf8Schema "String"%string 23.
Proof.
  intros utf8 limit Hlimit Hempty Htext. split.
  - apply the_actual_string_source_supplies_complete_empty_and_nonempty_joins.
    + split; [constructor|cbn; lia].
    + exact Hempty.
  - apply the_actual_string_source_supplies_complete_empty_and_nonempty_joins.
    + split; [repeat constructor; lia|cbn; lia].
    + exact Htext.
Qed.

Example the_non_ascii_string_control_composes_under_the_existing_binder : forall utf8 limit,
  3 <= limit -> utf8 [195; 169; 0] = true ->
  T.RegisteredTyped composed_sorts (T.ConstructorNodeContract [(99, ([20; 30], 10))])
    (View.literal_sorts (fixture_context (S.StringLiteral [195; 169; 0])))
    (O.lexical_scope composed_frames []) (F.Node 99 Native.native_fixture_values) 10.
Proof.
  intros utf8 limit Hlimit Hutf8.
  exact (proj1 (the_actual_parent_derives_typing_and_complete_readback_from_the_string_children
    utf8 limit [195; 169; 0] 23 ltac:(split; [repeat constructor; lia|cbn; lia]) Hutf8)).
Qed.

Example the_i128_boundary_controls_have_complete_native_joins : forall utf8 limit,
  Forall (fun value => FixtureAt utf8 limit (S.IntegerLiteral value)
    (Atom.le_bytes 16 (Atom.signed_word 15 value)) (Atom.SignedSchema (Some 128)) "i128"%string 17)
    [(-1)%Z; 0%Z; (-170141183460469231731687303715884105728)%Z; 170141183460469231731687303715884105727%Z].
Proof.
  intros utf8 limit. eapply Forall_impl with (P := fun value => Codec.in_i128 value = true).
  - intros value Hvalue. now apply the_actual_i128_source_supplies_complete_finite_joins.
  - exact (proj1 i128_controls_cover_negative_one_zero_both_endpoints_and_adjacent_overflows).
Qed.

Theorem an_invalid_utf8_string_cannot_supply_a_complete_native_join : forall utf8 limit bytes coefficient,
  utf8 bytes = false ->
  ~ FixtureAt utf8 limit (S.StringLiteral bytes) bytes Atom.Utf8Schema "String"%string coefficient.
Proof.
  intros utf8 limit bytes coefficient Hinvalid Hjoin.
  eapply an_unrepresentable_full_payload_refuses_the_join; [|exact Hjoin].
  intros [_ Hvalid]. congruence.
Qed.

Theorem an_overflowing_i128_cannot_supply_a_complete_native_join : forall utf8 limit value coefficient,
  Codec.in_i128 value = false ->
  ~ FixtureAt utf8 limit (S.IntegerLiteral value) (Atom.le_bytes 16 (Atom.signed_word 15 value))
    (Atom.SignedSchema (Some 128)) "i128"%string coefficient.
Proof.
  intros utf8 limit value coefficient Hoverflow Hjoin.
  eapply an_unrepresentable_full_payload_refuses_the_join; [|exact Hjoin].
  cbn. congruence.
Qed.


Theorem the_str_spelling_supplies_the_same_complete_string_join : forall utf8 limit bytes coefficient,
  Payload.ByteSequenceFits limit bytes -> utf8 bytes = true ->
  FixtureAt utf8 limit (S.StringLiteral bytes) bytes Atom.Utf8Schema "str"%string coefficient.
Proof.
  intros utf8 limit bytes coefficient Hfits Hutf8.
  apply the_complete_fixture_retains_an_arbitrary_exact_codec_coefficient.
  - constructor.
    + split; [reflexivity|]. exists tt. repeat split; reflexivity.
    + reflexivity.
    + exact Hfits.
    + exact Hutf8.
  - eapply every_finite_canonical_native_fixture_has_its_exact_reflected_label with (limit := limit).
    + exists Routes.TextRoute. reflexivity.
    + split; assumption.
    + reflexivity.
Qed.

Theorem a_changed_full_string_payload_refuses_even_the_same_schema_and_coefficient :
  forall utf8 limit original changed coefficient,
  original <> changed ->
  ~ FixtureAt utf8 limit (S.StringLiteral original) changed Atom.Utf8Schema "String"%string coefficient.
Proof.
  intros utf8 limit original changed coefficient Hdifferent [Hsource Hdecoded].
  destruct Hsource. inversion native_source_payload0. congruence.
Qed.

Example same_carrier_string_payload_mismatch_is_refused : forall utf8 limit,
  Native.literal_carrier (S.StringLiteral [65]) = Native.literal_carrier (S.StringLiteral [66]) /\
  ~ FixtureAt utf8 limit (S.StringLiteral [65]) [66] Atom.Utf8Schema "String"%string 17.
Proof.
  intros utf8 limit. split; [reflexivity|].
  apply a_changed_full_string_payload_refuses_even_the_same_schema_and_coefficient. discriminate.
Qed.

Example invalid_utf8_and_adjacent_i128_overflow_controls_are_refused : forall utf8 limit,
  utf8 [255] = false ->
  ~ FixtureAt utf8 limit (S.StringLiteral [255]) [255] Atom.Utf8Schema "String"%string 17 /\
  ~ FixtureAt utf8 limit (S.IntegerLiteral 170141183460469231731687303715884105728%Z)
    (Atom.le_bytes 16 (Atom.signed_word 15 170141183460469231731687303715884105728%Z))
    (Atom.SignedSchema (Some 128)) "i128"%string 17 /\
  ~ FixtureAt utf8 limit (S.IntegerLiteral (-170141183460469231731687303715884105729)%Z)
    (Atom.le_bytes 16 (Atom.signed_word 15 (-170141183460469231731687303715884105729)%Z))
    (Atom.SignedSchema (Some 128)) "i128"%string 17.
Proof.
  intros utf8 limit Hinvalid. split.
  - now apply an_invalid_utf8_string_cannot_supply_a_complete_native_join.
  - split; apply an_overflowing_i128_cannot_supply_a_complete_native_join; reflexivity.
Qed.

End RewriteInstalledNativeSourceJoins.
