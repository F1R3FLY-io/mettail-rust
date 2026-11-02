From Stdlib Require Import List Bool PeanoNat Lia Strings.String ZArith NArith.
From IntegratedRewrite Require Import RewriteConstructorArguments RewriteSourceValueView.
From RuntimeGrammar Require Import NativeReflectionCodec.
Import ListNotations.
Module Args := RewriteConstructorArguments.RewriteConstructorArguments.
Module B := RewriteConstructorArguments.B.
Module Q := RewriteConstructorArguments.Q.
Module O := RewriteConstructorArguments.O.
Module G := RewriteConstructorArguments.G.
Module C := RewriteConstructorArguments.C.
Module F := RewriteConstructorArguments.F.
Module D := RewriteConstructorArguments.D.
Module T := RewriteConstructorArguments.T.
Module Fields := RewriteConstructorArguments.Fields.
Module View := RewriteSourceValueView.RewriteSourceValueView.
Module P := RewriteSourceValueView.P.
Module S := P.S.
Module K := P.K.
Module N := NativeReflectionCodec.NativeReflectionCodec.
Module E := RewriteConstructorArguments.E.

Module RewriteNativeLiteralTyping.

Inductive LiteralCarrier :=
| BooleanCarrier | IntegerCarrier | RationalCarrier | FixedPointCarrier
| FloatCarrier | StringCarrier | BytesCarrier | UnitCarrier
| ExternalCarrier (abi : string) | HostOpaqueCarrier (abi : string).

Definition literal_carrier (literal : S.Literal) : LiteralCarrier :=
  match literal with
  | S.BooleanLiteral _ => BooleanCarrier
  | S.IntegerLiteral _ | S.BigIntegerLiteral _ => IntegerCarrier
  | S.BigRationalLiteral _ _ => RationalCarrier
  | S.FixedPointLiteral _ _ => FixedPointCarrier
  | S.FloatLiteral _ => FloatCarrier
  | S.StringLiteral _ => StringCarrier
  | S.BytesLiteral _ => BytesCarrier
  | S.UnitLiteral => UnitCarrier
  end.

Definition canonical_signed_bytes (bytes : list nat) : bool :=
  match bytes with
  | [] => false
  | first :: second :: _ =>
      negb ((Nat.eqb first 0 && negb (Nat.testbit second 7)) ||
        (Nat.eqb first 255 && Nat.testbit second 7))
  | [_] => true
  end.

Definition signed_bytes_value (bytes : list nat) : Z :=
  let unsigned := fold_left (fun value byte => (256 * value + Z.of_nat byte)%Z) bytes 0%Z in
  match bytes with
  | first :: _ => if Nat.testbit first 7
      then (unsigned - 256 ^ Z.of_nat (List.length bytes))%Z else unsigned
  | [] => unsigned
  end.

Definition canonical_rational_bytes numerator denominator :=
  canonical_signed_bytes numerator && canonical_signed_bytes denominator &&
  (match denominator with
   | [] => false
   | first :: _ => negb (Nat.testbit first 7) && negb (match denominator with [0] => true | _ => false end)
   end) && Z.eqb (Z.gcd (signed_bytes_value numerator) (signed_bytes_value denominator)) 1.

Definition canonical_literal (literal : S.Literal) : bool :=
  match literal with
  | S.BigIntegerLiteral bytes => canonical_signed_bytes bytes
  | S.BigRationalLiteral numerator denominator => canonical_rational_bytes numerator denominator
  | S.FixedPointLiteral unscaled _ => canonical_signed_bytes unscaled
  | _ => true
  end.

Definition LiteralAdmission carrier literal :=
  literal_carrier literal = carrier /\ canonical_literal literal = true.

Definition NativeAdmission (sort_carrier : nat -> option LiteralCarrier) sort literal :=
  exists carrier, sort_carrier sort = Some carrier /\ LiteralAdmission carrier literal.

Definition carrier_eq_dec : forall left right : LiteralCarrier, {left = right} + {left <> right}.
Proof. decide equality; apply string_dec. Defined.

Definition native_literal_support (sort_carrier : nat -> option LiteralCarrier)
    (operators : nat -> option P.Operator) identity : option (list nat) :=
  match operators identity with
  | Some (P.LiteralOperator sort literal) =>
      match sort_carrier sort with
      | Some carrier => if carrier_eq_dec (literal_carrier literal) carrier
          then if canonical_literal literal then Some [] else None else None
      | None => None
      end
  | _ => None
  end.

Theorem admitted_primitive_literals_have_closed_lexical_support : forall sort_carrier operators identity sort literal,
  operators identity = Some (P.LiteralOperator sort literal) -> NativeAdmission sort_carrier sort literal ->
  native_literal_support sort_carrier operators identity = Some [].
Proof.
  intros sort_carrier operators identity sort literal Hop [carrier [Hsort [Hcarrier Hcanonical]]].
  unfold native_literal_support. rewrite Hop, Hsort.
  destruct (carrier_eq_dec (literal_carrier literal) carrier); [now rewrite Hcanonical|contradiction].
Qed.

Theorem missing_operators_do_not_acquire_closed_support : forall sort_carrier operators identity,
  operators identity = None -> native_literal_support sort_carrier operators identity = None.
Proof. intros. unfold native_literal_support. now rewrite H. Qed.

Theorem nonliteral_operators_do_not_acquire_primitive_literal_support : forall sort_carrier operators identity operator,
  operators identity = Some operator -> (forall sort literal, operator <> P.LiteralOperator sort literal) ->
  native_literal_support sort_carrier operators identity = None.
Proof.
  intros sort_carrier operators identity operator Hop Hnonliteral.
  unfold native_literal_support. rewrite Hop. destruct operator; try reflexivity.
  exfalso. eapply Hnonliteral. reflexivity.
Qed.

Theorem native_admission_preserves_the_exact_declared_carrier : forall sort_carrier sort literal,
  NativeAdmission sort_carrier sort literal ->
  sort_carrier sort = Some (literal_carrier literal) /\ canonical_literal literal = true.
Proof. intros sort_carrier sort literal [carrier [Hsort [Hcarrier Hcanonical]]]. subst carrier. auto. Qed.

Theorem an_unknown_native_sort_has_no_admitted_literal : forall sort_carrier sort literal,
  sort_carrier sort = None -> ~ NativeAdmission sort_carrier sort literal.
Proof. intros sort_carrier sort literal Hmissing [carrier [Hsort Hrest]]. congruence. Qed.

Theorem a_wrong_native_carrier_is_refused : forall sort_carrier sort literal carrier,
  sort_carrier sort = Some carrier -> literal_carrier literal <> carrier ->
  ~ NativeAdmission sort_carrier sort literal.
Proof. intros sort_carrier sort literal carrier Hsort Hwrong Hadmission. apply native_admission_preserves_the_exact_declared_carrier in Hadmission. destruct Hadmission. congruence. Qed.

Theorem noncanonical_native_payloads_are_refused : forall sort_carrier sort literal,
  canonical_literal literal = false -> ~ NativeAdmission sort_carrier sort literal.
Proof. intros sort_carrier sort literal Hbad Hadmission. apply native_admission_preserves_the_exact_declared_carrier in Hadmission. destruct Hadmission. congruence. Qed.

Theorem external_and_host_opaque_carriers_do_not_admit_builtin_literals : forall literal abi,
  ~ LiteralAdmission (ExternalCarrier abi) literal /\ ~ LiteralAdmission (HostOpaqueCarrier abi) literal.
Proof. intros literal abi. destruct literal; split; intros [H _]; discriminate. Qed.

Theorem every_boolean_value_has_its_exact_native_admission : forall sort_carrier sort value,
  sort_carrier sort = Some BooleanCarrier -> NativeAdmission sort_carrier sort (S.BooleanLiteral value).
Proof. intros. exists BooleanCarrier. split; [assumption|]. split; reflexivity. Qed.

Example a_redundant_integer_sign_byte_is_not_canonical :
  canonical_literal (S.BigIntegerLiteral [0; 1]) = false /\
  canonical_literal (S.BigIntegerLiteral [255; 255]) = false.
Proof. split; reflexivity. Qed.

Example rational_admission_checks_reduction_and_denominator_sign :
  canonical_literal (S.BigRationalLiteral [1] [2]) = true /\
  canonical_literal (S.BigRationalLiteral [2] [4]) = false /\
  canonical_literal (S.BigRationalLiteral [1] [0]) = false /\
  canonical_literal (S.BigRationalLiteral [1] [255]) = false.
Proof. repeat split; reflexivity. Qed.

Theorem fixed_point_canonicality_keeps_scale_independent : forall bytes first second,
  canonical_literal (S.FixedPointLiteral bytes first) = canonical_literal (S.FixedPointLiteral bytes second).
Proof. reflexivity. Qed.

Theorem distinct_fixed_point_scales_remain_distinct_payloads : forall bytes first second,
  first <> second -> S.FixedPointLiteral bytes first <> S.FixedPointLiteral bytes second.
Proof. intros. congruence. Qed.

Definition boolean_index (value : bool) : nat := if value then 1 else 0.
Definition boolean_bytes value := [boolean_index value].
Definition boolean_reflected_label value := String.append "^dynamic-boolean:"%string (N.encode_boolean value).
Definition encode_boolean_index index := match index with 0 => Some [0] | 1 => Some [1] | _ => None end.
Definition decode_boolean_bytes bytes := match bytes with [0] => Some 0 | [1] => Some 1 | _ => None end.

Lemma boolean_index_codec_decodes_every_encoding : forall index bytes,
  encode_boolean_index index = Some bytes -> decode_boolean_bytes bytes = Some index.
Proof. intros [|[|index]] bytes H; cbn in H; try discriminate; injection H as <-; reflexivity. Qed.

Lemma boolean_index_codec_encodes_every_decoding : forall bytes index,
  decode_boolean_bytes bytes = Some index -> encode_boolean_index index = Some bytes.
Proof.
  intros [|[|[|first]] rest] index H; cbn in H; try discriminate;
    destruct rest; try discriminate; injection H as <-; reflexivity.
Qed.

Definition boolean_codec : G.ExactCodec := G.exact_codec encode_boolean_index decode_boolean_bytes
  boolean_index_codec_decodes_every_encoding boolean_index_codec_encodes_every_decoding.

Theorem generated_boolean_bytes_retain_the_complete_boolean : forall left right,
  boolean_bytes left = boolean_bytes right -> left = right.
Proof. intros [] [] H; cbv [boolean_bytes boolean_index] in H; congruence. Qed.

Theorem the_existing_boolean_reflection_decoder_preserves_the_same_value : forall value text,
  N.decode_boolean text = Some value -> text = N.encode_boolean value /\
  N.decode_boolean (N.encode_boolean value) = Some value.
Proof. intros. split; [symmetry; now apply N.encode_decoded_boolean|apply N.decode_encoded_boolean]. Qed.

Theorem exact_boolean_coefficients_retain_schema_and_value : forall codecs schema value,
  codecs schema = Some boolean_codec ->
  G.decode_coefficient codecs (Some schema) (Some (C.scalar schema (boolean_bytes value))) = Some (Some (boolean_index value)).
Proof. intros codecs schema [] Hcodec; cbn; rewrite Nat.eqb_refl, Hcodec; reflexivity. Qed.

Theorem another_coefficient_schema_cannot_supply_the_boolean : forall codecs expected actual value,
  expected <> actual ->
  G.decode_coefficient codecs (Some expected) (Some (C.scalar actual (boolean_bytes value))) = None.
Proof. intros. cbn. apply Nat.eqb_neq in H. now rewrite H. Qed.

Theorem an_unavailable_boolean_codec_cannot_supply_a_coefficient : forall codecs schema value,
  codecs schema = None ->
  G.decode_coefficient codecs (Some schema) (Some (C.scalar schema (boolean_bytes value))) = None.
Proof. intros. cbn. now rewrite Nat.eqb_refl, H. Qed.

Definition projected_native_carrier
    (installed_sort : nat -> option (string * E.AdmittedSortShape))
    (carrier_view : nat -> option LiteralCarrier) sort :=
  match installed_sort sort with
  | Some (_, E.SyntaxShape (Some carrier_tag)) => carrier_view carrier_tag
  | _ => None
  end.

Theorem projected_native_carriers_retain_the_same_installed_sort_row : forall installed_sort carrier_view sort carrier,
  projected_native_carrier installed_sort carrier_view sort = Some carrier ->
  exists name tag, installed_sort sort = Some (name, E.SyntaxShape (Some tag)) /\ carrier_view tag = Some carrier.
Proof.
  intros installed_sort carrier_view sort carrier H.
  unfold projected_native_carrier in H.
  destruct (installed_sort sort) as [[name [[tag|]|]]|] eqn:Hsort; try discriminate.
  exists name, tag. auto.
Qed.

Theorem syntax_sorts_without_native_carriers_do_not_supply_a_native_projection : forall installed_sort carrier_view sort name,
  installed_sort sort = Some (name, E.SyntaxShape None) -> projected_native_carrier installed_sort carrier_view sort = None.
Proof. intros. unfold projected_native_carrier. now rewrite H. Qed.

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
Variable native_type : Source -> Category -> option string.
Variable boolean_atom_schema : Source -> nat -> bool.
Variable source_boolean : Source -> nat -> option bool.
Variable reflected_boolean_text : Source -> nat -> option string.
Variable reflected_children : Source -> nat -> list nat.
Variable reflected_owner : Source -> nat -> option S.SourceOwner.
Variable reflected_category : Source -> nat -> option nat.
Variable reflected_constructor : Source -> nat -> string -> option nat.
Variable installed_fingerprint : Source -> string.
Variable reflected_fingerprint : Source -> nat -> option string.
Variable value_context : Source -> View.SourceContext.
Variable installed_sort : Source -> nat -> option (string * E.AdmittedSortShape).
Variable carrier_view : Source -> nat -> option LiteralCarrier.

Definition sort_carrier source := projected_native_carrier (installed_sort source) (carrier_view source).

Definition SelectedLiteralRow := @B.BoundRow Source Category Variant Entry
  categories category_name category_tag roster layout source_kind variant_label entry_variant constructor_tag
  accepted_discriminant grammar_category production_lookup generated_constructor qualified_label artifact_fields artifact_payload signature.

Record BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source
    schema coefficient value text owner operator expected : Prop := {
  boolean_source_row : SelectedLiteralRow source ci ordinal ri category variant entry row;
  boolean_same_signature : Q.context_signature (context source) = signature source;
  boolean_raw_role : source_kind variant = B.Literal;
  boolean_declared_type : native_type source category = Some "bool"%string;
  boolean_selected_schema : boolean_atom_schema source schema = true;
  boolean_schema_payload : Q.signature_payload_schema row = Some schema;
  boolean_complete_schema : Q.signature_fields row = [];
  boolean_source_node : nth_error (nodes source) root = Some canonical_source;
  boolean_source_index : fst canonical_source = ri;
  boolean_selected_row : Q.SelectedProjectionRow (context source) ri row projection;
  boolean_header : Q.HeaderMatches row (C.node_op (snd canonical_source));
  boolean_source_value : source_boolean source root = Some value;
  boolean_exact_payload : C.core_payload (C.node_op (snd canonical_source)) = Some (C.scalar schema (boolean_bytes value));
  boolean_complete_fields : C.node_fields (snd canonical_source) = [];
  boolean_installed_codec : exists codec, codecs source schema = Some codec /\ G.codec_encode codec coefficient = Some (boolean_bytes value);
  boolean_whole_decode : G.decode_typed_node (codecs source) (RewriteFieldOccurrences.Readback.selected_layout row)
    (snd canonical_source) = Some (G.typed_node (G.typed_op (G.layout_category (Q.signature_layout row))
      (G.layout_constructor (Q.signature_layout row)) (G.layout_discriminant (Q.signature_layout row))
      (Some coefficient)) []);
  boolean_reflected_text : reflected_boolean_text source root = Some (String.append "^dynamic-boolean:"%string text);
  boolean_reflected_nullary : reflected_children source root = [];
  boolean_reflected_value : N.decode_boolean text = Some value;
  boolean_reflected_owner : reflected_owner source root = Some owner;
  boolean_reflected_category : reflected_category source root = Some (G.layout_category (Q.signature_layout row));
  boolean_native_branch : reflected_constructor source expected (String.append "^dynamic-boolean:"%string text) = None;
  boolean_reflected_fingerprint : reflected_fingerprint source root = Some (installed_fingerprint source);
  boolean_owner : owner = View.context_owner (value_context source);
  boolean_registry : View.CheckedRegistry (value_context source);
  boolean_nominal_sort : category_sort source (G.layout_category (Q.signature_layout row)) = Some expected;
  boolean_syntax_sort : D.lookup expected (View.context_sorts (value_context source)) = Some D.Syntax;
  boolean_native_sort : sort_carrier source expected = Some BooleanCarrier;
  boolean_named_installed_sort : exists tag,
    installed_sort source expected = Some (category_name category, E.SyntaxShape (Some tag)) /\
    carrier_view source tag = Some BooleanCarrier;
  boolean_native_admission : forall sort literal,
    View.context_literal_admitted (value_context source) sort literal <-> NativeAdmission (sort_carrier source) sort literal;
  boolean_exact_operator : View.context_operators (value_context source) operator = Some (P.LiteralOperator expected (S.BooleanLiteral value))
}.

Theorem the_source_boolean_derives_its_owner_bound_literal_view :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected environment,
  BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected ->
  View.SourceValueView (value_context source) owner environment (K.LogicApplication operator []) (F.Atom operator) expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected environment Hliteral.
  destruct Hliteral. split; [assumption|]. split; [assumption|].
  eapply View.view_literal; [eassumption|exists D.Syntax; eassumption|].
  apply boolean_native_admission0. eapply every_boolean_value_has_its_exact_native_admission. eassumption.
Qed.

Theorem the_source_boolean_derives_registered_typing :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected (environment : S.Environment) scope,
  BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected ->
  NoDup (map F.binder_identity scope) ->
  T.RegisteredTyped (View.context_sorts (value_context source)) (View.node_contract (value_context source))
    (View.literal_sorts (value_context source)) scope (F.Atom operator) expected.
Proof.
  intros. eapply View.owner_checked_value_view_has_one_registered_result with (environment := environment); [|eassumption].
  eapply the_source_boolean_derives_its_owner_bound_literal_view; eassumption.
Qed.

Theorem the_source_boolean_retains_both_distinct_payload_encodings :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected,
  BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected ->
  C.core_payload (C.node_op (snd canonical_source)) = Some (C.scalar schema (boolean_bytes value)) /\
  text = N.encode_boolean value /\
  View.context_operators (value_context source) operator = Some (P.LiteralOperator expected (S.BooleanLiteral value)).
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected Hliteral.
  destruct Hliteral. split; [assumption|]. split; [symmetry; now apply N.encode_decoded_boolean|assumption].
Qed.

Theorem a_native_source_root_cannot_change_its_boolean_value :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected
    ci' ordinal' ri' category' variant' entry' row' projection' canonical_source' schema' coefficient' value' text' owner' operator' expected',
  BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected ->
  BooleanLiteralAt source ci' ordinal' ri' category' variant' entry' row' projection' root canonical_source' schema' coefficient' value' text' owner' operator' expected' ->
  value = value' /\ owner = owner'.
Proof. intros. destruct H. destruct H0. split; congruence. Qed.

Theorem the_owner_operator_cannot_replace_the_full_boolean_payload :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected other_sort other,
  BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected ->
  View.context_operators (value_context source) operator = Some (P.LiteralOperator other_sort other) ->
  other_sort = expected /\ other = S.BooleanLiteral value.
Proof. intros. destruct H. split; congruence. Qed.

Theorem a_boolean_source_has_no_semantic_children :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected environment children viewed result,
  BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected ->
  View.ValueView (value_context source) environment (K.LogicApplication operator children) viewed result ->
  children = [] /\ viewed = F.Atom operator /\ result = expected.
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected environment children viewed result Hliteral Hview.
  destruct Hliteral.
  pose proof (View.a_literal_view_retains_the_exact_carrier_payload_and_empty_children
    (value_context source) environment operator expected (S.BooleanLiteral value) children viewed result
    boolean_exact_operator0 Hview) as Hexact. tauto.
Qed.

Theorem an_ordinary_constructor_cannot_be_reclassified_as_a_native_literal :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected,
  source_kind variant <> B.Literal ->
  ~ BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected.
Proof. intros. intros Hliteral. destruct Hliteral. contradiction. Qed.

Theorem a_reflected_value_mismatch_refuses_the_native_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected other,
  N.decode_boolean text = Some other -> value <> other ->
  ~ BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected.
Proof. intros. intros Hliteral. destruct Hliteral. congruence. Qed.

Theorem the_source_boolean_codec_retains_its_arbitrary_coefficient :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected,
  BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected ->
  G.decode_coefficient (codecs source) (Some schema) (Some (C.scalar schema (boolean_bytes value))) = Some (Some coefficient).
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected Hliteral.
  destruct Hliteral. destruct boolean_installed_codec0 as [codec [Hcodec Hencode]].
  unfold G.decode_coefficient. cbn. rewrite Nat.eqb_refl, Hcodec.
  now rewrite (@G.codec_decode_encode codec coefficient (boolean_bytes value) Hencode).
Qed.

Theorem the_source_boolean_has_closed_lexical_support :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected,
  BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected ->
  T.dependencies (native_literal_support (sort_carrier source) (View.context_operators (value_context source))) (F.Atom operator) = Some [].
Proof.
  intros source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected Hliteral.
  destruct Hliteral. cbn. eapply admitted_primitive_literals_have_closed_lexical_support; [eassumption|].
  eapply every_boolean_value_has_its_exact_native_admission. eassumption.
Qed.

Theorem a_foreign_reflected_fingerprint_refuses_the_native_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected foreign,
  reflected_fingerprint source root = Some foreign -> foreign <> installed_fingerprint source ->
  ~ BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected.
Proof. intros. intros Hliteral. destruct Hliteral. congruence. Qed.

Theorem a_foreign_reflected_owner_refuses_the_native_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected foreign,
  reflected_owner source root = Some foreign -> foreign <> owner ->
  ~ BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected.
Proof. intros. intros Hliteral. destruct Hliteral. congruence. Qed.

Theorem a_constructor_binding_prevents_native_branch_selection :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected constructor,
  reflected_constructor source expected (String.append "^dynamic-boolean:"%string text) = Some constructor ->
  ~ BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected.
Proof. intros. intros Hliteral. destruct Hliteral. congruence. Qed.

Theorem nonempty_reflected_children_refuse_the_native_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected,
  reflected_children source root <> [] ->
  ~ BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected.
Proof. intros. intros Hliteral. destruct Hliteral. contradiction. Qed.

Theorem a_wrong_atom_schema_refuses_the_native_join :
  forall source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected,
  boolean_atom_schema source schema = false ->
  ~ BooleanLiteralAt source ci ordinal ri category variant entry row projection root canonical_source schema coefficient value text owner operator expected.
Proof. intros. intros Hliteral. destruct Hliteral. congruence. Qed.

End Source.

Module U := RewriteConstructorArguments.U.
Module R := RewriteConstructorArguments.R.
Module Bridge := RewriteConstructorArguments.Bridge.
Module Bytes := RewriteProducerBinding.B.
Module Params := RewriteConstructorArguments.Params.
Import Args.

Definition native_fixture_owner := S.Build_SourceOwner [1] [2] [3] None.
Definition native_fixture_installed_sort sort :=
  if Nat.eqb sort 10 then Some ("Proc"%string, E.SyntaxShape (Some 0)) else None.
Definition native_fixture_carrier sort :=
  projected_native_carrier native_fixture_installed_sort
    (fun tag => if Nat.eqb tag 0 then Some BooleanCarrier else None) sort.
Definition native_fixture_context value := View.Build_SourceContext native_fixture_owner composed_sorts
  [(99, ([20; 30], 10))]
  (fun operator => if Nat.eqb operator 61 then Some (P.LiteralOperator 10 (S.BooleanLiteral value)) else None)
  (NativeAdmission native_fixture_carrier).
Definition literal_body_node payload := C.node (C.core_op 7 44 2 (Some (C.scalar 0 payload))) [].
Definition literal_body_nodes payload := [(7, composed_name_node); (2, literal_body_node payload); (0, composed_ordinary_node)].
Definition native_fixture_node value := literal_body_node (boolean_bytes value).
Definition native_fixture_nodes value := literal_body_nodes (boolean_bytes value).
Definition native_fixture_codecs schema := if Nat.eqb schema 0 then Some boolean_codec else None.
Definition native_fixture_constructor (_ : unit) sort label :=
  if Nat.eqb sort 10 && String.eqb label "Ordinary"%string then Some 99 else None.

Definition NativeFixtureLiteralAt value := @BooleanLiteralAt unit nat nat nat unit unit
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => composed_signature) (fun _ => composed_context) (fun _ => native_fixture_nodes value) (fun _ => native_fixture_codecs)
  composed_category_sort (fun _ category => if Nat.eqb category 0 then Some "bool"%string else None)
  (fun _ schema => Nat.eqb schema 0)
  (fun _ root => if Nat.eqb root 1 then Some value else None)
  (fun _ root => if Nat.eqb root 1 then Some (boolean_reflected_label value) else None)
  (fun _ _ => []) (fun _ root => if Nat.eqb root 1 then Some native_fixture_owner else None)
  (fun _ root => if Nat.eqb root 1 then Some 7 else None) native_fixture_constructor
  (fun _ => "fixture"%string) (fun _ root => if Nat.eqb root 1 then Some "fixture"%string else None)
  (fun _ => native_fixture_context value) (fun _ => native_fixture_installed_sort)
  (fun _ tag => if Nat.eqb tag 0 then Some BooleanCarrier else None).

Example the_actual_literal_producer_supplies_both_boolean_values : forall value,
  NativeFixtureLiteralAt value tt 0 3 2 0 3 3 (B.fixture_row 3) (U.fixture_projection 3)
    1 (2, native_fixture_node value) 0 (boolean_index value) value (N.encode_boolean value) native_fixture_owner 61 10.
Proof.
  intros value. constructor; try reflexivity.
  - constructor; try reflexivity; try discriminate. split; reflexivity.
  - apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ composed_rows_are_completely_checked)).
    reflexivity.
  - repeat split; reflexivity.
  - exists boolean_codec. split; [reflexivity|]. destruct value; reflexivity.
  - destruct value; reflexivity.
  - apply N.decode_encoded_boolean.
  - split; cbn; repeat constructor; cbn; intuition discriminate.
  - exists 0. split; reflexivity.
Qed.

Lemma literal_body_references_are_strictly_backward : forall payload,
  C.well_formed_arena (map snd (literal_body_nodes payload)).
Proof.
  intros payload [|[|[|index]]] references Hreferences; cbn in Hreferences.
  - injection Hreferences as <-. constructor.
  - injection Hreferences as <-. constructor.
  - injection Hreferences as <-. repeat constructor; lia.
  - destruct index; discriminate.
Qed.

Lemma native_fixture_references_are_strictly_backward : forall value,
  C.well_formed_arena (map snd (native_fixture_nodes value)).
Proof. intros value. apply literal_body_references_are_strictly_backward. Qed.

Definition LiteralBodyVariableAt payload codec_env := @U.VariableAt unit nat nat nat unit unit
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => composed_signature) (fun _ => composed_context) (fun _ => literal_body_nodes payload) (fun _ => codec_env)
  composed_category_sort (fun _ => composed_sorts).

Example literal_body_name_uses_the_actual_name_producer : forall payload codec_env,
  LiteralBodyVariableAt payload codec_env tt 1 0 7 1 2 102 composed_name_row composed_name_projection 0 (7, composed_name_node)
    (C.BoundVariable 0 0) (F.binding 20 20) 20 (O.scope_limits 8 8) 8 composed_frames [] (fun _ => None).
Proof.
  intros payload codec_env. constructor; try reflexivity.
  - constructor; try reflexivity; try discriminate. split; reflexivity.
  - constructor.
    + constructor; try reflexivity.
      * apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ composed_rows_are_completely_checked)).
        reflexivity.
      * repeat split; reflexivity.
      * split; [|constructor]. split; [exact I|].
        unfold RewriteFieldOccurrences.Payload.FieldPayloadFits, Bytes.VariableFits, Bytes.U32Fits, Bytes.WordFits.
        split; vm_compute; reflexivity.
    + exact (literal_body_references_are_strictly_backward payload).
    + exact composed_rows_have_unique_grammar_operator_pairs.
    + constructor. unfold Fields.NonScope. intros domain arity body Hequal. discriminate Hequal.
  - split.
    + intros left right left_reference right_reference Hleft. discriminate Hleft.
    + split.
      * change (NoDup [30; 20]). repeat constructor; cbn; intuition discriminate.
      * eapply O.reference_bound with (selected := composed_name_frame); try reflexivity.
        -- lia.
        -- exists D.Syntax. reflexivity.
Qed.


Definition NativeFixtureVariableAt value := LiteralBodyVariableAt (boolean_bytes value) native_fixture_codecs.

Example native_fixture_name_uses_the_actual_name_producer : forall value,
  NativeFixtureVariableAt value tt 1 0 7 1 2 102 composed_name_row composed_name_projection 0 (7, composed_name_node)
    (C.BoundVariable 0 0) (F.binding 20 20) 20 (O.scope_limits 8 8) 8 composed_frames [] (fun _ => None).
Proof. intros value. apply literal_body_name_uses_the_actual_name_producer. Qed.

Definition LiteralBodyUnaryScopeAt payload codec_env := @U.UnaryScopeAt unit nat nat nat unit unit
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => composed_signature) (fun _ => composed_context) (fun _ => literal_body_nodes payload) (fun _ => codec_env)
  composed_category_sort (fun _ => composed_sorts) (nat * bool)%type composed_plan (fun _ => composed_descriptors)
  Bridge.fixture_scope_names B.fixture_raw_fields Bridge.fixture_prefix_fields Bridge.fixture_field_action Bridge.fixture_field_schema (fun _ => true).

Example literal_body_scope_retains_its_actual_name_and_literal_body : forall payload codec_env,
  LiteralBodyUnaryScopeAt payload codec_env tt 0 0 0 0 0 0 (B.fixture_row 0) (U.fixture_projection 0) (B.fixture_descriptor 0)
    2 (0, composed_ordinary_node) "Name"%string "Proc"%string [R.CategoryField 1 R.Required] [Q.SchemaChild 8] 0
    (O.scope_schema 8 7 1 (Some 1)) [C.ChildRef 0] 8 1 1 [F.binding 10 20] 30 20 10
    (O.scope_limits 8 8) composed_frames [] composed_extended.
Proof.
  intros payload codec_env. constructor; try reflexivity.
  - constructor; try reflexivity.
    + constructor; try reflexivity. constructor; try reflexivity; try discriminate. split; reflexivity.
    + constructor; [reflexivity|constructor].
    + constructor; [reflexivity|constructor].
    + constructor; [constructor; exists "Name"%string; split; reflexivity|constructor].
    + constructor.
  - split; [|split; reflexivity]. constructor.
    + constructor; try reflexivity.
      * apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ composed_rows_are_completely_checked)).
        reflexivity.
      * repeat split; reflexivity.
      * split.
        -- split.
           ++ split; [reflexivity|]. split; [cbn; lia|]. intros maximum Hmaximum. injection Hmaximum as <-. lia.
           ++ unfold RewriteFieldOccurrences.Payload.FieldPayloadFits, Bytes.U32Fits, Bytes.WordFits. vm_compute. reflexivity.
        -- constructor; [|constructor]. split; [lia|]. exists (2, literal_body_node payload), (B.fixture_row 3). repeat split; reflexivity.
    + exact (literal_body_references_are_strictly_backward payload).
    + exact composed_rows_have_unique_grammar_operator_pairs.
    + constructor. eapply O.scope_checked with (body_node := literal_body_node payload) (domain_sort := 20) (body_sort := 10);
        try reflexivity.
      * exists D.Syntax. reflexivity.
      * exists D.Syntax. reflexivity.
      * intros maximum Hmaximum. injection Hmaximum as <-. lia.
      * cbn. lia.
      * cbn. lia.
      * constructor; [reflexivity|constructor].
      * change (NoDup [30; 20; 10]). repeat constructor; cbn; intuition discriminate.
  - exists [G.TypedChild 0], (G.typed_op 7 41 0 None). split; reflexivity.
Qed.


Definition NativeFixtureUnaryScopeAt value := LiteralBodyUnaryScopeAt (boolean_bytes value) native_fixture_codecs.

Example native_fixture_scope_retains_its_actual_name_and_literal_body : forall value,
  NativeFixtureUnaryScopeAt value tt 0 0 0 0 0 0 (B.fixture_row 0) (U.fixture_projection 0) (B.fixture_descriptor 0)
    2 (0, composed_ordinary_node) "Name"%string "Proc"%string [R.CategoryField 1 R.Required] [Q.SchemaChild 8] 0
    (O.scope_schema 8 7 1 (Some 1)) [C.ChildRef 0] 8 1 1 [F.binding 10 20] 30 20 10
    (O.scope_limits 8 8) composed_frames [] composed_extended.
Proof. intros value. apply literal_body_scope_retains_its_actual_name_and_literal_body. Qed.

Definition LiteralBodyConstructorAt payload codec_env := @ConstructorAt unit nat nat nat unit unit (nat * bool)%type
  (fun _ => [0; 1]) B.fixture_category_name (fun category => category)
  composed_roster composed_layout B.fixture_kind B.fixture_label composed_variant composed_tag composed_discriminant
  B.fixture_grammar_category B.fixture_production composed_generated composed_qualified composed_fields composed_payload
  (fun _ => composed_signature) (fun _ => composed_context) (fun _ => literal_body_nodes payload) (fun _ => codec_env)
  composed_category_sort (fun _ => composed_sorts) composed_plan (fun _ => composed_descriptors)
  Bridge.fixture_scope_names B.fixture_raw_fields Bridge.fixture_prefix_fields Bridge.fixture_field_action Bridge.fixture_field_schema (fun _ => true)
  (fun _ => [B.fixture_installed_binding]) (fun _ => [(99, ([20; 30], 10))])
  (fun _ constructor => if Nat.eqb constructor 99 then Some B.fixture_installed_signature else None)
  (fun _ => native_fixture_installed_sort)
  (fun _ constructor => if Nat.eqb constructor 41 then Some "Ordinary"%string else None)
  (fun _ => composed_parameters) (fun _ _ _ => 0) (fun _ _ entry => if Nat.eqb entry 0 then composed_slots else [])
  composed_slot_schema composed_source_type composed_source_name composed_type_name composed_resolve_sort (fun _ => [composed_binder_metadata]).


Definition NativeFixtureConstructorAt value := LiteralBodyConstructorAt (boolean_bytes value) native_fixture_codecs.

Definition native_fixture_values := [F.Bound (F.binding 20 20); F.Bind [F.binding 10 20] (F.Atom 61)].

Inductive NativeFixtureInterpretation (value : bool) : list O.Frame -> nat -> F.Value -> nat -> Prop :=
| native_name_argument :
    NativeFixtureVariableAt value tt 1 0 7 1 2 102 composed_name_row composed_name_projection 0 (7, composed_name_node)
      (C.BoundVariable 0 0) (F.binding 20 20) 20 (O.scope_limits 8 8) 8 composed_frames [] (fun _ => None) ->
    NativeFixtureInterpretation value composed_frames 0 (F.Bound (F.binding 20 20)) 20
| native_boolean_argument : forall frames,
    NativeFixtureLiteralAt value tt 0 3 2 0 3 3 (B.fixture_row 3) (U.fixture_projection 3)
      1 (2, native_fixture_node value) 0 (boolean_index value) value (N.encode_boolean value) native_fixture_owner 61 10 ->
    NoDup (map F.binder_identity (O.lexical_scope frames [])) ->
    NativeFixtureInterpretation value frames 1 (F.Atom 61) 10.

Lemma native_fixture_interpretation_derives_registered_typing : forall boolean frames root value expected,
  NativeFixtureInterpretation boolean frames root value expected ->
  T.RegisteredTyped composed_sorts (View.node_contract (native_fixture_context boolean))
    (View.literal_sorts (native_fixture_context boolean)) (O.lexical_scope frames []) value expected.
Proof.
  intros boolean frames root value expected Hinterpreted. destruct Hinterpreted.
  - eapply U.a_source_variable_retains_its_actual_reference_field_and_registered_sort in H.
    exact (proj2 (proj2 H)).
  - eapply the_source_boolean_derives_registered_typing in H; [exact H|exact []|exact H0].
Qed.

Lemma native_arguments_cover_each_source_and_storage_occurrence :
  ConsistentArgumentValues composed_leaves composed_slots native_fixture_values (map (@Some F.Value) native_fixture_values).
Proof.
  split.
  - split.
    + intros [|[|argument]] leaf Hleaf; cbn in Hleaf.
      * injection Hleaf as <-. exists 0, fixture_first, fixture_first_slot. repeat split; reflexivity.
      * injection Hleaf as <-. exists 1, fixture_binder, fixture_binder_slot. repeat split; reflexivity.
      * destruct argument; discriminate.
    + intros [|[|position]] field original Hfield Hsource; cbn in Hfield.
      * injection Hfield as <-. exists 0, fixture_first, fixture_first_slot. repeat split; reflexivity.
      * injection Hfield as <-. exists 1, fixture_binder, fixture_binder_slot. repeat split; reflexivity.
      * destruct position; discriminate.
  - split; [reflexivity|]. split; [reflexivity|].
    intros [|[|argument]] [|[|position]] [leaf [field [Hleaf [Hfield [Hsource Hoptional]]]]];
      cbn in Hleaf, Hfield; try (destruct argument; discriminate); try (destruct position; discriminate);
      injection Hleaf as <-; injection Hfield as <-; try discriminate Hsource.
    + exists (F.Bound (F.binding 20 20)). split; reflexivity.
    + exists (F.Bind [F.binding 10 20] (F.Atom 61)). split; reflexivity.
Qed.

Theorem the_complete_constructor_accepts_exact_literal_body_observations : forall payload codec_env interpret,
  interpret composed_frames 0 (F.Bound (F.binding 20 20)) 20 ->
  interpret composed_extended 1 (F.Atom 61) 10 ->
  LiteralBodyConstructorAt payload codec_env tt 0 0 0 0 0 0 (B.fixture_row 0) (U.fixture_projection 0) B.fixture_installed_binding
    2 (0, composed_ordinary_node) composed_leaves composed_slots native_fixture_values (map (@Some F.Value) native_fixture_values)
    (G.typed_op 7 41 0 None) [G.TypedChild 0; G.TypedScope 8 1 1] (O.scope_limits 8 8) composed_frames []
    interpret.
Proof.
  intros payload codec_env interpret Hname Hbody. constructor; try reflexivity.
  - split.
    + constructor; try reflexivity; try discriminate. split; reflexivity.
    + split; [reflexivity|]. exists B.fixture_installed_signature, "Proc"%string, (E.SyntaxShape (Some 0)),
        (E.sort_binding 7 10 (Some 0)), 11, "Ordinary"%string. repeat split; try reflexivity.
      left. reflexivity.
  - apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ composed_rows_are_completely_checked)).
    reflexivity.
  - repeat split; reflexivity.
  - eapply parameters_yield; [reflexivity|]. eapply parameters_yield; [reflexivity|]. constructor. reflexivity.
  - repeat constructor.
  - exact native_arguments_cover_each_source_and_storage_occurrence.
  - intros argument position value expected Hassociation Hvalue Hexpected.
    pose proof Hassociation as [leaf [field [Hleaf [Hfield [Hsource Hoptional]]]]].
    destruct argument as [|[|argument]]; cbn in Hvalue, Hexpected, Hleaf.
    + injection Hvalue as <-. injection Hexpected as <-. injection Hleaf as <-.
      destruct position as [|[|position]]; cbn in Hfield.
      * eapply required_child_argument with (original := 10) (name := 100) (ty := 20) (type_name := 8)
          (child_category := 8) (child := 0) (child_frames := composed_frames); try reflexivity.
        -- exact Hassociation.
        -- split; [|split; reflexivity]. constructor.
           ++ constructor; try reflexivity.
              ** apply (proj1 (Q.existing_indexed_selector_matches_checked_row_selection _ _ _ _ _ _ composed_rows_are_completely_checked)).
                 reflexivity.
              ** repeat split; reflexivity.
              ** split; [split; exact I|]. constructor; [|constructor]. split; [lia|].
                 exists (7, composed_name_node), composed_name_row. repeat split; reflexivity.
           ++ exact (literal_body_references_are_strictly_backward payload).
           ++ exact composed_rows_have_unique_grammar_operator_pairs.
           ++ constructor. unfold Fields.NonScope. intros domain arity body Hequal. discriminate Hequal.
        -- exact Hname.
      * injection Hfield as <-. discriminate Hsource.
      * destruct position; discriminate.
    + injection Hvalue as <-. injection Hexpected as <-. injection Hleaf as <-.
      destruct position as [|[|position]]; cbn in Hfield.
      * injection Hfield as <-. discriminate Hsource.
      * eapply unary_binder_argument with (original := 12) (binder := 300) (body_name := 301) (ty := 30)
          (metadata := composed_binder_metadata) (domain_type := 20) (body_type := 10) (domain_name := 8) (result_name := 7)
          (descriptor := B.fixture_descriptor 0) (actions := [R.CategoryField 1 R.Required]) (schemas := [Q.SchemaChild 8])
          (body_tag := 0) (schema := O.scope_schema 8 7 1 (Some 1)) (prefix_fields := [C.ChildRef 0])
          (raw_domain := 8) (arity := 1) (body := 1) (domain_sort := 20) (body_sort := 10) (extended := composed_extended).
        -- constructor; try reflexivity. left. reflexivity.
        -- exact Hassociation.
        -- reflexivity.
        -- apply literal_body_scope_retains_its_actual_name_and_literal_body.
        -- exact Hbody.
      * destruct position; discriminate.
    + destruct argument; discriminate.
  - change (NoDup [99]). repeat constructor; cbn; intuition discriminate.
  - change (NoDup [30; 20]). repeat constructor; cbn; intuition discriminate.
Qed.

Example the_complete_constructor_accepts_both_native_boolean_bodies : forall boolean,
  NativeFixtureConstructorAt boolean tt 0 0 0 0 0 0 (B.fixture_row 0) (U.fixture_projection 0) B.fixture_installed_binding
    2 (0, composed_ordinary_node) composed_leaves composed_slots native_fixture_values (map (@Some F.Value) native_fixture_values)
    (G.typed_op 7 41 0 None) [G.TypedChild 0; G.TypedScope 8 1 1] (O.scope_limits 8 8) composed_frames []
    (NativeFixtureInterpretation boolean).
Proof.
  intros boolean. apply the_complete_constructor_accepts_exact_literal_body_observations.
  - apply native_name_argument. apply native_fixture_name_uses_the_actual_name_producer.
  - apply native_boolean_argument.
    + apply the_actual_literal_producer_supplies_both_boolean_values.
    + change (NoDup [30; 20; 10]). repeat constructor; cbn; intuition discriminate.
Qed.

Example the_actual_constructor_composes_its_name_and_scoped_native_literal : forall boolean,
  T.RegisteredTyped composed_sorts (T.ConstructorNodeContract [(99, ([20; 30], 10))]) (View.literal_sorts (native_fixture_context boolean))
    (O.lexical_scope composed_frames []) (F.Node 99 native_fixture_values) 10.
Proof.
  intros boolean.
  pose proof (the_complete_constructor_accepts_both_native_boolean_bodies boolean) as Hconstructor.
  eapply the_actual_source_constructor_has_registered_typing_and_retains_its_complete_decoded_node with
    (literals := View.literal_sorts (native_fixture_context boolean)) in Hconstructor.
  - exact (proj1 Hconstructor).
  - intros child_frames child value expected Hbefore Hinterpreted.
    eapply native_fixture_interpretation_derives_registered_typing. exact Hinterpreted.
Qed.


Definition shifted_boolean_encode coefficient :=
  if Nat.eqb coefficient 17 then Some [0] else if Nat.eqb coefficient 23 then Some [1] else None.
Definition shifted_boolean_decode bytes := match bytes with [0] => Some 17 | [1] => Some 23 | _ => None end.

Lemma shifted_boolean_encode_preserves_the_existing_partial_inverse : forall coefficient bytes,
  shifted_boolean_encode coefficient = Some bytes -> shifted_boolean_decode bytes = Some coefficient.
Proof.
  intros coefficient bytes H. unfold shifted_boolean_encode in H.
  destruct (Nat.eqb coefficient 17) eqn:Hfirst.
  - apply Nat.eqb_eq in Hfirst. subst coefficient. injection H as <-. reflexivity.
  - destruct (Nat.eqb coefficient 23) eqn:Hsecond; [|discriminate].
    apply Nat.eqb_eq in Hsecond. subst coefficient. injection H as <-. reflexivity.
Qed.

Lemma shifted_boolean_decode_preserves_the_existing_partial_inverse : forall bytes coefficient,
  shifted_boolean_decode bytes = Some coefficient -> shifted_boolean_encode coefficient = Some bytes.
Proof.
  intros [|[|[|first]] rest] coefficient H; cbn in H; try discriminate;
    destruct rest; try discriminate; injection H as <-; reflexivity.
Qed.

Definition shifted_boolean_codec := G.exact_codec shifted_boolean_encode shifted_boolean_decode
  shifted_boolean_encode_preserves_the_existing_partial_inverse shifted_boolean_decode_preserves_the_existing_partial_inverse.

Example coefficient_identity_is_separate_from_the_boolean_and_operator_identities : forall (value : bool),
  let coefficient := if value then 23 else 17 in
  G.codec_encode shifted_boolean_codec coefficient = Some (boolean_bytes value) /\
  G.decode_coefficient (fun schema => if Nat.eqb schema 0 then Some shifted_boolean_codec else None)
    (Some 0) (Some (C.scalar 0 (boolean_bytes value))) = Some (Some coefficient) /\
  coefficient <> boolean_index value /\ coefficient <> 61.
Proof. intros []; cbn; repeat split; try reflexivity; discriminate. Qed.

Example equal_carriers_do_not_identify_different_boolean_payloads :
  NativeAdmission native_fixture_carrier 10 (S.BooleanLiteral true) /\
  NativeAdmission native_fixture_carrier 10 (S.BooleanLiteral false) /\
  S.BooleanLiteral true <> S.BooleanLiteral false.
Proof. split; [apply every_boolean_value_has_its_exact_native_admission; reflexivity|].
  split; [apply every_boolean_value_has_its_exact_native_admission; reflexivity|discriminate]. Qed.

Example the_source_literal_cannot_change_its_boolean_under_the_same_carrier : forall value,
  ~ NativeFixtureLiteralAt value tt 0 3 2 0 3 3 (B.fixture_row 3) (U.fixture_projection 3)
    1 (2, native_fixture_node value) 0 (boolean_index (negb value)) (negb value) (N.encode_boolean (negb value)) native_fixture_owner 61 10.
Proof. intros value Hliteral. destruct Hliteral. destruct value; discriminate boolean_source_value0. Qed.

Example canonicality_alone_does_not_establish_rust_integer_bounds :
  canonical_literal (S.IntegerLiteral (2 ^ 127)) = true /\ N.in_i128 (2 ^ 127) = false.
Proof. split; reflexivity. Qed.

End RewriteNativeLiteralTyping.
