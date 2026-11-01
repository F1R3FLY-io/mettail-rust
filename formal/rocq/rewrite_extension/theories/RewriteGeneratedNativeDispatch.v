From Stdlib Require Import List String Bool PeanoNat Lia.
From PrattailWpdaRuntime Require Import ConstructorLabelProjection.
From IntegratedRewrite Require Import RewriteNativeLiteralTyping.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Module Native := NativeKindProjection.NativeKindProjection.
Module Kind := ConstructorLabelProjection.ConstructorLabelProjection.

Module RewriteGeneratedNativeDispatch.

Inductive AtomSchema :=
| BooleanAtom
| SignedAtom (bits : option nat)
| UnsignedAtom (bits : option nat)
| FloatAtom (bits : nat)
| Utf8Atom
| UnitAtom.

Definition schema_rows : list (string * AtomSchema) :=
  [("bool", BooleanAtom);
   ("i8", SignedAtom (Some 8)); ("i16", SignedAtom (Some 16));
   ("i32", SignedAtom (Some 32)); ("i64", SignedAtom (Some 64));
   ("i128", SignedAtom (Some 128));
   ("u8", UnsignedAtom (Some 8)); ("u16", UnsignedAtom (Some 16));
   ("u32", UnsignedAtom (Some 32)); ("u64", UnsignedAtom (Some 64));
   ("u128", UnsignedAtom (Some 128));
   ("BigInt", SignedAtom None); ("CanonicalBigInt", SignedAtom None);
   ("f32", FloatAtom 32); ("f64", FloatAtom 64); ("CanonicalFloat64", FloatAtom 64);
   ("String", Utf8Atom); ("str", Utf8Atom); ("()", UnitAtom)].

Definition schema_from_terminal name :=
  option_map snd (find (fun row => String.eqb name (fst row)) schema_rows).

Lemma every_source_schema_row_is_selected_exactly :
  Forall (fun row => schema_from_terminal (fst row) = Some (snd row)) schema_rows.
Proof. vm_compute. repeat constructor. Qed.

Theorem successful_schema_selection_preserves_the_exact_source_row : forall name schema,
  schema_from_terminal name = Some schema -> In (name, schema) schema_rows.
Proof.
  intros name schema Hselected. unfold schema_from_terminal in Hselected.
  destruct (find (fun row => String.eqb name (fst row)) schema_rows) as [[found selected]|] eqn:Hfind;
    cbn in Hselected; try discriminate.
  injection Hselected as <-. apply find_some in Hfind.
  destruct Hfind as [Hrow Hname]. apply String.eqb_eq in Hname. cbn in Hname. now subst found.
Qed.

Theorem each_declared_schema_row_has_its_exact_selection : forall name schema,
  In (name, schema) schema_rows -> schema_from_terminal name = Some schema.
Proof.
  intros name schema Hrow.
  pose proof every_source_schema_row_is_selected_exactly as Hall.
  apply Forall_forall with (x := (name, schema)) in Hall; assumption.
Qed.

Theorem schema_selection_has_exactly_the_existing_finite_domain : forall name schema,
  schema_from_terminal name = Some schema <-> In (name, schema) schema_rows.
Proof.
  split; [apply successful_schema_selection_preserves_the_exact_source_row|
    apply each_declared_schema_row_has_its_exact_selection].
Qed.

Theorem an_unlisted_terminal_cannot_acquire_a_schema : forall name,
  ~ In name (map fst schema_rows) -> schema_from_terminal name = None.
Proof.
  intros name Hmissing. destruct (schema_from_terminal name) as [schema|] eqn:Hschema; [|reflexivity].
  exfalso. apply Hmissing. apply in_map_iff. exists (name, schema). split; [reflexivity|].
  now apply successful_schema_selection_preserves_the_exact_source_row.
Qed.

Definition valid_builtin_schema schema :=
  match schema with
  | SignedAtom (Some bits) | UnsignedAtom (Some bits) =>
      negb (Nat.eqb bits 0) && Nat.eqb (bits mod 8) 0
  | FloatAtom bits => Nat.eqb bits 32 || Nat.eqb bits 64
  | _ => true
  end.

Lemma every_generated_schema_fits_the_existing_validator :
  Forall (fun row => valid_builtin_schema (snd row) = true) schema_rows.
Proof. vm_compute. repeat constructor. Qed.

Theorem selected_schemas_have_valid_declared_widths : forall name schema,
  schema_from_terminal name = Some schema -> valid_builtin_schema schema = true.
Proof.
  intros name schema Hschema. apply successful_schema_selection_preserves_the_exact_source_row in Hschema.
  pose proof every_generated_schema_fits_the_existing_validator as Hall.
  now apply Forall_forall with (x := (name, schema)) in Hall.
Qed.

Inductive ContentWriter :=
| EmptyFramedWriter
| BooleanByteWriter
| Utf8Writer
| FixedIntegerWriter (signed : bool) (bits : nat)
| PlatformIntegerWriter (signed : bool)
| CanonicalFloatWriter (bits : nat)
| CanonicalBigIntegerWriter
| CanonicalRationalWriter
| CanonicalFixedPointWriter
| DebugWriter.

Definition writer_from_native_type (kind : Kind.NativeType) : ContentWriter :=
  match kind with
  | Kind.BoolType => BooleanByteWriter
  | Kind.Str => Utf8Writer
  | Kind.Float32 => CanonicalFloatWriter 32
  | Kind.Float64 => CanonicalFloatWriter 64
  | Kind.Int8 => FixedIntegerWriter true 8
  | Kind.Int16 => FixedIntegerWriter true 16
  | Kind.Int32 => FixedIntegerWriter true 32
  | Kind.Int64 => FixedIntegerWriter true 64
  | Kind.Int128 => FixedIntegerWriter true 128
  | Kind.UInt8 => FixedIntegerWriter false 8
  | Kind.UInt16 => FixedIntegerWriter false 16
  | Kind.UInt32 => FixedIntegerWriter false 32
  | Kind.UInt64 => FixedIntegerWriter false 64
  | Kind.UInt128 => FixedIntegerWriter false 128
  | Kind.Isize => PlatformIntegerWriter true
  | Kind.Usize => PlatformIntegerWriter false
  | Kind.CanonicalBigInt => CanonicalBigIntegerWriter
  | Kind.CanonicalBigRat => CanonicalRationalWriter
  | Kind.CanonicalFixedPoint => CanonicalFixedPointWriter
  | Kind.VecCollection | Kind.HashBagCollection | Kind.HashSetCollection
  | Kind.HashMapLitCollection | Kind.HashMapCollection | Kind.Other _ => DebugWriter
  end.

Definition writer_from_source_type source := writer_from_native_type (Kind.original_from_syn_type source).
Definition projected_writer source := writer_from_native_type (Kind.shared_syn_adapter source).
Definition writer_from_path_terminal name := writer_from_native_type (Kind.original_from_type_str name).

Theorem content_writer_reuses_the_original_native_type_observation : forall source,
  projected_writer source = writer_from_source_type source.
Proof. intros. unfold projected_writer, writer_from_source_type. now rewrite Kind.syn_adapter_reuses_exact_classifier. Qed.

Theorem path_prefix_and_generic_arguments_do_not_change_the_native_writer : forall qself colon segments,
  writer_from_source_type (Native.SourcePath qself colon segments) =
  writer_from_source_type (Native.SourcePath None false
    (map (fun segment => {| Native.ident_spelling := Native.ident_spelling segment;
                           Native.unobserved_arguments := 0 |}) segments)).
Proof.
  intros. unfold writer_from_source_type, Kind.original_from_syn_type, Kind.original_type_spelling.
  rewrite Native.last_observation_map. destruct (Native.last_observation segments); reflexivity.
Qed.

Theorem nonpath_types_retain_the_existing_writer_fallback : forall payload,
  writer_from_source_type (Native.SourceNonPath payload) = DebugWriter.
Proof. reflexivity. Qed.

Definition expected_writer_rows : list ContentWriter :=
  [BooleanByteWriter;
   FixedIntegerWriter true 8; FixedIntegerWriter true 16; FixedIntegerWriter true 32;
   FixedIntegerWriter true 64; FixedIntegerWriter true 128;
   FixedIntegerWriter false 8; FixedIntegerWriter false 16; FixedIntegerWriter false 32;
   FixedIntegerWriter false 64; FixedIntegerWriter false 128;
   CanonicalBigIntegerWriter; CanonicalBigIntegerWriter;
   CanonicalFloatWriter 32; CanonicalFloatWriter 64; DebugWriter;
   Utf8Writer; Utf8Writer; DebugWriter].

Theorem all_generated_schema_names_retain_their_actual_writer_dispatch :
  map (fun row => writer_from_path_terminal (fst row)) schema_rows = expected_writer_rows.
Proof. vm_compute. reflexivity. Qed.

Example canonical_float_schema_alias_keeps_the_explicit_writer_fallback :
  schema_from_terminal "f64" = Some (FloatAtom 64) /\
  schema_from_terminal "CanonicalFloat64" = Some (FloatAtom 64) /\
  writer_from_path_terminal "f64" = CanonicalFloatWriter 64 /\
  writer_from_path_terminal "CanonicalFloat64" = DebugWriter.
Proof. repeat split; reflexivity. Qed.

Example unit_schema_admission_does_not_supply_an_empty_content_writer : forall payload,
  schema_from_terminal "()" = Some UnitAtom /\
  writer_from_source_type (Native.SourceNonPath payload) = DebugWriter.
Proof. intros. split; reflexivity. Qed.

Example platform_integer_writers_do_not_grant_generated_schema_admission :
  schema_from_terminal "isize" = None /\ schema_from_terminal "usize" = None /\
  writer_from_path_terminal "isize" = PlatformIntegerWriter true /\
  writer_from_path_terminal "usize" = PlatformIntegerWriter false.
Proof. repeat split; reflexivity. Qed.

Example the_bigint_suffix_rule_does_not_extend_the_schema_name_table :
  schema_from_terminal "BigInt" = Some (SignedAtom None) /\
  schema_from_terminal "CanonicalBigInt" = Some (SignedAtom None) /\
  schema_from_terminal "UserBigInt" = None /\
  writer_from_path_terminal "UserBigInt" = CanonicalBigIntegerWriter.
Proof. repeat split; reflexivity. Qed.

Example unsupported_native_schema_names_remain_unsupported :
  map schema_from_terminal ["CanonicalBigRat"; "CanonicalFixedPoint"; "CanonicalFloat32";
    "UserBigInt"; "r#String"; "boolx"; "unknown"] = repeat None 7.
Proof. reflexivity. Qed.

Example canonical_rational_and_fixed_point_writers_retain_their_separate_domain :
  writer_from_path_terminal "CanonicalBigRat" = CanonicalRationalWriter /\
  writer_from_path_terminal "CanonicalFixedPoint" = CanonicalFixedPointWriter /\
  schema_from_terminal "CanonicalBigRat" = None /\
  schema_from_terminal "CanonicalFixedPoint" = None.
Proof. repeat split; reflexivity. Qed.

Example both_string_spellings_share_the_same_schema_and_native_writer :
  schema_from_terminal "String" = Some Utf8Atom /\ schema_from_terminal "str" = Some Utf8Atom /\
  writer_from_path_terminal "String" = Utf8Writer /\ writer_from_path_terminal "str" = Utf8Writer.
Proof. repeat split; reflexivity. Qed.

Theorem schema_aliases_do_not_determine_content_writer_identity :
  ~ (forall first second schema,
     schema_from_terminal first = Some schema -> schema_from_terminal second = Some schema ->
     writer_from_path_terminal first = writer_from_path_terminal second).
Proof.
  intros Hsame. specialize (Hsame "f64" "CanonicalFloat64" (FloatAtom 64) eq_refl eq_refl).
  discriminate.
Qed.

Theorem content_writer_identity_does_not_determine_schema_admission :
  ~ (forall first second,
     writer_from_path_terminal first = writer_from_path_terminal second ->
     schema_from_terminal first = schema_from_terminal second).
Proof.
  intros Hsame. specialize (Hsame "BigInt" "UserBigInt" eq_refl). discriminate.
Qed.

Section SourceObservation.
Context {Category NativeHandle : Type}.
Variable native_type_handle : Category -> option NativeHandle.
Variable collection_kind : Category -> option nat.
Variable native_ast : NativeHandle -> Native.SourceType.
Variable compact_terminal : NativeHandle -> string.

Definition source_schema category :=
  match native_type_handle category with
  | None => None
  | Some handle => schema_from_terminal (compact_terminal handle)
  end.

Definition scalar_writer_observation category :=
  match collection_kind category with
  | Some _ => None
  | None => Some (match native_type_handle category with
      | None => EmptyFramedWriter
      | Some handle => writer_from_source_type (native_ast handle)
      end)
  end.

Theorem one_native_handle_supplies_both_exact_dispatch_observations : forall category schema writer,
  collection_kind category = None ->
  (source_schema category = Some schema /\ scalar_writer_observation category = Some writer <->
   exists handle,
     native_type_handle category = Some handle /\
     schema_from_terminal (compact_terminal handle) = Some schema /\
     writer_from_source_type (native_ast handle) = writer).
Proof.
  intros category schema writer Hscalar.
  unfold source_schema, scalar_writer_observation. rewrite Hscalar.
  destruct (native_type_handle category) as [handle|] eqn:Hnative.
  - split.
    + intros [Hschema Hwriter]. injection Hwriter as <-. exists handle. auto.
    + intros [selected [Hequal [Hschema Hwriter]]]. injection Hequal as <-. now subst writer.
  - split.
    + intros [Hschema _]. discriminate.
    + intros [handle [Hnative' _]]. discriminate.
Qed.

Theorem fixed_native_lookup_prevents_a_different_source_handle : forall category first second,
  native_type_handle category = Some first -> native_type_handle category = Some second -> first = second.
Proof. intros. congruence. Qed.

Theorem missing_native_metadata_preserves_schema_refusal_and_empty_framing : forall category,
  native_type_handle category = None -> collection_kind category = None ->
  source_schema category = None /\ scalar_writer_observation category = Some EmptyFramedWriter.
Proof. intros. unfold source_schema, scalar_writer_observation. now rewrite H, H0. Qed.

Theorem a_collection_category_is_outside_the_scalar_writer_observation : forall category kind,
  collection_kind category = Some kind -> scalar_writer_observation category = None.
Proof. intros. unfold scalar_writer_observation. now rewrite H. Qed.

End SourceObservation.

Inductive FixtureHandle := QualifiedBigInt | GenericBigInt | UnitType | ExplicitFloat64.

Definition fixture_ast handle :=
  match handle with
  | QualifiedBigInt => Native.SourcePath None true
      [{| Native.ident_spelling := "runtime"; Native.unobserved_arguments := 0 |};
       {| Native.ident_spelling := "BigInt"; Native.unobserved_arguments := 0 |}]
  | GenericBigInt => Native.SourcePath None false
      [{| Native.ident_spelling := "BigInt"; Native.unobserved_arguments := 1 |}]
  | UnitType => Native.SourceNonPath 0
  | ExplicitFloat64 => Native.SourcePath None false
      [{| Native.ident_spelling := "CanonicalFloat64"; Native.unobserved_arguments := 0 |}]
  end.

Definition fixture_terminal handle :=
  match handle with
  | QualifiedBigInt => "BigInt"
  | GenericBigInt => "BigInt<Proc>"
  | UnitType => "()"
  | ExplicitFloat64 => "CanonicalFloat64"
  end.

Definition fixture_native_handle (category : option FixtureHandle) := category.
Definition fixture_collection (_ : option FixtureHandle) : option nat := None.

Example a_qualified_native_declaration_supplies_both_original_dispatches :
  source_schema fixture_native_handle fixture_terminal (Some QualifiedBigInt) = Some (SignedAtom None) /\
  scalar_writer_observation fixture_native_handle fixture_collection fixture_ast (Some QualifiedBigInt) =
    Some CanonicalBigIntegerWriter.
Proof. split; reflexivity. Qed.

Example generic_spelling_and_last_identifier_remain_distinct_observations :
  source_schema fixture_native_handle fixture_terminal (Some GenericBigInt) = None /\
  scalar_writer_observation fixture_native_handle fixture_collection fixture_ast (Some GenericBigInt) =
    Some CanonicalBigIntegerWriter.
Proof. split; reflexivity. Qed.

Example a_unit_declaration_preserves_both_actual_source_views :
  source_schema fixture_native_handle fixture_terminal (Some UnitType) = Some UnitAtom /\
  scalar_writer_observation fixture_native_handle fixture_collection fixture_ast (Some UnitType) = Some DebugWriter.
Proof. split; reflexivity. Qed.

Example an_explicit_float_wrapper_preserves_both_actual_source_views :
  source_schema fixture_native_handle fixture_terminal (Some ExplicitFloat64) = Some (FloatAtom 64) /\
  scalar_writer_observation fixture_native_handle fixture_collection fixture_ast (Some ExplicitFloat64) = Some DebugWriter.
Proof. split; reflexivity. Qed.

Example absent_metadata_and_nonpath_metadata_keep_distinct_writer_operations :
  scalar_writer_observation fixture_native_handle fixture_collection fixture_ast None = Some EmptyFramedWriter /\
  scalar_writer_observation fixture_native_handle fixture_collection fixture_ast (Some UnitType) = Some DebugWriter /\
  EmptyFramedWriter <> DebugWriter.
Proof. repeat split; try reflexivity; discriminate. Qed.

Module Literal := RewriteNativeLiteralTyping.RewriteNativeLiteralTyping.

Definition installed_inbound_has_carrier_branch carrier :=
  match carrier with
  | Literal.StringCarrier | Literal.IntegerCarrier | Literal.BooleanCarrier => true
  | _ => false
  end.

Example generated_float_schema_admission_does_not_supply_an_inbound_carrier_branch :
  schema_from_terminal "f64" = Some (FloatAtom 64) /\
  installed_inbound_has_carrier_branch Literal.FloatCarrier = false.
Proof. split; reflexivity. Qed.

Theorem the_current_inbound_carrier_branch_roster_is_exact : forall carrier,
  installed_inbound_has_carrier_branch carrier = true <->
  carrier = Literal.StringCarrier \/ carrier = Literal.IntegerCarrier \/ carrier = Literal.BooleanCarrier.
Proof. intros carrier. destruct carrier; cbn; intuition discriminate. Qed.

Theorem complete_literal_carrier_support_is_not_implied_by_generated_unit_schema :
  schema_from_terminal "()" = Some UnitAtom /\
  installed_inbound_has_carrier_branch Literal.UnitCarrier = false.
Proof. split; reflexivity. Qed.

End RewriteGeneratedNativeDispatch.
