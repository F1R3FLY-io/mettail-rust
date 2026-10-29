From Stdlib Require Import List String Arith Bool.
From PrattailWpdaRuntime Require Import KeywordReservation.
From RhoBridge Require Import DdlFinishErasure.
Import ListNotations.
Open Scope string_scope.

Inductive CarrierSyntax :=
| NamedCarrier (name : string)
| BooleanCarrier
| StringCarrier.

Definition carrier_text (value : CarrierSyntax) : string :=
  match value with
  | NamedCarrier name => name
  | BooleanCarrier => "bool"
  | StringCarrier => "str"
  end.

Definition legacy_read (token : TokenKind) (text : string) : option CarrierSyntax :=
  match token with
  | Ident => Some (NamedCarrier text)
  | Fixed 0 => Some BooleanCarrier
  | _ => None
  end.

Definition extended_read (token : TokenKind) (text : string) : option CarrierSyntax :=
  match token with
  | Fixed 1 => Some StringCarrier
  | _ => legacy_read token text
  end.

Definition token_spelling (token : TokenKind) (text : string) : Prop :=
  match token with
  | Fixed 0 => text = "bool"
  | Fixed 1 => text = "str"
  | _ => True
  end.

Theorem prior_carrier_readings_are_preserved : forall token text value,
  legacy_read token text = Some value -> extended_read token text = Some value.
Proof.
  intros [|[|[|n]]] text value H; simpl in *; congruence.
Qed.

Theorem only_the_missing_string_reading_is_added : forall token text value,
  extended_read token text = Some value <->
  legacy_read token text = Some value \/
  token = Fixed 1 /\ value = StringCarrier.
Proof.
  intros [|[|[|n]]] text value; simpl; split; intro H;
    intuition congruence.
Qed.

Theorem admitted_carrier_spelling_is_exact : forall token text value,
  token_spelling token text ->
  extended_read token text = Some value -> carrier_text value = text.
Proof.
  intros [|[|[|n]]] text value VALID READ; simpl in *;
    inversion READ; subst; reflexivity.
Qed.

Theorem existing_keyword_redeclaration_preserves_lexing : forall reserved keyword alts,
  In keyword reserved ->
  resolve_accept (reserved ++ [keyword]) alts = resolve_accept reserved alts.
Proof.
  intros reserved keyword [|[|primary] tail] IN; try reflexivity.
  unfold resolve_accept. rewrite existsb_app. simpl.
  destruct (Nat.eqb primary keyword) eqn:EQUAL.
  - apply Nat.eqb_eq in EQUAL. subst primary.
    rewrite (existsb_eqb_in keyword reserved IN). reflexivity.
  - now rewrite orb_false_r.
Qed.

Theorem string_keyword_keeps_its_own_accept :
  resolve_accept [0; 1] [Fixed 1; Ident] = [Fixed 1] /\
  seed_source 1 true true = SeedFixed 1.
Proof.
  split.
  - apply T3_reserving_removes_ident_co_accept. simpl; auto.
  - apply T8_nullary_keyword_lexfork_seeds_own_accept.
Qed.

Definition source_token (name : string) : TokenKind :=
  if String.eqb name "bool" then Fixed 0
  else if String.eqb name "str" then Fixed 1 else Ident.

Definition scalar_names : list string :=
  ["i8"; "i16"; "i32"; "i64"; "i128"; "isize";
   "u8"; "u16"; "u32"; "u64"; "u128"; "usize"; "BigInt";
   "BigRat"; "Fixed"; "f32"; "f64"; "Bytes"; "bool"; "str"; "String"].

Theorem complete_scalar_roster_has_exact_carrier_readings :
  Forall (fun name => exists value,
    extended_read (source_token name) name = Some value /\
    carrier_text value = name) scalar_names.
Proof.
  unfold scalar_names. repeat constructor; eexists; split; reflexivity.
Qed.

Theorem reserved_string_witness_was_missing :
  legacy_read (source_token "str") "str" = None /\
  extended_read (source_token "str") "str" = Some StringCarrier.
Proof. split; reflexivity. Qed.

Theorem boolean_and_named_string_controls_are_unchanged :
  legacy_read (source_token "bool") "bool" =
    extended_read (source_token "bool") "bool" /\
  legacy_read (source_token "String") "String" =
    extended_read (source_token "String") "String".
Proof. split; reflexivity. Qed.

Definition category_payload (closed : bool) (category : string)
    (carrier : CarrierSyntax) : string * list string :=
  (if closed then "category-noadmit-carrier" else "category-carrier",
    [category; carrier_text carrier]).

Theorem string_constructor_has_exact_existing_category_payload :
  forall closed category,
  category_payload closed category StringCarrier =
  category_payload closed category (NamedCarrier "str").
Proof. reflexivity. Qed.

Theorem category_payload_preserves_name_flag_and_order :
  forall closed category token text value,
  token_spelling token text -> extended_read token text = Some value ->
  category_payload closed category value =
  (if closed then "category-noadmit-carrier" else "category-carrier",
    [category; text]).
Proof.
  intros. unfold category_payload.
  now rewrite (admitted_carrier_spelling_is_exact token text value H H0).
Qed.

Theorem carrier_text_uses_existing_encoder_erasure :
  forall A B (erase : A -> B) (build_a : string -> A) (build_b : string -> B),
  (forall text, erase (build_a text) = build_b text) ->
  forall value values,
  map erase (values ++ [build_a (carrier_text value)])%list =
    (map erase values ++ [build_b (carrier_text value)])%list.
Proof.
  intros. now apply text_constructor_erases_exactly.
Qed.
