From Stdlib Require Import List.
From IndexedScope Require Import RewriteScopeActionAssociation.
From RhoBridge Require Import CaptureTokenSamplingAdapter.
Import ListNotations.
Module RewriteFieldSamplingDispatch.
Module Assembly := RewriteScopeActionAssociation.RewriteScopeActionAssociation.
Inductive Source := ParameterSource (identity category : nat)
  | SingleScope (identity domain body_category : nat)
  | MultipleScope (identity domain body_category : nat)
  | TokenCapture (kind : nat) | GuestCapture (opener closer : nat).
Record Request := request {
  physical_ordinal : nat;
  original_source : Source;
  supplied_depth : nat;
  ambient_environment : list nat
}.
Inductive Field := Optional (original : Request) | Required (original : Request).
Definition dispatch {Value : Type} (sample : Request -> option Value) field :=
  match field with
  | Optional _ => ([], Some None)
  | Required original => ([original], option_map (@Some Value) (sample original))
  end.
Definition assemble {Value : Type} (sample : Request -> option Value) fields :=
  Assembly.assemble (fun field => snd (dispatch sample field)) fields.

Theorem optional_dispatch_preserves_position_without_sampling :
  forall Value (sample : Request -> option Value) original,
  dispatch sample (Optional original) = ([], Some None).
Proof. reflexivity. Qed.

Theorem required_dispatch_retains_the_exact_original_call :
  forall Value (sample : Request -> option Value) ordinal source depth environment,
  dispatch sample (Required (request ordinal source depth environment)) =
    ([request ordinal source depth environment],
     option_map (@Some Value) (sample (request ordinal source depth environment))).
Proof. reflexivity. Qed.
End RewriteFieldSamplingDispatch.
