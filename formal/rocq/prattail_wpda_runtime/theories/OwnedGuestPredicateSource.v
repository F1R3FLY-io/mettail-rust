From Stdlib Require Import List.
From RhoBridge Require Import MonikerLeafOperations FltSelectorBinding.
From PrattailWpdaRuntime Require Import OwnedActionSourceRetention.
Import ListNotations KnownRosterLeaves.
Set Implicit Arguments.

Module OwnedGuestPredicateSource.
Module F := SelectorPayloadComposition.
Module R := OwnedActionSourceRetention.OwnedActionSourceRetention.

Section SelectedEvent.
Context {Capture : Type}.
Variable lookup : @R.Lookup Capture.
Variable construct : @R.Constructor Capture F.Node.

Theorem retained_capture_event_uses_original_selector_close :
  forall path (retained : @R.RetainedField Capture F.Node)
    maximum depth roster event,
  R.retain_field lookup construct (R.CaptureField path) = Some retained ->
  F.checked_node CloseLeaf maximum depth roster (R.constructed_field retained) = Some event ->
  exists captured,
    lookup path = Some captured /\
    R.original_payloads retained = [captured] /\
    R.selected_field retained = R.CaptureField path /\
    R.original_field lookup construct (R.CaptureField path) =
      Some (R.constructed_field retained) /\
    event = F.reference_close_node depth roster (R.constructed_field retained) /\
    F.payload event = F.payload (R.constructed_field retained).
Proof.
  intros path retained maximum depth roster event Hretain Hclose.
  pose proof (@R.capture_retention_keeps_the_actual_source_payload
    Capture F.Node lookup construct path retained Hretain)
    as [captured [Hpayload [Hlookup Hfield]]].
  pose proof (@R.retention_uses_the_original_constructor_result
    Capture F.Node lookup construct (R.CaptureField path)) as Hconstruct.
  rewrite Hretain in Hconstruct. cbn in Hconstruct.
  pose proof (@F.successful_close_is_reference_close maximum depth roster
    (R.constructed_field retained) event Hclose) as Hreference.
  pose proof (@F.successful_node_has_exact_selector_and_unchanged_payload CloseLeaf
    maximum depth roster (R.constructed_field retained) event Hclose)
    as [_ Hunchanged].
  exists captured. repeat split; try assumption. symmetry. exact Hconstruct.
Qed.
End SelectedEvent.

Print Assumptions retained_capture_event_uses_original_selector_close.
End OwnedGuestPredicateSource.
