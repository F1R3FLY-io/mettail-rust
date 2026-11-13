From Stdlib Require Import List Arith Lia.
Import ListNotations.

Module RecoveryEventIndex.
Section Events.
Context {Event : Type}.

Definition record (events : list Event) (event : Event) :=
  (length events, events ++ [event]).

Theorem recorded_serial_recovers_exact_event : forall events event,
  nth_error (snd (record events event)) (fst (record events event)) = Some event.
Proof.
  intros; unfold record; simpl.
  rewrite nth_error_app2 by lia.
  rewrite Nat.sub_diag; reflexivity.
Qed.

Theorem later_events_preserve_recorded_event : forall (events : list Event) serial event later,
  nth_error events serial = Some event ->
  nth_error (events ++ later) serial = Some event.
Proof.
  intros events serial event later H.
  rewrite nth_error_app1; [exact H|].
  apply nth_error_Some; rewrite H; discriminate.
Qed.

Theorem consecutive_records_have_distinct_serials : forall events first second,
  fst (record events first) < fst (record (snd (record events first)) second).
Proof. intros; unfold record; simpl; rewrite app_length; simpl; lia. Qed.

Theorem reset_removes_every_event : forall serial,
  nth_error ([] : list Event) serial = None.
Proof. intros [|serial]; reflexivity. Qed.

End Events.
Print Assumptions recorded_serial_recovers_exact_event.
Print Assumptions later_events_preserve_recorded_event.
Print Assumptions consecutive_records_have_distinct_serials.
Print Assumptions reset_removes_every_event.
End RecoveryEventIndex.
