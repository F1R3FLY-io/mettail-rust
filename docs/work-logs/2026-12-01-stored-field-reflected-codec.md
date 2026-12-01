# Stored field reflected codec

Task 14734 adds canonical Scope and Bound labels to the existing reflected Par envelope.

Scope retains its multiple flag, arity, and one body child. Bound retains depth and slot as separate unsigned 32-bit coordinates.

The strict decoder rejects noncanonical decimal forms, excess coordinates, and incorrect child counts. The context checks the exact owner and marker envelope.

The new head observation retains the actual marker. The original view method still requires a true ground marker.

The stored-field check takes the caller's checked child markers. A Scope marker equals its body marker. A Bound marker is false.

The caller must validate each child before this check establishes complete marker agreement. The false marker records hereditary Bound presence, not lexical invalidity.

The implementation reuses nine codec and marker laws from InstalledStoredFieldTransport. The model, receipt, log, object, and all 84 dependency sources match the existing checked evidence.

Two generated properties passed with 64 cases each. They check actual assembled and serialized values, malformed labels, exact resource limits, cancellation, and refusal.

All 16 scoped tests passed in the shared R8 batch. The batch retained unchanged source hashes and used one build job, 14 GiB, and no swap.

The results include 13 existing codec controls and the strict nonground-marker control. Receipts and logs are in `formal/rocq/prattail_wpda_runtime/evidence/20261128-owned-synthesized-actions-r1/` as `rust-r8-check-1` and `rust-r8-check-2`.

This component makes no parent completion claim.

The task 14735 review found no M1 caller for the proposed host shift extension. That extra component is cancelled. Existing live shift behavior remains unchanged. The codec model does not prove shift overflow behavior.

Task 14586 retains kernel admission, source publication, and actual C(f) -> D(f) execution. Retained Apply and MApply still need their exact transport contract.
