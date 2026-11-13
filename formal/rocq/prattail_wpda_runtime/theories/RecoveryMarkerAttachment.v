From Stdlib Require Import List.
Import ListNotations.

Module RecoveryMarkerAttachment.
Section Attachment.
Context {Token Factor Error : Type}.

Record prefix := {
  prefix_tokens : list Token;
  prefix_factors : list Factor
}.

Inductive attachment :=
| Bare (marker : Token)
| Unary (factor : Factor) (marker : Token)
| Binary (factor : option Factor) (before : prefix) (marker : Token).

Definition factor_word (factor : option Factor) : list Factor :=
  match factor with None => [] | Some value => [value] end.

Definition marker_factor (family_b : bool) (repair : option Factor) :=
  if family_b then None else repair.

Definition attach (before : option prefix) (marker : Token)
    (factor : option Factor) : attachment :=
  match before with
  | None => match factor with None => Bare marker | Some value => Unary value marker end
  | Some value => Binary factor value marker
  end.

Definition tokens (result : attachment) : list Token :=
  match result with
  | Bare marker | Unary _ marker => [marker]
  | Binary _ before marker => prefix_tokens before ++ [marker]
  end.

Definition factors (result : attachment) : list Factor :=
  match result with
  | Bare _ => []
  | Unary factor _ => [factor]
  | Binary factor before _ => factor_word factor ++ prefix_factors before
  end.

Definition before_tokens (before : option prefix) :=
  match before with None => [] | Some value => prefix_tokens value end.

Definition before_factors (before : option prefix) :=
  match before with None => [] | Some value => prefix_factors value end.

Definition reseed before marker family_b repair :=
  attach before marker (marker_factor family_b repair).

Definition pop_request (family_b : bool) (repair : option Factor) :=
  if family_b then [repair] else [].

Theorem exact_marker_projection : forall before marker factor,
  tokens (attach before marker factor) = before_tokens before ++ [marker].
Proof. intros [before|] marker [factor|]; reflexivity. Qed.

Theorem ordered_factor_retention : forall before marker factor,
  factors (attach before marker factor) = factor_word factor ++ before_factors before.
Proof. intros [before|] marker [factor|]; simpl; try rewrite app_nil_r; reflexivity. Qed.

Theorem empty_nonunit_retains_factor : forall marker factor,
  factors (attach None marker (Some factor)) = [factor].
Proof. reflexivity. Qed.

Theorem nonempty_branch_unchanged : forall before marker factor,
  attach (Some before) marker factor = Binary factor before marker.
Proof. reflexivity. Qed.

Theorem unit_attachment_preserves_factors : forall before marker,
  factors (attach before marker None) = before_factors before.
Proof. intros [before|] marker; reflexivity. Qed.

Theorem ordinary_repair_has_one_attachment_and_no_pop : forall before marker factor,
  factors (reseed before marker false (Some factor)) = [factor] ++ before_factors before /\
  pop_request false (Some factor) = [].
Proof. intros; split; [apply ordered_factor_retention | reflexivity]. Qed.

Theorem family_b_preserves_attachment_and_charges_pop_once : forall before marker factor,
  factors (reseed before marker true (Some factor)) = before_factors before /\
  pop_request true (Some factor) = [Some factor].
Proof. intros; split; [apply unit_attachment_preserves_factors | reflexivity]. Qed.

Theorem family_b_unit_still_requests_one_pop :
  pop_request true None = [None].
Proof. reflexivity. Qed.

Theorem old_empty_fold_loses_nonunit_factor : forall marker factor,
  factors (Bare marker) <> factors (attach None marker (Some factor)).
Proof. discriminate. Qed.

Inductive admission :=
| Admitted (result : attachment)
| Refused (error : Error).

Definition publish (result : admission) : (list attachment + Error)%type :=
  match result with
  | Admitted value => inl [value]
  | Refused error => inr error
  end.

Theorem attachment_refusal_prevents_publication : forall error,
  publish (Refused error) = inr error.
Proof. reflexivity. Qed.

End Attachment.

Print Assumptions exact_marker_projection.
Print Assumptions ordered_factor_retention.
Print Assumptions empty_nonunit_retains_factor.
Print Assumptions nonempty_branch_unchanged.
Print Assumptions unit_attachment_preserves_factors.
Print Assumptions ordinary_repair_has_one_attachment_and_no_pop.
Print Assumptions family_b_preserves_attachment_and_charges_pop_once.
Print Assumptions family_b_unit_still_requests_one_pop.
Print Assumptions old_empty_fold_loses_nonunit_factor.
Print Assumptions attachment_refusal_prevents_publication.
End RecoveryMarkerAttachment.
