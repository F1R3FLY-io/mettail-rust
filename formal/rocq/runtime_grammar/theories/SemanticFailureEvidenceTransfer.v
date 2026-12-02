From Stdlib Require Import Lists.List.
Import ListNotations.

Module SemanticFailureEvidenceTransfer.
Section Ownership.
Context (Premise Step JudgmentProofWitness : Type).

Record ReturnedJudgments := returned_judgments {
  returned_rule : nat;
  returned_premise : nat;
  returned_proofs : list JudgmentProofWitness
}.

Record EntryOwner := entry_owner {
  entry_completed : list (list Premise);
  entry_active : option (list Premise);
  entry_fork : option (list Premise);
  entry_frontier : list (list Premise);
  entry_pending : option Premise;
  entry_judgments : option ReturnedJudgments
}.

Record PreparationOwner := preparation_owner {
  preparation_steps : list Step;
  preparation_current : option (list Premise);
  preparation_remaining : list (list Premise)
}.

Record PublicationOwner := publication_owner {
  publication_occurrences : list Step;
  publication_current : option Step;
  publication_remaining : list Step
}.

Inductive PhaseOwner :=
| EmptyOwner
| Entry (owned : EntryOwner)
| Preparation (owned : PreparationOwner)
| Publication (owned : PublicationOwner).

Definition visit_phase {A : Type}
    (premise_group : list Premise -> A -> A)
    (step : Step -> A -> A)
    (judgment_group : nat -> nat -> list JudgmentProofWitness -> A -> A)
    (owned : PhaseOwner) (initial : A) : A :=
  match owned with
  | EmptyOwner => initial
  | Entry e =>
      let a := fold_left (fun a group => premise_group group a)
        (entry_completed e) initial in
      let a := match entry_active e with
        | None => a | Some group => premise_group group a end in
      let a := match entry_fork e with
        | None => a | Some group => premise_group group a end in
      let a := fold_left (fun a group => premise_group group a)
        (entry_frontier e) a in
      let a := match entry_pending e with
        | None => a | Some p => premise_group [p] a end in
      match entry_judgments e with
      | None => a
      | Some j => judgment_group (returned_rule j) (returned_premise j)
          (returned_proofs j) a
      end
  | Preparation p =>
      let a := fold_left (fun a proof => step proof a)
        (preparation_steps p) initial in
      let a := match preparation_current p with
        | None => a | Some group => premise_group group a end in
      fold_left (fun a group => premise_group group a)
        (preparation_remaining p) a
  | Publication p =>
      let a := fold_left (fun a proof => step proof a)
        (publication_occurrences p) initial in
      let a := match publication_current p with
        | None => a | Some proof => step proof a end in
      fold_left (fun a proof => step proof a) (publication_remaining p) a
  end.

Record FailureEvidence := failure_evidence {
  retained_owner : PhaseOwner
}.

Definition visit_receipts {A : Type}
    (premise_group : list Premise -> A -> A)
    (step : Step -> A -> A)
    (judgment_group : nat -> nat -> list JudgmentProofWitness -> A -> A)
    (evidence : FailureEvidence) (initial : A) : A :=
  visit_phase premise_group step judgment_group (retained_owner evidence) initial.

Inductive TransferEffect :=
| Reserve | CopyReceipt | ComputeKey | Admit | PollCancellation.

Section Decisions.
Context (Success Refutation Undetermined Stats : Type).

Inductive Failure :=
| Refuted (reason : Refutation)
| UndeterminedFailure (reason : Undetermined) (work : nat) (stats : Stats).

Inductive OriginalDecision :=
| OriginalSuccess (result : Success)
| OriginalFailure (failure : Failure).

Inductive Decision :=
| Published (result : Success)
| Refused (failure : Failure) (evidence : FailureEvidence).

Definition transfer (failure : Failure) (owned : PhaseOwner)
    : Decision * list TransferEffect :=
  (Refused failure (failure_evidence owned), []).

Definition publish (result : OriginalDecision) (owned : PhaseOwner)
    : Decision * list TransferEffect :=
  match result with
  | OriginalSuccess value => (Published value, [])
  | OriginalFailure failure => transfer failure owned
  end.

Definition erase (result : Decision) : OriginalDecision :=
  match result with
  | Published value => OriginalSuccess value
  | Refused failure _ => OriginalFailure failure
  end.

Definition published_result (result : Decision) : option Success :=
  match result with Published value => Some value | Refused _ _ => None end.

Theorem failure_transfer_preserves_exact_owned_receipts :
  forall failure owned,
    match fst (transfer failure owned) with
    | Published _ => False
    | Refused _ evidence =>
        retained_owner evidence = owned /\
        forall (A : Type)
          (premise_group : list Premise -> A -> A)
          (step : Step -> A -> A)
          (judgment_group : nat -> nat -> list JudgmentProofWitness -> A -> A)
          (initial : A),
          visit_receipts premise_group step judgment_group evidence initial =
          visit_phase premise_group step judgment_group owned initial
    end.
Proof. intros; split; [reflexivity | intros; reflexivity]. Qed.

Theorem evidence_erasure_preserves_the_existing_decision :
  forall result owned, erase (fst (publish result owned)) = result.
Proof. intros result owned; destruct result; reflexivity. Qed.

Theorem failure_transfer_is_terminal_and_effect_free :
  forall failure owned,
    fst (transfer failure owned) = Refused failure (failure_evidence owned) /\
    snd (transfer failure owned) = [] /\
    published_result (fst (transfer failure owned)) = None.
Proof. intros; repeat split; reflexivity. Qed.

End Decisions.
End Ownership.
End SemanticFailureEvidenceTransfer.
