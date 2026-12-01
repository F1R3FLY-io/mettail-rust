From Stdlib Require Import Init.Datatypes.
Set Implicit Arguments.

Module IndependentGrammarPublication.

Definition publish {Bytes Error Semantic : Type}
    (grammar : Bytes + Error) (semantic : Semantic)
    : (option Bytes * option Error) * Semantic :=
  (match grammar with
   | inl bytes => (Some bytes, None)
   | inr error => (None, Some error)
   end, semantic).

Theorem independent_grammar_publication_is_exact :
  forall (Bytes Error Semantic : Type)
    (grammar : Bytes + Error) (semantic : Semantic),
    snd (publish grammar semantic) = semantic /\
    match grammar with
    | inl bytes => fst (publish grammar semantic) = (Some bytes, None)
    | inr error => fst (publish grammar semantic) = (None, Some error)
    end.
Proof.
  intros Bytes Error Semantic [bytes | error] semantic;
    split; reflexivity.
Qed.

End IndependentGrammarPublication.
