From Stdlib Require Import List Arith.
From IntegratedRewrite Require Import RewriteConstructorArguments.
From RuntimeGrammar Require Import InstalledFltHeadCodec.
Import ListNotations.

Module InstalledArgumentInverse.

Section Gather.
Context {Value : Type}.

Fixpoint checked_gather (sorts ordinals : list nat) (semantic : list Value)
    : option (list (nat * Value)) :=
  match sorts, ordinals with
  | [], [] => Some []
  | sort :: later_sorts, ordinal :: later_ordinals =>
      match nth_error semantic ordinal with
      | None => None
      | Some value =>
          match checked_gather later_sorts later_ordinals semantic with
          | None => None
          | Some later => Some ((sort, value) :: later)
          end
      end
  | _, _ => None
  end.

Theorem checked_gather_restores_exact_physical_order :
  forall sorts ordinals semantic physical,
  List.length sorts = List.length physical ->
  List.length ordinals = List.length physical ->
  (forall position ordinal,
    nth_error ordinals position = Some ordinal ->
    nth_error semantic ordinal = nth_error physical position) ->
  checked_gather sorts ordinals semantic = Some (combine sorts physical).
Proof.
  induction sorts as [|sort sorts IH];
    intros ordinals semantic physical Hsorts Hordinals Hvalues;
    destruct ordinals as [|ordinal ordinals];
    destruct physical as [|value physical];
    cbn in Hsorts, Hordinals; try discriminate.
  - reflexivity.
  - injection Hsorts as Hsorts. injection Hordinals as Hordinals.
    assert (Hhead : nth_error semantic ordinal = Some value).
    { apply (Hvalues 0 ordinal). reflexivity. }
    cbn [checked_gather]. rewrite Hhead.
    rewrite (IH ordinals semantic physical Hsorts Hordinals).
    + reflexivity.
    + intros position selected Hselected.
      exact (Hvalues (S position) selected Hselected).
Qed.

End Gather.
End InstalledArgumentInverse.
