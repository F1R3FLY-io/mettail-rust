From Stdlib Require Import List Bool PeanoNat.
From IntegratedRewrite Require Import RewriteVariantFieldLayout.
Import ListNotations.
Module A := RewriteConstructorArguments.RewriteConstructorArguments.
Module P := RewriteConstructorArguments.Params.
Module L := RewriteVariantFieldLayout.RewriteVariantFieldLayout.

Module RewriteOwnedFieldLayout.

Definition actual_lookup selected name leaves :=
  match find (fun leaf => Nat.eqb name (L.leaf_name leaf)) leaves with
  | Some leaf => if L.is_selected selected leaf then None else Some leaf
  | None => None
  end.

Theorem actual_lookup_refines_existing_success : forall selected name leaves leaf,
  actual_lookup selected name leaves = Some leaf ->
  L.lookup_leaf selected name leaves = Some leaf.
Proof.
  intros selected name leaves leaf.
  unfold actual_lookup, L.lookup_leaf.
  induction leaves as [|first rest IH]; cbn; [discriminate|].
  destruct (Nat.eqb name (L.leaf_name first)) eqn:Hname.
  - destruct (L.is_selected selected first); cbn; [discriminate|auto].
  - destruct (L.is_selected selected first); cbn; exact IH.
Qed.

Theorem selected_first_spelling_match_stops_lookup : forall selected name leaves first,
  find (fun leaf => Nat.eqb name (L.leaf_name leaf)) leaves = Some first ->
  L.is_selected selected first = true ->
  actual_lookup selected name leaves = None.
Proof.
  intros selected name leaves first Hfirst Hselected.
  unfold actual_lookup. now rewrite Hfirst, Hselected.
Qed.

Example selected_first_match_does_not_fall_through :
  let scope := P.Build_Leaf (P.LAbstraction 1 0 7 9) false in
  let later := P.Build_Leaf (P.LSimple 2 7 9) false in
  actual_lookup (Some scope) 7 [scope; later] = None /\
  L.lookup_leaf (Some scope) 7 [scope; later] = Some later.
Proof. split; reflexivity. Qed.

End RewriteOwnedFieldLayout.
