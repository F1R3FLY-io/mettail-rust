From Stdlib Require Import List String Arith.
From PrattailWpdaRuntime Require Import InfixClassifierProjection
  BinderRuleProjection MixfixDescriptorProjection.
Import ListNotations.
Open Scope string_scope.
Set Implicit Arguments.

Module InfixTokenCapture.
Module B := BinderRuleProjection.BinderRuleProjection.
Module M := MixfixDescriptorProjection.MixfixDescriptorProjection.

Definition capture_part name bind preceding : M.MixfixPart :=
  {| M.operand_category := name;
     M.param_name := match bind with Some bound => bound | None => "__tok_" ++ name end;
     M.preceding_terminals := preceding; M.following_terminals := [];
     M.repetition := None; M.capture_kind := Some name |}.

Theorem capture_part_exact : forall name bind preceding,
  M.operand_category (capture_part name bind preceding) = name /\
  M.param_name (capture_part name bind preceding) =
    match bind with Some bound => bound | None => "__tok_" ++ name end /\
  M.preceding_terminals (capture_part name bind preceding) = preceding /\
  M.following_terminals (capture_part name bind preceding) = [] /\
  M.repetition (capture_part name bind preceding) = None /\
  M.capture_kind (capture_part name bind preceding) = Some name.
Proof. intros; repeat split; reflexivity. Qed.

Theorem capture_name_reuses_binder_convention : forall reader name bind preceding,
  M.param_name (capture_part (B.spelling reader name)
    (option_map (B.spelling reader) bind) preceding) = B.token_name reader name bind.
Proof. intros reader name [bound|] preceding; reflexivity. Qed.

Record Cursor := {
  parts : list M.MixfixPart;
  preceding_buffer : list string;
  simple_index : nat;
  syntax_index : nat
}.

Definition append_capture name bind cursor :=
  {| parts := (parts cursor ++ [capture_part name bind (preceding_buffer cursor)])%list;
     preceding_buffer := []; simple_index := simple_index cursor;
     syntax_index := S (syntax_index cursor) |}.

Theorem capture_updates_only_syntax_cursor : forall name bind cursor,
  simple_index (append_capture name bind cursor) = simple_index cursor /\
  syntax_index (append_capture name bind cursor) = S (syntax_index cursor) /\
  preceding_buffer (append_capture name bind cursor) = [].
Proof. intros; repeat split; reflexivity. Qed.

Theorem capture_appends_exact_part_without_changing_prefix : forall name bind cursor,
  parts (append_capture name bind cursor) =
    (parts cursor ++ [capture_part name bind (preceding_buffer cursor)])%list /\
  firstn (List.length (parts cursor)) (parts (append_capture name bind cursor)) = parts cursor /\
  List.length (parts (append_capture name bind cursor)) = S (List.length (parts cursor)).
Proof.
  intros; cbn; split; [reflexivity|]; split.
  - rewrite firstn_app, firstn_all, Nat.sub_diag; cbn; apply app_nil_r.
  - rewrite app_length; cbn; apply Nat.add_1_r.
Qed.

Print Assumptions capture_part_exact.
Print Assumptions capture_name_reuses_binder_convention.
Print Assumptions capture_updates_only_syntax_cursor.
Print Assumptions capture_appends_exact_part_without_changing_prefix.
End InfixTokenCapture.
