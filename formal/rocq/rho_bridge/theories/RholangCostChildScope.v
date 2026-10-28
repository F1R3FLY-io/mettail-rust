From Stdlib Require Import List Arith Lia.
From RhoBridge Require Import RholangInheritedBindingFold RholangSourceScope.
Import ListNotations.
Import InheritedBindingFold.

Module RholangCostChildScope.

Inductive ChildKind := NameChild | ProcChild | SignatureChild |
  StackChild | ChainChild | ReceiveRowsChild.

Inductive CostCase :=
| GroundVariableCase
| GroundQuoteCase
| HashCase
| CompoundCase
| SignatureGroupCase
| StackLiftCase
| StackParallelCase
| EmptyChainCase
| ChainBatchCase (signatures : nat) (grouped_tail : bool)
| ChainGroupCase
| SignedPlainCase
| SignedReceiveCase
| SignedTransferCase
| SignedBindSignatureCase
| SignedBindSourceCase.

Definition child_kinds (case : CostCase) : list ChildKind :=
  match case with
  | GroundVariableCase | EmptyChainCase => []
  | GroundQuoteCase | SignedBindSourceCase => [NameChild]
  | HashCase => [ProcChild]
  | CompoundCase => [SignatureChild; SignatureChild]
  | SignatureGroupCase | SignedBindSignatureCase => [SignatureChild]
  | StackLiftCase => [ChainChild]
  | StackParallelCase => [StackChild; ChainChild]
  | ChainBatchCase count grouped =>
      repeat SignatureChild count ++ if grouped then [StackChild] else []
  | ChainGroupCase => [StackChild]
  | SignedPlainCase => [SignatureChild; ProcChild]
  | SignedReceiveCase | SignedTransferCase => [SignatureChild; ReceiveRowsChild]
  end.

Definition scheduled_children (case : CostCase) (parent_env : nat) :=
  map (fun kind => (kind, parent_env)) (child_kinds case).

Theorem scheduled_child_count_matches_roster : forall case parent_env,
  length (scheduled_children case parent_env) = length (child_kinds case).
Proof. intros; apply length_map. Qed.

Theorem every_cost_child_keeps_parent_environment : forall case parent_env kind assigned,
  In (kind, assigned) (scheduled_children case parent_env) -> assigned = parent_env.
Proof.
  intros case parent_env kind assigned H. apply in_map_iff in H.
  destruct H as [source [Equal Member]]. inversion Equal. reflexivity.
Qed.

Theorem every_source_child_is_scheduled : forall case parent_env kind,
  In kind (child_kinds case) -> In (kind, parent_env) (scheduled_children case parent_env).
Proof.
  intros case parent_env kind Member. unfold scheduled_children.
  apply in_map_iff. exists kind. auto.
Qed.

Theorem source_order_and_environment_are_preserved : forall case parent_env index,
  nth_error (scheduled_children case parent_env) index =
  option_map (fun kind => (kind, parent_env)) (nth_error (child_kinds case) index).
Proof. intros; apply nth_error_map. Qed.

Theorem distinct_environment_is_never_substituted : forall case parent_env other_env kind,
  parent_env <> other_env -> ~ In (kind, other_env) (scheduled_children case parent_env).
Proof.
  intros case parent_env other_env kind Distinct Member.
  pose proof (every_cost_child_keeps_parent_environment _ _ _ _ Member). congruence.
Qed.

Theorem siblings_keep_the_same_parent : forall case parent_env first second left_env right_env,
  In (first, left_env) (scheduled_children case parent_env) ->
  In (second, right_env) (scheduled_children case parent_env) ->
  left_env = parent_env /\ right_env = parent_env.
Proof. intros; split; eapply every_cost_child_keeps_parent_environment; eauto. Qed.

Theorem each_cost_child_preserves_lexical_lookup :
  forall (environments : nat -> Scope) case parent_env kind assigned key,
  In (kind, assigned) (scheduled_children case parent_env) ->
  lookup_scope key (environments assigned) = lookup_scope key (environments parent_env).
Proof.
  intros environments case parent_env kind assigned key Member.
  now rewrite (every_cost_child_keeps_parent_environment _ _ _ _ Member).
Qed.

Theorem chain_batch_has_one_grouped_tail : forall count parent_env,
  scheduled_children (ChainBatchCase count true) parent_env =
    repeat (SignatureChild, parent_env) count ++ [(StackChild, parent_env)].
Proof.
  intros; unfold scheduled_children, child_kinds.
  rewrite map_app, map_repeat. reflexivity.
Qed.

Definition cost_edge_role (_tag _index : nat) := OrdinaryChild.

Theorem ordinary_cost_edge_preserves_binding_depth : forall maximum operation depth tag index,
  child_depth maximum operation depth (cost_edge_role tag index) = Some depth.
Proof. intros; apply ordinary_child_keeps_parent_depth. Qed.

Theorem cost_sibling_results_do_not_change_inherited_depth :
  forall A maximum tag index operation depth (first second : Operation -> nat -> option A) x y,
  first operation depth = Some x -> second operation depth = Some y ->
  evaluate_children maximum cost_edge_role tag index operation depth [first; second] = Some [x; y].
Proof.
  intros A maximum tag index operation depth first second x y First Second.
  eapply siblings_do_not_inherit_each_others_depth; eauto;
    apply ordinary_cost_edge_preserves_binding_depth.
Qed.

Theorem enclosing_binders_select_local_or_shift_outer_reference : forall scope slots key,
  lookup_scope key (extend_scope scope slots) =
    match assigned_index slots key with
    | Some index => Some index
    | None => option_map (fun index => index + length slots) (lookup_scope key scope)
    end.
Proof. exact extension_preserves_selected_slot_or_shifted_outer_lookup. Qed.

Theorem cost_child_under_binders_uses_the_extended_environment :
  forall (environments : nat -> Scope) case parent_env kind assigned scope slots key,
  environments parent_env = extend_scope scope slots ->
  In (kind, assigned) (scheduled_children case parent_env) ->
  lookup_scope key (environments assigned) =
    match assigned_index slots key with
    | Some index => Some index
    | None => option_map (fun index => index + length slots) (lookup_scope key scope)
    end.
Proof.
  intros environments case parent_env kind assigned scope slots key Extended Member.
  rewrite (each_cost_child_preserves_lexical_lookup _ _ _ _ _ _ Member), Extended.
  apply enclosing_binders_select_local_or_shift_outer_reference.
Qed.

End RholangCostChildScope.
