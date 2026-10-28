From Stdlib Require Import List Arith Lia Relations Relation_Operators.
From Trampoline Require Import WorklistFoldEquivalence.
From RhoBridge Require Import RholangWorklistStorage RholangCostSurface.
Import ListNotations.
Import RholangCostSurface.RholangCostSurface.

Module RholangCostWorklist.

Fixpoint nodes (input : tree) : nat :=
  match input with Node _ children => S (forest_nodes children) end
with forest_nodes (children : forest) : nat :=
  match children with
  | FNil => 0
  | FCons head tail => nodes head + forest_nodes tail
  end.

Fixpoint children (inputs : forest) : list tree :=
  match inputs with
  | FNil => []
  | FCons head tail => head :: children tail
  end.

Definition weight (job : Work tree) : nat :=
  match job with Enter input => 2 * nodes input | Combine _ _ => 1 end.
Definition work_weight (work : list (Work tree)) : nat := total weight work.
Definition potential (work : list (Work tree)) (values : nat) :=
  work_weight work + values.

Lemma work_weight_app : forall first second,
  work_weight (first ++ second) = work_weight first + work_weight second.
Proof.
  induction first as [|job rest IH]; intros second.
  - reflexivity.
  - change (weight job + work_weight (rest ++ second) =
      weight job + work_weight rest + work_weight second).
    rewrite IH. lia.
Qed.

Lemma child_work_weight : forall inputs,
  work_weight (map (@Enter tree) (children inputs)) = 2 * forest_nodes inputs.
Proof.
  induction inputs as [|head tail IH].
  - reflexivity.
  - change (2 * nodes head + work_weight (map (@Enter tree) (children tail)) =
      2 * (nodes head + forest_nodes tail)).
    rewrite IH. lia.
Qed.

Lemma work_frames_bounded_by_weight : forall work,
  length work <= work_weight work.
Proof.
  induction work as [|job rest IH]; [reflexivity|].
  change (S (length rest) <= weight job + work_weight rest).
  destruct job as [[tag inputs]|arity input]; cbn [weight nodes]; lia.
Qed.

Inductive transition : (list (Work tree) * nat) -> (list (Work tree) * nat) -> Prop :=
| Expand : forall tag inputs work values,
    transition (Enter (Node tag inputs) :: work, values)
      (map (@Enter tree) (children inputs) ++
        Combine (length (children inputs)) (Node tag inputs) :: work, values)
| Leaf : forall tag work values,
    transition (Enter (Node tag FNil) :: work, values) (work, S values)
| Alias : forall tag child work values,
    transition (Enter (Node tag (FCons child FNil)) :: work, values)
      (Enter child :: work, values)
| Assemble : forall input arity work values,
    arity <= values ->
    transition (Combine arity input :: work, values) (work, values - arity + 1).

Definition reachable := clos_refl_trans_1n _ transition.

Theorem transition_does_not_increase_potential : forall before after,
  transition before after ->
  potential (fst after) (snd after) <= potential (fst before) (snd before).
Proof.
  intros before after H; destruct H; cbn [fst snd potential].
  - change (work_weight (map (@Enter tree) (children inputs) ++
        Combine (length (children inputs)) (Node tag inputs) :: work) + values <=
        2 * S (forest_nodes inputs) + work_weight work + values).
    rewrite work_weight_app, child_work_weight.
    change (2 * forest_nodes inputs + (1 + work_weight work) + values <=
      2 * S (forest_nodes inputs) + work_weight work + values). lia.
  - change (work_weight work + S values <= 2 * 1 + work_weight work + values). lia.
  - change (2 * nodes child + work_weight work + values <=
      2 * S (nodes child + 0) + work_weight work + values). lia.
  - change (work_weight work + (values - arity + 1) <=
      1 + work_weight work + values). lia.
Qed.

Theorem reachable_does_not_increase_potential : forall before after,
  reachable before after ->
  potential (fst after) (snd after) <= potential (fst before) (snd before).
Proof.
  intros before after H. induction H.
  - lia.
  - pose proof (transition_does_not_increase_potential _ _ H). lia.
Qed.

Theorem reachable_work_and_values_have_linear_bound : forall root work values,
  reachable ([Enter root], 0) (work, values) ->
  length work + values <= 2 * nodes root.
Proof.
  intros root work values H.
  pose proof (reachable_does_not_increase_potential _ _ H).
  pose proof (work_frames_bounded_by_weight work).
  change (work_weight work + values <= 2 * nodes root + 0 + 0) in H0. lia.
Qed.

Theorem both_stacks_are_individually_bounded : forall root work values,
  reachable ([Enter root], 0) (work, values) ->
  length work <= 2 * nodes root /\ values <= 2 * nodes root.
Proof.
  intros. pose proof (reachable_work_and_values_have_linear_bound _ _ _ H). lia.
Qed.

Theorem assembly_consumes_only_the_completed_suffix : forall V (prefix results : list V),
  checked_suffix (length results) (prefix ++ results) = Some (prefix, results).
Proof. exact suffix_source_order. Qed.

Lemma work_length_is_enter_plus_combine : forall (work : list (Work tree)),
  length work = enters (count_work work) + konts (count_work work).
Proof.
  induction work as [|job rest IH]; [reflexivity|].
  change (S (length rest) = entered job + enters (count_work rest) +
    (continued job + konts (count_work rest))).
  destruct job; cbn [entered continued]; lia.
Qed.

Lemma debt_is_frame_equation : forall (work : list (Work tree)) values,
  debt values (count_work work) <-> values + length work = 1 + total owed work.
Proof.
  intros. unfold debt. rewrite work_length_is_enter_plus_combine.
  change (values + enters (count_work work) + konts (count_work work) =
    1 + total owed work <->
    values + (enters (count_work work) + konts (count_work work)) = 1 + total owed work).
  lia.
Qed.

Lemma total_owed_app : forall (first second : list (Work tree)),
  total owed (first ++ second) = total owed first + total owed second.
Proof.
  induction first as [|job rest IH]; intros second; [reflexivity|].
  change (owed job + total owed (rest ++ second) =
    owed job + total owed rest + total owed second).
  rewrite IH. lia.
Qed.

Lemma entered_roster_owes_no_results : forall inputs,
  total owed (map (@Enter tree) inputs) = 0.
Proof. induction inputs; simpl [total owed] in *; auto. Qed.

Theorem transition_preserves_storage_debt : forall before after,
  transition before after ->
  debt (snd before) (count_work (fst before)) ->
  debt (snd after) (count_work (fst after)).
Proof.
  intros before after Step. destruct Step; cbn [fst snd];
    rewrite !debt_is_frame_equation; intro Debt.
  - rewrite length_app, length_map, total_owed_app, entered_roster_owes_no_results.
    change (values + (length (children inputs) + S (length work)) =
      1 + (0 + (length (children inputs) + total owed work))).
    change (values + S (length work) = 1 + (0 + total owed work)) in Debt. lia.
  - change (S values + length work = 1 + total owed work).
    change (values + S (length work) = 1 + (0 + total owed work)) in Debt. lia.
  - exact Debt.
  - change (values - arity + 1 + length work = 1 + total owed work).
    change (values + S (length work) = 1 + (arity + total owed work)) in Debt. lia.
Qed.

Theorem reachable_preserves_storage_debt : forall before after,
  reachable before after ->
  debt (snd before) (count_work (fst before)) ->
  debt (snd after) (count_work (fst after)).
Proof.
  intros before after Run. induction Run; intros Debt; [exact Debt|].
  apply IHRun. eapply transition_preserves_storage_debt; eauto.
Qed.

Theorem reachable_empty_work_has_one_result : forall root values,
  reachable ([Enter root], 0) ([], values) -> values = 1.
Proof.
  intros root values Run.
  pose proof (reachable_preserves_storage_debt _ _ Run (initial_debt _ root)) as Debt.
  exact (halted_debt_has_one_value tree values Debt).
Qed.

Section CostShape.
Variable process_nodes : nat -> nat.

Fixpoint signature_nodes (sig : Signature) : nat :=
  match sig with
  | Ground _ => 1
  | NameQuote body | Quote body => S (process_nodes body)
  | Compound lhs rhs | Transfer lhs rhs =>
      S (signature_nodes lhs + signature_nodes rhs)
  end.

Fixpoint stack_nodes (stack : FactoredStack) : nat :=
  match stack with
  | StackLift chain => S (chain_nodes chain)
  | StackJoin lhs rhs => S (stack_nodes lhs + chain_nodes rhs)
  end
with chain_nodes (chain : FactoredChain) : nat :=
  match chain with
  | ChainEmpty => 1
  | ChainCons head tail => S (signature_nodes head + chain_nodes tail)
  | ChainGroup inner => S (stack_nodes inner)
  end.

Inductive ChainEntry := ChainSignature (sig : Signature) | ChainGroupedTail (stack : FactoredStack).

Fixpoint chain_roster (chain : FactoredChain) : list ChainEntry :=
  match chain with
  | ChainEmpty => []
  | ChainCons head tail => ChainSignature head :: chain_roster tail
  | ChainGroup inner => [ChainGroupedTail inner]
  end.

Definition entry_size (entry : ChainEntry) :=
  match entry with
  | ChainSignature sig => signature_nodes sig
  | ChainGroupedTail stack => stack_nodes stack
  end.

Definition chain_roster_sizes chain := map entry_size (chain_roster chain).

Definition size_sum (sizes : list nat) := fold_right Nat.add 0 sizes.

Lemma signature_has_an_authored_node : forall sig, 1 <= signature_nodes sig.
Proof. intros []; cbn; lia. Qed.

Lemma stack_has_an_authored_node : forall stack, 1 <= stack_nodes stack.
Proof. intros []; cbn; lia. Qed.

Theorem coalescing_preserves_each_signature_occurrence : forall head tail,
  chain_roster (ChainCons head tail) = ChainSignature head :: chain_roster tail.
Proof. reflexivity. Qed.

Theorem grouped_tail_is_scheduled_once : forall inner,
  chain_roster (ChainGroup inner) = [ChainGroupedTail inner].
Proof. reflexivity. Qed.

Theorem coalescing_preserves_prefix_order_and_tail : forall heads tail,
  chain_roster (fold_right ChainCons tail heads) =
    map ChainSignature heads ++ chain_roster tail.
Proof. induction heads; intros; simpl; [reflexivity|now rewrite IHheads]. Qed.

Theorem coalesced_tree_is_bounded_by_authored_nodes : forall chain,
  S (size_sum (chain_roster_sizes chain)) <= chain_nodes chain.
Proof.
  fix IH 1. intros [|head tail|inner].
  - reflexivity.
  - change (S (signature_nodes head + size_sum (chain_roster_sizes tail)) <=
      S (signature_nodes head + chain_nodes tail)).
    specialize (IH tail). lia.
  - change (S (stack_nodes inner + 0) <= S (stack_nodes inner)). lia.
Qed.

Theorem temporary_signature_roster_is_bounded : forall chain,
  length (chain_roster_sizes chain) <= chain_nodes chain.
Proof.
  fix IH 1. intros [|head tail|inner].
  - change (0 <= 1). lia.
  - change (S (length (chain_roster_sizes tail)) <=
      S (signature_nodes head + chain_nodes tail)).
    specialize (IH tail). lia.
  - change (1 <= S (stack_nodes inner)). lia.
Qed.

Theorem coalesced_run_is_bounded_by_authored_nodes : forall chain root work values,
  nodes root = S (size_sum (chain_roster_sizes chain)) ->
  reachable ([Enter root], 0) (work, values) ->
  length work + values <= 2 * chain_nodes chain.
Proof.
  intros chain root work values Size Run.
  pose proof (reachable_work_and_values_have_linear_bound _ _ _ Run).
  pose proof (coalesced_tree_is_bounded_by_authored_nodes chain). lia.
Qed.

End CostShape.

End RholangCostWorklist.
