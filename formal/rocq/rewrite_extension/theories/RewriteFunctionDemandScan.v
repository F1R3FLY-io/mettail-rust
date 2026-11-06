From Stdlib Require Import List Bool.
From IntegratedRewrite Require Import RewriteMacroExtensionTransport.
Import ListNotations.
Module M := RewriteMacroExtensionTransport.RewriteMacroExtensionTransport.
Module Params := RewriteMacroExtensionTransport.Params.

Module RewriteFunctionDemandScan.
Section Scan.
Variable head_at : nat -> M.TypeHead.

Definition pending_demand roots := exists root,
  In root roots /\ M.FunctionAt head_at root.

Lemma function_at_unfold : forall root,
  M.FunctionAt head_at root <->
  M.is_arrow (head_at root) = true \/
  exists child, In child (M.children (head_at root)) /\ M.FunctionAt head_at child.
Proof.
  intros root. split.
  - intros [path [terminal [Hpath Harrow]]]. inversion Hpath; subst.
    + now left.
    + right. eexists. split.
      * eapply nth_error_In; eassumption.
      * repeat eexists; eassumption.
  - intros [Harrow | [child [Hin [path [terminal [Hpath Harrow]]]]]].
    + exists [], root. split; [constructor|assumption].
    + apply In_nth_error in Hin. destruct Hin as [position Hposition].
      exists (position :: path), terminal. split; [econstructor; eassumption|assumption].
Qed.

Lemma expanding_a_nonfunction_preserves_demand : forall root rest,
  M.is_arrow (head_at root) = false ->
  (pending_demand (root :: rest) <-> pending_demand (M.children (head_at root) ++ rest)).
Proof.
  intros root rest Hhead. unfold pending_demand. split.
  - intros [node [[Heq | Hin] Hfunction]].
    + subst node. apply function_at_unfold in Hfunction.
      destruct Hfunction as [Hbad | [child [Hin Hchild]]]; [congruence|].
      exists child. split; [apply in_or_app; now left|assumption].
    + exists node. split; [apply in_or_app; now right|assumption].
  - intros [node [Hin Hfunction]]. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + exists root. split; [now left|]. apply function_at_unfold. right. now exists node.
    + exists node. split; [now right|assumption].
Qed.

Inductive Scan : list nat -> bool -> Prop :=
| scan_empty : Scan [] false
| scan_hit : forall root rest,
    M.is_arrow (head_at root) = true -> Scan (root :: rest) true
| scan_next : forall root rest answer,
    M.is_arrow (head_at root) = false ->
    Scan (M.children (head_at root) ++ rest) answer -> Scan (root :: rest) answer.

Theorem worklist_answer_is_exact : forall roots answer,
  Scan roots answer -> (answer = true <-> pending_demand roots).
Proof.
  intros roots answer Hscan. induction Hscan.
  - unfold pending_demand. split; [discriminate|intros [? [Hbad _]]; contradiction].
  - split; [intros _|reflexivity]. exists root. split; [now left|].
    apply function_at_unfold. now left.
  - rewrite IHHscan. symmetry. now apply expanding_a_nonfunction_preserves_demand.
Qed.

Theorem worklist_false_excludes_every_function : forall roots,
  Scan roots false -> ~ pending_demand roots.
Proof. intros roots Hscan Hsome. apply (worklist_answer_is_exact _ _ Hscan) in Hsome. discriminate. Qed.

Definition leaf_answer (answer : nat -> bool) leaf :=
  match M.parameter_type leaf with Some root => answer root | None => false end.

Theorem complete_parameter_scan_is_source_function_demand : forall leaves answer,
  (forall leaf root, In leaf leaves -> M.parameter_type leaf = Some root -> Scan [root] (answer root)) ->
  (existsb (leaf_answer answer) leaves = true <->
   M.SourceFunctionAt (fun _ : unit => head_at) tt leaves).
Proof.
  intros leaves answer Hscan. rewrite existsb_exists. unfold M.SourceFunctionAt. split.
  - intros [leaf [Hin Hanswer]]. unfold leaf_answer in Hanswer.
    destruct (M.parameter_type leaf) as [root|] eqn:Htype; [|discriminate].
    pose proof (worklist_answer_is_exact _ _ (Hscan leaf root Hin Htype)) as Hexact.
    apply Hexact in Hanswer. destruct Hanswer as [node [[Heq|Hbad] Hfunction]]; [subst node|contradiction].
    apply In_nth_error in Hin. destruct Hin as [position Hposition].
    exists position, leaf, root. auto.
  - intros [position [leaf [root [Hposition [Htype Hfunction]]]]].
    pose proof (nth_error_In _ _ Hposition) as Hin. exists leaf. split; [assumption|].
    unfold leaf_answer. rewrite Htype.
    apply (worklist_answer_is_exact _ _ (Hscan leaf root Hin Htype)).
    exists root. split; [now left|assumption].
Qed.
End Scan.
End RewriteFunctionDemandScan.
