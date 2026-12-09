(*
 * LookaheadTraceDelivery: the wire-shape obligations for complete lookahead
 * provenance paths.
 *
 * A reduction trace publishes the submitted process, the administratively
 * saturated initial configuration, and every successor configuration.  A
 * digest names a retained path; it is not a substitute for any process node.
 * Success reports retain the complete path positionally, while the aggregate
 * delivery places that same path in a set-valued PathMap carrier.
 *
 * Owner ruling Q2-FIPS (2026-12-09): the success name of the reply holds the
 * branches that finished before the bound and the branches that still run at
 * the bound.  The last node of each trace is its continuation.  The
 * version-tagged truncation report is retired.  LookaheadBoundedTraces
 * (RuntimeGrammar) states the bounded semantics and the continuation law.
 *
 * This file states F1R3Lang semantics only and makes no claim about the Rust
 * runtime (owner ruling D9).  The property map
 * docs/design/audits/installed-lookahead-demo-proof-property-map.md records
 * the generated properties and examples that carry each theorem to the
 * implementation.
 *
 * The model is constructive and finite.  It has no axioms, admitted results,
 * classical choice, or recursive native-stack assumption.
 *)

From Stdlib Require Import List Lia.
Import ListNotations.

Section CompleteProcessTrace.
  Context {Process Digest : Type}.

  Inductive WireNode : Type :=
  | ProcessNode : Process -> WireNode
  | DigestNode : Digest -> WireNode.

  Record ReductionTrace : Type := {
    submitted_input : Process;
    saturated_initial : Process;
    successor_configurations : list Process
  }.

  Definition process_path (trace : ReductionTrace) : list Process :=
    submitted_input trace
      :: saturated_initial trace
      :: successor_configurations trace.

  Definition published_trace (trace : ReductionTrace) : list WireNode :=
    map ProcessNode (process_path trace).

  Definition trace_terminal (trace : ReductionTrace) : Process :=
    last (process_path trace) (saturated_initial trace).

  Definition SuccessReport : Type := (list WireNode * list Process)%type.

  Definition success_report
      (trace : ReductionTrace) (terms : list Process) : SuccessReport :=
    (published_trace trace, terms).

  (** A set-mode PathMap is modeled extensionally by membership.  Trie layout,
      prefix sharing, and enumeration order are representation choices; set
      membership is the semantic interface the delivery contract consumes. *)
  Definition PathSet : Type := list Process -> Prop.

  Definition success_delivery (trace : ReductionTrace) : PathSet :=
    fun candidate => candidate = process_path trace.

  Definition truncated_handle (digest : Digest) : WireNode :=
    DigestNode digest.

  Theorem published_trace_starts_with_submitted_input :
    forall trace,
      hd_error (published_trace trace) =
        Some (ProcessNode (submitted_input trace)).
  Proof.
    intros trace. reflexivity.
  Qed.

  Lemma last_map_nonempty :
    forall (values : list Process) (default_process : Process)
           (default_wire : WireNode),
      values <> [] ->
      last (map ProcessNode values) default_wire =
        ProcessNode (last values default_process).
  Proof.
    induction values as [|head tail IH]; intros default_process default_wire Hnonempty.
    - contradiction.
    - destruct tail as [|next rest].
      + reflexivity.
      + simpl. apply IH. discriminate.
  Qed.

  Theorem published_trace_ends_with_terminal_configuration :
    forall trace,
      last (published_trace trace)
        (ProcessNode (saturated_initial trace)) =
      ProcessNode (trace_terminal trace).
  Proof.
    intros trace.
    unfold published_trace, trace_terminal.
    apply last_map_nonempty.
    unfold process_path. discriminate.
  Qed.

  Theorem published_trace_has_two_roots_and_every_successor :
    forall trace,
      length (published_trace trace) =
        2 + length (successor_configurations trace).
  Proof.
    intros trace.
    unfold published_trace, process_path.
    rewrite length_map. simpl. lia.
  Qed.

  Theorem success_report_retains_the_complete_process_path :
    forall trace terms,
      fst (success_report trace terms) =
        map ProcessNode (process_path trace).
  Proof.
    reflexivity.
  Qed.

  Theorem success_delivery_contains_the_complete_process_path :
    forall trace,
      success_delivery trace (process_path trace).
  Proof.
    intros trace. reflexivity.
  Qed.

  Theorem success_delivery_contains_only_the_complete_process_path :
    forall trace candidate,
      success_delivery trace candidate ->
      candidate = process_path trace.
  Proof.
    intros trace candidate Hmember. exact Hmember.
  Qed.

  Theorem published_trace_never_substitutes_a_digest_for_a_process :
    forall trace digest,
      ~ In (DigestNode digest) (published_trace trace).
  Proof.
    intros trace digest Hin.
    unfold published_trace in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [process [Hequal _]].
    discriminate Hequal.
  Qed.

  Theorem truncated_handle_is_a_name_not_a_trace_node :
    forall trace digest,
      truncated_handle digest = DigestNode digest /\
      ~ In (truncated_handle digest) (published_trace trace).
  Proof.
    intros trace digest. split.
    - reflexivity.
    - apply published_trace_never_substitutes_a_digest_for_a_process.
  Qed.
End CompleteProcessTrace.

(** The v2 reply is one RSpace datum with exactly two payloads: the success
    name and the failure name.  By ruling Q2-FIPS the success name holds the
    rendered finished branches and the rendered running branches; there is
    no third public collection.  Rendering every branch is a prerequisite
    for constructing either PathMap; a failed render or a failed publication
    guard leaves the reply channel untouched. *)
Section CompletePathMapReply.
  Context {Entry : Type}.

  Definition PathMapName : Type := Entry -> Prop.

  Fixpoint render_all (leaves : list (option Entry)) : option (list Entry) :=
    match leaves with
    | [] => Some []
    | Some entry :: rest =>
        match render_all rest with
        | Some entries => Some (entry :: entries)
        | None => None
        end
    | None :: _ => None
    end.

  Definition pathmap_name (entries : list Entry) : PathMapName :=
    fun candidate => In candidate entries.

  (** [finished] holds the branches that stopped before the bound, [running]
      the branches that still run at the bound, and [failure] the aborted
      branches.  The success name is the union of the first two. *)
  Definition prepare_reply
      (finished running failure : list (option Entry))
      : option (PathMapName * PathMapName) :=
    match render_all finished, render_all running, render_all failure with
    | Some finished_entries, Some running_entries, Some failures =>
        Some (pathmap_name (finished_entries ++ running_entries),
              pathmap_name failures)
    | _, _, _ => None
    end.

  (** A single produce receives the whole payload vector.  This is the public
      reply's atomic unit, not two independent one-payload sends. *)
  Definition publish_reply
      (guard_admits : bool) (finished running failure : list (option Entry))
      : option (list PathMapName) :=
    if guard_admits then
      match prepare_reply finished running failure with
      | Some (success_name, failure_name) =>
          Some [success_name; failure_name]
      | None => None
      end
    else None.

  Lemma render_all_preserves_branch_count :
    forall leaves entries,
      render_all leaves = Some entries -> length entries = length leaves.
  Proof.
    induction leaves as [|[entry|] rest IH]; intros entries Hrender.
    - inversion Hrender. reflexivity.
    - simpl in Hrender. destruct (render_all rest) as [tail|] eqn:Htail;
        try discriminate.
      inversion Hrender; subst. simpl. f_equal. apply IH. reflexivity.
    - discriminate Hrender.
  Qed.

  Theorem published_reply_has_exactly_two_pathmap_names :
    forall guard finished running failure payloads,
      publish_reply guard finished running failure = Some payloads ->
      length payloads = 2.
  Proof.
    intros guard finished running failure payloads Hpublished.
    unfold publish_reply in Hpublished.
    destruct guard; try discriminate.
    destruct (prepare_reply finished running failure)
      as [[success_name failure_name]|]; try discriminate.
    inversion Hpublished. reflexivity.
  Qed.

  Theorem failed_render_publishes_no_reply :
    forall guard finished running failure,
      render_all finished = None \/ render_all running = None \/
        render_all failure = None ->
      publish_reply guard finished running failure = None.
  Proof.
    intros guard finished running failure Hfailed.
    unfold publish_reply, prepare_reply.
    destruct guard; [|reflexivity].
    destruct (render_all finished) as [finished_entries|] eqn:Hfinished;
      destruct (render_all running) as [running_entries|] eqn:Hrunning;
      destruct (render_all failure) as [failures|] eqn:Hfailure;
      try reflexivity.
    destruct Hfailed as [Hfailed|[Hfailed|Hfailed]]; congruence.
  Qed.

  Theorem refused_guard_publishes_no_reply :
    forall finished running failure,
      publish_reply false finished running failure = None.
  Proof. reflexivity. Qed.

  Theorem published_reply_contains_every_prepared_branch :
    forall finished running failure finished_entries running_entries failures
        payloads,
      render_all finished = Some finished_entries ->
      render_all running = Some running_entries ->
      render_all failure = Some failures ->
      publish_reply true finished running failure = Some payloads ->
      exists success_name failure_name,
        payloads = [success_name; failure_name] /\
        (forall entry, success_name entry <->
           In entry finished_entries \/ In entry running_entries) /\
        (forall entry, failure_name entry <-> In entry failures).
  Proof.
    intros finished running failure finished_entries running_entries failures
      payloads Hfinished Hrunning Hfailure Hpublished.
    unfold publish_reply, prepare_reply in Hpublished.
    rewrite Hfinished, Hrunning, Hfailure in Hpublished.
    inversion Hpublished; subst.
    exists (pathmap_name (finished_entries ++ running_entries)),
      (pathmap_name failures).
    split; [reflexivity|].
    split; intros entry.
    - unfold pathmap_name. apply in_app_iff.
    - split; intro Hmember; exact Hmember.
  Qed.
End CompletePathMapReply.

Print Assumptions published_trace_starts_with_submitted_input.
Print Assumptions published_trace_ends_with_terminal_configuration.
Print Assumptions published_trace_has_two_roots_and_every_successor.
Print Assumptions success_report_retains_the_complete_process_path.
Print Assumptions success_delivery_contains_the_complete_process_path.
Print Assumptions success_delivery_contains_only_the_complete_process_path.
Print Assumptions published_trace_never_substitutes_a_digest_for_a_process.
Print Assumptions truncated_handle_is_a_name_not_a_trace_node.
Print Assumptions render_all_preserves_branch_count.
Print Assumptions published_reply_has_exactly_two_pathmap_names.
Print Assumptions failed_render_publishes_no_reply.
Print Assumptions refused_guard_publishes_no_reply.
Print Assumptions published_reply_contains_every_prepared_branch.
