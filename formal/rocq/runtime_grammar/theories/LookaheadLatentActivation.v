(** * LookaheadLatentActivation: latent FLT activation in bounded lookahead

    This file is the M0e model of design 27
    (docs/work-logs/f1r3lang-m1-takeover-20261209-27-latent-flt-activation-design.md
    in the node checkout, section 7).  It extends the multi-slot model of
    design 25 (LookaheadMultiSlot, model M0b) with slots that a host step
    activates.  An FLT inside a receive body or a [new] body is latent.  It
    becomes a running slot when the host evaluator puts it in process
    position.

    Owner rulings that apply:
    - OQ1 and OQ11 (2026-12-09): explicit v4 grants.  A grant is a language
      handle.  A slot and an activation each need exactly one grant of the
      request.
    - OQ3: a failure aborts the branch.  An activation that the admission
      refuses aborts the host edge that activates it, as one failure leaf.
    - OQ10, in the words of the owner: "Option 1, each lookead step
      corresponds to a rewrite transition, not a COMM event. Multiple COMMs
      might be required for a single rewrite transition."  The COMMs that
      the lowering adds are administrative.  They are not trace steps.
      [confined_admin_closure_preserves_traces] carries this rule.
    - OQ12: the capture aborts where it cannot decide.  Such an abort is a
      host error in this model.
    - OQ13: no slot limit beyond phlogiston.  The model has no slot limit.
    - OQ14: pattern roots are never slots or claims.  The model receives
      only roots in process position.
    - OQ19 (owner answer of 2026-12-10; design 27 sections 4.1, 5.3 and
      5.6): an activation under a live grant without the Reduce right stays
      inert.  The root is not a slot, and the branch continues.  A top-level
      root of an explicit request without the Reduce right still fails with
      a capability error.  An activation without exactly one grant still
      aborts.
    - Lookahead only (owner ruling of 2026-12-10): an FLT reduces only in
      lookahead and in the explicit semantic services.  Ordinary evaluation
      drops an active FLT ([ordinary_saturate]).
    - Q2-FIPS and ZERO-BOUND, through LookaheadBoundedTraces.
    - D9 (2026-12-08): the file states language semantics only.  The
      capture of activations, settle, reification and the kernel roster are
      section variables.  Each Rust fact that a law needs is an explicit
      section hypothesis.  No hypothesis is an axiom: Part 6 gives one
      instance that satisfies all of them.

    ** The origin of an activation is abstract

    The section variables [inject] and [host_edges] say which roots
    activate: [inject] for the administrative reduction of the host part of
    the subject, and [host_edges] for each host COMM, up to administrative
    quiescence.  The model does not read how the roots are found.  The one
    concrete origin is the pre-scan of design 27 section 5.2 (OQ12).  The
    ordinary-evaluation guest driver of design 28 is not built (the
    lookahead-only ruling), so it is no origin.  Each admitted or inert
    activation carries a grant of the request
    ([accept_carries_request_grant] and [inert_carries_request_grant]).

    ** The model

    - The subject splits as in M0b.  Its top-level roots (class [TopLevel]
      of LookaheadOccurrencePaths) follow the explicit rule.  The rest is
      the host part [host_part], which is the second part of the exact split
      of M0b ([host_part_is_the_split]).  The roots that [inject] and
      [host_edges] report are [Latent] occurrences that a step puts in
      process position.
    - The admission [accept grants root] of one root has three results
      ([RootAdmission]): a slot under the one selected grant; [RootInert
      handle], when the selected grant [handle] is live and lacks the Reduce
      right (OQ19); or a refusal (no unique grant, a dead owner, or a failed
      check of design 27 section 5.3).
    - The explicit rule [accept_top]: each top-level root must become a
      slot.  An inert result is the capability error [TopLevelLacksReduce],
      and a refusal is [TopLevelRefused].
    - The activation rule [accept_all]: a slot joins the configuration, an
      inert root adds nothing, and a refusal refuses the whole list.
    - A configuration is a host state and a list of slots, as in M0b.  The
      public configuration is the view of M0b: [reify host] with the slot
      expressions appended ([Par::append]).
    - [saturate grants subject] admits the top-level roots, injects the host
      part, admits the activated roots, and inserts all slots in canonical
      order.
    - [dynamic_roster c] lists every host edge, then every guest edge of
      every slot under its own handle.  Nothing is pruned (EveryTrace).
    - A host edge admits its activated roots and inserts the slots.  Its
      label is [[]]: activation is part of the host step, not a separate
      step.  If the admission refuses one root, the edge aborts.
    - A guest edge replaces one slot and keeps the host.
    - Ordinary evaluation is the same host semantics without slots:
      [ordinary_explore].

    ** Laws (design 27 section 7)

    1. [slots_after_host_edge].
    2. [guest_edge_frame_dynamic].
    3. [slots_come_from_activations] and [latent_root_stays_inert].
    4. [host_projection_sound], [dynamic_run_projects] and
       [host_projection_of_failure].
    5. [host_projection_complete].
    6. [one_slot_per_activation] and [dynamic_run_slot_count].
    7. [slot_grant_in_request].
    8. [inadmissible_activation_is_one_failure],
       [inadmissible_subject_activation_is_one_failure] and
       [accept_all_refuses_first].
    9. [zero_bound_activates_administrative_roots].
    10. [reroot_roundtrip_dynamic].
    11. [continuation_law_dynamic].
    12. [every_trace_dynamic], [dynamic_roster_is_union] and
        [equal_slots_are_two_slots].
    13. [confined_admin_closure_preserves_traces] and
        [confined_admin_closure_same_visible_traces].
    OQ19: [inert_activation_is_ignored], [inert_activations_keep_slots],
    [top_level_root_without_reduce_fails] and
    [top_level_root_without_reduce_refuses].

    ** Restatements of the design text

    - The design gives the admission the type
      [list Grant -> Root -> (nat * Term) + Error], where the number is the
      grant index of batch S1.  The model returns a [RootAdmission]: the
      slot (the handle and the term), the inert result with its grant
      (OQ19), or the refusal.  The grant index is a Rust representation of
      the handle (D9).
    - Theorem 1, "the old slots plus the admitted roots of that edge": an
      inert root does not become a slot (OQ19), so the new slots are
      [accepted_activations grants roots], the slots of the roots that the
      admission makes slots, in order.
    - Theorem 3 says that each slot comes from [inject] or from a fired host
      edge.  With the subject split, a slot can also come from a top-level
      root of the subject.  The model proves more: the slots of the
      top-level roots and of the admitted activations of the run, up to
      order, descend one by one to the slots ([slot_descends]).
    - Theorem 4: the bound of the lookahead also counts guest steps, so the
      ordinary run has at most [bound] steps.
    - Theorem 5 has three outcomes: the run lifts; the subject is refused
      (a top-level root that is not a slot, or a refused activation of the
      subject), and the request is one failure; or the run lifts up to a
      host step whose activated roots hold a refused root, and that edge is
      one failure leaf.  An inert root never stops the lift (OQ19).
    - Theorem 6: the slot count is the number of top-level roots plus the
      number of activations that the admission makes slots.  An inert
      activation adds no slot (OQ19).
    - Theorem 8: "not admissible" means refused.  A missing Reduce right on
      an activation is not a refusal (OQ19).
    - Theorem 10 does not follow from [inject (reify h) = inl (h, [])] and
      idempotent admission alone.  It needs the codec facts of M0b
      ([flt_root_embed] and [reify_holds_no_root]), which make the host
      part of the public view the reified host; the canonical insert that
      rebuilds the slots of a reached configuration
      ([canonical_insert_keeps_order] and [canonical_order_ignores_terms]);
      and a guest rewrite that keeps a slot acceptable under its handle
      ([guest_rewrite_accepts_again]).  The example
      [front_insert_breaks_rebuild] shows that the rebuild is not
      automatic.  Theorem 10 holds for the reached configurations.
    - Theorem 11 follows from [continuation_law_resent] of M0b, because the
      re-rooting premise holds only at the reached configurations.
    - Theorem 12 states [Permutation], as in M0b: the breadth-first search
      lists the leaves in another order than [grow].
    - Theorem 13 is stated for an abstract system.  Its hypotheses are that
      settle computes an administrative normal form, that two
      administrative steps from one state are equal or join in one step
      each (a deterministic closure satisfies this), and that an
      administrative step commutes with each visible step (confinement).
      The run-time confinement check is a Rust fact (D9) for the tests of
      batch L1.

    ** Reuse (owner directive of 2026-12-10)

    The file reuses M0b: [Multi.view], [Multi.slot_locator],
    [Multi.top_level_roots], [Multi.roots_from], [Multi.composite_roots],
    [Multi.remove_all], [Multi.remove_at_after_prefix], [Multi.slot_roots],
    [Multi.par_eta], [Multi.canonical_insert_all] with its permutation law,
    the slot roster, the [replace_nth] lemmas,
    [Multi.explore_reached_invariant], [Multi.continuation_law_resent] and
    [Multi.every_trace_explore_is_explore].  It reuses the Rocq standard
    library: [clos_refl_trans_1n] and [clos_refl_trans_n1] for the two
    closures, and [Forall2_app], [Forall2_app_inv_l], [Forall2_cons_iff],
    [Forall2_length], [Permutation_Forall2], [filter_app],
    [forallb_filter_id], [filter_ext_in], [filter_false], [in_flat_map] and
    [flat_map_app].  The searches of the proof lane found no existing
    statement of [RootAdmission], of the host part, of the two-rule
    admission, of the strip lemma of Part 2, or of the [Forall2] lemmas of
    Part 1, except the mirror of [forall2_in_left] that Part 1 names. *)

From Stdlib Require Import List Lia PeanoNat Bool Permutation Relations.
From RuntimeGrammar Require Import LookaheadBoundedTraces InstalledLookaheadEveryTrace.
From RuntimeGrammar Require LookaheadMultiSlot.
Import ListNotations.

Module Bounded := LookaheadBoundedTraces.LookaheadBoundedTraces.
Module Installed := InstalledLookaheadEveryTrace.InstalledLookaheadEveryTrace.
Module Locator := Installed.CompositeLocator.
Module Multi := LookaheadMultiSlot.

(** ** Part 1. Three lemmas on [Forall2]

    The Rocq standard library has no lemma for these three facts (searches
    dev-17, dev-19 and dev-21 of the proof lane).  In the formal tree, only
    [SourceEquationSection.forall2_right_member] states the mirror of
    [forall2_in_left] (membership in the right list).  This file does not
    import it: that module depends on ExecutableTheoryCore,
    SemanticTransitionKernel and DovetailSaturation, which the lookahead
    models do not use.  The proof of [forall2_in_left] uses only standard
    lemmas ([in_split], [Forall2_app_inv_l] and [Forall2_cons_iff]). *)

Lemma forall2_reflexive :
  forall (A : Type) (relation : A -> A -> Prop) items,
    (forall item, relation item item) -> Forall2 relation items items.
Proof.
  intros A relation items Hreflexive.
  induction items as [|item rest IH]; [constructor|].
  constructor; [apply Hreflexive|exact IH].
Qed.

(** Each member of the left list has a related member in the right list. *)
Lemma forall2_in_left :
  forall (A B : Type) (relation : A -> B -> Prop) items partners item,
    Forall2 relation items partners -> In item items ->
    exists partner, In partner partners /\ relation item partner.
Proof.
  intros A B relation items partners item Hall Hin.
  destruct (in_split item items Hin) as [front [back Hsplit]]. subst items.
  destruct (Forall2_app_inv_l front (item :: back) Hall)
    as [front_partners [back_partners [_ [Hback Hpartners]]]].
  destruct back_partners as [|partner rest]; [inversion Hback|].
  apply Forall2_cons_iff in Hback. destruct Hback as [Hrelated _].
  exists partner. split; [|exact Hrelated].
  rewrite Hpartners. apply in_or_app. right. left. reflexivity.
Qed.

(** A [Forall2] survives the replacement of one member of the left list by
    a member with the same partner relation. *)
Lemma forall2_replace_nth_left :
  forall (A B : Type) (relation : A -> B -> Prop) (items : list A) (partners : list B),
    Forall2 relation items partners ->
    forall index item next,
      nth_error items index = Some item ->
      (forall partner, nth_error partners index = Some partner ->
         relation item partner -> relation next partner) ->
      Forall2 relation (Installed.replace_nth index next items) partners.
Proof.
  intros A B relation items partners Hall.
  induction Hall as [|found partner rest_items rest_partners Hhead Hrest IH];
    intros index item next Hnth Hstep.
  - destruct index; simpl in Hnth; discriminate Hnth.
  - destruct index as [|index]; simpl in Hnth |- *.
    + injection Hnth as Hfound. subst found.
      constructor; [|exact Hrest].
      apply (Hstep partner); [reflexivity|exact Hhead].
    + constructor; [exact Hhead|].
      apply (IH index item next Hnth).
      intros other Hother Hrelated.
      apply (Hstep other); [simpl; exact Hother|exact Hrelated].
Qed.

(** ** Part 2. The administrative closure (ruling OQ10, theorem 13)

    A system has administrative steps and visible steps.  An interleaved run
    fires both kinds in any order and records the labels of the visible
    steps.  An eager run settles after each visible step: [settle] fires
    administrative steps until none is enabled.  The theorem: both runs have
    the same visible traces, and the eager run ends in the settled end state
    of the interleaved run.  Its hypotheses:
    - [settle_reaches] and [settle_is_quiescent]: [settle] computes an
      administrative normal form;
    - [administrative_diamond]: two administrative steps from one state are
      equal or join in one step each (a deterministic closure satisfies
      this);
    - [administrative_confined]: an administrative step commutes with each
      visible step and keeps its label.  The run-time confinement check of
      design 27 section 5.1 (a reply name with one datum and one linear
      continuation that occurs nowhere else) gives this fact.
    Zero or more administrative steps are the reflexive and transitive
    closure [clos_refl_trans_1n] of the standard library. *)

Section AdministrativeClosure.
  Context {State Label : Type}.
  Context (administrative : State -> State -> Prop)
          (visible : State -> Label -> State -> Prop)
          (settle : State -> State).

  Local Notation administrative_star := (clos_refl_trans_1n State administrative).

  Hypothesis settle_reaches : forall state, administrative_star state (settle state).
  Hypothesis settle_is_quiescent :
    forall state next, ~ administrative (settle state) next.
  Hypothesis administrative_diamond :
    forall state one other,
      administrative state one -> administrative state other ->
      one = other \/
      exists joined, administrative one joined /\ administrative other joined.
  Hypothesis administrative_confined :
    forall state middle label next,
      administrative state middle -> visible state label next ->
      exists joined, visible middle label joined /\ administrative next joined.

  Inductive interleaved_run : State -> list Label -> State -> Prop :=
  | interleaved_here : forall state, interleaved_run state [] state
  | interleaved_administrative : forall state middle labels final,
      administrative state middle -> interleaved_run middle labels final ->
      interleaved_run state labels final
  | interleaved_visible : forall state label middle labels final,
      visible state label middle -> interleaved_run middle labels final ->
      interleaved_run state (label :: labels) final.

  Inductive eager_run : State -> list Label -> State -> Prop :=
  | eager_here : forall state, eager_run state [] state
  | eager_visible : forall state label next labels final,
      visible state label next -> eager_run (settle next) labels final ->
      eager_run state (label :: labels) final.

  (** The strip lemma of the one-step diamond. *)
  Lemma administrative_strip :
    forall state many,
      administrative_star state many ->
      forall one, administrative state one ->
        exists joined,
          administrative_star one joined /\
          (many = joined \/ administrative many joined).
  Proof.
    intros state many Hstar.
    induction Hstar as [point|point middle reached Hstep Hrest IH]; intros one Hone.
    - exists one. split; [apply rt1n_refl|right; exact Hone].
    - destruct (administrative_diamond point one middle Hone Hstep)
        as [Hsame|[joined [Hone_joined Hmiddle_joined]]].
      + subst middle. exists reached. split; [exact Hrest|left; reflexivity].
      + destruct (IH joined Hmiddle_joined) as [final [Hjoined_final Hreached_final]].
        exists final. split; [|exact Hreached_final].
        eapply Relation_Operators.rt1n_trans; [exact Hone_joined|exact Hjoined_final].
  Qed.

  Lemma administrative_confluent :
    forall state one other,
      administrative_star state one -> administrative_star state other ->
      exists joined,
        administrative_star one joined /\ administrative_star other joined.
  Proof.
    intros state one other Hone. revert other.
    induction Hone as [point|point middle reached Hstep Hrest IH]; intros other Hother.
    - exists other. split; [exact Hother|apply rt1n_refl].
    - destruct (administrative_strip point other Hother middle Hstep)
        as [joined [Hmiddle_joined Hother_joined]].
      destruct (IH joined Hmiddle_joined) as [final [Hreached_final Hjoined_final]].
      exists final. split; [exact Hreached_final|].
      destruct Hother_joined as [Hsame|Hother_step].
      + subst joined. exact Hjoined_final.
      + eapply Relation_Operators.rt1n_trans; [exact Hother_step|exact Hjoined_final].
  Qed.

  Lemma quiescent_star :
    forall start final,
      administrative_star start final ->
      forall state, start = settle state -> final = settle state.
  Proof.
    intros start final Hstar.
    destruct Hstar as [|middle reached Hstep Hrest]; intros state Hstart.
    - exact Hstart.
    - exfalso. rewrite Hstart in Hstep.
      exact (settle_is_quiescent state middle Hstep).
  Qed.

  Lemma settle_unique :
    forall state other,
      administrative_star state other -> settle other = settle state.
  Proof.
    intros state other Hstar.
    assert (Hthrough : administrative_star state (settle other)).
    { apply clos_rt_rt1n. apply (rt_trans _ _ _ other).
      - apply clos_rt1n_rt. exact Hstar.
      - apply clos_rt1n_rt. apply settle_reaches. }
    destruct (administrative_confluent state (settle state) (settle other)
                (settle_reaches state) Hthrough)
      as [joined [Hfrom_state Hfrom_other]].
    pose proof (quiescent_star _ _ Hfrom_state state eq_refl) as Hstate.
    pose proof (quiescent_star _ _ Hfrom_other other eq_refl) as Hother.
    congruence.
  Qed.

  Lemma visible_through_star :
    forall state middle,
      administrative_star state middle ->
      forall label next,
        visible state label next ->
        exists joined, visible middle label joined /\ administrative_star next joined.
  Proof.
    intros state middle Hstar.
    induction Hstar as [point|point next_point reached Hstep Hrest IH];
      intros label next Hvisible.
    - exists next. split; [exact Hvisible|apply rt1n_refl].
    - destruct (administrative_confined point next_point label next Hstep Hvisible)
        as [joined [Hjoined_visible Hnext_joined]].
      destruct (IH label joined Hjoined_visible)
        as [final [Hfinal_visible Hjoined_final]].
      exists final. split; [exact Hfinal_visible|].
      eapply Relation_Operators.rt1n_trans; [exact Hnext_joined|exact Hjoined_final].
  Qed.

  Lemma settle_simulates :
    forall state label next,
      visible state label next ->
      exists joined, visible (settle state) label joined /\ settle joined = settle next.
  Proof.
    intros state label next Hvisible.
    destruct (visible_through_star state (settle state) (settle_reaches state)
                label next Hvisible) as [joined [Hjoined Hnext_joined]].
    exists joined. split; [exact Hjoined|].
    exact (settle_unique next joined Hnext_joined).
  Qed.

  Lemma star_interleaved :
    forall state middle,
      administrative_star state middle ->
      forall labels final,
        interleaved_run middle labels final -> interleaved_run state labels final.
  Proof.
    intros state middle Hstar.
    induction Hstar as [point|point next_point reached Hstep Hrest IH];
      intros labels final Hrun; [exact Hrun|].
    eapply interleaved_administrative; [exact Hstep|exact (IH labels final Hrun)].
  Qed.

  (** Design 27 theorem 13 (ruling OQ10). *)
  Theorem confined_admin_closure_preserves_traces :
    (forall state labels final,
       interleaved_run state labels final ->
       eager_run (settle state) labels (settle final)) /\
    (forall state labels final,
       eager_run (settle state) labels final ->
       interleaved_run state labels final).
  Proof.
    split.
    - intros state labels final Hrun.
      induction Hrun as [point|point middle rest_labels reached Hstep Hrest IH|
                         point label middle rest_labels reached Hvisible Hrest IH].
      + apply eager_here.
      + pose proof (settle_unique point middle (clos_rt1n_step _ _ _ _ Hstep))
          as Hsame.
        rewrite Hsame in IH. exact IH.
      + destruct (settle_simulates point label middle Hvisible)
          as [joined [Hjoined Hsame]].
        eapply eager_visible; [exact Hjoined|]. rewrite Hsame. exact IH.
    - assert (Hgeneral :
        forall start labels final,
          eager_run start labels final ->
          forall state, administrative_star state start ->
            interleaved_run state labels final).
      { intros start labels final Hrun.
        induction Hrun as [point|point label next rest_labels reached Hvisible Hrest IH];
          intros state Hstar.
        - eapply star_interleaved; [exact Hstar|apply interleaved_here].
        - eapply star_interleaved; [exact Hstar|].
          eapply interleaved_visible; [exact Hvisible|].
          apply IH. apply settle_reaches. }
      intros state labels final Hrun.
      exact (Hgeneral (settle state) labels final Hrun state (settle_reaches state)).
  Qed.

  Corollary confined_admin_closure_same_visible_traces :
    forall state labels,
      (exists final, interleaved_run state labels final) <->
      (exists final, eager_run (settle state) labels final).
  Proof.
    intros state labels.
    destruct confined_admin_closure_preserves_traces as [Hlazy Heager]. split.
    - intros [final Hrun]. exists (settle final). exact (Hlazy state labels final Hrun).
    - intros [final Hrun]. exists final. exact (Heager state labels final Hrun).
  Qed.
End AdministrativeClosure.

(** ** Part 3. Admission results, failures, edges and run steps *)

(** The admission of one root under the request grants (design 27 section
    5.3).  [RootSlot slot]: the one selected grant is live with the Reduce
    right, and every check passes.  [RootInert handle]: the selected grant
    [handle] is live and lacks the Reduce right (OQ19).  [RootRefused
    reason]: no unique grant, a dead owner, or a failed check. *)
Inductive RootAdmission (Slot Handle ActivationError : Type) :=
| RootSlot (slot : Slot)
| RootInert (handle : Handle)
| RootRefused (reason : ActivationError).
Arguments RootSlot {Slot Handle ActivationError} _.
Arguments RootInert {Slot Handle ActivationError} _.
Arguments RootRefused {Slot Handle ActivationError} _.

(** The failures of a request.  The first two are the explicit rule for the
    top-level roots of the subject, at the position of the root. *)
Inductive ActivationFailure (Handle HostError ActivationError GuestError : Type) :=
| TopLevelRefused (position : nat) (reason : ActivationError)
| TopLevelLacksReduce (position : nat) (handle : Handle)
| InjectFailed (error : HostError)
| ActivationRefused (reason : ActivationError)
| HostCommFailed (error : HostError)
| GuestRewriteFailed (slot : nat) (error : GuestError).
Arguments TopLevelRefused {Handle HostError ActivationError GuestError} _ _.
Arguments TopLevelLacksReduce {Handle HostError ActivationError GuestError} _ _.
Arguments InjectFailed {Handle HostError ActivationError GuestError} _.
Arguments ActivationRefused {Handle HostError ActivationError GuestError} _.
Arguments HostCommFailed {Handle HostError ActivationError GuestError} _.
Arguments GuestRewriteFailed {Handle HostError ActivationError GuestError} _ _.

(** A roster entry: a host COMM with the roots that it activates, or a guest
    edge of one slot. *)
Inductive DynamicEdge (Host Root HostError Term Handle Proof GuestError : Type) :=
| DynamicHost (outcome : (Host * list Root) + HostError)
| DynamicGuest (edge : Multi.SlotEdge Term Handle Proof GuestError).
Arguments DynamicHost {Host Root HostError Term Handle Proof GuestError} _.
Arguments DynamicGuest {Host Root HostError Term Handle Proof GuestError} _.

(** One fired step of a run: a host step with the roots that it activates,
    or one guest rewrite. *)
Inductive DynamicStep (Host Root Term Proof : Type) :=
| HostStep (next : Host) (roots : list Root)
| GuestStep (index : nat) (proof : Proof) (next : Term).
Arguments HostStep {Host Root Term Proof} _ _.
Arguments GuestStep {Host Root Term Proof} _ _ _.

(** ** Part 4. Latent activation *)

Section LatentActivation.
  Context {Host Body Expr Root Term Handle Proof HostError GuestError
           ActivationError : Type}.

  Local Notation ParT := (Multi.Par Body Expr).
  Local Notation SlotT := (Multi.Slot Term Handle).
  Local Notation ConfigurationT := (Multi.Configuration Host Term Handle).
  Local Notation OutcomeT := (Multi.GuestOutcome Term Proof GuestError).
  Local Notation AdmissionT := (RootAdmission SlotT Handle ActivationError).
  Local Notation FailureT :=
    (ActivationFailure Handle HostError ActivationError GuestError).
  Local Notation DynamicEdgeT :=
    (DynamicEdge Host Root HostError Term Handle Proof GuestError).
  Local Notation StepT := (DynamicStep Host Root Term Proof).
  Local Notation EdgeT := (@Bounded.Edge ParT ConfigurationT FailureT).
  Local Notation LeafT := (@Bounded.Leaf ParT ConfigurationT FailureT).
  Local Notation HostEdgeT := (@Bounded.Edge ParT Host HostError).
  Local Notation HostLeafT := (@Bounded.Leaf ParT Host HostError).

  (** The host semantics with activation (D9).  [inject] is the
      administrative reduction of the host part of a subject, and it
      reports the roots that it puts in process position.  [host_edges]
      lists each host COMM, up to administrative quiescence, with the roots
      that its body puts in process position.  Neither says how the roots
      are found. *)
  Context (reify : Host -> ParT)
          (inject : ParT -> (Host * list Root) + HostError)
          (host_edges : Host -> list ((Host * list Root) + HostError)).
  (** The reflected codec of M0b: [flt_root] reads the root term of a
      top-level expression, and [embed] (the [slot_expr] of M0b) writes the
      expression of a slot term. *)
  Context (flt_root : Expr -> option Term)
          (embed : Term -> Expr).
  (** The admission of one root under the request grants, and the root of
      a term. *)
  Context (accept : list Handle -> Root -> AdmissionT)
          (term_root : Term -> Root).
  (** The kernel roster of one slot under one handle, the proof marker, and
      the canonical insert position. *)
  Context (guest_edges : Handle -> Term -> list OutcomeT)
          (guest_marker : Locator.Locator -> Handle -> Proof -> ParT)
          (position : list SlotT -> SlotT -> nat).

  (** The public configuration and the locator of a slot are those of M0b. *)
  Local Notation view := (Multi.view reify embed).
  Local Notation slot_locator := (Multi.slot_locator reify).

  (** The codec facts of M0b ([flt_root_slot_expr] and
      [reify_holds_no_root]): the codec decodes what it encodes, and a
      reified host holds no top-level root, because it holds only pending
      sends and receives (design 27 section 5.4, first fact). *)
  Hypothesis flt_root_embed : forall term, flt_root (embed term) = Some term.
  Hypothesis reify_holds_no_root :
    forall host expr, In expr (Multi.par_exprs (reify host)) -> flt_root expr = None.
  (** Each admitted activation and each inert activation carries one grant
      of the request (OQ1, OQ11), whatever found it. *)
  Hypothesis accept_carries_request_grant :
    forall grants root slot,
      accept grants root = RootSlot slot -> In (Multi.slot_handle slot) grants.
  Hypothesis inert_carries_request_grant :
    forall grants root handle,
      accept grants root = RootInert handle -> In handle grants.
  (** Idempotent admission: the slot that a root gives is accepted again, as
      the same slot, from its expression in the public view. *)
  Hypothesis accepted_slot_accepts_again :
    forall grants root slot,
      accept grants root = RootSlot slot ->
      accept grants (term_root (Multi.slot_term slot)) = RootSlot slot.
  (** A guest rewrite keeps the language of the slot and gives a term that
      the admission accepts under the same handle. *)
  Hypothesis guest_rewrite_accepts_again :
    forall grants handle term proof next,
      accept grants (term_root term) = RootSlot (Multi.mkSlot handle term) ->
      In (Multi.GuestFired proof next) (guest_edges handle term) ->
      accept grants (term_root next) = RootSlot (Multi.mkSlot handle next).
  (** Settle completes: a reified host activates nothing (design 27 section
      5.4, first fact). *)
  Hypothesis inject_settles :
    forall part host roots,
      inject part = inl (host, roots) -> inject (reify host) = inl (host, []).
  Hypothesis host_edge_settles :
    forall host next roots,
      In (inl (next, roots)) (host_edges host) -> inject (reify next) = inl (next, []).

  (** A slot list is in canonical order when the canonical insert of its
      slots, one by one, rebuilds it. *)
  Definition canonical (slots : list SlotT) : Prop :=
    Multi.canonical_insert_all position [] slots = slots.

  (** The canonical order (design 27 section 5.4, third fact): an insert
      keeps it, and it does not read the guest terms. *)
  Hypothesis canonical_insert_keeps_order :
    forall slots slot,
      canonical slots -> canonical (Multi.canonical_insert position slots slot).
  Hypothesis canonical_order_ignores_terms :
    forall slots index slot term,
      canonical slots -> nth_error slots index = Some slot ->
      canonical (Installed.replace_nth index
                   (Multi.mkSlot (Multi.slot_handle slot) term) slots).

  (** *** The subject: its top-level roots and its host part *)

  Definition is_root (expr : Expr) : bool :=
    match flt_root expr with
    | Some _ => true
    | None => false
    end.

  (** The host part of a subject: the subject without its top-level
      roots. *)
  Definition host_part (subject : ParT) : ParT :=
    Multi.mkPar (Multi.par_body subject)
      (filter (fun expr => negb (is_root expr)) (Multi.par_exprs subject)).

  Lemma remove_roots_after_prefix :
    forall exprs prefix,
      Multi.remove_all (map fst (Multi.roots_from flt_root (length prefix) exprs))
        (prefix ++ exprs) =
      Some (filter is_root exprs,
            prefix ++ filter (fun expr => negb (is_root expr)) exprs).
  Proof.
    induction exprs as [|expr later IH]; intros prefix.
    - reflexivity.
    - replace (prefix ++ expr :: later) with ((prefix ++ [expr]) ++ later)
        by (rewrite <- app_assoc; reflexivity).
      cbn [Multi.roots_from filter].
      destruct (flt_root expr) as [term|] eqn:Hroot.
      + assert (Hflag : is_root expr = true)
          by (unfold is_root; rewrite Hroot; reflexivity).
        rewrite Hflag. cbn [map fst negb Multi.remove_all].
        replace (S (length prefix)) with (length (prefix ++ [expr]))
          by (rewrite length_app; cbn [length]; lia).
        rewrite IH. cbv beta iota.
        rewrite <- app_assoc. cbn [app].
        rewrite Multi.remove_at_after_prefix. reflexivity.
      + assert (Hflag : is_root expr = false)
          by (unfold is_root; rewrite Hroot; reflexivity).
        rewrite Hflag. cbn [map negb].
        replace (S (length prefix)) with (length (prefix ++ [expr]))
          by (rewrite length_app; cbn [length]; lia).
        rewrite IH. rewrite <- app_assoc. reflexivity.
  Qed.

  (** The host part is the second part of the exact split of M0b at the
      top-level root positions; the first part holds the root
      expressions. *)
  Theorem host_part_is_the_split :
    forall subject,
      Multi.remove_all (map fst (Multi.top_level_roots flt_root subject))
        (Multi.par_exprs subject) =
      Some (filter is_root (Multi.par_exprs subject),
            Multi.par_exprs (host_part subject)).
  Proof.
    intros subject. exact (remove_roots_after_prefix (Multi.par_exprs subject) []).
  Qed.

  (** The host part of a public configuration is its reified host. *)
  Lemma host_part_of_view :
    forall host (slots : list SlotT),
      host_part (view (Multi.mkConfiguration host slots)) = reify host.
  Proof.
    intros host slots.
    unfold host_part, Multi.view, Multi.par_append_exprs.
    cbn [Multi.configuration_host Multi.configuration_slots
         Multi.par_body Multi.par_exprs].
    rewrite filter_app.
    rewrite (forallb_filter_id _ (Multi.par_exprs (reify host))).
    - rewrite (filter_ext_in _ (fun _ => false) (Multi.slot_exprs embed slots)).
      + rewrite filter_false, app_nil_r. apply Multi.par_eta.
      + intros expr Hexpr. unfold Multi.slot_exprs in Hexpr.
        apply in_map_iff in Hexpr. destruct Hexpr as [slot [Hexpr _]].
        subst expr. unfold is_root. rewrite flt_root_embed. reflexivity.
    - apply forallb_forall. intros expr Hexpr. unfold is_root.
      rewrite (reify_holds_no_root host expr Hexpr). reflexivity.
  Qed.

  (** *** Admission of roots *)

  (** The explicit rule for the top-level roots of a request: each one must
      become a slot.  An inert result is a capability error (OQ19). *)
  Fixpoint accept_top (grants : list Handle) (roots : list (nat * Term))
      : list SlotT + FailureT :=
    match roots with
    | [] => inl []
    | root :: later =>
        match accept grants (term_root (snd root)) with
        | RootSlot slot =>
            match accept_top grants later with
            | inl slots => inl (slot :: slots)
            | inr failure => inr failure
            end
        | RootInert handle => inr (TopLevelLacksReduce (fst root) handle)
        | RootRefused reason => inr (TopLevelRefused (fst root) reason)
        end
    end.

  (** The activation rule for activated roots: an inert root adds no slot
      (OQ19), and a refused root refuses the list (OQ3). *)
  Fixpoint accept_all (grants : list Handle) (roots : list Root)
      : list SlotT + ActivationError :=
    match roots with
    | [] => inl []
    | root :: later =>
        match accept grants root with
        | RootSlot slot =>
            match accept_all grants later with
            | inl slots => inl (slot :: slots)
            | inr reason => inr reason
            end
        | RootInert _ => accept_all grants later
        | RootRefused reason => inr reason
        end
    end.

  Definition admission_slots (admission : AdmissionT) : list SlotT :=
    match admission with
    | RootSlot slot => [slot]
    | RootInert _ | RootRefused _ => []
    end.

  Definition not_refused (admission : AdmissionT) : Prop :=
    match admission with
    | RootRefused _ => False
    | RootSlot _ | RootInert _ => True
    end.

  (** The slots of the activated roots that the admission makes slots, in
      order. *)
  Definition accepted_activations (grants : list Handle) (roots : list Root)
      : list SlotT :=
    flat_map (fun root => admission_slots (accept grants root)) roots.

  (** [first_refusal grants roots reason]: the roots before [root] are not
      refused, and [root] is refused with [reason]. *)
  Definition first_refusal (grants : list Handle) (roots : list Root)
      (reason : ActivationError) : Prop :=
    exists prefix root later accepted,
      roots = prefix ++ root :: later /\
      accept_all grants prefix = inl accepted /\
      accept grants root = RootRefused reason.

  Lemma accept_all_success :
    forall grants roots added,
      accept_all grants roots = inl added <->
      Forall (fun root => not_refused (accept grants root)) roots /\
      added = accepted_activations grants roots.
  Proof.
    intros grants roots. unfold accepted_activations.
    induction roots as [|root later IH]; intros added; cbn [accept_all flat_map].
    - split.
      + intros Hall. injection Hall as Hadded. subst added.
        split; [constructor|reflexivity].
      + intros [_ Hadded]. subst added. reflexivity.
    - rewrite Forall_cons_iff.
      destruct (accept grants root) as [slot|handle|reason];
        cbn [not_refused admission_slots app].
      + split.
        * intros Hall.
          destruct (accept_all grants later) as [slots|reason] eqn:Hlater;
            [|discriminate Hall].
          injection Hall as Hadded. subst added.
          destruct (proj1 (IH slots) ltac:(first [exact Hlater|reflexivity]))
            as [Hforall Hslots].
          split; [split; [exact I|exact Hforall]|rewrite Hslots; reflexivity].
        * intros [[_ Hforall] Hadded]. subst added.
          rewrite (proj2 (IH _) (conj Hforall eq_refl)). reflexivity.
      + split.
        * intros Hall. destruct (proj1 (IH added) Hall) as [Hforall Hadded].
          split; [split; [exact I|exact Hforall]|exact Hadded].
        * intros [[_ Hforall] Hadded]. apply (proj2 (IH added)).
          split; [exact Hforall|exact Hadded].
      + split.
        * intros Hall. discriminate Hall.
        * intros [[Hfalse _] _]. destruct Hfalse.
  Qed.

  Lemma accepted_activations_member :
    forall grants roots slot,
      In slot (accepted_activations grants roots) <->
      exists root, In root roots /\ accept grants root = RootSlot slot.
  Proof.
    intros grants roots slot. unfold accepted_activations. rewrite in_flat_map.
    split.
    - intros [root [Hroot Hslot]]. exists root. split; [exact Hroot|].
      destruct (accept grants root) as [found|handle|reason];
        cbn [admission_slots In] in Hslot.
      + destruct Hslot as [Hsame|[]]. subst found. reflexivity.
      + destruct Hslot.
      + destruct Hslot.
    - intros [root [Hroot Haccept]]. exists root. split; [exact Hroot|].
      rewrite Haccept. cbn [admission_slots In]. left. reflexivity.
  Qed.

  (** The refusal of [accept_all] is the refusal of the first refused
      root. *)
  Lemma accept_all_refuses_first :
    forall grants roots reason,
      accept_all grants roots = inr reason <-> first_refusal grants roots reason.
  Proof.
    intros grants roots reason. unfold first_refusal. split.
    - induction roots as [|root later IH]; intros Hall; cbn [accept_all] in Hall;
        [discriminate Hall|].
      destruct (accept grants root) as [slot|handle|refusal] eqn:Hroot.
      + destruct (accept_all grants later) as [slots|refusal] eqn:Hlater;
          [discriminate Hall|].
        injection Hall as Hrefusal. subst refusal.
        destruct (IH ltac:(first [exact Hlater|reflexivity]))
          as [prefix [refused [rest [accepted [Hsplit [Hprefix Hrefused]]]]]].
        exists (root :: prefix), refused, rest, (slot :: accepted).
        split; [cbn [app]; rewrite Hsplit; reflexivity|].
        split; [cbn [accept_all]; rewrite Hroot, Hprefix; reflexivity|exact Hrefused].
      + destruct (IH Hall)
          as [prefix [refused [rest [accepted [Hsplit [Hprefix Hrefused]]]]]].
        exists (root :: prefix), refused, rest, accepted.
        split; [cbn [app]; rewrite Hsplit; reflexivity|].
        split; [cbn [accept_all]; rewrite Hroot; exact Hprefix|exact Hrefused].
      + injection Hall as Hrefusal. subst refusal.
        exists [], root, later, []. split; [reflexivity|].
        split; [reflexivity|exact Hroot].
    - intros [prefix [root [later [accepted [Hsplit [Hprefix Hroot]]]]]].
      subst roots. revert accepted Hprefix.
      induction prefix as [|head prefix IH]; intros accepted Hprefix;
        cbn [app accept_all] in *.
      + rewrite Hroot. reflexivity.
      + destruct (accept grants head) as [slot|handle|refusal] eqn:Hhead;
          rewrite ?Hhead in Hprefix.
        * destruct (accept_all grants prefix) as [slots|refusal] eqn:Hrest;
            rewrite ?Hrest in Hprefix; [|discriminate Hprefix].
          rewrite (IH slots ltac:(first [exact Hrest|reflexivity])). reflexivity.
        * exact (IH accepted Hprefix).
        * discriminate Hprefix.
  Qed.

  (** A refused activated root makes the whole list refused. *)
  Lemma accept_all_refuses_member :
    forall grants roots root refusal,
      In root roots -> accept grants root = RootRefused refusal ->
      exists reason, accept_all grants roots = inr reason.
  Proof.
    intros grants roots root refusal Hin Hroot.
    induction roots as [|head later IH]; [destruct Hin|].
    cbn [accept_all]. destruct Hin as [Hsame|Hin].
    - subst head. rewrite Hroot. exists refusal. reflexivity.
    - destruct (IH Hin) as [reason Hlater].
      destruct (accept grants head) as [slot|handle|other].
      + rewrite Hlater. exists reason. reflexivity.
      + exists reason. exact Hlater.
      + exists other. reflexivity.
  Qed.

  (** OQ19: an inert root is invisible to the admission of activated
      roots. *)
  Lemma accept_all_skips_inert :
    forall grants prefix root later handle,
      accept grants root = RootInert handle ->
      accept_all grants (prefix ++ root :: later) = accept_all grants (prefix ++ later).
  Proof.
    intros grants prefix root later handle Hinert.
    induction prefix as [|head prefix IH]; cbn [app accept_all].
    - rewrite Hinert. reflexivity.
    - rewrite IH. reflexivity.
  Qed.

  Lemma accept_top_pointwise :
    forall grants roots slots,
      accept_top grants roots = inl slots ->
      Forall2 (fun slot root => accept grants (term_root (snd root)) = RootSlot slot)
        slots roots.
  Proof.
    intros grants roots. induction roots as [|root later IH]; intros slots Htop;
      cbn [accept_top] in Htop.
    - injection Htop as Hslots. subst slots. constructor.
    - destruct (accept grants (term_root (snd root))) as [slot|handle|reason] eqn:Hroot;
        [|discriminate Htop|discriminate Htop].
      destruct (accept_top grants later) as [found|failure] eqn:Hlater;
        [|discriminate Htop].
      injection Htop as Hslots. subst slots.
      constructor; [exact Hroot|apply IH; first [exact Hlater|reflexivity]].
  Qed.

  Lemma accept_top_after_prefix :
    forall grants prefix rest slots,
      accept_top grants prefix = inl slots ->
      accept_top grants (prefix ++ rest) =
        match accept_top grants rest with
        | inl more => inl (slots ++ more)
        | inr failure => inr failure
        end.
  Proof.
    intros grants prefix rest. induction prefix as [|root later IH];
      intros slots Hprefix; cbn [accept_top app] in Hprefix |- *.
    - injection Hprefix as Hslots. subst slots. cbn [app].
      destruct (accept_top grants rest); reflexivity.
    - destruct (accept grants (term_root (snd root))) as [slot|handle|reason];
        [|discriminate Hprefix|discriminate Hprefix].
      destruct (accept_top grants later) as [found|failure] eqn:Hlater;
        [|discriminate Hprefix].
      injection Hprefix as Hslots. subst slots.
      rewrite (IH found ltac:(first [exact Hlater|reflexivity])).
      destruct (accept_top grants rest); reflexivity.
  Qed.

  Lemma accept_top_fails_member :
    forall grants roots root,
      In root roots ->
      (forall slot, accept grants (term_root (snd root)) <> RootSlot slot) ->
      exists failure, accept_top grants roots = inr failure.
  Proof.
    intros grants roots root Hin Hnot.
    induction roots as [|head later IH]; [destruct Hin|].
    cbn [accept_top]. destruct Hin as [Hsame|Hin].
    - subst head.
      destruct (accept grants (term_root (snd root))) as [slot|handle|reason] eqn:Hroot.
      + exfalso. exact (Hnot slot ltac:(first [exact Hroot|reflexivity])).
      + exists (TopLevelLacksReduce (fst root) handle). reflexivity.
      + exists (TopLevelRefused (fst root) reason). reflexivity.
    - destruct (IH Hin) as [failure Hlater].
      destruct (accept grants (term_root (snd head))) as [slot|handle|reason].
      + rewrite Hlater. exists failure. reflexivity.
      + exists (TopLevelLacksReduce (fst head) handle). reflexivity.
      + exists (TopLevelRefused (fst head) reason). reflexivity.
  Qed.

  Lemma accept_top_of_settled :
    forall grants slots offset,
      (forall slot, In slot slots ->
         accept grants (term_root (Multi.slot_term slot)) = RootSlot slot) ->
      accept_top grants (Multi.slot_roots offset slots) = inl slots.
  Proof.
    intros grants slots. induction slots as [|slot later IH]; intros offset Hstable;
      cbn [Multi.slot_roots accept_top fst snd]; [reflexivity|].
    rewrite (Hstable slot (or_introl eq_refl)).
    rewrite (IH (S offset)); [reflexivity|].
    intros other Hother. apply Hstable. right. exact Hother.
  Qed.

  (** *** Configurations *)

  Definition initial_configuration (host : Host) (slots : list SlotT)
      : ConfigurationT :=
    Multi.mkConfiguration host (Multi.canonical_insert_all position [] slots).

  Definition host_successor (configuration : ConfigurationT) (next : Host)
      (added : list SlotT) : ConfigurationT :=
    Multi.mkConfiguration next
      (Multi.canonical_insert_all position
         (Multi.configuration_slots configuration) added).

  Definition guest_successor (configuration : ConfigurationT) (index : nat)
      (handle : Handle) (next : Term) : ConfigurationT :=
    Multi.mkConfiguration (Multi.configuration_host configuration)
      (Installed.replace_nth index (Multi.mkSlot handle next)
         (Multi.configuration_slots configuration)).

  (** Admission and administrative reduction of a request: the explicit
      rule for the top-level roots, then the activation rule for the roots
      of the host part. *)
  Definition saturate (grants : list Handle) (subject : ParT)
      : ConfigurationT + FailureT :=
    match accept_top grants (Multi.top_level_roots flt_root subject) with
    | inr failure => inr failure
    | inl top_slots =>
        match inject (host_part subject) with
        | inr error => inr (InjectFailed error)
        | inl (host, roots) =>
            match accept_all grants roots with
            | inr reason => inr (ActivationRefused reason)
            | inl added => inl (initial_configuration host (top_slots ++ added))
            end
        end
    end.

  Lemma saturate_success :
    forall grants subject configuration,
      saturate grants subject = inl configuration ->
      exists top_slots host roots,
        accept_top grants (Multi.top_level_roots flt_root subject) = inl top_slots /\
        inject (host_part subject) = inl (host, roots) /\
        Forall (fun root => not_refused (accept grants root)) roots /\
        configuration =
          initial_configuration host (top_slots ++ accepted_activations grants roots).
  Proof.
    intros grants subject configuration Hsaturate. unfold saturate in Hsaturate.
    destruct (accept_top grants (Multi.top_level_roots flt_root subject))
      as [top_slots|failure] eqn:Htop; [|discriminate Hsaturate].
    destruct (inject (host_part subject)) as [[host roots]|error] eqn:Hinject;
      [|discriminate Hsaturate].
    destruct (accept_all grants roots) as [added|reason] eqn:Hall;
      [|discriminate Hsaturate].
    injection Hsaturate as Hconfiguration. subst configuration.
    destruct (proj1 (accept_all_success grants roots added)
                ltac:(first [exact Hall|reflexivity])) as [Hforall Hadded].
    subst added.
    exists top_slots, host, roots.
    split; [first [exact Htop|reflexivity]|].
    split; [first [exact Hinject|reflexivity]|].
    split; [exact Hforall|reflexivity].
  Qed.

  Lemma saturate_failure :
    forall grants subject failure,
      saturate grants subject = inr failure ->
      accept_top grants (Multi.top_level_roots flt_root subject) = inr failure \/
      (exists top_slots error,
         accept_top grants (Multi.top_level_roots flt_root subject) = inl top_slots /\
         inject (host_part subject) = inr error /\
         failure = InjectFailed error) \/
      (exists top_slots host roots reason,
         accept_top grants (Multi.top_level_roots flt_root subject) = inl top_slots /\
         inject (host_part subject) = inl (host, roots) /\
         accept_all grants roots = inr reason /\
         failure = ActivationRefused reason).
  Proof.
    intros grants subject failure Hsaturate. unfold saturate in Hsaturate.
    destruct (accept_top grants (Multi.top_level_roots flt_root subject))
      as [top_slots|refusal] eqn:Htop.
    2: { left. injection Hsaturate as Hfailure. subst refusal.
         first [exact Htop|reflexivity]. }
    right.
    destruct (inject (host_part subject)) as [[host roots]|error] eqn:Hinject.
    - destruct (accept_all grants roots) as [added|reason] eqn:Hall;
        [discriminate Hsaturate|].
      injection Hsaturate as Hfailure. subst failure.
      right. exists top_slots, host, roots, reason.
      split; [first [exact Htop|reflexivity]|].
      split; [first [exact Hinject|reflexivity]|].
      split; [first [exact Hall|reflexivity]|reflexivity].
    - injection Hsaturate as Hfailure. subst failure.
      left. exists top_slots, error.
      split; [first [exact Htop|reflexivity]|].
      split; [first [exact Hinject|reflexivity]|reflexivity].
  Qed.

  (** *** Steps *)

  Definition dynamic_roster (configuration : ConfigurationT) : list DynamicEdgeT :=
    map DynamicHost (host_edges (Multi.configuration_host configuration)) ++
    map DynamicGuest
      (Multi.slot_roster guest_edges (Multi.configuration_slots configuration)).

  Definition fire (grants : list Handle) (configuration : ConfigurationT)
      (edge : DynamicEdgeT) : EdgeT :=
    match edge with
    | DynamicHost (inl (next, roots)) =>
        match accept_all grants roots with
        | inl added => Bounded.Fired [] (host_successor configuration next added)
        | inr reason => Bounded.Aborts (ActivationRefused reason)
        end
    | DynamicHost (inr error) => Bounded.Aborts (HostCommFailed error)
    | DynamicGuest (Multi.mkSlotEdge index handle (Multi.GuestFired proof next)) =>
        Bounded.Fired [guest_marker (slot_locator configuration index) handle proof]
          (guest_successor configuration index handle next)
    | DynamicGuest (Multi.mkSlotEdge index _ (Multi.GuestAborts error)) =>
        Bounded.Aborts (GuestRewriteFailed index error)
    end.

  Definition dynamic_steps (grants : list Handle) (configuration : ConfigurationT)
      : list EdgeT :=
    map (fire grants configuration) (dynamic_roster configuration).

  (** [x!(subject)[bound]] with the v4 grants [grants]. *)
  Definition lookahead (grants : list Handle) (bound : nat) (subject : ParT)
      : list LeafT :=
    Bounded.explore (saturate grants) (dynamic_steps grants) view bound subject.

  (** The breadth-first EveryTrace search of the same request. *)
  Definition every_trace_lookahead (grants : list Handle) (bound : nat)
      (subject : ParT) : list LeafT :=
    Multi.every_trace_explore (dynamic_steps grants) view (saturate grants)
      bound subject.

  Theorem dynamic_roster_is_union :
    forall configuration edge,
      In edge (dynamic_roster configuration) <->
      (exists outcome,
         edge = DynamicHost outcome /\
         In outcome (host_edges (Multi.configuration_host configuration))) \/
      (exists index slot outcome,
         nth_error (Multi.configuration_slots configuration) index = Some slot /\
         edge = DynamicGuest (Multi.mkSlotEdge index (Multi.slot_handle slot) outcome) /\
         In outcome (guest_edges (Multi.slot_handle slot) (Multi.slot_term slot))).
  Proof.
    intros configuration edge. unfold dynamic_roster.
    rewrite in_app_iff, in_map_iff, in_map_iff. split.
    - intros [[outcome [Hedge Hin]]|[slot_edge [Hedge Hin]]].
      + left. exists outcome. split; [symmetry; exact Hedge|exact Hin].
      + right. unfold Multi.slot_roster in Hin.
        apply Multi.in_slot_roster_from in Hin.
        destruct Hin as [index [slot [outcome [Hnth [Hslot_edge Hin]]]]].
        exists index, slot, outcome. split; [exact Hnth|]. split; [|exact Hin].
        rewrite <- Hedge, Hslot_edge. reflexivity.
    - intros [[outcome [Hedge Hin]]|
              [index [slot [outcome [Hnth [Hedge Hin]]]]]].
      + left. exists outcome. split; [symmetry; exact Hedge|exact Hin].
      + right. exists (Multi.mkSlotEdge index (Multi.slot_handle slot) outcome).
        split; [symmetry; exact Hedge|].
        unfold Multi.slot_roster. apply Multi.in_slot_roster_from.
        exists index, slot, outcome. split; [exact Hnth|].
        split; [reflexivity|exact Hin].
  Qed.

  (** Design 27 section 4.2: slots are a multiset.  Two equal slots are two
      slots, and the roster lists the edges of both. *)
  Theorem equal_slots_are_two_slots :
    forall configuration first second slot outcome,
      first <> second ->
      nth_error (Multi.configuration_slots configuration) first = Some slot ->
      nth_error (Multi.configuration_slots configuration) second = Some slot ->
      In outcome (guest_edges (Multi.slot_handle slot) (Multi.slot_term slot)) ->
      In (DynamicGuest (Multi.mkSlotEdge first (Multi.slot_handle slot) outcome))
        (dynamic_roster configuration) /\
      In (DynamicGuest (Multi.mkSlotEdge second (Multi.slot_handle slot) outcome))
        (dynamic_roster configuration) /\
      DynamicGuest (Multi.mkSlotEdge first (Multi.slot_handle slot) outcome) <>
        (DynamicGuest (Multi.mkSlotEdge second (Multi.slot_handle slot) outcome)
           : DynamicEdgeT).
  Proof.
    intros configuration first second slot outcome Hdiffer Hfirst Hsecond Hin.
    split; [|split].
    - apply dynamic_roster_is_union. right. exists first, slot, outcome.
      split; [exact Hfirst|]. split; [reflexivity|exact Hin].
    - apply dynamic_roster_is_union. right. exists second, slot, outcome.
      split; [exact Hsecond|]. split; [reflexivity|exact Hin].
    - intros Hsame. apply Hdiffer. congruence.
  Qed.

  Lemma fired_cases :
    forall grants configuration label next,
      In (Bounded.Fired label next) (dynamic_steps grants configuration) ->
      (exists next_host roots,
         In (inl (next_host, roots)) (host_edges (Multi.configuration_host configuration)) /\
         Forall (fun root => not_refused (accept grants root)) roots /\
         label = [] /\
         next = host_successor configuration next_host (accepted_activations grants roots)) \/
      (exists index slot proof term,
         nth_error (Multi.configuration_slots configuration) index = Some slot /\
         In (Multi.GuestFired proof term)
           (guest_edges (Multi.slot_handle slot) (Multi.slot_term slot)) /\
         label = [guest_marker (slot_locator configuration index)
                    (Multi.slot_handle slot) proof] /\
         next = guest_successor configuration index (Multi.slot_handle slot) term).
  Proof.
    intros grants configuration label next Hin.
    unfold dynamic_steps in Hin. apply in_map_iff in Hin.
    destruct Hin as [edge [Hfire Hedge]].
    apply dynamic_roster_is_union in Hedge.
    destruct Hedge as [[outcome [Hedge Hhost]]|
                       [index [slot [outcome [Hnth [Hedge Hguest]]]]]];
      subst edge.
    - destruct outcome as [[next_host roots]|error]; simpl in Hfire;
        [|discriminate Hfire].
      destruct (accept_all grants roots) as [added|reason] eqn:Hall;
        [|discriminate Hfire].
      injection Hfire as Hlabel Hnext.
      destruct (proj1 (accept_all_success grants roots added)
                  ltac:(first [exact Hall|reflexivity])) as [Hforall Hadded].
      subst added.
      left. exists next_host, roots.
      split; [exact Hhost|]. split; [exact Hforall|].
      split; [symmetry; exact Hlabel|symmetry; exact Hnext].
    - destruct outcome as [proof term|error]; simpl in Hfire; [|discriminate Hfire].
      injection Hfire as Hlabel Hnext. right. exists index, slot, proof, term.
      split; [exact Hnth|]. split; [exact Hguest|].
      split; [symmetry; exact Hlabel|symmetry; exact Hnext].
  Qed.

  Lemma aborted_cases :
    forall grants configuration failure,
      In (Bounded.Aborts failure) (dynamic_steps grants configuration) ->
      (exists next roots reason,
         In (inl (next, roots)) (host_edges (Multi.configuration_host configuration)) /\
         accept_all grants roots = inr reason /\
         failure = ActivationRefused reason) \/
      (exists error,
         In (inr error) (host_edges (Multi.configuration_host configuration)) /\
         failure = HostCommFailed error) \/
      (exists index slot error,
         nth_error (Multi.configuration_slots configuration) index = Some slot /\
         In (Multi.GuestAborts error)
           (guest_edges (Multi.slot_handle slot) (Multi.slot_term slot)) /\
         failure = GuestRewriteFailed index error).
  Proof.
    intros grants configuration failure Hin.
    unfold dynamic_steps in Hin. apply in_map_iff in Hin.
    destruct Hin as [edge [Hfire Hedge]].
    apply dynamic_roster_is_union in Hedge.
    destruct Hedge as [[outcome [Hedge Hhost]]|
                       [index [slot [outcome [Hnth [Hedge Hguest]]]]]];
      subst edge.
    - destruct outcome as [[next roots]|error]; simpl in Hfire.
      + destruct (accept_all grants roots) as [added|reason] eqn:Hall;
          [discriminate Hfire|].
        injection Hfire as Hfailure. left. exists next, roots, reason.
        split; [exact Hhost|]. split; [exact Hall|symmetry; exact Hfailure].
      + injection Hfire as Hfailure. right. left. exists error.
        split; [exact Hhost|symmetry; exact Hfailure].
    - destruct outcome as [proof term|error]; simpl in Hfire; [discriminate Hfire|].
      injection Hfire as Hfailure. right. right. exists index, slot, error.
      split; [exact Hnth|]. split; [exact Hguest|symmetry; exact Hfailure].
  Qed.

  Lemma host_edge_fires :
    forall grants configuration next roots added,
      In (inl (next, roots)) (host_edges (Multi.configuration_host configuration)) ->
      accept_all grants roots = inl added ->
      In (Bounded.Fired [] (host_successor configuration next added))
        (dynamic_steps grants configuration).
  Proof.
    intros grants configuration next roots added Hhost Hall.
    unfold dynamic_steps. apply in_map_iff.
    exists (DynamicHost (inl (next, roots))). split.
    - simpl. rewrite Hall. reflexivity.
    - unfold dynamic_roster. apply in_or_app. left. apply in_map. exact Hhost.
  Qed.

  Lemma refused_edge_aborts :
    forall grants configuration next roots reason,
      accept_all grants roots = inr reason ->
      fire grants configuration (DynamicHost (inl (next, roots))) =
        Bounded.Aborts (ActivationRefused reason).
  Proof.
    intros grants configuration next roots reason Hall. simpl. rewrite Hall.
    reflexivity.
  Qed.

  Lemma refused_edge_is_listed :
    forall grants configuration next roots reason,
      In (inl (next, roots)) (host_edges (Multi.configuration_host configuration)) ->
      accept_all grants roots = inr reason ->
      In (Bounded.Aborts (ActivationRefused reason)) (dynamic_steps grants configuration).
  Proof.
    intros grants configuration next roots reason Hhost Hall.
    unfold dynamic_steps. apply in_map_iff.
    exists (DynamicHost (inl (next, roots))).
    split; [exact (refused_edge_aborts grants configuration next roots reason Hall)|].
    unfold dynamic_roster. apply in_or_app. left. apply in_map. exact Hhost.
  Qed.

  (** *** Laws 1 and 2: the two kinds of edges *)

  (** Design 27 theorem 1.  No length premise: no slot limit (OQ13). *)
  Theorem slots_after_host_edge :
    forall grants configuration next roots label successor,
      fire grants configuration (DynamicHost (inl (next, roots))) =
        Bounded.Fired label successor ->
      Forall (fun root => not_refused (accept grants root)) roots /\
      label = [] /\
      Multi.configuration_host successor = next /\
      Multi.configuration_slots successor =
        Multi.canonical_insert_all position (Multi.configuration_slots configuration)
          (accepted_activations grants roots) /\
      Permutation (Multi.configuration_slots successor)
        (Multi.configuration_slots configuration ++ accepted_activations grants roots).
  Proof.
    intros grants configuration next roots label successor Hfire. simpl in Hfire.
    destruct (accept_all grants roots) as [added|reason] eqn:Hall;
      [|discriminate Hfire].
    injection Hfire as Hlabel Hsuccessor. subst label successor.
    destruct (proj1 (accept_all_success grants roots added)
                ltac:(first [exact Hall|reflexivity])) as [Hforall Hadded].
    subst added.
    split; [exact Hforall|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|].
    cbn [host_successor Multi.configuration_slots].
    eapply Permutation_trans;
      [apply (Multi.canonical_insert_all_permutation _ _ position)|].
    apply Permutation_app_comm.
  Qed.

  (** Design 27 theorem 2. *)
  Theorem guest_edge_frame_dynamic :
    forall grants configuration index handle outcome label successor,
      In (DynamicGuest (Multi.mkSlotEdge index handle outcome))
        (dynamic_roster configuration) ->
      fire grants configuration (DynamicGuest (Multi.mkSlotEdge index handle outcome)) =
        Bounded.Fired label successor ->
      Multi.configuration_host successor = Multi.configuration_host configuration /\
      length (Multi.configuration_slots successor) =
        length (Multi.configuration_slots configuration) /\
      exists before proof next,
        outcome = Multi.GuestFired proof next /\
        nth_error (Multi.configuration_slots configuration) index = Some before /\
        handle = Multi.slot_handle before /\
        In (Multi.GuestFired proof next)
          (guest_edges (Multi.slot_handle before) (Multi.slot_term before)) /\
        nth_error (Multi.configuration_slots successor) index =
          Some (Multi.mkSlot (Multi.slot_handle before) next) /\
        (forall other, other <> index ->
           nth_error (Multi.configuration_slots successor) other =
             nth_error (Multi.configuration_slots configuration) other).
  Proof.
    intros grants configuration index handle outcome label successor Hin Hfire.
    apply dynamic_roster_is_union in Hin.
    destruct Hin as [[host_outcome [Hedge _]]|
                     [found_index [before [found_outcome [Hnth [Hedge Hguest]]]]]];
      [discriminate Hedge|].
    injection Hedge as Hindex Hhandle Houtcome.
    subst found_index handle found_outcome.
    destruct outcome as [proof next|error]; simpl in Hfire; [|discriminate Hfire].
    injection Hfire as Hlabel Hsuccessor. subst label successor.
    cbn [guest_successor Multi.configuration_slots Multi.configuration_host].
    split; [reflexivity|]. split; [apply Multi.length_replace_nth|].
    exists before, proof, next.
    split; [reflexivity|]. split; [exact Hnth|]. split; [reflexivity|].
    split; [exact Hguest|].
    split; [exact (Installed.nth_error_replace_nth _ _ _ before _ Hnth)|].
    intros other Hother. apply Multi.nth_error_replace_nth_other. exact Hother.
  Qed.

  (** *** OQ19: an inert activation, and a top-level root without Reduce *)

  (** Design 27 section 5.3, step 2: an activation under a live grant
      without the Reduce right stays inert.  Its grant is a request grant,
      it is not a slot, and the host edge is the same as without it: the
      edge fires or aborts as the other activations decide. *)
  Theorem inert_activation_is_ignored :
    forall grants configuration next prefix root later handle,
      accept grants root = RootInert handle ->
      In handle grants /\
      fire grants configuration (DynamicHost (inl (next, prefix ++ root :: later))) =
        fire grants configuration (DynamicHost (inl (next, prefix ++ later))).
  Proof.
    intros grants configuration next prefix root later handle Hinert.
    split; [exact (inert_carries_request_grant grants root handle Hinert)|].
    cbn [fire]. rewrite (accept_all_skips_inert grants prefix root later handle Hinert).
    reflexivity.
  Qed.

  (** A host edge whose activations are all inert fires, and the slots stay
      as they are: the branch continues. *)
  Corollary inert_activations_keep_slots :
    forall grants configuration next roots,
      Forall (fun root => exists handle, accept grants root = RootInert handle) roots ->
      fire grants configuration (DynamicHost (inl (next, roots))) =
        Bounded.Fired []
          (Multi.mkConfiguration next (Multi.configuration_slots configuration)).
  Proof.
    intros grants configuration next roots Hinert.
    assert (Hall : accept_all grants roots = inl []).
    { induction Hinert as [|root later [handle Hroot] Hlater IH]; cbn [accept_all];
        [reflexivity|].
      rewrite Hroot. exact IH. }
    cbn [fire]. rewrite Hall. reflexivity.
  Qed.

  (** Design 27 section 4.1: an explicit request whose top-level root lacks
      the Reduce right fails with a capability error.  When the top-level
      roots before it are slots, the request is one failure leaf with that
      error. *)
  Theorem top_level_root_without_reduce_fails :
    forall grants bound subject prefix root_position term later top_slots handle,
      Multi.top_level_roots flt_root subject = prefix ++ (root_position, term) :: later ->
      accept_top grants prefix = inl top_slots ->
      accept grants (term_root term) = RootInert handle ->
      lookahead grants bound subject =
        [Bounded.Failed [subject] (TopLevelLacksReduce root_position handle)].
  Proof.
    intros grants bound subject prefix root_position term later top_slots handle
      Hroots Hprefix Hinert.
    unfold lookahead. apply Bounded.unsaturable_subject_is_one_failure.
    unfold saturate. rewrite Hroots.
    rewrite (accept_top_after_prefix grants prefix ((root_position, term) :: later)
               top_slots Hprefix).
    cbn [accept_top fst snd]. rewrite Hinert. reflexivity.
  Qed.

  (** Any top-level root without the Reduce right refuses the request, as
      one failure leaf. *)
  Corollary top_level_root_without_reduce_refuses :
    forall grants bound subject root_position term handle,
      In (root_position, term) (Multi.top_level_roots flt_root subject) ->
      accept grants (term_root term) = RootInert handle ->
      exists failure,
        accept_top grants (Multi.top_level_roots flt_root subject) = inr failure /\
        lookahead grants bound subject = [Bounded.Failed [subject] failure].
  Proof.
    intros grants bound subject root_position term handle Hin Hinert.
    assert (Hnot : forall slot,
               accept grants (term_root (snd (root_position, term))) <> RootSlot slot).
    { intros slot Hslot. cbn [snd] in Hslot. rewrite Hinert in Hslot.
      discriminate Hslot. }
    destruct (accept_top_fails_member grants (Multi.top_level_roots flt_root subject)
                (root_position, term) Hin Hnot) as [failure Htop].
    exists failure. split; [exact Htop|].
    unfold lookahead. apply Bounded.unsaturable_subject_is_one_failure.
    unfold saturate. rewrite Htop. reflexivity.
  Qed.

  (** *** Runs *)

  (** A run of fired edges from a configuration, with the record of each
      step. *)
  Inductive dynamic_run (grants : list Handle)
      : ConfigurationT -> list StepT -> ConfigurationT -> Prop :=
  | dynamic_run_here : forall configuration,
      dynamic_run grants configuration [] configuration
  | dynamic_run_host : forall configuration next roots rest final,
      In (inl (next, roots)) (host_edges (Multi.configuration_host configuration)) ->
      Forall (fun root => not_refused (accept grants root)) roots ->
      dynamic_run grants
        (host_successor configuration next (accepted_activations grants roots))
        rest final ->
      dynamic_run grants configuration (HostStep next roots :: rest) final
  | dynamic_run_guest : forall configuration index slot proof next rest final,
      nth_error (Multi.configuration_slots configuration) index = Some slot ->
      In (Multi.GuestFired proof next)
        (guest_edges (Multi.slot_handle slot) (Multi.slot_term slot)) ->
      dynamic_run grants
        (guest_successor configuration index (Multi.slot_handle slot) next) rest final ->
      dynamic_run grants configuration (GuestStep index proof next :: rest) final.

  Fixpoint run_roots (steps : list StepT) : list Root :=
    match steps with
    | [] => []
    | HostStep _ roots :: rest => roots ++ run_roots rest
    | GuestStep _ _ _ :: rest => run_roots rest
    end.

  Fixpoint run_hosts (steps : list StepT) : list Host :=
    match steps with
    | [] => []
    | HostStep next _ :: rest => next :: run_hosts rest
    | GuestStep _ _ _ :: rest => run_hosts rest
    end.

  Lemma run_hosts_length :
    forall steps, length (run_hosts steps) <= length steps.
  Proof.
    induction steps as [|[next roots|index proof term] rest IH]; simpl; lia.
  Qed.

  Lemma path_run_dynamic_run :
    forall grants path configuration depth trace final,
      Bounded.path_run (dynamic_steps grants) view path configuration depth trace final ->
      exists steps, length steps = depth /\ dynamic_run grants configuration steps final.
  Proof.
    intros grants path configuration depth trace final Hrun.
    induction Hrun as [start_path start|
                       start_path start label next rest_depth reached_trace reached
                       Hin Hrest IH].
    - exists []. split; [reflexivity|apply dynamic_run_here].
    - destruct IH as [steps [Hlength Hsteps]].
      destruct (fired_cases grants start label next Hin) as
        [[next_host [roots [Hhost [Hforall [_ Hnext]]]]]|
         [index [slot [proof [term [Hnth [Hguest [_ Hnext]]]]]]]];
        subst next.
      + exists (HostStep next_host roots :: steps).
        split; [simpl; rewrite Hlength; reflexivity|].
        exact (dynamic_run_host grants start next_host roots steps reached
                 Hhost Hforall Hsteps).
      + exists (GuestStep index proof term :: steps).
        split; [simpl; rewrite Hlength; reflexivity|].
        exact (dynamic_run_guest grants start index slot proof term steps reached
                 Hnth Hguest Hsteps).
  Qed.

  Lemma reached_run :
    forall grants bound subject trace final,
      In (Bounded.Reached trace final) (lookahead grants bound subject) ->
      exists top_slots host roots steps,
        accept_top grants (Multi.top_level_roots flt_root subject) = inl top_slots /\
        inject (host_part subject) = inl (host, roots) /\
        Forall (fun root => not_refused (accept grants root)) roots /\
        dynamic_run grants
          (initial_configuration host (top_slots ++ accepted_activations grants roots))
          steps final /\
        length steps <= bound.
  Proof.
    intros grants bound subject trace final Hin.
    unfold lookahead, Bounded.explore in Hin.
    destruct (saturate grants subject) as [configuration|failure] eqn:Hsaturate;
      [|destruct Hin as [Hleaf|[]]; discriminate Hleaf].
    destruct (saturate_success grants subject configuration Hsaturate)
      as [top_slots [host [roots [Htop [Hinject [Hforall Hconfiguration]]]]]].
    subst configuration.
    apply Bounded.success_is_running_or_quiescent in Hin.
    destruct Hin as [depth [Hdepth [Hpath _]]].
    destruct (path_run_dynamic_run grants _ _ _ _ _ Hpath) as [steps [Hlength Hrun]].
    exists top_slots, host, roots, steps.
    split; [exact Htop|]. split; [exact Hinject|]. split; [exact Hforall|].
    split; [exact Hrun|lia].
  Qed.

  (** *** Law 3: each slot comes from an admitted root *)

  (** One guest rewrite of a slot under its own handle. *)
  Definition guest_rewrite (slot next : SlotT) : Prop :=
    Multi.slot_handle next = Multi.slot_handle slot /\
    exists proof,
      In (Multi.GuestFired proof (Multi.slot_term next))
        (guest_edges (Multi.slot_handle slot) (Multi.slot_term slot)).

  (** [slot_descends origin slot]: [slot] is [origin] after zero or more
      guest rewrites under its own handle.  It is the reflexive and
      transitive closure [clos_refl_trans_n1] of the standard library. *)
  Definition slot_descends (origin slot : SlotT) : Prop :=
    clos_refl_trans_n1 SlotT guest_rewrite origin slot.

  Lemma slot_descends_keeps_handle :
    forall origin slot,
      slot_descends origin slot -> Multi.slot_handle slot = Multi.slot_handle origin.
  Proof.
    intros origin slot Hdescends. unfold slot_descends in Hdescends.
    induction Hdescends as [|middle final [Hhandle _] Hrest IH]; [reflexivity|].
    rewrite Hhandle. exact IH.
  Qed.

  Lemma dynamic_run_descends :
    forall grants configuration steps final,
      dynamic_run grants configuration steps final ->
      forall arranged base,
        Permutation arranged base ->
        Forall2 (fun slot origin => slot_descends origin slot)
          (Multi.configuration_slots configuration) arranged ->
        exists final_arranged,
          Permutation final_arranged
            (base ++ accepted_activations grants (run_roots steps)) /\
          Forall2 (fun slot origin => slot_descends origin slot)
            (Multi.configuration_slots final) final_arranged.
  Proof.
    intros grants configuration steps final Hrun.
    induction Hrun as [current|
                       current next roots rest reached Hhost Hforall Hrest IH|
                       current index slot proof term rest reached Hnth Hguest Hrest IH];
      intros arranged base Hperm Hdescends.
    - exists arranged. cbn [run_roots accepted_activations flat_map].
      rewrite app_nil_r. split; [exact Hperm|exact Hdescends].
    - assert (Hwide :
        Forall2 (fun slot origin => slot_descends origin slot)
          (accepted_activations grants roots ++ Multi.configuration_slots current)
          (accepted_activations grants roots ++ arranged)).
      { apply Forall2_app; [|exact Hdescends].
        apply forall2_reflexive. intros slot. cbv beta. unfold slot_descends.
        apply rtn1_refl. }
      assert (Hmove :
        Permutation
          (accepted_activations grants roots ++ Multi.configuration_slots current)
          (Multi.configuration_slots
             (host_successor current next (accepted_activations grants roots)))).
      { cbn [host_successor Multi.configuration_slots]. apply Permutation_sym.
        apply (Multi.canonical_insert_all_permutation _ _ position). }
      destruct (Permutation_Forall2 Hmove Hwide) as [moved [Hmoved Hrelated]].
      assert (Hbase : Permutation moved (base ++ accepted_activations grants roots)).
      { eapply Permutation_trans; [apply Permutation_sym; exact Hmoved|].
        eapply Permutation_trans; [apply Permutation_app_comm|].
        apply Permutation_app_tail. exact Hperm. }
      destruct (IH moved (base ++ accepted_activations grants roots) Hbase Hrelated)
        as [final_arranged [Hfinal Hfinal_descends]].
      exists final_arranged. split; [|exact Hfinal_descends].
      cbn [run_roots]. unfold accepted_activations in Hfinal |- *.
      rewrite flat_map_app, app_assoc. exact Hfinal.
    - assert (Hnext :
        Forall2 (fun slot origin => slot_descends origin slot)
          (Multi.configuration_slots
             (guest_successor current index (Multi.slot_handle slot) term))
          arranged).
      { cbn [guest_successor Multi.configuration_slots].
        apply (forall2_replace_nth_left _ _ (fun slot origin => slot_descends origin slot)
                 (Multi.configuration_slots current) arranged Hdescends index slot).
        - exact Hnth.
        - intros origin _ Horigin. cbv beta in Horigin |- *.
          unfold slot_descends in Horigin |- *.
          eapply Relation_Operators.rtn1_trans; [|exact Horigin].
          split; [reflexivity|]. exists proof. exact Hguest. }
      destruct (IH arranged base Hperm Hnext) as [final_arranged [Hfinal Hfinal_descends]].
      exists final_arranged. split; [exact Hfinal|exact Hfinal_descends].
  Qed.

  (** Design 27 theorem 3.  The slots of the top-level roots and of the
      admitted activations of [inject] and of the fired host edges, up to
      order, descend one by one to the slots.  So every slot comes from an
      admitted root, and no admitted root is lost. *)
  Theorem slots_come_from_activations :
    forall grants bound subject trace final,
      In (Bounded.Reached trace final) (lookahead grants bound subject) ->
      exists top_slots host roots steps arranged,
        accept_top grants (Multi.top_level_roots flt_root subject) = inl top_slots /\
        inject (host_part subject) = inl (host, roots) /\
        dynamic_run grants
          (initial_configuration host (top_slots ++ accepted_activations grants roots))
          steps final /\
        length steps <= bound /\
        Permutation arranged
          (top_slots ++ accepted_activations grants (roots ++ run_roots steps)) /\
        Forall2 (fun slot origin => slot_descends origin slot)
          (Multi.configuration_slots final) arranged.
  Proof.
    intros grants bound subject trace final Hin.
    destruct (reached_run grants bound subject trace final Hin)
      as [top_slots [host [roots [steps [Htop [Hinject [_ [Hrun Hlength]]]]]]]].
    assert (Hstart :
      Permutation
        (Multi.canonical_insert_all position []
           (top_slots ++ accepted_activations grants roots))
        (top_slots ++ accepted_activations grants roots)).
    { pose proof (Multi.canonical_insert_all_permutation _ _ position
                    (top_slots ++ accepted_activations grants roots) []) as Hperm.
      rewrite app_nil_r in Hperm. exact Hperm. }
    assert (Hreflexive :
      Forall2 (fun slot origin => slot_descends origin slot)
        (Multi.configuration_slots
           (initial_configuration host (top_slots ++ accepted_activations grants roots)))
        (Multi.canonical_insert_all position []
           (top_slots ++ accepted_activations grants roots))).
    { cbn [initial_configuration Multi.configuration_slots].
      apply forall2_reflexive. intros slot. cbv beta. unfold slot_descends.
      apply rtn1_refl. }
    destruct (dynamic_run_descends grants _ steps final Hrun _ _ Hstart Hreflexive)
      as [arranged [Hperm Hdescends]].
    exists top_slots, host, roots, steps, arranged.
    split; [exact Htop|]. split; [exact Hinject|]. split; [exact Hrun|].
    split; [exact Hlength|]. split; [|exact Hdescends].
    unfold accepted_activations in Hperm |- *.
    rewrite flat_map_app, app_assoc. exact Hperm.
  Qed.

  (** A latent root stays inert until its body runs: a slot of a reached
      configuration descends from the admission of a top-level root, or of
      a root that [inject] or a fired host edge activated. *)
  Corollary latent_root_stays_inert :
    forall grants bound subject trace final slot,
      In (Bounded.Reached trace final) (lookahead grants bound subject) ->
      In slot (Multi.configuration_slots final) ->
      exists top_slots host roots steps origin,
        accept_top grants (Multi.top_level_roots flt_root subject) = inl top_slots /\
        inject (host_part subject) = inl (host, roots) /\
        dynamic_run grants
          (initial_configuration host (top_slots ++ accepted_activations grants roots))
          steps final /\
        ((exists root, In root (Multi.top_level_roots flt_root subject) /\
            accept grants (term_root (snd root)) = RootSlot origin) \/
         (exists root, (In root roots \/ In root (run_roots steps)) /\
            accept grants root = RootSlot origin)) /\
        slot_descends origin slot.
  Proof.
    intros grants bound subject trace final slot Hin Hslot.
    destruct (slots_come_from_activations grants bound subject trace final Hin)
      as [top_slots [host [roots [steps [arranged
           [Htop [Hinject [Hrun [_ [Hperm Hdescends]]]]]]]]]].
    destruct (forall2_in_left _ _ _ _ _ slot Hdescends Hslot)
      as [origin [Horigin Hdescends_origin]].
    assert (Haccepted :
      In origin (top_slots ++ accepted_activations grants (roots ++ run_roots steps)))
      by (eapply Permutation_in; [exact Hperm|exact Horigin]).
    exists top_slots, host, roots, steps, origin.
    split; [exact Htop|]. split; [exact Hinject|]. split; [exact Hrun|].
    split; [|exact Hdescends_origin].
    apply in_app_or in Haccepted. destruct Haccepted as [Htop_slot|Hlater].
    - left.
      destruct (forall2_in_left _ _ _ _ _ origin
                  (accept_top_pointwise grants _ top_slots Htop) Htop_slot)
        as [root [Hroot Haccept]].
      exists root. split; [exact Hroot|exact Haccept].
    - right. apply accepted_activations_member in Hlater.
      destruct Hlater as [root [Hroot Haccept]].
      exists root. split; [|exact Haccept].
      apply in_app_or. exact Hroot.
  Qed.

  (** *** Law 6: one slot for each admitted root *)

  Lemma dynamic_run_slot_count :
    forall grants configuration steps final,
      dynamic_run grants configuration steps final ->
      length (Multi.configuration_slots final) =
        length (Multi.configuration_slots configuration) +
        length (accepted_activations grants (run_roots steps)).
  Proof.
    intros grants configuration steps final Hrun.
    induction Hrun as [current|
                       current next roots rest reached Hhost Hforall Hrest IH|
                       current index slot proof term rest reached Hnth Hguest Hrest IH].
    - cbn [run_roots accepted_activations flat_map length]. lia.
    - assert (Hcount :
        length (Multi.configuration_slots
                  (host_successor current next (accepted_activations grants roots))) =
          length (accepted_activations grants roots) +
          length (Multi.configuration_slots current)).
      { cbn [host_successor Multi.configuration_slots].
        rewrite (Permutation_length
                   (Multi.canonical_insert_all_permutation _ _ position
                      (accepted_activations grants roots)
                      (Multi.configuration_slots current))).
        apply length_app. }
      rewrite IH, Hcount. cbn [run_roots].
      unfold accepted_activations. rewrite flat_map_app, length_app. lia.
    - rewrite IH. cbn [guest_successor Multi.configuration_slots run_roots].
      rewrite Multi.length_replace_nth. reflexivity.
  Qed.

  (** Design 27 theorem 6: one slot for each top-level root and for each
      activation that the admission makes a slot.  An inert activation adds
      no slot (OQ19). *)
  Theorem one_slot_per_activation :
    forall grants bound subject trace final,
      In (Bounded.Reached trace final) (lookahead grants bound subject) ->
      exists top_slots host roots steps,
        accept_top grants (Multi.top_level_roots flt_root subject) = inl top_slots /\
        inject (host_part subject) = inl (host, roots) /\
        dynamic_run grants
          (initial_configuration host (top_slots ++ accepted_activations grants roots))
          steps final /\
        length (Multi.configuration_slots final) =
          length (Multi.top_level_roots flt_root subject) +
          length (accepted_activations grants (roots ++ run_roots steps)).
  Proof.
    intros grants bound subject trace final Hin.
    destruct (reached_run grants bound subject trace final Hin)
      as [top_slots [host [roots [steps [Htop [Hinject [_ [Hrun _]]]]]]]].
    exists top_slots, host, roots, steps.
    split; [exact Htop|]. split; [exact Hinject|]. split; [exact Hrun|].
    rewrite (dynamic_run_slot_count grants _ steps final Hrun).
    cbn [initial_configuration Multi.configuration_slots].
    rewrite (Permutation_length
               (Multi.canonical_insert_all_permutation _ _ position
                  (top_slots ++ accepted_activations grants roots) [])).
    rewrite app_nil_r, length_app.
    rewrite (Forall2_length (accept_top_pointwise grants _ top_slots Htop)).
    unfold accepted_activations. rewrite flat_map_app, length_app. lia.
  Qed.

  (** *** Laws 4 and 5: the host projection *)

  Definition forget_roots (outcome : (Host * list Root) + HostError) : HostEdgeT :=
    match outcome with
    | inl (next, _) => Bounded.Fired [] next
    | inr error => Bounded.Aborts error
    end.

  (** Ordinary evaluation: the same host semantics without slots.  It drops
      the top-level roots of the subject and every activated root, as the
      reducer drops an active FLT (design 27 section 3.2, lookahead-only
      ruling). *)
  Definition ordinary_saturate (subject : ParT) : Host + HostError :=
    match inject (host_part subject) with
    | inl (host, _) => inl host
    | inr error => inr error
    end.

  Definition ordinary_steps (host : Host) : list HostEdgeT :=
    map forget_roots (host_edges host).

  Definition ordinary_explore (bound : nat) (subject : ParT) : list HostLeafT :=
    Bounded.explore ordinary_saturate ordinary_steps reify bound subject.

  Inductive ordinary_run : Host -> list Host -> Host -> Prop :=
  | ordinary_run_here : forall host, ordinary_run host [] host
  | ordinary_run_comm : forall host next roots later final,
      In (inl (next, roots)) (host_edges host) ->
      ordinary_run next later final ->
      ordinary_run host (next :: later) final.

  Lemma ordinary_run_path :
    forall host hosts final path,
      ordinary_run host hosts final ->
      exists trace,
        Bounded.path_run ordinary_steps reify path host (length hosts) trace final.
  Proof.
    intros host hosts final path Hrun. revert path.
    induction Hrun as [current|current next roots later reached Hhost Hrest IH];
      intros path.
    - exists path. apply Bounded.path_run_here.
    - destruct (IH (path ++ [] ++ [reify next])) as [trace Htrace].
      exists trace. cbn [length].
      eapply Bounded.path_run_fire; [|exact Htrace].
      unfold ordinary_steps. apply in_map_iff.
      exists (inl (next, roots)). split; [reflexivity|exact Hhost].
  Qed.

  (** A lookahead run without its slots is an ordinary run.  Guest steps
      keep the host: they are stutter steps. *)
  Lemma dynamic_run_projects :
    forall grants configuration steps final,
      dynamic_run grants configuration steps final ->
      ordinary_run (Multi.configuration_host configuration) (run_hosts steps)
        (Multi.configuration_host final).
  Proof.
    intros grants configuration steps final Hrun.
    induction Hrun as [current|
                       current next roots rest reached Hhost Hforall Hrest IH|
                       current index slot proof term rest reached Hnth Hguest Hrest IH];
      cbn [run_hosts].
    - apply ordinary_run_here.
    - exact (ordinary_run_comm _ next roots _ _ Hhost IH).
    - exact IH.
  Qed.

  (** Design 27 theorem 4. *)
  Theorem host_projection_sound :
    forall grants bound subject trace final,
      In (Bounded.Reached trace final) (lookahead grants bound subject) ->
      exists host_count ordinary_trace,
        host_count <= bound /\
        In (Bounded.Reached ordinary_trace (Multi.configuration_host final))
          (ordinary_explore host_count subject).
  Proof.
    intros grants bound subject trace final Hin.
    destruct (reached_run grants bound subject trace final Hin)
      as [top_slots [host [roots [steps [Htop [Hinject [_ [Hrun Hlength]]]]]]]].
    pose proof (dynamic_run_projects grants _ steps final Hrun) as Hordinary.
    cbn [initial_configuration Multi.configuration_host] in Hordinary.
    destruct (ordinary_run_path _ _ _ [subject; reify host] Hordinary)
      as [ordinary_trace Hpath].
    pose proof (run_hosts_length steps) as Hcount.
    exists (length (run_hosts steps)), ordinary_trace. split; [lia|].
    unfold ordinary_explore.
    rewrite (Bounded.explore_saturated ordinary_saturate ordinary_steps reify
               (length (run_hosts steps)) subject host).
    - apply Bounded.success_is_running_or_quiescent.
      exists (length (run_hosts steps)). split; [lia|].
      split; [exact Hpath|left; reflexivity].
    - unfold ordinary_saturate. rewrite Hinject. reflexivity.
  Qed.

  (** The failures: a top-level root that is not a slot refuses the request
      at once; a failed injection fails in ordinary evaluation too; a failed
      host COMM fails there after the same host run; an activation refusal
      or a guest abort ends a branch whose host part is an ordinary run. *)
  Theorem host_projection_of_failure :
    forall grants bound subject trace failure,
      In (Bounded.Failed trace failure) (lookahead grants bound subject) ->
      (trace = [subject] /\
       accept_top grants (Multi.top_level_roots flt_root subject) = inr failure) \/
      (exists error,
         failure = InjectFailed error /\
         ordinary_explore bound subject = [Bounded.Failed [subject] error]) \/
      (exists host_count ordinary_trace host,
         host_count <= bound /\
         In (Bounded.Reached ordinary_trace host) (ordinary_explore host_count subject) /\
         ((exists error,
             failure = HostCommFailed error /\ host_count < bound /\
             In (Bounded.Failed ordinary_trace error)
               (ordinary_explore (S host_count) subject)) \/
          (exists reason, failure = ActivationRefused reason) \/
          (exists index error, failure = GuestRewriteFailed index error))).
  Proof.
    intros grants bound subject trace failure Hin.
    unfold lookahead, Bounded.explore in Hin.
    destruct (saturate grants subject) as [initial|refusal] eqn:Hsaturate.
    - destruct (saturate_success grants subject initial Hsaturate)
        as [top_slots [host [roots [Htop [Hinject [Hforall Hinitial]]]]]].
      subst initial.
      apply Bounded.failure_is_one_aborted_edge in Hin.
      destruct Hin as [depth [final [Hdepth [Hpath Habort]]]].
      destruct (path_run_dynamic_run grants _ _ _ _ _ Hpath) as [steps [Hlength Hrun]].
      pose proof (dynamic_run_projects grants _ steps final Hrun) as Hordinary.
      cbn [initial_configuration Multi.configuration_host] in Hordinary.
      destruct (ordinary_run_path _ _ _ [subject; reify host] Hordinary)
        as [ordinary_trace Hordinary_path].
      pose proof (run_hosts_length steps) as Hcount.
      assert (Hordinary_saturate : ordinary_saturate subject = inl host).
      { unfold ordinary_saturate. rewrite Hinject. reflexivity. }
      right. right. exists (length (run_hosts steps)), ordinary_trace,
        (Multi.configuration_host final).
      split; [lia|]. split.
      + unfold ordinary_explore.
        rewrite (Bounded.explore_saturated ordinary_saturate ordinary_steps reify
                   (length (run_hosts steps)) subject host Hordinary_saturate).
        apply Bounded.success_is_running_or_quiescent.
        exists (length (run_hosts steps)). split; [lia|].
        split; [exact Hordinary_path|left; reflexivity].
      + destruct (aborted_cases grants final failure Habort) as
          [[next [found_roots [reason [_ [_ Hfailure]]]]]|
           [[error [Hhost Hfailure]]|[index [slot [error [_ [_ Hfailure]]]]]]];
          subst failure.
        * right. left. exists reason. reflexivity.
        * left. exists error. split; [reflexivity|]. split; [lia|].
          unfold ordinary_explore.
          rewrite (Bounded.explore_saturated ordinary_saturate ordinary_steps reify
                     (S (length (run_hosts steps))) subject host Hordinary_saturate).
          apply Bounded.failure_is_one_aborted_edge.
          exists (length (run_hosts steps)), (Multi.configuration_host final).
          split; [lia|]. split; [exact Hordinary_path|].
          unfold ordinary_steps. apply in_map_iff.
          exists (inr error). split; [reflexivity|exact Hhost].
        * right. right. exists index, error. reflexivity.
    - destruct Hin as [Hleaf|[]]. injection Hleaf as Htrace Hfailure.
      subst trace failure.
      destruct (saturate_failure grants subject refusal Hsaturate) as
        [Htop|[[top_slots [error [Htop [Hinject Hrefusal]]]]|
               [top_slots [host [roots [reason [Htop [Hinject [Hall Hrefusal]]]]]]]]].
      + left. split; [reflexivity|exact Htop].
      + subst refusal. right. left. exists error. split; [reflexivity|].
        unfold ordinary_explore. apply Bounded.unsaturable_subject_is_one_failure.
        unfold ordinary_saturate. rewrite Hinject. reflexivity.
      + subst refusal. right. right. exists 0, [subject; reify host], host.
        split; [lia|]. split.
        * unfold ordinary_explore.
          rewrite (Bounded.zero_bound_is_one_saturated_trace ordinary_saturate
                     ordinary_steps reify subject host).
          -- left. reflexivity.
          -- unfold ordinary_saturate. rewrite Hinject. reflexivity.
        * right. left. exists reason. reflexivity.
  Qed.

  (** An ordinary run lifts step by step.  At the first host step whose
      activated roots hold a refused root the lift stops, and that host edge
      aborts.  An inert root does not stop it (OQ19). *)
  Lemma ordinary_run_lifts :
    forall grants host hosts final_host,
      ordinary_run host hosts final_host ->
      forall configuration path,
        Multi.configuration_host configuration = host ->
        (exists trace final,
           Bounded.path_run (dynamic_steps grants) view path configuration
             (length hosts) trace final /\
           Multi.configuration_host final = final_host) \/
        (exists prefix next later trace final roots reason,
           hosts = prefix ++ next :: later /\
           ordinary_run host prefix (Multi.configuration_host final) /\
           Bounded.path_run (dynamic_steps grants) view path configuration
             (length prefix) trace final /\
           In (inl (next, roots)) (host_edges (Multi.configuration_host final)) /\
           accept_all grants roots = inr reason /\
           ordinary_run next later final_host).
  Proof.
    intros grants host hosts final_host Hrun.
    induction Hrun as [current|current next roots later reached Hhost Hrest IH];
      intros configuration path Hconfiguration.
    - left. exists path, configuration.
      split; [apply Bounded.path_run_here|exact Hconfiguration].
    - subst current.
      destruct (accept_all grants roots) as [added|reason] eqn:Hall.
      + pose proof (host_edge_fires grants configuration next roots added Hhost Hall)
          as Hfires.
        destruct (IH (host_successor configuration next added)
                     (path ++ [] ++ [view (host_successor configuration next added)])
                     eq_refl)
          as [[trace [final [Hpath Hfinal]]]|
              [prefix [following [rest [trace [final [found_roots [reason
                [Hlater [Hprefix [Hpath [Hedge [Hrefused Hrest_run]]]]]]]]]]]]].
        * left. exists trace, final. split; [|exact Hfinal].
          cbn [length]. eapply Bounded.path_run_fire; [exact Hfires|exact Hpath].
        * right.
          exists (next :: prefix), following, rest, trace, final, found_roots, reason.
          split; [rewrite Hlater; reflexivity|].
          split; [exact (ordinary_run_comm _ next roots _ _ Hhost Hprefix)|].
          split; [cbn [length]; eapply Bounded.path_run_fire;
                    [exact Hfires|exact Hpath]|].
          split; [exact Hedge|]. split; [exact Hrefused|exact Hrest_run].
      + right. exists [], next, later, path, configuration, roots, reason.
        split; [reflexivity|]. split; [apply ordinary_run_here|].
        split; [apply Bounded.path_run_here|].
        split; [exact Hhost|]. split; [exact Hall|exact Hrest].
  Qed.

  (** *** Law 8: a refused activation (OQ3) *)

  Lemma refused_subject_is_one_failure :
    forall grants bound subject top_slots host roots reason,
      accept_top grants (Multi.top_level_roots flt_root subject) = inl top_slots ->
      inject (host_part subject) = inl (host, roots) ->
      accept_all grants roots = inr reason ->
      lookahead grants bound subject =
        [Bounded.Failed [subject] (ActivationRefused reason)].
  Proof.
    intros grants bound subject top_slots host roots reason Htop Hinject Hall.
    unfold lookahead. apply Bounded.unsaturable_subject_is_one_failure.
    unfold saturate. rewrite Htop, Hinject. cbn beta iota. rewrite Hall. reflexivity.
  Qed.

  (** A refused activated root of the subject: the request is one failure,
      with the reason of the first refused root. *)
  Theorem inadmissible_subject_activation_is_one_failure :
    forall grants bound subject top_slots host roots root refusal,
      accept_top grants (Multi.top_level_roots flt_root subject) = inl top_slots ->
      inject (host_part subject) = inl (host, roots) ->
      In root roots ->
      accept grants root = RootRefused refusal ->
      exists reason,
        first_refusal grants roots reason /\
        lookahead grants bound subject =
          [Bounded.Failed [subject] (ActivationRefused reason)].
  Proof.
    intros grants bound subject top_slots host roots root refusal Htop Hinject Hroot
      Hrefused.
    destruct (accept_all_refuses_member grants roots root refusal Hroot Hrefused)
      as [reason Hall].
    exists reason. split; [apply accept_all_refuses_first; exact Hall|].
    exact (refused_subject_is_one_failure grants bound subject top_slots host roots
             reason Htop Hinject Hall).
  Qed.

  (** Design 27 theorem 8: a host edge that activates a refused root never
      fires.  It aborts as one failure leaf, with the reason of the first
      refused root. *)
  Theorem inadmissible_activation_is_one_failure :
    forall grants configuration next roots root refusal,
      In (inl (next, roots)) (host_edges (Multi.configuration_host configuration)) ->
      In root roots ->
      accept grants root = RootRefused refusal ->
      exists reason,
        first_refusal grants roots reason /\
        fire grants configuration (DynamicHost (inl (next, roots))) =
          Bounded.Aborts (ActivationRefused reason) /\
        In (Bounded.Aborts (ActivationRefused reason))
          (dynamic_steps grants configuration) /\
        (forall rest path,
           Bounded.edge_leaves view (Bounded.grow (dynamic_steps grants) view rest) path
             (fire grants configuration (DynamicHost (inl (next, roots)))) =
           [Bounded.Failed path (ActivationRefused reason)]).
  Proof.
    intros grants configuration next roots root refusal Hhost Hroot Hrefused.
    destruct (accept_all_refuses_member grants roots root refusal Hroot Hrefused)
      as [reason Hall].
    pose proof (refused_edge_aborts grants configuration next roots reason Hall)
      as Hfire.
    exists reason. split; [apply accept_all_refuses_first; exact Hall|].
    split; [exact Hfire|].
    split; [exact (refused_edge_is_listed grants configuration next roots reason
                     Hhost Hall)|].
    intros rest path. rewrite Hfire. reflexivity.
  Qed.

  (** Design 27 theorem 5. *)
  Theorem host_projection_complete :
    forall grants subject host roots hosts final_host,
      inject (host_part subject) = inl (host, roots) ->
      ordinary_run host hosts final_host ->
      (exists trace final,
         In (Bounded.Reached trace final) (lookahead grants (length hosts) subject) /\
         Multi.configuration_host final = final_host) \/
      (exists failure,
         lookahead grants (length hosts) subject = [Bounded.Failed [subject] failure] /\
         (accept_top grants (Multi.top_level_roots flt_root subject) = inr failure \/
          exists reason,
            failure = ActivationRefused reason /\ first_refusal grants roots reason)) \/
      (exists prefix next later trace (final : ConfigurationT) edge_roots reason,
         hosts = prefix ++ next :: later /\
         ordinary_run host prefix (Multi.configuration_host final) /\
         In (inl (next, edge_roots)) (host_edges (Multi.configuration_host final)) /\
         first_refusal grants edge_roots reason /\
         In (Bounded.Failed trace (ActivationRefused reason))
           (lookahead grants (length hosts) subject)).
  Proof.
    intros grants subject host roots hosts final_host Hinject Hrun.
    destruct (accept_top grants (Multi.top_level_roots flt_root subject))
      as [top_slots|failure] eqn:Htop.
    2: { right. left. exists failure.
         split; [|left; first [exact Htop|reflexivity]].
         unfold lookahead. apply Bounded.unsaturable_subject_is_one_failure.
         unfold saturate. rewrite Htop. reflexivity. }
    destruct (accept_all grants roots) as [added|reason] eqn:Hall.
    - assert (Hsaturate :
        saturate grants subject = inl (initial_configuration host (top_slots ++ added))).
      { unfold saturate. rewrite Htop, Hinject. cbn beta iota. rewrite Hall.
        reflexivity. }
      unfold lookahead.
      rewrite (Bounded.explore_saturated (saturate grants) (dynamic_steps grants) view
                 (length hosts) subject (initial_configuration host (top_slots ++ added))
                 Hsaturate).
      destruct (ordinary_run_lifts grants host hosts final_host Hrun
                  (initial_configuration host (top_slots ++ added))
                  [subject; view (initial_configuration host (top_slots ++ added))]
                  eq_refl)
        as [[trace [final [Hpath Hfinal]]]|
            [prefix [next [later [trace [final [edge_roots [reason
              [Hhosts [Hprefix [Hpath [Hedge [Hrefused Hlater]]]]]]]]]]]]].
      + left. exists trace, final. split; [|exact Hfinal].
        apply Bounded.success_is_running_or_quiescent.
        exists (length hosts). split; [lia|].
        split; [exact Hpath|left; reflexivity].
      + right. right. exists prefix, next, later, trace, final, edge_roots, reason.
        split; [exact Hhosts|]. split; [exact Hprefix|]. split; [exact Hedge|].
        split; [apply accept_all_refuses_first; exact Hrefused|].
        apply Bounded.failure_is_one_aborted_edge.
        exists (length prefix), final. split.
        * rewrite Hhosts, length_app. cbn [length]. lia.
        * split; [exact Hpath|].
          exact (refused_edge_is_listed grants final next edge_roots reason
                   Hedge Hrefused).
    - right. left. exists (ActivationRefused reason). split.
      + exact (refused_subject_is_one_failure grants (length hosts) subject top_slots
                 host roots reason ltac:(first [exact Htop|reflexivity]) Hinject Hall).
      + right. exists reason. split; [reflexivity|].
        apply accept_all_refuses_first. exact Hall.
  Qed.

  (** *** Law 9: the zero bound (ruling ZERO-BOUND) *)

  (** Design 27 theorem 9: [x!(P)[0]] returns [[P; S]], and [S] already
      holds the slots of the top-level roots and of the roots that
      administrative reduction activates and the admission makes slots, for
      example in a [new] body. *)
  Theorem zero_bound_activates_administrative_roots :
    forall grants subject top_slots host roots,
      accept_top grants (Multi.top_level_roots flt_root subject) = inl top_slots ->
      inject (host_part subject) = inl (host, roots) ->
      Forall (fun root => not_refused (accept grants root)) roots ->
      lookahead grants 0 subject =
        [Bounded.Reached
           [subject;
            view (initial_configuration host
                    (top_slots ++ accepted_activations grants roots))]
           (initial_configuration host (top_slots ++ accepted_activations grants roots))] /\
      Permutation
        (Multi.configuration_slots
           (initial_configuration host (top_slots ++ accepted_activations grants roots)))
        (top_slots ++ accepted_activations grants roots).
  Proof.
    intros grants subject top_slots host roots Htop Hinject Hforall. split.
    - unfold lookahead. apply Bounded.zero_bound_is_one_saturated_trace.
      unfold saturate. rewrite Htop, Hinject. cbn beta iota.
      rewrite (proj2 (accept_all_success grants roots _) (conj Hforall eq_refl)).
      reflexivity.
    - cbn [initial_configuration Multi.configuration_slots].
      pose proof (Multi.canonical_insert_all_permutation _ _ position
                    (top_slots ++ accepted_activations grants roots) []) as Hperm.
      rewrite app_nil_r in Hperm. exact Hperm.
  Qed.

  (** *** Laws 7, 10 and 11: re-rooting and continuation *)

  Lemma canonical_insert_all_keeps_order :
    forall added slots,
      canonical slots -> canonical (Multi.canonical_insert_all position slots added).
  Proof.
    induction added as [|slot later IH]; intros slots Hcanonical;
      cbn [Multi.canonical_insert_all]; [exact Hcanonical|].
    apply IH. apply canonical_insert_keeps_order. exact Hcanonical.
  Qed.

  (** The invariant of the reached configurations. *)
  Definition settled (grants : list Handle) (configuration : ConfigurationT) : Prop :=
    inject (reify (Multi.configuration_host configuration)) =
      inl (Multi.configuration_host configuration, []) /\
    canonical (Multi.configuration_slots configuration) /\
    (forall slot, In slot (Multi.configuration_slots configuration) ->
       accept grants (term_root (Multi.slot_term slot)) = RootSlot slot).

  Lemma settled_initial :
    forall grants subject configuration,
      saturate grants subject = inl configuration -> settled grants configuration.
  Proof.
    intros grants subject configuration Hsaturate.
    destruct (saturate_success grants subject configuration Hsaturate)
      as [top_slots [host [roots [Htop [Hinject [_ Hconfiguration]]]]]].
    subst configuration. unfold settled.
    cbn [initial_configuration Multi.configuration_host Multi.configuration_slots].
    split; [exact (inject_settles _ host roots Hinject)|].
    split; [apply canonical_insert_all_keeps_order; reflexivity|].
    intros slot Hslot.
    assert (Hboth : In slot (top_slots ++ accepted_activations grants roots)).
    { pose proof (Multi.canonical_insert_all_permutation _ _ position
                    (top_slots ++ accepted_activations grants roots) []) as Hperm.
      rewrite app_nil_r in Hperm. eapply Permutation_in; [exact Hperm|exact Hslot]. }
    apply in_app_or in Hboth. destruct Hboth as [Htop_slot|Hadded].
    - destruct (forall2_in_left _ _ _ _ _ slot
                  (accept_top_pointwise grants _ top_slots Htop) Htop_slot)
        as [root [_ Hroot]].
      cbv beta in Hroot.
      exact (accepted_slot_accepts_again grants _ slot Hroot).
    - apply accepted_activations_member in Hadded.
      destruct Hadded as [root [_ Hroot]].
      exact (accepted_slot_accepts_again grants root slot Hroot).
  Qed.

  Lemma settled_step :
    forall grants configuration label next,
      settled grants configuration ->
      In (Bounded.Fired label next) (dynamic_steps grants configuration) ->
      settled grants next.
  Proof.
    intros grants configuration label next Hsettled Hin.
    unfold settled in Hsettled. destruct Hsettled as [Hinject [Hcanonical Hstable]].
    destruct (fired_cases grants configuration label next Hin) as
      [[next_host [roots [Hhost [_ [_ Hnext]]]]]|
       [index [slot [proof [term [Hnth [Hguest [_ Hnext]]]]]]]];
      subst next; unfold settled.
    - cbn [host_successor Multi.configuration_host Multi.configuration_slots].
      split; [exact (host_edge_settles _ next_host roots Hhost)|].
      split; [apply canonical_insert_all_keeps_order; exact Hcanonical|].
      intros slot Hslot.
      assert (Hboth : In slot (accepted_activations grants roots ++
                               Multi.configuration_slots configuration)).
      { eapply Permutation_in;
          [apply (Multi.canonical_insert_all_permutation _ _ position)|exact Hslot]. }
      apply in_app_or in Hboth. destruct Hboth as [Hadded|Hold].
      + apply accepted_activations_member in Hadded.
        destruct Hadded as [root [_ Hroot]].
        exact (accepted_slot_accepts_again grants root slot Hroot).
      + exact (Hstable slot Hold).
    - cbn [guest_successor Multi.configuration_host Multi.configuration_slots].
      split; [exact Hinject|].
      split; [exact (canonical_order_ignores_terms _ index slot term Hcanonical Hnth)|].
      intros other Hother.
      destruct (Multi.in_replace_nth _ index _ _ other Hother) as [Hsame|Hold].
      + subst other. cbn [Multi.slot_term].
        apply (guest_rewrite_accepts_again grants (Multi.slot_handle slot)
                 (Multi.slot_term slot) proof term).
        * rewrite Multi.slot_eta. apply Hstable. exact (nth_error_In _ _ Hnth).
        * exact Hguest.
      + exact (Hstable other Hold).
  Qed.

  Lemma reached_settled :
    forall grants bound subject trace final,
      In (Bounded.Reached trace final) (lookahead grants bound subject) ->
      settled grants final.
  Proof.
    intros grants bound subject trace final Hin.
    exact (Multi.explore_reached_invariant (dynamic_steps grants) view
             (saturate grants) (settled grants) bound subject
             (fun initial Hsaturate => settled_initial grants subject initial Hsaturate)
             (fun configuration label next Hsettled Hstep =>
                settled_step grants configuration label next Hsettled Hstep)
             trace final Hin).
  Qed.

  (** Design 27 theorem 7. *)
  Theorem slot_grant_in_request :
    forall grants bound subject trace final slot,
      In (Bounded.Reached trace final) (lookahead grants bound subject) ->
      In slot (Multi.configuration_slots final) ->
      In (Multi.slot_handle slot) grants.
  Proof.
    intros grants bound subject trace final slot Hin Hslot.
    pose proof (reached_settled grants bound subject trace final Hin) as Hsettled.
    unfold settled in Hsettled. destruct Hsettled as [_ [_ Hstable]].
    exact (accept_carries_request_grant grants _ slot (Hstable slot Hslot)).
  Qed.

  Lemma reroot_of_settled :
    forall grants configuration,
      settled grants configuration ->
      saturate grants (view configuration) = inl configuration.
  Proof.
    intros grants [host slots] Hsettled.
    unfold settled in Hsettled.
    cbn [Multi.configuration_host Multi.configuration_slots] in Hsettled.
    destruct Hsettled as [Hinject [Hcanonical Hstable]].
    unfold canonical in Hcanonical.
    unfold saturate.
    rewrite (Multi.composite_roots reify flt_root embed flt_root_embed
               reify_holds_no_root host slots).
    rewrite (accept_top_of_settled grants slots (Multi.host_expr_count reify host)
               Hstable).
    rewrite host_part_of_view, Hinject.
    cbn [accept_all]. rewrite app_nil_r.
    unfold initial_configuration. rewrite Hcanonical. reflexivity.
  Qed.

  (** Design 27 theorem 10. *)
  Theorem reroot_roundtrip_dynamic :
    forall grants bound subject trace final,
      In (Bounded.Reached trace final) (lookahead grants bound subject) ->
      saturate grants (view final) = inl final.
  Proof.
    intros grants bound subject trace final Hin.
    exact (reroot_of_settled grants final
             (reached_settled grants bound subject trace final Hin)).
  Qed.

  (** Design 27 theorem 11: [[n]] followed by [[k]] is [[n + k]].  The
      continuation re-sends the last state with the same grants. *)
  Theorem continuation_law_dynamic :
    forall grants bound extra subject,
      lookahead grants (bound + extra) subject =
        flat_map (fun leaf =>
          match leaf with
          | Bounded.Reached trace _ =>
              map (Bounded.splice trace) (lookahead grants extra (last trace subject))
          | Bounded.Failed trace error => [Bounded.Failed trace error]
          end) (lookahead grants bound subject).
  Proof.
    intros grants bound extra subject. unfold lookahead.
    apply (Multi.continuation_law_resent (dynamic_steps grants) view (saturate grants)
             (fun _ => saturate grants) bound extra subject).
    intros trace final Hin.
    exact (reroot_roundtrip_dynamic grants bound subject trace final Hin).
  Qed.

  (** *** Law 12: EveryTrace *)

  (** Design 27 theorem 12: the search lists the leaves of [grow] over the
      host and guest edges, in breadth-first order, with no pruning. *)
  Theorem every_trace_dynamic :
    forall grants bound subject,
      Permutation (every_trace_lookahead grants bound subject)
        (lookahead grants bound subject).
  Proof.
    intros grants bound subject.
    exact (Multi.every_trace_explore_is_explore (dynamic_steps grants) view
             (saturate grants) bound subject).
  Qed.
End LatentActivation.

(** ** Part 5. The canonical order is a real premise

    A comparator that inserts each slot at the front reverses the slots, so
    the canonical insert does not rebuild them, and re-rooting would change
    the configuration.  [canonical_insert_keeps_order] excludes it. *)
Example front_insert_breaks_rebuild :
  Multi.canonical_insert_all (fun (_ : list (Multi.Slot nat nat)) _ => 0) []
    [Multi.mkSlot 0 1; Multi.mkSlot 0 2] =
  [Multi.mkSlot 0 2; Multi.mkSlot 0 1].
Proof. reflexivity. Qed.

(** ** Part 6. The section hypotheses are satisfiable

    One small instance satisfies every hypothesis of [LatentActivation], so
    the laws are not vacuous.  The host is a list of numbers.  An expression
    is [Some term] (a root) or [None] (a host process).  The injection
    activates the root 1 for each host process of the host part, and each
    host COMM adds one datum and activates the root 1.  The first grant
    decides the admission: the grant 0 stands for a live grant without the
    Reduce right, so its roots are inert; another grant makes every root a
    slot; no grant refuses.  A guest rewrite increments its term, and the
    comparator appends. *)

Definition witness_reify (host : list nat) : Multi.Par (list nat) (option nat) :=
  Multi.mkPar host [].

Definition witness_inject (subject : Multi.Par (list nat) (option nat))
    : (list nat * list nat) + unit :=
  inl (Multi.par_body subject, map (fun _ => 1) (Multi.par_exprs subject)).

Definition witness_host_edges (host : list nat)
    : list ((list nat * list nat) + unit) :=
  [inl (0 :: host, [1])].

Definition witness_flt_root (expr : option nat) : option nat := expr.

Definition witness_embed (term : nat) : option nat := Some term.

Definition witness_accept (grants : list nat) (root : nat)
    : RootAdmission (Multi.Slot nat nat) nat unit :=
  match grants with
  | [] => RootRefused tt
  | handle :: _ =>
      if Nat.eqb handle 0 then RootInert handle
      else RootSlot (Multi.mkSlot handle root)
  end.

Definition witness_term_root (term : nat) : nat := term.

Definition witness_guest_edges (handle term : nat)
    : list (Multi.GuestOutcome nat unit unit) :=
  [Multi.GuestFired tt (S term)].

Definition witness_marker (_ : Locator.Locator) (_ : nat) (_ : unit)
    : Multi.Par (list nat) (option nat) :=
  Multi.mkPar [] [].

Definition witness_position (slots : list (Multi.Slot nat nat))
    (_ : Multi.Slot nat nat) : nat :=
  length slots.

Lemma witness_insert_appends :
  forall (slots : list (Multi.Slot nat nat)) slot,
    Multi.canonical_insert witness_position slots slot = slots ++ [slot].
Proof.
  intros slots slot. unfold Multi.canonical_insert, witness_position.
  rewrite Nat.min_id.
  induction slots as [|head tail IH]; simpl; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma witness_insert_all_appends :
  forall (added slots : list (Multi.Slot nat nat)),
    Multi.canonical_insert_all witness_position slots added = slots ++ added.
Proof.
  induction added as [|slot later IH]; intros slots;
    cbn [Multi.canonical_insert_all]; [rewrite app_nil_r; reflexivity|].
  rewrite IH, witness_insert_appends, <- app_assoc. reflexivity.
Qed.

Example witness_flt_root_embed :
  forall term, witness_flt_root (witness_embed term) = Some term.
Proof. intros term. reflexivity. Qed.

Example witness_reify_holds_no_root :
  forall host expr,
    In expr (Multi.par_exprs (witness_reify host)) -> witness_flt_root expr = None.
Proof. intros host expr Hin. simpl in Hin. destruct Hin. Qed.

Example witness_accept_carries_request_grant :
  forall grants root slot,
    witness_accept grants root = RootSlot slot -> In (Multi.slot_handle slot) grants.
Proof.
  intros [|handle grants] root slot Haccept; simpl in Haccept;
    [discriminate Haccept|].
  destruct (Nat.eqb handle 0); [discriminate Haccept|].
  injection Haccept as Hslot. subst slot. simpl. left. reflexivity.
Qed.

Example witness_inert_carries_request_grant :
  forall grants root handle,
    witness_accept grants root = RootInert handle -> In handle grants.
Proof.
  intros [|granted grants] root handle Haccept; simpl in Haccept;
    [discriminate Haccept|].
  destruct (Nat.eqb granted 0); [|discriminate Haccept].
  injection Haccept as Hhandle. subst handle. simpl. left. reflexivity.
Qed.

Example witness_accepted_slot_accepts_again :
  forall grants root slot,
    witness_accept grants root = RootSlot slot ->
    witness_accept grants (witness_term_root (Multi.slot_term slot)) = RootSlot slot.
Proof.
  intros [|handle grants] root slot Haccept; simpl in Haccept;
    [discriminate Haccept|].
  destruct (Nat.eqb handle 0) eqn:Hzero; [discriminate Haccept|].
  injection Haccept as Hslot. subst slot. simpl. rewrite Hzero. reflexivity.
Qed.

Example witness_guest_rewrite_accepts_again :
  forall grants handle term (proof : unit) next,
    witness_accept grants (witness_term_root term) = RootSlot (Multi.mkSlot handle term) ->
    In (Multi.GuestFired proof next) (witness_guest_edges handle term) ->
    witness_accept grants (witness_term_root next) = RootSlot (Multi.mkSlot handle next).
Proof.
  intros [|granted grants] handle term proof next Haccept _;
    cbv [witness_accept witness_term_root] in Haccept |- *; [discriminate Haccept|].
  destruct (Nat.eqb granted 0); [discriminate Haccept|congruence].
Qed.

Example witness_inject_settles :
  forall subject host (roots : list nat),
    witness_inject subject = inl (host, roots) ->
    witness_inject (witness_reify host) = inl (host, []).
Proof. intros subject host roots _. reflexivity. Qed.

Example witness_host_edge_settles :
  forall host next roots,
    In (inl (next, roots)) (witness_host_edges host) ->
    witness_inject (witness_reify next) = inl (next, []).
Proof. intros host next roots _. reflexivity. Qed.

Example witness_canonical_insert_keeps_order :
  forall slots slot,
    Multi.canonical_insert_all witness_position [] slots = slots ->
    Multi.canonical_insert_all witness_position []
      (Multi.canonical_insert witness_position slots slot) =
    Multi.canonical_insert witness_position slots slot.
Proof.
  intros slots slot _. rewrite witness_insert_all_appends. reflexivity.
Qed.

Example witness_canonical_order_ignores_terms :
  forall slots index (slot : Multi.Slot nat nat) term,
    Multi.canonical_insert_all witness_position [] slots = slots ->
    nth_error slots index = Some slot ->
    Multi.canonical_insert_all witness_position []
      (Installed.replace_nth index (Multi.mkSlot (Multi.slot_handle slot) term) slots) =
    Installed.replace_nth index (Multi.mkSlot (Multi.slot_handle slot) term) slots.
Proof.
  intros slots index slot term _ _. rewrite witness_insert_all_appends. reflexivity.
Qed.

(** The lookahead of the instance. *)
Definition witness_lookahead (grants : list nat) (bound : nat)
    (subject : Multi.Par (list nat) (option nat)) :=
  lookahead witness_reify witness_inject witness_host_edges witness_flt_root
    witness_embed witness_accept witness_term_root witness_guest_edges witness_marker
    witness_position grants bound subject.

(** OQ19, explicit rule: a top-level root under the grant 0 is a capability
    error, and the request is one failure leaf. *)
Example witness_top_level_root_without_reduce :
  witness_lookahead [0] 3 (Multi.mkPar [] [Some 5]) =
    [Bounded.Failed [Multi.mkPar [] [Some 5]] (TopLevelLacksReduce 0 0)].
Proof. reflexivity. Qed.

(** OQ19, activation rule: the host COMM activates the root 1 under the
    grant 0.  The root stays inert, and the branch continues with no
    slot. *)
Example witness_inert_activation_continues :
  witness_lookahead [0] 1 (Multi.mkPar [] []) =
    [Bounded.Reached [Multi.mkPar [] []; Multi.mkPar [] []; Multi.mkPar [0] []]
       (Multi.mkConfiguration [0] [])].
Proof. reflexivity. Qed.

(** The same activation under the grant 1 becomes a slot. *)
Example witness_activation_becomes_slot :
  witness_lookahead [1] 1 (Multi.mkPar [] []) =
    [Bounded.Reached [Multi.mkPar [] []; Multi.mkPar [] []; Multi.mkPar [0] [Some 1]]
       (Multi.mkConfiguration [0] [Multi.mkSlot 1 1])].
Proof. reflexivity. Qed.

(** With no grant the admission refuses the activation, and the host edge
    aborts as one failure leaf (OQ3). *)
Example witness_activation_without_grant_aborts :
  witness_lookahead [] 1 (Multi.mkPar [] []) =
    [Bounded.Failed [Multi.mkPar [] []; Multi.mkPar [] []] (ActivationRefused tt)].
Proof. reflexivity. Qed.

(** The laws apply to the instance.  Each application below type-checks
    only if the examples above have the types of the section hypotheses. *)
Example witness_slot_grant_in_request :
  forall grants bound subject trace final slot,
    In (Bounded.Reached trace final) (witness_lookahead grants bound subject) ->
    In slot (Multi.configuration_slots final) ->
    In (Multi.slot_handle slot) grants.
Proof.
  intros grants bound subject trace final slot Hin Hslot.
  exact (slot_grant_in_request witness_reify witness_inject witness_host_edges
           witness_flt_root witness_embed witness_accept witness_term_root
           witness_guest_edges witness_marker witness_position
           witness_accept_carries_request_grant witness_accepted_slot_accepts_again
           witness_guest_rewrite_accepts_again witness_inject_settles
           witness_host_edge_settles witness_canonical_insert_keeps_order
           witness_canonical_order_ignores_terms
           grants bound subject trace final slot Hin Hslot).
Qed.

Example witness_reroot_roundtrip :
  forall grants bound subject trace final,
    In (Bounded.Reached trace final) (witness_lookahead grants bound subject) ->
    saturate (GuestError := unit) witness_inject witness_flt_root witness_accept
      witness_term_root witness_position grants
      (Multi.view witness_reify witness_embed final) = inl final.
Proof.
  intros grants bound subject trace final Hin.
  exact (reroot_roundtrip_dynamic witness_reify witness_inject witness_host_edges
           witness_flt_root witness_embed witness_accept witness_term_root
           witness_guest_edges witness_marker witness_position
           witness_flt_root_embed witness_reify_holds_no_root
           witness_accepted_slot_accepts_again witness_guest_rewrite_accepts_again
           witness_inject_settles witness_host_edge_settles
           witness_canonical_insert_keeps_order witness_canonical_order_ignores_terms
           grants bound subject trace final Hin).
Qed.

Example witness_inert_root_is_ignored :
  forall (configuration : Multi.Configuration (list nat) nat nat) next
         (prefix later : list nat),
    In 0 [0] /\
    fire (HostError := unit) (GuestError := unit) witness_reify witness_accept
      witness_marker witness_position [0] configuration
      (DynamicHost (inl (next, prefix ++ 1 :: later))) =
    fire (HostError := unit) (GuestError := unit) witness_reify witness_accept
      witness_marker witness_position [0] configuration
      (DynamicHost (inl (next, prefix ++ later))).
Proof.
  intros configuration next prefix later.
  exact (inert_activation_is_ignored witness_reify witness_accept witness_marker
           witness_position witness_inert_carries_request_grant [0] configuration next
           prefix 1 later 0 eq_refl).
Qed.

Print Assumptions forall2_reflexive.
Print Assumptions forall2_in_left.
Print Assumptions forall2_replace_nth_left.
Print Assumptions administrative_strip.
Print Assumptions administrative_confluent.
Print Assumptions quiescent_star.
Print Assumptions settle_unique.
Print Assumptions visible_through_star.
Print Assumptions settle_simulates.
Print Assumptions star_interleaved.
Print Assumptions confined_admin_closure_preserves_traces.
Print Assumptions confined_admin_closure_same_visible_traces.
Print Assumptions remove_roots_after_prefix.
Print Assumptions host_part_is_the_split.
Print Assumptions host_part_of_view.
Print Assumptions accept_all_success.
Print Assumptions accepted_activations_member.
Print Assumptions accept_all_refuses_first.
Print Assumptions accept_all_refuses_member.
Print Assumptions accept_all_skips_inert.
Print Assumptions accept_top_pointwise.
Print Assumptions accept_top_after_prefix.
Print Assumptions accept_top_fails_member.
Print Assumptions accept_top_of_settled.
Print Assumptions saturate_success.
Print Assumptions saturate_failure.
Print Assumptions dynamic_roster_is_union.
Print Assumptions equal_slots_are_two_slots.
Print Assumptions fired_cases.
Print Assumptions aborted_cases.
Print Assumptions host_edge_fires.
Print Assumptions refused_edge_aborts.
Print Assumptions refused_edge_is_listed.
Print Assumptions slots_after_host_edge.
Print Assumptions guest_edge_frame_dynamic.
Print Assumptions inert_activation_is_ignored.
Print Assumptions inert_activations_keep_slots.
Print Assumptions top_level_root_without_reduce_fails.
Print Assumptions top_level_root_without_reduce_refuses.
Print Assumptions run_hosts_length.
Print Assumptions path_run_dynamic_run.
Print Assumptions reached_run.
Print Assumptions slot_descends_keeps_handle.
Print Assumptions dynamic_run_descends.
Print Assumptions slots_come_from_activations.
Print Assumptions latent_root_stays_inert.
Print Assumptions dynamic_run_slot_count.
Print Assumptions one_slot_per_activation.
Print Assumptions ordinary_run_path.
Print Assumptions dynamic_run_projects.
Print Assumptions host_projection_sound.
Print Assumptions host_projection_of_failure.
Print Assumptions ordinary_run_lifts.
Print Assumptions refused_subject_is_one_failure.
Print Assumptions inadmissible_subject_activation_is_one_failure.
Print Assumptions inadmissible_activation_is_one_failure.
Print Assumptions host_projection_complete.
Print Assumptions zero_bound_activates_administrative_roots.
Print Assumptions canonical_insert_all_keeps_order.
Print Assumptions settled_initial.
Print Assumptions settled_step.
Print Assumptions reached_settled.
Print Assumptions slot_grant_in_request.
Print Assumptions reroot_of_settled.
Print Assumptions reroot_roundtrip_dynamic.
Print Assumptions continuation_law_dynamic.
Print Assumptions every_trace_dynamic.
Print Assumptions front_insert_breaks_rebuild.
Print Assumptions witness_insert_appends.
Print Assumptions witness_insert_all_appends.
Print Assumptions witness_flt_root_embed.
Print Assumptions witness_reify_holds_no_root.
Print Assumptions witness_accept_carries_request_grant.
Print Assumptions witness_inert_carries_request_grant.
Print Assumptions witness_accepted_slot_accepts_again.
Print Assumptions witness_guest_rewrite_accepts_again.
Print Assumptions witness_inject_settles.
Print Assumptions witness_host_edge_settles.
Print Assumptions witness_canonical_insert_keeps_order.
Print Assumptions witness_canonical_order_ignores_terms.
Print Assumptions witness_top_level_root_without_reduce.
Print Assumptions witness_inert_activation_continues.
Print Assumptions witness_activation_becomes_slot.
Print Assumptions witness_activation_without_grant_aborts.
Print Assumptions witness_slot_grant_in_request.
Print Assumptions witness_reroot_roundtrip.
Print Assumptions witness_inert_root_is_ignored.
