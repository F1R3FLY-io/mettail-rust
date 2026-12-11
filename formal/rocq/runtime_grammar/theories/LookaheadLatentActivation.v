(** * LookaheadLatentActivation: latent FLT activation in bounded lookahead

    This file is the M0e model of design 27
    (docs/work-logs/f1r3lang-m1-takeover-20261209-27-latent-flt-activation-design.md
    in the node checkout, section 7).  It extends the multi-slot model of
    design 25 (LookaheadMultiSlot, model M0b) with slots that a host step
    activates.  An FLT inside a receive body or a [new] body is latent.  It
    becomes a running slot when the host evaluator puts it in process
    position.

    ** Revision r2: the grant checks of the inert roots

    Revision r1 checked no inert root of the subject: its admission took
    no Data occurrence and no Latent occurrence into account, and it had
    no v2 claim.  Revision r2 adds the checks of design 27 sections 4.1
    and 5.6 (the refusal matrix that the owner decided on 2026-12-09):
    - "Data root | inert under a grant.  It activates under that grant
      when a body evaluates it."  The subject admission keeps the check of
      M0b ([Multi.check_data]): one grant selected by the fingerprint
      (OQ1 (b)), and that grant live; else [DataGrantNotUnique] or
      [DataGrantNotLive].
    - "Latent root that the scan finds in a body | inert under a v2 claim
      or a v4 grant."  A Latent root without a v2 claim gets the same
      check.  A Latent root under a v2 claim is admitted as inert ("An
      inert Latent occurrence needs only a live grant"), and the handle of
      the claim joins the grants of the activations (section 4.1, "v2
      claims").
    - A v2 claim may also name a Data occurrence.  Report 25 section 3.1
      (record 12034, test [v2_key_claim_is_inert_data]) admits a claimed
      Data occurrence as inert data.  It is admitted exactly as a claimed
      Latent occurrence, and its handle joins the same grants.  A Pattern
      occurrence is never claimable (OQ14).
    - The activation rules do not change: an activation without exactly
      one grant aborts, and an activation under a grant without the Reduce
      right stays inert (OQ19).
    The statements that change are listed under "Restatements of revision
    r1" below.

    ** Revision r3: new inert roots under a grant

    Revision r2 assumed, as two section hypotheses, that the administrative
    reduction and a host step make no inert root with a new fingerprint.
    That is false for legitimate programs: the trampoline of a latent FLT
    holds no root until its construct COMM runs, so a construction into a
    datum makes a new inert root, also under a grant (the code facts of
    batch L2, record 14846).  Revision r3 replaces the two hypotheses by
    the premise [new_roots_granted grants] of the laws that need them: a
    new inert root after the administrative reduction or a host step is
    allowed only when exactly one handle of [grants] has its fingerprint
    and that handle is live (the select-by-fingerprint and live check of
    [Multi.check_data]); every other new inert root stays excluded.  The
    premise names the grant list of a request, which the section does not
    fix, so it is a premise and not a section hypothesis.  Batch C1 makes
    it a fact of the Rust code: the explorer refuses a state that holds a
    root that no live grant covers.  Theorems 10 and 11 and the lemmas
    behind them ([host_granted_initial], [reached_host_granted] and
    [inert_fingerprint_keeps_live_grant]) take the premise
    [new_roots_granted (activation_grants grants claims)], and
    [host_granted_step] takes it for the grant list of its steps; no other
    statement changes.  [witness_granted_construction_into_datum] is a
    construction into a datum under a granted handle: it violates the r2
    hypothesis on host steps, it satisfies the r3 premise, and its run
    reaches the datum.

    Owner rulings that apply:
    - OQ1 and OQ11 (2026-12-09): explicit v4 grants.  A grant is a language
      handle.  A slot and an activation each need exactly one grant of the
      request.  OQ1 (b): the fingerprint of a root selects its grant
      ([Multi.select_grant]).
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
      section hypothesis, or an explicit premise of the law when it names
      the grant list of a request ([new_roots_granted], revision r3).  No
      hypothesis is an axiom: Part 6 gives one instance that satisfies all
      of them and the premise.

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
      [host_edges] report are inert roots that a step puts in process
      position: [Latent] occurrences, and [Data] occurrences that a body
      evaluates (design 27 section 5.6).
    - The admission [accept grants root] of one root has three results
      ([RootAdmission]): a slot under the one selected grant; [RootInert
      handle], when the selected grant [handle] is live and lacks the Reduce
      right (OQ19); or a refusal (no unique grant, a dead owner, or a failed
      check of design 27 section 5.3).
    - A request has v4 grants and v2 claims (revision r2).  A
      [LatentClaim] names a Data or a Latent occurrence by its child path
      (the path of a v2 owner binding, [Installed.BindingPath]) and names
      a handle.  The identifier keeps the name of its first use.
      All selections of one request read one list,
      [activation_grants grants claims]: the handles of the claims, then
      the v4 grants.  Without claims it is the v4 grants
      ([activation_grants_without_claims]).
    - The explicit rule [accept_top]: each top-level root must become a
      slot.  An inert result is the capability error [TopLevelLacksReduce],
      and a refusal is [TopLevelRefused].
    - The inert-root check [inert_roots_check] of the host part (revision
      r2): the claim paths are canonical and each claim names a claimable
      occurrence (a Data or a Latent occurrence, [claimable_occurrences]),
      else [LatentClaimsMalformed]; each claimed occurrence needs a live
      claimed handle with its fingerprint, else [LatentClaimRefused]; each
      unclaimed Data or Latent occurrence needs the check
      [Multi.check_data] of M0b, else [InertRootRefused] with
      [DataGrantNotUnique] or [DataGrantNotLive].
    - The activation rule [accept_all]: a slot joins the configuration, an
      inert root adds nothing, and a refusal refuses the whole list.
    - A configuration is a host state and a list of slots, as in M0b.  The
      public configuration is the view of M0b: [reify host] with the slot
      expressions appended ([Par::append]).
    - [saturate grants claims subject] admits the top-level roots, checks
      the inert roots of the host part, injects the host part, admits the
      activated roots, and inserts all slots in canonical order.  The order
      is the order of M0b: the roots and the Data check before the host
      saturation.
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
    Revision r2 (design 27 sections 4.1 and 5.6, report 25 section 3.1):
    [data_root_needs_live_grant], [unclaimed_latent_root_needs_live_grant],
    [claimed_occurrence_is_inert], [claimed_latent_root_is_inert],
    [claimed_data_root_is_inert], [refused_claim_refuses],
    [misplaced_claim_refuses], [claim_handles_are_checked],
    [inert_refusal_is_one_failure], [inert_roots_check_none],
    [check_data_refuses_first], [slot_grant_is_grant_or_claim] and
    [inert_fingerprint_keeps_live_grant].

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

    ** Restatements of revision r1

    Every statement that names [saturate], [lookahead] or
    [every_trace_lookahead] now takes the claims of the request and reads
    [activation_grants grants claims] where r1 read [grants].  For a
    request without claims the two lists are equal
    ([activation_grants_without_claims]).  These r1 statements are false
    in revision r2, and the counterexamples are computed in Part 6:
    - [saturate_failure] and [host_projection_of_failure] (theorem 4): a
      refused inert root is a fifth kind of subject failure.
      Counterexample [witness_data_root_without_grant_refuses]: no grant
      and no claim, and a host part with one Data root of fingerprint 2.
      The top-level rule and the injection succeed, no activation is
      refused, and the request is the one failure
      [InertRootRefused (DataGrantNotUnique 2)].  Restated: a new
      disjunct for a refused inert-root check.
    - [host_projection_complete] (theorem 5): the same counterexample with
      the empty ordinary run.  Restated: the second outcome also covers a
      refused inert-root check.
    - [refused_subject_is_one_failure] and
      [inadmissible_subject_activation_is_one_failure] (theorem 8): the
      inert-root check comes before the activations.  Counterexample
      [witness_inert_check_precedes_activation]: the activation of the
      subject is refused, and the failure is the refused Data root.
      Restated with the premise that the inert-root check passes.
    - [zero_bound_activates_administrative_roots] (theorem 9): the same
      counterexample as for theorem 4 gives a failure, not a trace.
      Restated with the premise that the inert-root check passes.
    - [slot_grant_in_request] (theorem 7), "the grant of each slot is a
      request grant": a slot can hold the handle of a claim.
      Counterexample [witness_claimed_latent_root_is_inert]: no v4 grant,
      one claim with the handle 4, and a reached slot under the handle 4.
      Restated: the handle is in [activation_grants grants claims], that
      is a v4 grant or the handle of a claim
      ([slot_grant_is_grant_or_claim]), and each claimed handle is checked
      ([claim_handles_are_checked]).
    - [reroot_roundtrip_dynamic] (theorem 10) and
      [continuation_law_dynamic] (theorem 11), when the continuation
      re-sends the grants and the claims of the first request: the claims
      name paths of the first subject.  Counterexample
      [witness_claim_paths_do_not_survive]: after one host step the claim
      names no Latent occurrence of the view, so re-rooting refuses with
      [LatentClaimsMalformed].  Restated: the continuation re-sends the
      view with the grants of the activations and no claim (design 27
      section 5.4, C1), under the premise [claims = [] \/
      grants_unambiguous (activation_grants grants claims)].  The premise
      is needed: in [witness_ambiguous_claims_break_reroot] two claims
      with two handles of one fingerprint pass, and re-rooting without the
      claims finds no unique grant.  Theorems 10 and 11 also need the
      premise [new_roots_granted (activation_grants grants claims)]
      (revision r3): [forged_data_root_breaks_reroot] shows a host step
      that makes a Data root that no grant covers, after which re-rooting
      refuses.

    ** Model choices of revision r2

    - One grant list for the whole request: the top-level rule, the
      inert-root check and the activations all select in
      [activation_grants grants claims].  Then a Data root activates under
      the grant that the check selected (section 5.6).  A wire request is
      v2 (claims) or v4 (grants), so the two lists never mix there; the
      model allows both.
    - A claim names a handle and a path.  The category of a claim matters
      when its root activates (section 4.1, Category); the activation
      admission [accept] is a section variable, so the claim does not
      carry a category here.
    - A Pattern occurrence is never claimable (OQ14): the scans report no
      Pattern occurrence, so a claim on one names no claimable occurrence
      and refuses the request ([misplaced_claim_refuses]).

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
    Part 1, except the mirror of [forall2_in_left] that Part 1 names.
    Revision r2 reuses the grant selection of M0b ([Multi.select_grant],
    [Multi.fingerprint_matches], [Multi.grant_selects_unique_handle]), the
    Data check of M0b ([Multi.check_data], [Multi.check_data_none],
    [Multi.data_granted], [Multi.AdmissionError]) and
    [Multi.grants_unambiguous], the v2 binding paths of
    InstalledLookaheadEveryTrace ([Installed.BindingPath],
    [Installed.path_eqb], [Installed.path_eqb_eq] and
    [Installed.canonical_paths]), and [find_some] of the standard
    library.  [path_eqb_refl] is new: the formal tree proves only the
    other direction of [path_eqb]. *)

From Stdlib Require Import List Lia PeanoNat Bool Permutation Relations.
From RuntimeGrammar Require Import LookaheadBoundedTraces InstalledLookaheadEveryTrace.
From RuntimeGrammar Require LookaheadMultiSlot.
Import ListNotations.

Module Bounded := LookaheadBoundedTraces.LookaheadBoundedTraces.
Module Installed := InstalledLookaheadEveryTrace.InstalledLookaheadEveryTrace.
Module Locator := Installed.CompositeLocator.
Module Multi := LookaheadMultiSlot.

(** ** Part 1. Three lemmas on [Forall2], and one on binding paths

    The Rocq standard library has no lemma for the three [Forall2] facts (searches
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

(** [Installed.path_eqb] is reflexive (revision r2).  The formal tree
    proves only the other direction, [Installed.path_eqb_eq] (search of
    the proof lane over the formal tree). *)
Lemma path_eqb_refl :
  forall path, Installed.path_eqb path path = true.
Proof.
  induction path as [|index rest IH]; simpl; [reflexivity|].
  rewrite Nat.eqb_refl, IH. reflexivity.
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

(** A v2 claim on a Latent occurrence (design 27 section 4.1, revision
    r2): the child path of the occurrence in the subject, as a v2 owner
    binding names it ([Installed.BindingPath]), and the handle that the
    claim names. *)
Record LatentClaim (Handle : Type) := mkLatentClaim {
  latent_claim_path : Installed.BindingPath;
  latent_claim_handle : Handle
}.
Arguments mkLatentClaim {Handle} _ _.
Arguments latent_claim_path {Handle} _.
Arguments latent_claim_handle {Handle} _.

(** The failures of a request.  The first five refuse the subject: the
    explicit rule for its top-level roots, at the position of the root,
    and the check of its inert roots (revision r2).  [InertRootRefused]
    carries the reason of the Data check of M0b. *)
Inductive ActivationFailure (Handle Fingerprint HostError ActivationError GuestError : Type) :=
| TopLevelRefused (position : nat) (reason : ActivationError)
| TopLevelLacksReduce (position : nat) (handle : Handle)
| LatentClaimsMalformed
| LatentClaimRefused (path : Installed.BindingPath)
| InertRootRefused (reason : Multi.AdmissionError Fingerprint)
| InjectFailed (error : HostError)
| ActivationRefused (reason : ActivationError)
| HostCommFailed (error : HostError)
| GuestRewriteFailed (slot : nat) (error : GuestError).
Arguments TopLevelRefused {Handle Fingerprint HostError ActivationError GuestError} _ _.
Arguments TopLevelLacksReduce {Handle Fingerprint HostError ActivationError GuestError} _ _.
Arguments LatentClaimsMalformed {Handle Fingerprint HostError ActivationError GuestError}.
Arguments LatentClaimRefused {Handle Fingerprint HostError ActivationError GuestError} _.
Arguments InertRootRefused {Handle Fingerprint HostError ActivationError GuestError} _.
Arguments InjectFailed {Handle Fingerprint HostError ActivationError GuestError} _.
Arguments ActivationRefused {Handle Fingerprint HostError ActivationError GuestError} _.
Arguments HostCommFailed {Handle Fingerprint HostError ActivationError GuestError} _.
Arguments GuestRewriteFailed {Handle Fingerprint HostError ActivationError GuestError} _ _.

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
  Context {Host Body Expr Root Term Handle Fingerprint Proof HostError GuestError
           ActivationError : Type}.

  Local Notation ParT := (Multi.Par Body Expr).
  Local Notation SlotT := (Multi.Slot Term Handle).
  Local Notation ConfigurationT := (Multi.Configuration Host Term Handle).
  Local Notation OutcomeT := (Multi.GuestOutcome Term Proof GuestError).
  Local Notation AdmissionT := (RootAdmission SlotT Handle ActivationError).
  Local Notation LatentClaimT := (LatentClaim Handle).
  Local Notation OccurrenceT := (Installed.BindingPath * Fingerprint)%type.
  Local Notation FailureT :=
    (ActivationFailure Handle Fingerprint HostError ActivationError GuestError).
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
  (** Revision r2.  The grant selection of M0b (OQ1 (b)): the fingerprint
      of a handle, decidable equality, and whether the owner of a handle
      is live. *)
  Context (handle_fingerprint : Handle -> Fingerprint)
          (handle_eq_dec : forall first second : Handle, {first = second} + {first <> second})
          (fingerprint_eq_dec :
             forall first second : Fingerprint, {first = second} + {first <> second})
          (grant_live : Handle -> bool).
  (** Revision r2.  The occurrence scan of LookaheadOccurrencePaths on a
      host part: its Data occurrences and its Latent occurrences, each with
      its child path and the fingerprint of its root.  The scan reports no
      Pattern occurrence (OQ14). *)
  Context (data_occurrences : ParT -> list OccurrenceT)
          (latent_occurrences : ParT -> list OccurrenceT).

  (** The public configuration and the locator of a slot are those of M0b. *)
  Local Notation view := (Multi.view reify embed).
  Local Notation slot_locator := (Multi.slot_locator reify).
  (** The grant selection and the Data check of M0b. *)
  Local Notation select :=
    (Multi.select_grant handle_fingerprint handle_eq_dec fingerprint_eq_dec).
  Local Notation check_data :=
    (Multi.check_data handle_fingerprint handle_eq_dec fingerprint_eq_dec grant_live).

  (** The fingerprints of the Data occurrences of a host part (the
      [data_fingerprints] of M0b). *)
  Definition data_fingerprints (part : ParT) : list Fingerprint :=
    map snd (data_occurrences part).

  (** The occurrences that a v2 claim may name: the Data occurrences (report
      25 section 3.1) and the Latent occurrences (design 27 section 4.1). *)
  Definition claimable_occurrences (part : ParT) : list OccurrenceT :=
    data_occurrences part ++ latent_occurrences part.

  (** The fingerprints of the inert roots of a host part: its Data
      occurrences and its Latent occurrences. *)
  Definition inert_fingerprints (part : ParT) : list Fingerprint :=
    data_fingerprints part ++ map snd (latent_occurrences part).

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
  (** Revision r3.  The new inert roots of a step have a grant: the
      administrative reduction and a host step make no inert root with a
      new fingerprint, unless one live grant of [grants] covers the
      fingerprint (the grant that [select] gives is live, as in
      [Multi.check_data]).  A construction into a datum makes such a root
      (batch L2).  Re-rooting (theorems 10 and 11) takes it as a premise
      for the grant list of the request; batch C1 makes it a fact of the
      Rust code. *)
  Definition new_roots_granted (grants : list Handle) : Prop :=
    (forall part host roots fingerprint,
       inject part = inl (host, roots) ->
       In fingerprint (inert_fingerprints (reify host)) ->
       In fingerprint (inert_fingerprints part) \/
       exists handle, select grants fingerprint = Some handle /\ grant_live handle = true) /\
    (forall host next roots fingerprint,
       In (inl (next, roots)) (host_edges host) ->
       In fingerprint (inert_fingerprints (reify next)) ->
       In fingerprint (inert_fingerprints (reify host)) \/
       exists handle, select grants fingerprint = Some handle /\ grant_live handle = true).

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

  (** *** Grants and v2 claims (revision r2)

      One request selects its grants in one list: the handle of each v2
      claim on a Latent occurrence, then the v4 grants (design 27 section
      4.1: "its handle joins the activation grants").  Selection reads the
      set ([Multi.select_grant_reads_the_set]), and the provider sorts the
      grants and removes duplicates (section 4.1, Grant normalization), so
      the order of the list carries no meaning. *)
  Definition activation_grants (grants : list Handle) (claims : list LatentClaimT)
      : list Handle :=
    map latent_claim_handle claims ++ grants.

  Lemma activation_grants_without_claims :
    forall grants, activation_grants grants [] = grants.
  Proof. intros grants. reflexivity. Qed.

  Lemma in_activation_grants :
    forall grants claims handle,
      In handle (activation_grants grants claims) <->
      In handle grants \/
      exists claim, In claim claims /\ latent_claim_handle claim = handle.
  Proof.
    intros grants claims handle. unfold activation_grants.
    rewrite in_app_iff, in_map_iff. split.
    - intros [[claim [Hhandle Hin]]|Hgrant].
      + right. exists claim. split; [exact Hin|exact Hhandle].
      + left. exact Hgrant.
    - intros [Hgrant|[claim [Hin Hhandle]]].
      + right. exact Hgrant.
      + left. exists claim. split; [exact Hhandle|exact Hin].
  Qed.

  (** The claim on the occurrence at [path], if any. *)
  Definition latent_claim_at (claims : list LatentClaimT) (path : Installed.BindingPath)
      : option LatentClaimT :=
    find (fun claim => Installed.path_eqb (latent_claim_path claim) path) claims.

  Lemma latent_claim_at_some :
    forall claims path claim,
      latent_claim_at claims path = Some claim ->
      In claim claims /\ latent_claim_path claim = path.
  Proof.
    intros claims path claim Hat. unfold latent_claim_at in Hat.
    apply find_some in Hat. destruct Hat as [Hin Hpath].
    split; [exact Hin|exact (Installed.path_eqb_eq _ _ Hpath)].
  Qed.

  (** With distinct claim paths, the claim at the path of a claim is that
      claim. *)
  Lemma latent_claim_at_member :
    forall claims claim,
      Installed.distinct_paths (map latent_claim_path claims) = true ->
      In claim claims ->
      latent_claim_at claims (latent_claim_path claim) = Some claim.
  Proof.
    intros claims claim Hdistinct Hin.
    induction claims as [|first rest IH]; [destruct Hin|].
    cbn [map Installed.distinct_paths] in Hdistinct.
    apply andb_true_iff in Hdistinct. destruct Hdistinct as [Hfresh Hrest].
    unfold latent_claim_at. cbn [find].
    destruct Hin as [Hsame|Hin].
    - subst first. rewrite path_eqb_refl. reflexivity.
    - assert (Hdiffer :
        Installed.path_eqb (latent_claim_path first) (latent_claim_path claim) = false).
      { rewrite forallb_forall in Hfresh.
        pose proof (Hfresh (latent_claim_path claim) (in_map _ _ _ Hin)) as Hnot.
        cbv beta in Hnot.
        destruct (Installed.path_eqb (latent_claim_path first) (latent_claim_path claim));
          [cbn in Hnot; discriminate Hnot|reflexivity]. }
      rewrite Hdiffer. exact (IH Hrest Hin).
  Qed.

  (** The rules of the v2 envelope (InstalledLookaheadEveryTrace) for the
      claims: the claim paths are canonical, and each claim names one of the
      given occurrences ([claimable_occurrences] in [inert_roots_check]). *)
  Definition latent_claims_well_placed (claims : list LatentClaimT)
      (occurrences : list OccurrenceT) : bool :=
    Installed.canonical_paths (map latent_claim_path claims) &&
    forallb (fun claim =>
               existsb (fun occurrence =>
                          Installed.path_eqb (fst occurrence) (latent_claim_path claim))
                 occurrences) claims.

  (** "An inert Latent occurrence needs only a live grant" (design 27
      section 4.1), and so does a claimed Data occurrence (report 25 section
      3.1): the claimed handle is live, and it carries the fingerprint of
      the occurrence. *)
  Definition latent_claim_accepts (claim : LatentClaimT) (fingerprint : Fingerprint)
      : bool :=
    grant_live (latent_claim_handle claim) &&
    Multi.fingerprint_matches handle_fingerprint fingerprint_eq_dec fingerprint
      (latent_claim_handle claim).

  Lemma latent_claim_accepts_spec :
    forall claim fingerprint,
      latent_claim_accepts claim fingerprint = true <->
      grant_live (latent_claim_handle claim) = true /\
      handle_fingerprint (latent_claim_handle claim) = fingerprint.
  Proof.
    intros claim fingerprint. unfold latent_claim_accepts, Multi.fingerprint_matches.
    rewrite andb_true_iff.
    destruct (fingerprint_eq_dec (handle_fingerprint (latent_claim_handle claim)) fingerprint)
      as [Hsame|Hdiffer].
    - split.
      + intros [Hlive _]. split; [exact Hlive|exact Hsame].
      + intros [Hlive _]. split; [exact Hlive|reflexivity].
    - split.
      + intros [_ Hmatch]. discriminate Hmatch.
      + intros [_ Hsame]. contradiction.
  Qed.

  (** The path of the first claimed occurrence whose claim fails. *)
  Fixpoint first_refused_claim (claims : list LatentClaimT)
      (occurrences : list OccurrenceT) : option Installed.BindingPath :=
    match occurrences with
    | [] => None
    | occurrence :: later =>
        match latent_claim_at claims (fst occurrence) with
        | Some claim =>
            if latent_claim_accepts claim (snd occurrence)
            then first_refused_claim claims later
            else Some (fst occurrence)
        | None => first_refused_claim claims later
        end
    end.

  Lemma first_refused_claim_none :
    forall claims occurrences,
      first_refused_claim claims occurrences = None <->
      (forall path fingerprint claim,
         In (path, fingerprint) occurrences ->
         latent_claim_at claims path = Some claim ->
         latent_claim_accepts claim fingerprint = true).
  Proof.
    intros claims occurrences.
    induction occurrences as [|[path fingerprint] later IH];
      cbn [first_refused_claim fst snd].
    - split; [intros _ path fingerprint claim []|intros _; reflexivity].
    - destruct (latent_claim_at claims path) as [claim|] eqn:Hat.
      + destruct (latent_claim_accepts claim fingerprint) eqn:Haccepts.
        * rewrite IH. split.
          -- intros Hlater other_path other_fingerprint other_claim [Hsame|Hin] Hother.
             ++ injection Hsame as Hpath Hfingerprint.
                subst other_path other_fingerprint.
                rewrite Hat in Hother. injection Hother as Hclaim. subst other_claim.
                exact Haccepts.
             ++ exact (Hlater other_path other_fingerprint other_claim Hin Hother).
          -- intros Hall other_path other_fingerprint other_claim Hin Hother.
             exact (Hall other_path other_fingerprint other_claim (or_intror Hin) Hother).
        * split; [intros Hnone; discriminate Hnone|].
          intros Hall.
          rewrite (Hall path fingerprint claim (or_introl eq_refl) Hat) in Haccepts.
          discriminate Haccepts.
      + rewrite IH. split.
        * intros Hlater other_path other_fingerprint other_claim [Hsame|Hin] Hother.
          -- injection Hsame as Hpath Hfingerprint. subst other_path other_fingerprint.
             rewrite Hat in Hother. discriminate Hother.
          -- exact (Hlater other_path other_fingerprint other_claim Hin Hother).
        * intros Hall other_path other_fingerprint other_claim Hin Hother.
          exact (Hall other_path other_fingerprint other_claim (or_intror Hin) Hother).
  Qed.

  Definition unclaimed (claims : list LatentClaimT) (occurrence : OccurrenceT) : bool :=
    match latent_claim_at claims (fst occurrence) with
    | Some _ => false
    | None => true
    end.

  (** The fingerprints of the Latent occurrences that no claim names. *)
  Definition unclaimed_fingerprints (claims : list LatentClaimT)
      (occurrences : list OccurrenceT) : list Fingerprint :=
    map snd (filter (unclaimed claims) occurrences).

  Lemma in_unclaimed_fingerprints :
    forall claims occurrences fingerprint,
      In fingerprint (unclaimed_fingerprints claims occurrences) <->
      exists path, In (path, fingerprint) occurrences /\ latent_claim_at claims path = None.
  Proof.
    intros claims occurrences fingerprint. unfold unclaimed_fingerprints.
    rewrite in_map_iff. split.
    - intros [[path found] [Hfound Hin]]. cbn [snd] in Hfound. subst found.
      apply filter_In in Hin. destruct Hin as [Hin Hunclaimed].
      exists path. split; [exact Hin|].
      unfold unclaimed in Hunclaimed. cbn [fst] in Hunclaimed.
      destruct (latent_claim_at claims path); [discriminate Hunclaimed|reflexivity].
    - intros [path [Hin Hat]]. exists (path, fingerprint). split; [reflexivity|].
      apply filter_In. split; [exact Hin|].
      unfold unclaimed. cbn [fst]. rewrite Hat. reflexivity.
  Qed.

  (** The fingerprints that need a grant: the unclaimed Data and Latent
      occurrences of a host part. *)
  Definition granted_fingerprints (claims : list LatentClaimT) (part : ParT)
      : list Fingerprint :=
    unclaimed_fingerprints claims (claimable_occurrences part).

  (** The check of the inert roots of a host part (design 27 sections 4.1
      and 5.6, report 25 section 3.1).  The claims must be well placed: each
      names a Data or a Latent occurrence.  Each claimed occurrence needs
      its claim.  Each unclaimed Data or Latent occurrence needs the Data
      check of M0b: one grant selected by its fingerprint, and that grant
      live. *)
  Definition inert_roots_check (grants : list Handle) (claims : list LatentClaimT)
      (part : ParT) : option FailureT :=
    if latent_claims_well_placed claims (claimable_occurrences part) then
      match first_refused_claim claims (claimable_occurrences part) with
      | Some path => Some (LatentClaimRefused path)
      | None =>
          match check_data grants (granted_fingerprints claims part) with
          | Some reason => Some (InertRootRefused reason)
          | None => None
          end
      end
    else Some LatentClaimsMalformed.

  Lemma inert_roots_check_none :
    forall grants claims part,
      inert_roots_check grants claims part = None <->
      latent_claims_well_placed claims (claimable_occurrences part) = true /\
      (forall path fingerprint claim,
         In (path, fingerprint) (claimable_occurrences part) ->
         latent_claim_at claims path = Some claim ->
         grant_live (latent_claim_handle claim) = true /\
         handle_fingerprint (latent_claim_handle claim) = fingerprint) /\
      (forall fingerprint,
         In fingerprint (granted_fingerprints claims part) ->
         exists handle, select grants fingerprint = Some handle /\ grant_live handle = true).
  Proof.
    intros grants claims part. unfold inert_roots_check.
    destruct (latent_claims_well_placed claims (claimable_occurrences part)) eqn:Hplaced.
    - destruct (first_refused_claim claims (claimable_occurrences part)) as [path|] eqn:Hclaims.
      + split; [intros Hnone; discriminate Hnone|].
        intros [_ [Hall _]].
        assert (Hnone : first_refused_claim claims (claimable_occurrences part) = None).
        { apply first_refused_claim_none. intros other_path fingerprint claim Hin Hat.
          apply (proj2 (latent_claim_accepts_spec claim fingerprint)).
          exact (Hall other_path fingerprint claim Hin Hat). }
        rewrite Hnone in Hclaims. discriminate Hclaims.
      + pose proof (proj1 (first_refused_claim_none claims (claimable_occurrences part)) Hclaims)
          as Haccepted.
        destruct (check_data grants (granted_fingerprints claims part)) as [reason|] eqn:Hcheck.
        * split; [intros Hnone; discriminate Hnone|].
          intros [_ [_ Hgranted]].
          rewrite (proj2 (Multi.check_data_none handle_fingerprint handle_eq_dec
                            fingerprint_eq_dec grant_live grants _) Hgranted) in Hcheck.
          discriminate Hcheck.
        * split; [|intros _; reflexivity].
          intros _. split; [reflexivity|]. split.
          -- intros path fingerprint claim Hin Hat.
             apply (proj1 (latent_claim_accepts_spec claim fingerprint)).
             exact (Haccepted path fingerprint claim Hin Hat).
          -- apply (Multi.check_data_none handle_fingerprint handle_eq_dec fingerprint_eq_dec
                      grant_live grants _). exact Hcheck.
    - split; [intros Hnone; discriminate Hnone|].
      intros [Hfalse _]. discriminate Hfalse.
  Qed.

  (** Without claims the check selects a grant for every inert root. *)
  Lemma inert_roots_check_without_claims :
    forall grants part,
      Multi.data_granted handle_fingerprint handle_eq_dec fingerprint_eq_dec grant_live
        inert_fingerprints grants part ->
      inert_roots_check grants [] part = None.
  Proof.
    intros grants part Hgranted. apply inert_roots_check_none.
    split; [unfold latent_claims_well_placed; reflexivity|].
    split.
    - intros path fingerprint claim _ Hat.
      unfold latent_claim_at in Hat. cbn in Hat. discriminate Hat.
    - intros fingerprint Hin. apply Hgranted.
      unfold granted_fingerprints in Hin.
      apply in_unclaimed_fingerprints in Hin. destruct Hin as [path [Hin _]].
      unfold claimable_occurrences in Hin. unfold inert_fingerprints, data_fingerprints.
      apply in_app_or in Hin. apply in_or_app.
      destruct Hin as [Hdata|Hlatent].
      + left. apply in_map_iff. exists (path, fingerprint). split; [reflexivity|exact Hdata].
      + right. apply in_map_iff. exists (path, fingerprint).
        split; [reflexivity|exact Hlatent].
  Qed.

  (** The reason of a refused Data check of M0b: the first fingerprint
      without one live grant gives [DataGrantNotUnique] when no unique grant
      has its fingerprint, and [DataGrantNotLive] when that grant is not
      live. *)
  Lemma check_data_refuses_first :
    forall grants fingerprints reason,
      check_data grants fingerprints = Some reason <->
      exists prefix fingerprint later,
        fingerprints = prefix ++ fingerprint :: later /\
        check_data grants prefix = None /\
        ((select grants fingerprint = None /\
          reason = Multi.DataGrantNotUnique fingerprint) \/
         (exists handle,
            select grants fingerprint = Some handle /\ grant_live handle = false /\
            reason = Multi.DataGrantNotLive fingerprint)).
  Proof.
    intros grants fingerprints reason. split.
    - induction fingerprints as [|fingerprint later IH]; cbn [Multi.check_data].
      + intros Hcheck. discriminate Hcheck.
      + destruct (select grants fingerprint) as [handle|] eqn:Hselect; cbv beta iota.
        * destruct (grant_live handle) eqn:Hlive; cbv beta iota; intros Hcheck.
          -- destruct (IH Hcheck) as [prefix [found [rest [Hsplit [Hprefix Hcases]]]]].
             exists (fingerprint :: prefix), found, rest.
             split; [rewrite Hsplit; reflexivity|].
             split; [|exact Hcases].
             cbn [Multi.check_data]. rewrite Hselect. cbv beta iota. rewrite Hlive.
             exact Hprefix.
          -- injection Hcheck as Hreason. subst reason.
             exists [], fingerprint, later. split; [reflexivity|].
             split; [reflexivity|].
             right. exists handle. split; [exact Hselect|]. split; [exact Hlive|reflexivity].
        * intros Hcheck. injection Hcheck as Hreason. subst reason.
          exists [], fingerprint, later. split; [reflexivity|]. split; [reflexivity|].
          left. split; [exact Hselect|reflexivity].
    - intros [prefix [fingerprint [later [Hsplit [Hprefix Hcases]]]]]. subst fingerprints.
      induction prefix as [|head prefix IH]; cbn [app Multi.check_data] in *.
      + destruct Hcases as [[Hselect Hreason]|[handle [Hselect [Hlive Hreason]]]];
          subst reason; rewrite Hselect; cbv beta iota;
          [reflexivity|rewrite Hlive; reflexivity].
      + destruct (select grants head) as [handle|] eqn:Hhead; rewrite ?Hhead in Hprefix;
          cbv beta iota in Hprefix |- *; [|discriminate Hprefix].
        destruct (grant_live handle) eqn:Hlive; rewrite ?Hlive in Hprefix;
          cbv beta iota in Hprefix |- *; [|discriminate Hprefix].
        exact (IH Hprefix).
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
      rule for the top-level roots, the check of the inert roots of the host
      part (revision r2), then the activation rule for the roots that the
      administrative reduction of the host part activates.  Every rule
      selects in [activation_grants grants claims]. *)
  Definition saturate (grants : list Handle) (claims : list LatentClaimT) (subject : ParT)
      : ConfigurationT + FailureT :=
    match accept_top (activation_grants grants claims)
            (Multi.top_level_roots flt_root subject) with
    | inr failure => inr failure
    | inl top_slots =>
        match inert_roots_check (activation_grants grants claims) claims
                (host_part subject) with
        | Some failure => inr failure
        | None =>
            match inject (host_part subject) with
            | inr error => inr (InjectFailed error)
            | inl (host, roots) =>
                match accept_all (activation_grants grants claims) roots with
                | inr reason => inr (ActivationRefused reason)
                | inl added => inl (initial_configuration host (top_slots ++ added))
                end
            end
        end
    end.

  Lemma saturate_success :
    forall grants claims subject configuration,
      saturate grants claims subject = inl configuration ->
      exists top_slots host roots,
        accept_top (activation_grants grants claims)
          (Multi.top_level_roots flt_root subject) = inl top_slots /\
        inert_roots_check (activation_grants grants claims) claims (host_part subject) =
          None /\
        inject (host_part subject) = inl (host, roots) /\
        Forall (fun root => not_refused (accept (activation_grants grants claims) root))
          roots /\
        configuration =
          initial_configuration host
            (top_slots ++ accepted_activations (activation_grants grants claims) roots).
  Proof.
    intros grants claims subject configuration Hsaturate. unfold saturate in Hsaturate.
    destruct (accept_top (activation_grants grants claims)
                (Multi.top_level_roots flt_root subject))
      as [top_slots|failure] eqn:Htop; [|discriminate Hsaturate].
    destruct (inert_roots_check (activation_grants grants claims) claims (host_part subject))
      as [failure|] eqn:Hinert; [discriminate Hsaturate|].
    destruct (inject (host_part subject)) as [[host roots]|error] eqn:Hinject;
      [|discriminate Hsaturate].
    destruct (accept_all (activation_grants grants claims) roots) as [added|reason] eqn:Hall;
      [|discriminate Hsaturate].
    injection Hsaturate as Hconfiguration. subst configuration.
    destruct (proj1 (accept_all_success (activation_grants grants claims) roots added)
                ltac:(first [exact Hall|reflexivity])) as [Hforall Hadded].
    subst added.
    exists top_slots, host, roots.
    split; [first [exact Htop|reflexivity]|].
    split; [first [exact Hinert|reflexivity]|].
    split; [first [exact Hinject|reflexivity]|].
    split; [exact Hforall|reflexivity].
  Qed.

  Lemma saturate_failure :
    forall grants claims subject failure,
      saturate grants claims subject = inr failure ->
      accept_top (activation_grants grants claims) (Multi.top_level_roots flt_root subject) =
        inr failure \/
      (exists top_slots,
         accept_top (activation_grants grants claims)
           (Multi.top_level_roots flt_root subject) = inl top_slots /\
         inert_roots_check (activation_grants grants claims) claims (host_part subject) =
           Some failure) \/
      (exists top_slots error,
         accept_top (activation_grants grants claims)
           (Multi.top_level_roots flt_root subject) = inl top_slots /\
         inert_roots_check (activation_grants grants claims) claims (host_part subject) =
           None /\
         inject (host_part subject) = inr error /\
         failure = InjectFailed error) \/
      (exists top_slots host roots reason,
         accept_top (activation_grants grants claims)
           (Multi.top_level_roots flt_root subject) = inl top_slots /\
         inert_roots_check (activation_grants grants claims) claims (host_part subject) =
           None /\
         inject (host_part subject) = inl (host, roots) /\
         accept_all (activation_grants grants claims) roots = inr reason /\
         failure = ActivationRefused reason).
  Proof.
    intros grants claims subject failure Hsaturate. unfold saturate in Hsaturate.
    destruct (accept_top (activation_grants grants claims)
                (Multi.top_level_roots flt_root subject))
      as [top_slots|refusal] eqn:Htop.
    2: { left. injection Hsaturate as Hfailure. subst refusal.
         first [exact Htop|reflexivity]. }
    right.
    destruct (inert_roots_check (activation_grants grants claims) claims (host_part subject))
      as [refusal|] eqn:Hinert.
    { left. injection Hsaturate as Hfailure. subst refusal.
      exists top_slots. split; [first [exact Htop|reflexivity]|].
      first [exact Hinert|reflexivity]. }
    right.
    destruct (inject (host_part subject)) as [[host roots]|error] eqn:Hinject.
    - destruct (accept_all (activation_grants grants claims) roots) as [added|reason] eqn:Hall;
        [discriminate Hsaturate|].
      injection Hsaturate as Hfailure. subst failure.
      right. exists top_slots, host, roots, reason.
      split; [first [exact Htop|reflexivity]|].
      split; [first [exact Hinert|reflexivity]|].
      split; [first [exact Hinject|reflexivity]|].
      split; [first [exact Hall|reflexivity]|reflexivity].
    - injection Hsaturate as Hfailure. subst failure.
      left. exists top_slots, error.
      split; [first [exact Htop|reflexivity]|].
      split; [first [exact Hinert|reflexivity]|].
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

  (** [x!(subject)[bound]] with the v4 grants [grants] and the v2 claims
      [claims].  The host edges admit their activations under
      [activation_grants grants claims]. *)
  Definition lookahead (grants : list Handle) (claims : list LatentClaimT) (bound : nat)
      (subject : ParT) : list LeafT :=
    Bounded.explore (saturate grants claims)
      (dynamic_steps (activation_grants grants claims)) view bound subject.

  (** The breadth-first EveryTrace search of the same request. *)
  Definition every_trace_lookahead (grants : list Handle) (claims : list LatentClaimT)
      (bound : nat) (subject : ParT) : list LeafT :=
    Multi.every_trace_explore (dynamic_steps (activation_grants grants claims)) view
      (saturate grants claims) bound subject.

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
    forall grants claims bound subject prefix root_position term later top_slots handle,
      Multi.top_level_roots flt_root subject = prefix ++ (root_position, term) :: later ->
      accept_top (activation_grants grants claims) prefix = inl top_slots ->
      accept (activation_grants grants claims) (term_root term) = RootInert handle ->
      lookahead grants claims bound subject =
        [Bounded.Failed [subject] (TopLevelLacksReduce root_position handle)].
  Proof.
    intros grants claims bound subject prefix root_position term later top_slots handle
      Hroots Hprefix Hinert.
    unfold lookahead. apply Bounded.unsaturable_subject_is_one_failure.
    unfold saturate. rewrite Hroots.
    rewrite (accept_top_after_prefix (activation_grants grants claims) prefix
               ((root_position, term) :: later) top_slots Hprefix).
    cbn [accept_top fst snd]. rewrite Hinert. reflexivity.
  Qed.

  (** Any top-level root without the Reduce right refuses the request, as
      one failure leaf. *)
  Corollary top_level_root_without_reduce_refuses :
    forall grants claims bound subject root_position term handle,
      In (root_position, term) (Multi.top_level_roots flt_root subject) ->
      accept (activation_grants grants claims) (term_root term) = RootInert handle ->
      exists failure,
        accept_top (activation_grants grants claims)
          (Multi.top_level_roots flt_root subject) = inr failure /\
        lookahead grants claims bound subject = [Bounded.Failed [subject] failure].
  Proof.
    intros grants claims bound subject root_position term handle Hin Hinert.
    assert (Hnot : forall slot,
               accept (activation_grants grants claims) (term_root (snd (root_position, term)))
                 <> RootSlot slot).
    { intros slot Hslot. cbn [snd] in Hslot. rewrite Hinert in Hslot.
      discriminate Hslot. }
    destruct (accept_top_fails_member (activation_grants grants claims)
                (Multi.top_level_roots flt_root subject) (root_position, term) Hin Hnot)
      as [failure Htop].
    exists failure. split; [exact Htop|].
    unfold lookahead. apply Bounded.unsaturable_subject_is_one_failure.
    unfold saturate. rewrite Htop. reflexivity.
  Qed.

  (** *** The inert roots of the subject (revision r2) *)

  (** A subject that the admission refuses is one failure leaf. *)
  Lemma subject_refused_is_one_failure :
    forall grants claims bound subject,
      (forall configuration, saturate grants claims subject <> inl configuration) ->
      exists failure,
        lookahead grants claims bound subject = [Bounded.Failed [subject] failure].
  Proof.
    intros grants claims bound subject Hrefused.
    destruct (saturate grants claims subject) as [configuration|failure] eqn:Hsaturate.
    - (* The destruct also rewrote [saturate grants claims subject] in
         [Hrefused]. *)
      exfalso. apply (Hrefused configuration). first [exact Hsaturate|reflexivity].
    - exists failure. unfold lookahead.
      apply Bounded.unsaturable_subject_is_one_failure. exact Hsaturate.
  Qed.

  (** A refused check of the inert roots is one failure leaf, with the
      failure of the check. *)
  Theorem inert_refusal_is_one_failure :
    forall grants claims bound subject top_slots failure,
      accept_top (activation_grants grants claims) (Multi.top_level_roots flt_root subject) =
        inl top_slots ->
      inert_roots_check (activation_grants grants claims) claims (host_part subject) =
        Some failure ->
      lookahead grants claims bound subject = [Bounded.Failed [subject] failure].
  Proof.
    intros grants claims bound subject top_slots failure Htop Hinert.
    unfold lookahead. apply Bounded.unsaturable_subject_is_one_failure.
    unfold saturate. rewrite Htop. cbn beta iota. rewrite Hinert. reflexivity.
  Qed.

  (** Design 27 section 5.6, "Data root | inert under a grant": a Data root
      that no claim names needs the one grant that its fingerprint selects,
      and that grant live.  Without it the admission refuses the subject,
      and the request is one failure leaf.  A claimed Data root needs only
      its claim ([claimed_data_root_is_inert]). *)
  Theorem data_root_needs_live_grant :
    forall grants claims bound subject path fingerprint,
      In (path, fingerprint) (data_occurrences (host_part subject)) ->
      latent_claim_at claims path = None ->
      (forall handle,
         select (activation_grants grants claims) fingerprint = Some handle ->
         grant_live handle = false) ->
      (forall configuration, saturate grants claims subject <> inl configuration) /\
      exists failure,
        lookahead grants claims bound subject = [Bounded.Failed [subject] failure].
  Proof.
    intros grants claims bound subject path fingerprint Hdata Hunclaimed Hnot.
    assert (Hrefused : forall configuration, saturate grants claims subject <> inl configuration).
    { intros configuration Hsaturate.
      destruct (saturate_success grants claims subject configuration Hsaturate)
        as [top_slots [host [roots [_ [Hinert _]]]]].
      apply inert_roots_check_none in Hinert. destruct Hinert as [_ [_ Hgranted]].
      destruct (Hgranted fingerprint) as [handle [Hselect Hlive]].
      - unfold granted_fingerprints. apply in_unclaimed_fingerprints. exists path.
        split; [|exact Hunclaimed].
        unfold claimable_occurrences. apply in_or_app. left. exact Hdata.
      - rewrite (Hnot handle Hselect) in Hlive. discriminate Hlive. }
    split; [exact Hrefused|].
    exact (subject_refused_is_one_failure grants claims bound subject Hrefused).
  Qed.

  (** Design 27 section 5.6, "Latent root ... | inert under a v2 claim or a
      v4 grant": a Latent root that no claim names gets the same check. *)
  Theorem unclaimed_latent_root_needs_live_grant :
    forall grants claims bound subject path fingerprint,
      In (path, fingerprint) (latent_occurrences (host_part subject)) ->
      latent_claim_at claims path = None ->
      (forall handle,
         select (activation_grants grants claims) fingerprint = Some handle ->
         grant_live handle = false) ->
      (forall configuration, saturate grants claims subject <> inl configuration) /\
      exists failure,
        lookahead grants claims bound subject = [Bounded.Failed [subject] failure].
  Proof.
    intros grants claims bound subject path fingerprint Hlatent Hunclaimed Hnot.
    assert (Hrefused : forall configuration, saturate grants claims subject <> inl configuration).
    { intros configuration Hsaturate.
      destruct (saturate_success grants claims subject configuration Hsaturate)
        as [top_slots [host [roots [_ [Hinert _]]]]].
      apply inert_roots_check_none in Hinert. destruct Hinert as [_ [_ Hgranted]].
      destruct (Hgranted fingerprint) as [handle [Hselect Hlive]].
      - unfold granted_fingerprints. apply in_unclaimed_fingerprints. exists path.
        split; [|exact Hunclaimed].
        unfold claimable_occurrences. apply in_or_app. right. exact Hlatent.
      - rewrite (Hnot handle Hselect) in Hlive. discriminate Hlive. }
    split; [exact Hrefused|].
    exact (subject_refused_is_one_failure grants claims bound subject Hrefused).
  Qed.

  (** Design 27 section 4.1, "v2 claims", and report 25 section 3.1: a
      claim admits its Data or Latent occurrence as inert.  The claimed
      handle is live, it carries the fingerprint of the occurrence, and it
      is one of the grants of the activations.  No v4 grant is needed for
      the occurrence ([witness_claimed_latent_root_is_inert] and
      [witness_claimed_data_root_is_inert]). *)
  Theorem claimed_occurrence_is_inert :
    forall grants claims subject configuration path fingerprint claim,
      saturate grants claims subject = inl configuration ->
      In (path, fingerprint) (claimable_occurrences (host_part subject)) ->
      latent_claim_at claims path = Some claim ->
      grant_live (latent_claim_handle claim) = true /\
      handle_fingerprint (latent_claim_handle claim) = fingerprint /\
      In (latent_claim_handle claim) (activation_grants grants claims).
  Proof.
    intros grants claims subject configuration path fingerprint claim Hsaturate Hclaimable
      Hat.
    destruct (saturate_success grants claims subject configuration Hsaturate)
      as [top_slots [host [roots [_ [Hinert _]]]]].
    apply inert_roots_check_none in Hinert. destruct Hinert as [_ [Haccepted _]].
    destruct (Haccepted path fingerprint claim Hclaimable Hat) as [Hlive Hprint].
    split; [exact Hlive|]. split; [exact Hprint|].
    apply in_activation_grants. right. exists claim.
    split; [exact (proj1 (latent_claim_at_some claims path claim Hat))|reflexivity].
  Qed.

  Corollary claimed_latent_root_is_inert :
    forall grants claims subject configuration path fingerprint claim,
      saturate grants claims subject = inl configuration ->
      In (path, fingerprint) (latent_occurrences (host_part subject)) ->
      latent_claim_at claims path = Some claim ->
      grant_live (latent_claim_handle claim) = true /\
      handle_fingerprint (latent_claim_handle claim) = fingerprint /\
      In (latent_claim_handle claim) (activation_grants grants claims).
  Proof.
    intros grants claims subject configuration path fingerprint claim Hsaturate Hlatent Hat.
    apply (claimed_occurrence_is_inert grants claims subject configuration path fingerprint
             claim Hsaturate); [|exact Hat].
    unfold claimable_occurrences. apply in_or_app. right. exact Hlatent.
  Qed.

  (** Report 25 section 3.1: a claimed Data occurrence is inert data. *)
  Corollary claimed_data_root_is_inert :
    forall grants claims subject configuration path fingerprint claim,
      saturate grants claims subject = inl configuration ->
      In (path, fingerprint) (data_occurrences (host_part subject)) ->
      latent_claim_at claims path = Some claim ->
      grant_live (latent_claim_handle claim) = true /\
      handle_fingerprint (latent_claim_handle claim) = fingerprint /\
      In (latent_claim_handle claim) (activation_grants grants claims).
  Proof.
    intros grants claims subject configuration path fingerprint claim Hsaturate Hdata Hat.
    apply (claimed_occurrence_is_inert grants claims subject configuration path fingerprint
             claim Hsaturate); [|exact Hat].
    unfold claimable_occurrences. apply in_or_app. left. exact Hdata.
  Qed.

  (** A claim whose handle is not live, or carries another fingerprint than
      its Data or Latent occurrence, refuses the request. *)
  Theorem refused_claim_refuses :
    forall grants claims bound subject path fingerprint claim,
      In (path, fingerprint) (claimable_occurrences (host_part subject)) ->
      latent_claim_at claims path = Some claim ->
      grant_live (latent_claim_handle claim) = false \/
      handle_fingerprint (latent_claim_handle claim) <> fingerprint ->
      (forall configuration, saturate grants claims subject <> inl configuration) /\
      exists failure,
        lookahead grants claims bound subject = [Bounded.Failed [subject] failure].
  Proof.
    intros grants claims bound subject path fingerprint claim Hclaimable Hat Hbad.
    assert (Hrefused : forall configuration, saturate grants claims subject <> inl configuration).
    { intros configuration Hsaturate.
      destruct (claimed_occurrence_is_inert grants claims subject configuration path
                  fingerprint claim Hsaturate Hclaimable Hat) as [Hlive [Hprint _]].
      destruct Hbad as [Hdead|Hother].
      - rewrite Hdead in Hlive. discriminate Hlive.
      - exact (Hother Hprint). }
    split; [exact Hrefused|].
    exact (subject_refused_is_one_failure grants claims bound subject Hrefused).
  Qed.

  (** Each claim names a Data or a Latent occurrence of the host part.  A
      claim that names none, a claim on a Pattern occurrence (OQ14)
      included, refuses the request. *)
  Theorem misplaced_claim_refuses :
    forall grants claims bound subject claim,
      In claim claims ->
      (forall fingerprint,
         ~ In (latent_claim_path claim, fingerprint)
             (claimable_occurrences (host_part subject))) ->
      (forall configuration, saturate grants claims subject <> inl configuration) /\
      exists failure,
        lookahead grants claims bound subject = [Bounded.Failed [subject] failure].
  Proof.
    intros grants claims bound subject claim Hclaim Hnone.
    assert (Hrefused : forall configuration, saturate grants claims subject <> inl configuration).
    { intros configuration Hsaturate.
      destruct (saturate_success grants claims subject configuration Hsaturate)
        as [top_slots [host [roots [_ [Hinert _]]]]].
      apply inert_roots_check_none in Hinert. destruct Hinert as [Hplaced _].
      unfold latent_claims_well_placed in Hplaced.
      apply andb_true_iff in Hplaced. destruct Hplaced as [_ Hnamed].
      rewrite forallb_forall in Hnamed.
      pose proof (Hnamed claim Hclaim) as Hexists. cbv beta in Hexists.
      apply existsb_exists in Hexists.
      destruct Hexists as [[found_path found_fingerprint] [Hin Hpath]].
      cbn [fst] in Hpath. apply Installed.path_eqb_eq in Hpath. subst found_path.
      exact (Hnone found_fingerprint Hin). }
    split; [exact Hrefused|].
    exact (subject_refused_is_one_failure grants claims bound subject Hrefused).
  Qed.

  (** Every handle that a claim adds to the grants of the activations is
      checked: it is live, and it carries the fingerprint of the Data or
      Latent occurrence that the claim names. *)
  Theorem claim_handles_are_checked :
    forall grants claims subject configuration claim,
      saturate grants claims subject = inl configuration ->
      In claim claims ->
      grant_live (latent_claim_handle claim) = true /\
      exists fingerprint,
        In (latent_claim_path claim, fingerprint)
          (claimable_occurrences (host_part subject)) /\
        handle_fingerprint (latent_claim_handle claim) = fingerprint.
  Proof.
    intros grants claims subject configuration claim Hsaturate Hclaim.
    destruct (saturate_success grants claims subject configuration Hsaturate)
      as [top_slots [host [roots [_ [Hinert _]]]]].
    pose proof Hinert as Hcheck.
    apply inert_roots_check_none in Hcheck. destruct Hcheck as [Hplaced [Haccepted _]].
    unfold latent_claims_well_placed in Hplaced.
    apply andb_true_iff in Hplaced. destruct Hplaced as [Hcanonical Hnamed].
    unfold Installed.canonical_paths in Hcanonical.
    apply andb_true_iff in Hcanonical. destruct Hcanonical as [_ Hdistinct].
    rewrite forallb_forall in Hnamed.
    pose proof (Hnamed claim Hclaim) as Hexists. cbv beta in Hexists.
    apply existsb_exists in Hexists.
    destruct Hexists as [[found_path fingerprint] [Hin Hpath]].
    cbn [fst] in Hpath. apply Installed.path_eqb_eq in Hpath. subst found_path.
    destruct (Haccepted (latent_claim_path claim) fingerprint claim Hin
                (latent_claim_at_member claims claim Hdistinct Hclaim)) as [Hlive Hprint].
    split; [exact Hlive|]. exists fingerprint. split; [exact Hin|exact Hprint].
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
    forall grants claims bound subject trace final,
      In (Bounded.Reached trace final) (lookahead grants claims bound subject) ->
      exists top_slots host roots steps,
        accept_top (activation_grants grants claims)
          (Multi.top_level_roots flt_root subject) = inl top_slots /\
        inert_roots_check (activation_grants grants claims) claims (host_part subject) =
          None /\
        inject (host_part subject) = inl (host, roots) /\
        Forall (fun root => not_refused (accept (activation_grants grants claims) root))
          roots /\
        dynamic_run (activation_grants grants claims)
          (initial_configuration host
             (top_slots ++ accepted_activations (activation_grants grants claims) roots))
          steps final /\
        length steps <= bound.
  Proof.
    intros grants claims bound subject trace final Hin.
    unfold lookahead, Bounded.explore in Hin.
    destruct (saturate grants claims subject) as [configuration|failure] eqn:Hsaturate;
      [|destruct Hin as [Hleaf|[]]; discriminate Hleaf].
    destruct (saturate_success grants claims subject configuration Hsaturate)
      as [top_slots [host [roots [Htop [Hinert [Hinject [Hforall Hconfiguration]]]]]]].
    subst configuration.
    apply Bounded.success_is_running_or_quiescent in Hin.
    destruct Hin as [depth [Hdepth [Hpath _]]].
    destruct (path_run_dynamic_run (activation_grants grants claims) _ _ _ _ _ Hpath)
      as [steps [Hlength Hrun]].
    exists top_slots, host, roots, steps.
    split; [exact Htop|]. split; [exact Hinert|]. split; [exact Hinject|].
    split; [exact Hforall|]. split; [exact Hrun|lia].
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
    forall grants claims bound subject trace final,
      In (Bounded.Reached trace final) (lookahead grants claims bound subject) ->
      exists top_slots host roots steps arranged,
        accept_top (activation_grants grants claims)
          (Multi.top_level_roots flt_root subject) = inl top_slots /\
        inject (host_part subject) = inl (host, roots) /\
        dynamic_run (activation_grants grants claims)
          (initial_configuration host
             (top_slots ++ accepted_activations (activation_grants grants claims) roots))
          steps final /\
        length steps <= bound /\
        Permutation arranged
          (top_slots ++
           accepted_activations (activation_grants grants claims) (roots ++ run_roots steps)) /\
        Forall2 (fun slot origin => slot_descends origin slot)
          (Multi.configuration_slots final) arranged.
  Proof.
    intros grants claims bound subject trace final Hin.
    destruct (reached_run grants claims bound subject trace final Hin)
      as [top_slots [host [roots [steps [Htop [_ [Hinject [_ [Hrun Hlength]]]]]]]]].
    assert (Hstart :
      Permutation
        (Multi.canonical_insert_all position []
           (top_slots ++ accepted_activations (activation_grants grants claims) roots))
        (top_slots ++ accepted_activations (activation_grants grants claims) roots)).
    { pose proof (Multi.canonical_insert_all_permutation _ _ position
                    (top_slots ++ accepted_activations (activation_grants grants claims) roots)
                    []) as Hperm.
      rewrite app_nil_r in Hperm. exact Hperm. }
    assert (Hreflexive :
      Forall2 (fun slot origin => slot_descends origin slot)
        (Multi.configuration_slots
           (initial_configuration host
              (top_slots ++ accepted_activations (activation_grants grants claims) roots)))
        (Multi.canonical_insert_all position []
           (top_slots ++ accepted_activations (activation_grants grants claims) roots))).
    { cbn [initial_configuration Multi.configuration_slots].
      apply forall2_reflexive. intros slot. cbv beta. unfold slot_descends.
      apply rtn1_refl. }
    destruct (dynamic_run_descends (activation_grants grants claims) _ steps final Hrun _ _
                Hstart Hreflexive)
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
    forall grants claims bound subject trace final slot,
      In (Bounded.Reached trace final) (lookahead grants claims bound subject) ->
      In slot (Multi.configuration_slots final) ->
      exists top_slots host roots steps origin,
        accept_top (activation_grants grants claims)
          (Multi.top_level_roots flt_root subject) = inl top_slots /\
        inject (host_part subject) = inl (host, roots) /\
        dynamic_run (activation_grants grants claims)
          (initial_configuration host
             (top_slots ++ accepted_activations (activation_grants grants claims) roots))
          steps final /\
        ((exists root, In root (Multi.top_level_roots flt_root subject) /\
            accept (activation_grants grants claims) (term_root (snd root)) =
              RootSlot origin) \/
         (exists root, (In root roots \/ In root (run_roots steps)) /\
            accept (activation_grants grants claims) root = RootSlot origin)) /\
        slot_descends origin slot.
  Proof.
    intros grants claims bound subject trace final slot Hin Hslot.
    destruct (slots_come_from_activations grants claims bound subject trace final Hin)
      as [top_slots [host [roots [steps [arranged
           [Htop [Hinject [Hrun [_ [Hperm Hdescends]]]]]]]]]].
    destruct (forall2_in_left _ _ _ _ _ slot Hdescends Hslot)
      as [origin [Horigin Hdescends_origin]].
    assert (Haccepted :
      In origin (top_slots ++
                 accepted_activations (activation_grants grants claims)
                   (roots ++ run_roots steps)))
      by (eapply Permutation_in; [exact Hperm|exact Horigin]).
    exists top_slots, host, roots, steps, origin.
    split; [exact Htop|]. split; [exact Hinject|]. split; [exact Hrun|].
    split; [|exact Hdescends_origin].
    apply in_app_or in Haccepted. destruct Haccepted as [Htop_slot|Hlater].
    - left.
      destruct (forall2_in_left _ _ _ _ _ origin
                  (accept_top_pointwise (activation_grants grants claims) _ top_slots Htop)
                  Htop_slot)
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
    forall grants claims bound subject trace final,
      In (Bounded.Reached trace final) (lookahead grants claims bound subject) ->
      exists top_slots host roots steps,
        accept_top (activation_grants grants claims)
          (Multi.top_level_roots flt_root subject) = inl top_slots /\
        inject (host_part subject) = inl (host, roots) /\
        dynamic_run (activation_grants grants claims)
          (initial_configuration host
             (top_slots ++ accepted_activations (activation_grants grants claims) roots))
          steps final /\
        length (Multi.configuration_slots final) =
          length (Multi.top_level_roots flt_root subject) +
          length (accepted_activations (activation_grants grants claims)
                    (roots ++ run_roots steps)).
  Proof.
    intros grants claims bound subject trace final Hin.
    destruct (reached_run grants claims bound subject trace final Hin)
      as [top_slots [host [roots [steps [Htop [_ [Hinject [_ [Hrun _]]]]]]]]].
    exists top_slots, host, roots, steps.
    split; [exact Htop|]. split; [exact Hinject|]. split; [exact Hrun|].
    rewrite (dynamic_run_slot_count (activation_grants grants claims) _ steps final Hrun).
    cbn [initial_configuration Multi.configuration_slots].
    rewrite (Permutation_length
               (Multi.canonical_insert_all_permutation _ _ position
                  (top_slots ++ accepted_activations (activation_grants grants claims) roots)
                  [])).
    rewrite app_nil_r, length_app.
    rewrite (Forall2_length
               (accept_top_pointwise (activation_grants grants claims) _ top_slots Htop)).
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
    forall grants claims bound subject trace final,
      In (Bounded.Reached trace final) (lookahead grants claims bound subject) ->
      exists host_count ordinary_trace,
        host_count <= bound /\
        In (Bounded.Reached ordinary_trace (Multi.configuration_host final))
          (ordinary_explore host_count subject).
  Proof.
    intros grants claims bound subject trace final Hin.
    destruct (reached_run grants claims bound subject trace final Hin)
      as [top_slots [host [roots [steps [Htop [_ [Hinject [_ [Hrun Hlength]]]]]]]]].
    pose proof (dynamic_run_projects (activation_grants grants claims) _ steps final Hrun)
      as Hordinary.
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

  (** The failures: a top-level root that is not a slot, or a refused check
      of the inert roots (revision r2), refuses the request at once; a
      failed injection fails in ordinary evaluation too; a failed host COMM
      fails there after the same host run; an activation refusal or a guest
      abort ends a branch whose host part is an ordinary run. *)
  Theorem host_projection_of_failure :
    forall grants claims bound subject trace failure,
      In (Bounded.Failed trace failure) (lookahead grants claims bound subject) ->
      (trace = [subject] /\
       accept_top (activation_grants grants claims)
         (Multi.top_level_roots flt_root subject) = inr failure) \/
      (trace = [subject] /\
       exists top_slots,
         accept_top (activation_grants grants claims)
           (Multi.top_level_roots flt_root subject) = inl top_slots /\
         inert_roots_check (activation_grants grants claims) claims (host_part subject) =
           Some failure) \/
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
    intros grants claims bound subject trace failure Hin.
    unfold lookahead, Bounded.explore in Hin.
    destruct (saturate grants claims subject) as [initial|refusal] eqn:Hsaturate.
    - destruct (saturate_success grants claims subject initial Hsaturate)
        as [top_slots [host [roots [Htop [Hinert [Hinject [Hforall Hinitial]]]]]]].
      subst initial.
      apply Bounded.failure_is_one_aborted_edge in Hin.
      destruct Hin as [depth [final [Hdepth [Hpath Habort]]]].
      destruct (path_run_dynamic_run (activation_grants grants claims) _ _ _ _ _ Hpath)
        as [steps [Hlength Hrun]].
      pose proof (dynamic_run_projects (activation_grants grants claims) _ steps final Hrun)
        as Hordinary.
      cbn [initial_configuration Multi.configuration_host] in Hordinary.
      destruct (ordinary_run_path _ _ _ [subject; reify host] Hordinary)
        as [ordinary_trace Hordinary_path].
      pose proof (run_hosts_length steps) as Hcount.
      assert (Hordinary_saturate : ordinary_saturate subject = inl host).
      { unfold ordinary_saturate. rewrite Hinject. reflexivity. }
      right. right. right. exists (length (run_hosts steps)), ordinary_trace,
        (Multi.configuration_host final).
      split; [lia|]. split.
      + unfold ordinary_explore.
        rewrite (Bounded.explore_saturated ordinary_saturate ordinary_steps reify
                   (length (run_hosts steps)) subject host Hordinary_saturate).
        apply Bounded.success_is_running_or_quiescent.
        exists (length (run_hosts steps)). split; [lia|].
        split; [exact Hordinary_path|left; reflexivity].
      + destruct (aborted_cases (activation_grants grants claims) final failure Habort) as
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
      destruct (saturate_failure grants claims subject refusal Hsaturate) as
        [Htop|[[top_slots [Htop Hinert]]|
               [[top_slots [error [Htop [Hinert [Hinject Hrefusal]]]]]|
                [top_slots [host [roots [reason
                  [Htop [Hinert [Hinject [Hall Hrefusal]]]]]]]]]]].
      + left. split; [reflexivity|exact Htop].
      + right. left. split; [reflexivity|].
        exists top_slots. split; [exact Htop|exact Hinert].
      + subst refusal. right. right. left. exists error. split; [reflexivity|].
        unfold ordinary_explore. apply Bounded.unsaturable_subject_is_one_failure.
        unfold ordinary_saturate. rewrite Hinject. reflexivity.
      + subst refusal. right. right. right. exists 0, [subject; reify host], host.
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
    forall grants claims bound subject top_slots host roots reason,
      accept_top (activation_grants grants claims) (Multi.top_level_roots flt_root subject) =
        inl top_slots ->
      inert_roots_check (activation_grants grants claims) claims (host_part subject) = None ->
      inject (host_part subject) = inl (host, roots) ->
      accept_all (activation_grants grants claims) roots = inr reason ->
      lookahead grants claims bound subject =
        [Bounded.Failed [subject] (ActivationRefused reason)].
  Proof.
    intros grants claims bound subject top_slots host roots reason Htop Hinert Hinject Hall.
    unfold lookahead. apply Bounded.unsaturable_subject_is_one_failure.
    unfold saturate. rewrite Htop. cbn beta iota. rewrite Hinert, Hinject. cbn beta iota.
    rewrite Hall. reflexivity.
  Qed.

  (** A refused activated root of the subject: the request is one failure,
      with the reason of the first refused root.  Revision r2: the check of
      the inert roots comes first, so it must pass. *)
  Theorem inadmissible_subject_activation_is_one_failure :
    forall grants claims bound subject top_slots host roots root refusal,
      accept_top (activation_grants grants claims) (Multi.top_level_roots flt_root subject) =
        inl top_slots ->
      inert_roots_check (activation_grants grants claims) claims (host_part subject) = None ->
      inject (host_part subject) = inl (host, roots) ->
      In root roots ->
      accept (activation_grants grants claims) root = RootRefused refusal ->
      exists reason,
        first_refusal (activation_grants grants claims) roots reason /\
        lookahead grants claims bound subject =
          [Bounded.Failed [subject] (ActivationRefused reason)].
  Proof.
    intros grants claims bound subject top_slots host roots root refusal Htop Hinert
      Hinject Hroot Hrefused.
    destruct (accept_all_refuses_member (activation_grants grants claims) roots root refusal
                Hroot Hrefused)
      as [reason Hall].
    exists reason. split; [apply accept_all_refuses_first; exact Hall|].
    exact (refused_subject_is_one_failure grants claims bound subject top_slots host roots
             reason Htop Hinert Hinject Hall).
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
    forall grants claims subject host roots hosts final_host,
      inject (host_part subject) = inl (host, roots) ->
      ordinary_run host hosts final_host ->
      (exists trace final,
         In (Bounded.Reached trace final) (lookahead grants claims (length hosts) subject) /\
         Multi.configuration_host final = final_host) \/
      (exists failure,
         lookahead grants claims (length hosts) subject =
           [Bounded.Failed [subject] failure] /\
         (accept_top (activation_grants grants claims)
            (Multi.top_level_roots flt_root subject) = inr failure \/
          (exists top_slots,
             accept_top (activation_grants grants claims)
               (Multi.top_level_roots flt_root subject) = inl top_slots /\
             inert_roots_check (activation_grants grants claims) claims (host_part subject) =
               Some failure) \/
          exists reason,
            failure = ActivationRefused reason /\
            first_refusal (activation_grants grants claims) roots reason)) \/
      (exists prefix next later trace (final : ConfigurationT) edge_roots reason,
         hosts = prefix ++ next :: later /\
         ordinary_run host prefix (Multi.configuration_host final) /\
         In (inl (next, edge_roots)) (host_edges (Multi.configuration_host final)) /\
         first_refusal (activation_grants grants claims) edge_roots reason /\
         In (Bounded.Failed trace (ActivationRefused reason))
           (lookahead grants claims (length hosts) subject)).
  Proof.
    intros grants claims subject host roots hosts final_host Hinject Hrun.
    destruct (accept_top (activation_grants grants claims)
                (Multi.top_level_roots flt_root subject))
      as [top_slots|failure] eqn:Htop.
    2: { right. left. exists failure.
         split; [|left; first [exact Htop|reflexivity]].
         unfold lookahead. apply Bounded.unsaturable_subject_is_one_failure.
         unfold saturate. rewrite Htop. reflexivity. }
    destruct (inert_roots_check (activation_grants grants claims) claims (host_part subject))
      as [failure|] eqn:Hinert.
    { right. left. exists failure. split.
      - exact (inert_refusal_is_one_failure grants claims (length hosts) subject top_slots
                 failure ltac:(first [exact Htop|reflexivity]) Hinert).
      - right. left. exists top_slots.
        split; [first [exact Htop|reflexivity]|first [exact Hinert|reflexivity]]. }
    destruct (accept_all (activation_grants grants claims) roots) as [added|reason] eqn:Hall.
    - assert (Hsaturate :
        saturate grants claims subject =
          inl (initial_configuration host (top_slots ++ added))).
      { unfold saturate. rewrite Htop. cbn beta iota. rewrite Hinert, Hinject.
        cbn beta iota. rewrite Hall. reflexivity. }
      unfold lookahead.
      rewrite (Bounded.explore_saturated (saturate grants claims)
                 (dynamic_steps (activation_grants grants claims)) view
                 (length hosts) subject (initial_configuration host (top_slots ++ added))
                 Hsaturate).
      destruct (ordinary_run_lifts (activation_grants grants claims) host hosts final_host Hrun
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
          exact (refused_edge_is_listed (activation_grants grants claims) final next
                   edge_roots reason Hedge Hrefused).
    - right. left. exists (ActivationRefused reason). split.
      + exact (refused_subject_is_one_failure grants claims (length hosts) subject top_slots
                 host roots reason ltac:(first [exact Htop|reflexivity]) Hinert Hinject Hall).
      + right. right. exists reason. split; [reflexivity|].
        apply accept_all_refuses_first. exact Hall.
  Qed.

  (** *** Law 9: the zero bound (ruling ZERO-BOUND) *)

  (** Design 27 theorem 9: [x!(P)[0]] returns [[P; S]], and [S] already
      holds the slots of the top-level roots and of the roots that
      administrative reduction activates and the admission makes slots, for
      example in a [new] body.  Revision r2: the check of the inert roots
      must pass. *)
  Theorem zero_bound_activates_administrative_roots :
    forall grants claims subject top_slots host roots,
      accept_top (activation_grants grants claims) (Multi.top_level_roots flt_root subject) =
        inl top_slots ->
      inert_roots_check (activation_grants grants claims) claims (host_part subject) = None ->
      inject (host_part subject) = inl (host, roots) ->
      Forall (fun root => not_refused (accept (activation_grants grants claims) root)) roots ->
      lookahead grants claims 0 subject =
        [Bounded.Reached
           [subject;
            view (initial_configuration host
                    (top_slots ++ accepted_activations (activation_grants grants claims) roots))]
           (initial_configuration host
              (top_slots ++ accepted_activations (activation_grants grants claims) roots))] /\
      Permutation
        (Multi.configuration_slots
           (initial_configuration host
              (top_slots ++ accepted_activations (activation_grants grants claims) roots)))
        (top_slots ++ accepted_activations (activation_grants grants claims) roots).
  Proof.
    intros grants claims subject top_slots host roots Htop Hinert Hinject Hforall. split.
    - unfold lookahead. apply Bounded.zero_bound_is_one_saturated_trace.
      unfold saturate. rewrite Htop. cbn beta iota. rewrite Hinert, Hinject. cbn beta iota.
      rewrite (proj2 (accept_all_success (activation_grants grants claims) roots _)
                 (conj Hforall eq_refl)).
      reflexivity.
    - cbn [initial_configuration Multi.configuration_slots].
      pose proof (Multi.canonical_insert_all_permutation _ _ position
                    (top_slots ++ accepted_activations (activation_grants grants claims) roots)
                    []) as Hperm.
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
    forall grants claims subject configuration,
      saturate grants claims subject = inl configuration ->
      settled (activation_grants grants claims) configuration.
  Proof.
    intros grants claims subject configuration Hsaturate.
    destruct (saturate_success grants claims subject configuration Hsaturate)
      as [top_slots [host [roots [Htop [_ [Hinject [_ Hconfiguration]]]]]]].
    subst configuration. unfold settled.
    cbn [initial_configuration Multi.configuration_host Multi.configuration_slots].
    split; [exact (inject_settles _ host roots Hinject)|].
    split; [apply canonical_insert_all_keeps_order; reflexivity|].
    intros slot Hslot.
    assert (Hboth :
      In slot (top_slots ++ accepted_activations (activation_grants grants claims) roots)).
    { pose proof (Multi.canonical_insert_all_permutation _ _ position
                    (top_slots ++ accepted_activations (activation_grants grants claims) roots)
                    []) as Hperm.
      rewrite app_nil_r in Hperm. eapply Permutation_in; [exact Hperm|exact Hslot]. }
    apply in_app_or in Hboth. destruct Hboth as [Htop_slot|Hadded].
    - destruct (forall2_in_left _ _ _ _ _ slot
                  (accept_top_pointwise (activation_grants grants claims) _ top_slots Htop)
                  Htop_slot)
        as [root [_ Hroot]].
      cbv beta in Hroot.
      exact (accepted_slot_accepts_again (activation_grants grants claims) _ slot Hroot).
    - apply accepted_activations_member in Hadded.
      destruct Hadded as [root [_ Hroot]].
      exact (accepted_slot_accepts_again (activation_grants grants claims) root slot Hroot).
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
    forall grants claims bound subject trace final,
      In (Bounded.Reached trace final) (lookahead grants claims bound subject) ->
      settled (activation_grants grants claims) final.
  Proof.
    intros grants claims bound subject trace final Hin.
    exact (Multi.explore_reached_invariant (dynamic_steps (activation_grants grants claims))
             view (saturate grants claims) (settled (activation_grants grants claims))
             bound subject
             (fun initial Hsaturate =>
                settled_initial grants claims subject initial Hsaturate)
             (fun configuration label next Hsettled Hstep =>
                settled_step (activation_grants grants claims) configuration label next
                  Hsettled Hstep)
             trace final Hin).
  Qed.

  (** Design 27 theorem 7.  Revision r2: the handle of a slot is in the
      grant list of the request, [activation_grants grants claims]. *)
  Theorem slot_grant_in_request :
    forall grants claims bound subject trace final slot,
      In (Bounded.Reached trace final) (lookahead grants claims bound subject) ->
      In slot (Multi.configuration_slots final) ->
      In (Multi.slot_handle slot) (activation_grants grants claims).
  Proof.
    intros grants claims bound subject trace final slot Hin Hslot.
    pose proof (reached_settled grants claims bound subject trace final Hin) as Hsettled.
    unfold settled in Hsettled. destruct Hsettled as [_ [_ Hstable]].
    exact (accept_carries_request_grant (activation_grants grants claims) _ slot
             (Hstable slot Hslot)).
  Qed.

  (** The handle of a slot is a v4 grant or the handle of a v2 claim.  The
      handle of a claim is checked ([claim_handles_are_checked]). *)
  Corollary slot_grant_is_grant_or_claim :
    forall grants claims bound subject trace final slot,
      In (Bounded.Reached trace final) (lookahead grants claims bound subject) ->
      In slot (Multi.configuration_slots final) ->
      In (Multi.slot_handle slot) grants \/
      exists claim, In claim claims /\ latent_claim_handle claim = Multi.slot_handle slot.
  Proof.
    intros grants claims bound subject trace final slot Hin Hslot.
    apply in_activation_grants.
    exact (slot_grant_in_request grants claims bound subject trace final slot Hin Hslot).
  Qed.

  (** Revision r2: the inert roots of the host of a configuration each keep
      one live grant.  This is the predicate [Multi.data_granted] of M0b,
      read on the Data and the Latent fingerprints. *)
  Definition host_granted (grants : list Handle) (configuration : ConfigurationT) : Prop :=
    Multi.data_granted handle_fingerprint handle_eq_dec fingerprint_eq_dec grant_live
      inert_fingerprints grants (reify (Multi.configuration_host configuration)).

  (** At admission each inert root has one live grant: the check of the
      unclaimed Data and Latent roots selects it, a claimed Data or Latent
      root selects the handle of its claim when the grant list of the
      request has no second handle with its fingerprint, and a new root of
      the administrative reduction has the grant that [new_roots_granted]
      gives. *)
  Lemma host_granted_initial :
    forall grants claims subject configuration,
      claims = [] \/
      Multi.grants_unambiguous handle_fingerprint (activation_grants grants claims) ->
      new_roots_granted (activation_grants grants claims) ->
      saturate grants claims subject = inl configuration ->
      host_granted (activation_grants grants claims) configuration.
  Proof.
    intros grants claims subject configuration Hclaims Hnew Hsaturate.
    destruct (saturate_success grants claims subject configuration Hsaturate)
      as [top_slots [host [roots [_ [Hinert [Hinject [_ Hconfiguration]]]]]]].
    subst configuration.
    apply inert_roots_check_none in Hinert. destruct Hinert as [_ [Haccepted Hgranted]].
    unfold host_granted, Multi.data_granted.
    cbn [initial_configuration Multi.configuration_host].
    intros fingerprint Hfingerprint.
    destruct (proj1 Hnew _ host roots fingerprint Hinject Hfingerprint) as [Hpart|Hcovered];
      [|exact Hcovered].
    assert (Hclaimable :
      exists path, In (path, fingerprint) (claimable_occurrences (host_part subject))).
    { unfold inert_fingerprints, data_fingerprints in Hpart.
      unfold claimable_occurrences.
      apply in_app_or in Hpart. destruct Hpart as [Hdata|Hlatent].
      - apply in_map_iff in Hdata. destruct Hdata as [[path found] [Hfound Hin]].
        cbn [snd] in Hfound. subst found. exists path. apply in_or_app. left. exact Hin.
      - apply in_map_iff in Hlatent. destruct Hlatent as [[path found] [Hfound Hin]].
        cbn [snd] in Hfound. subst found. exists path. apply in_or_app. right. exact Hin. }
    destruct Hclaimable as [path Hin].
    destruct (latent_claim_at claims path) as [claim|] eqn:Hat.
    - destruct (Haccepted path fingerprint claim Hin Hat) as [Hlive Hprint].
      destruct (latent_claim_at_some claims path claim Hat) as [Hclaim _].
      assert (Hgrant : In (latent_claim_handle claim) (activation_grants grants claims)).
      { apply in_activation_grants. right. exists claim. split; [exact Hclaim|reflexivity]. }
      exists (latent_claim_handle claim). split; [|exact Hlive].
      apply Multi.grant_selects_unique_handle.
      split; [exact Hgrant|]. split; [exact Hprint|].
      intros other Hother Hother_print.
      destruct Hclaims as [Hnone|Hunambiguous].
      + subst claims. destruct Hclaim.
      + apply Hunambiguous; [exact Hother|exact Hgrant|].
        rewrite Hother_print, Hprint. reflexivity.
    - apply Hgranted. unfold granted_fingerprints.
      apply in_unclaimed_fingerprints. exists path. split; [exact Hin|exact Hat].
  Qed.

  Lemma host_granted_step :
    forall grants configuration label next,
      new_roots_granted grants ->
      host_granted grants configuration ->
      In (Bounded.Fired label next) (dynamic_steps grants configuration) ->
      host_granted grants next.
  Proof.
    intros grants configuration label next Hnew Hgranted Hin.
    unfold host_granted, Multi.data_granted in *.
    destruct (fired_cases grants configuration label next Hin) as
      [[next_host [roots [Hhost [_ [_ Hnext]]]]]|
       [index [slot [proof [term [_ [_ [_ Hnext]]]]]]]];
      subst next.
    - cbn [host_successor Multi.configuration_host].
      intros fingerprint Hfingerprint.
      destruct (proj2 Hnew _ next_host roots fingerprint Hhost Hfingerprint)
        as [Hbefore|Hcovered]; [apply Hgranted; exact Hbefore|exact Hcovered].
    - cbn [guest_successor Multi.configuration_host]. exact Hgranted.
  Qed.

  Lemma reached_host_granted :
    forall grants claims bound subject trace final,
      claims = [] \/
      Multi.grants_unambiguous handle_fingerprint (activation_grants grants claims) ->
      new_roots_granted (activation_grants grants claims) ->
      In (Bounded.Reached trace final) (lookahead grants claims bound subject) ->
      host_granted (activation_grants grants claims) final.
  Proof.
    intros grants claims bound subject trace final Hclaims Hnew Hin.
    exact (Multi.explore_reached_invariant (dynamic_steps (activation_grants grants claims))
             view (saturate grants claims) (host_granted (activation_grants grants claims))
             bound subject
             (fun initial Hsaturate =>
                host_granted_initial grants claims subject initial Hclaims Hnew Hsaturate)
             (fun configuration label next Hgranted Hstep =>
                host_granted_step (activation_grants grants claims) configuration label next
                  Hnew Hgranted Hstep)
             trace final Hin).
  Qed.

  (** Revision r2: along every run, each Data and Latent fingerprint of the
      host keeps one live grant (the M0b law [data_occurrence_keeps_live_grant]
      for both classes). *)
  Theorem inert_fingerprint_keeps_live_grant :
    forall grants claims bound subject trace final fingerprint,
      claims = [] \/
      Multi.grants_unambiguous handle_fingerprint (activation_grants grants claims) ->
      new_roots_granted (activation_grants grants claims) ->
      In (Bounded.Reached trace final) (lookahead grants claims bound subject) ->
      In fingerprint (inert_fingerprints (reify (Multi.configuration_host final))) ->
      exists handle,
        select (activation_grants grants claims) fingerprint = Some handle /\
        grant_live handle = true.
  Proof.
    intros grants claims bound subject trace final fingerprint Hclaims Hnew Hin Hfingerprint.
    exact (reached_host_granted grants claims bound subject trace final Hclaims Hnew Hin
             fingerprint Hfingerprint).
  Qed.

  Lemma reroot_of_settled :
    forall grants configuration,
      settled grants configuration ->
      host_granted grants configuration ->
      saturate grants [] (view configuration) = inl configuration.
  Proof.
    intros grants [host slots] Hsettled Hgranted.
    unfold settled in Hsettled.
    cbn [Multi.configuration_host Multi.configuration_slots] in Hsettled.
    destruct Hsettled as [Hinject [Hcanonical Hstable]].
    unfold host_granted in Hgranted. cbn [Multi.configuration_host] in Hgranted.
    unfold canonical in Hcanonical.
    unfold saturate. rewrite activation_grants_without_claims.
    rewrite (Multi.composite_roots reify flt_root embed flt_root_embed
               reify_holds_no_root host slots).
    rewrite (accept_top_of_settled grants slots (Multi.host_expr_count reify host)
               Hstable).
    cbn beta iota.
    rewrite host_part_of_view.
    rewrite (inert_roots_check_without_claims grants (reify host) Hgranted).
    rewrite Hinject.
    cbn [accept_all]. rewrite app_nil_r.
    unfold initial_configuration. rewrite Hcanonical. reflexivity.
  Qed.

  (** Design 27 theorem 10.  Revision r2: the continuation re-sends the
      view with the grants of the activations and no claim (design 27
      section 5.4, C1: "A continuation must pass the grants of activated
      slots").  With claims, the grant list must give one handle for each
      fingerprint ([witness_ambiguous_claims_break_reroot]).  Revision r3:
      each new inert root of a step needs a live grant of that list
      ([new_roots_granted]; [forged_data_root_breaks_reroot] and
      [witness_granted_construction_into_datum]). *)
  Theorem reroot_roundtrip_dynamic :
    forall grants claims bound subject trace final,
      claims = [] \/
      Multi.grants_unambiguous handle_fingerprint (activation_grants grants claims) ->
      new_roots_granted (activation_grants grants claims) ->
      In (Bounded.Reached trace final) (lookahead grants claims bound subject) ->
      saturate (activation_grants grants claims) [] (view final) = inl final.
  Proof.
    intros grants claims bound subject trace final Hclaims Hnew Hin.
    apply reroot_of_settled.
    - exact (reached_settled grants claims bound subject trace final Hin).
    - exact (reached_host_granted grants claims bound subject trace final Hclaims Hnew Hin).
  Qed.

  (** Design 27 theorem 11: [[n]] followed by [[k]] is [[n + k]].  The
      continuation re-sends the last state with the grants of the
      activations and no claim. *)
  Theorem continuation_law_dynamic :
    forall grants claims bound extra subject,
      claims = [] \/
      Multi.grants_unambiguous handle_fingerprint (activation_grants grants claims) ->
      new_roots_granted (activation_grants grants claims) ->
      lookahead grants claims (bound + extra) subject =
        flat_map (fun leaf =>
          match leaf with
          | Bounded.Reached trace _ =>
              map (Bounded.splice trace)
                (lookahead (activation_grants grants claims) [] extra (last trace subject))
          | Bounded.Failed trace error => [Bounded.Failed trace error]
          end) (lookahead grants claims bound subject).
  Proof.
    intros grants claims bound extra subject Hclaims Hnew. unfold lookahead.
    rewrite activation_grants_without_claims.
    apply (Multi.continuation_law_resent (dynamic_steps (activation_grants grants claims))
             view (saturate grants claims)
             (fun _ => saturate (activation_grants grants claims) []) bound extra subject).
    intros trace final Hin.
    exact (reroot_roundtrip_dynamic grants claims bound subject trace final Hclaims Hnew Hin).
  Qed.

  (** *** Law 12: EveryTrace *)

  (** Design 27 theorem 12: the search lists the leaves of [grow] over the
      host and guest edges, in breadth-first order, with no pruning. *)
  Theorem every_trace_dynamic :
    forall grants claims bound subject,
      Permutation (every_trace_lookahead grants claims bound subject)
        (lookahead grants claims bound subject).
  Proof.
    intros grants claims bound subject.
    exact (Multi.every_trace_explore_is_explore (dynamic_steps (activation_grants grants claims))
             view (saturate grants claims) bound subject).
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

(** ** Part 6. The section hypotheses are satisfiable, and the restatements

    One small instance satisfies every hypothesis of [LatentActivation], so
    the laws are not vacuous.  A host is a list of entries: [None] is a
    host datum, [Some (true, fingerprint)] is a Data root and
    [Some (false, fingerprint)] is a Latent root; the child path of an
    entry is its position.  An expression is [Some term] (a top-level root)
    or [None] (a host process).  The injection activates the root 1 for
    each host process of the host part, and each host COMM adds one datum
    and activates the root 1.  The first grant decides the admission: the
    grant 0 stands for a live grant without the Reduce right, so its roots
    are inert; another grant makes every root a slot; no grant refuses.
    The fingerprint of a handle is half the handle (so the handles 4 and 5
    share the fingerprint 2), and only the handle 3 is dead.  A guest
    rewrite increments its term, and the comparator appends.  After the
    hypotheses, the examples compute the counterexamples that the header
    names. *)

Definition WitnessHost : Type := list (option (bool * nat)).

Definition witness_reify (host : WitnessHost) : Multi.Par WitnessHost (option nat) :=
  Multi.mkPar host [].

Definition witness_inject (subject : Multi.Par WitnessHost (option nat))
    : (WitnessHost * list nat) + unit :=
  inl (Multi.par_body subject, map (fun _ => 1) (Multi.par_exprs subject)).

Definition witness_host_edges (host : WitnessHost)
    : list ((WitnessHost * list nat) + unit) :=
  [inl (None :: host, [1])].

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
    : Multi.Par WitnessHost (option nat) :=
  Multi.mkPar [] [].

Definition witness_position (slots : list (Multi.Slot nat nat))
    (_ : Multi.Slot nat nat) : nat :=
  length slots.

Definition witness_handle_fingerprint (handle : nat) : nat := Nat.div2 handle.

Definition witness_grant_live (handle : nat) : bool := negb (Nat.eqb handle 3).

(** The entries of one class with their child paths: [data = true] gives
    the Data roots, [data = false] the Latent roots. *)
Fixpoint witness_entries (data : bool) (index : nat) (host : WitnessHost)
    : list (Installed.BindingPath * nat) :=
  match host with
  | [] => []
  | Some (class, fingerprint) :: later =>
      if Bool.eqb class data
      then ([index], fingerprint) :: witness_entries data (S index) later
      else witness_entries data (S index) later
  | None :: later => witness_entries data (S index) later
  end.

Definition witness_data_occurrences (part : Multi.Par WitnessHost (option nat))
    : list (Installed.BindingPath * nat) :=
  witness_entries true 0 (Multi.par_body part).

Definition witness_latent_occurrences (part : Multi.Par WitnessHost (option nat))
    : list (Installed.BindingPath * nat) :=
  witness_entries false 0 (Multi.par_body part).

Lemma witness_entries_fingerprints :
  forall data first second host,
    map snd (witness_entries data first host) = map snd (witness_entries data second host).
Proof.
  intros data first second host. revert first second.
  induction host as [|[[class fingerprint]|] later IH]; intros first second; simpl.
  - reflexivity.
  - destruct (Bool.eqb class data); simpl; [rewrite (IH (S first) (S second))|];
      [reflexivity|apply IH].
  - apply IH.
Qed.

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

Example witness_inject_forges_no_fingerprint :
  forall part host (roots : list nat) fingerprint,
    witness_inject part = inl (host, roots) ->
    In fingerprint (inert_fingerprints witness_data_occurrences witness_latent_occurrences
                      (witness_reify host)) ->
    In fingerprint (inert_fingerprints witness_data_occurrences witness_latent_occurrences
                      part).
Proof.
  intros part host roots fingerprint Hinject Hin.
  unfold witness_inject in Hinject. injection Hinject as Hhost _. subst host.
  exact Hin.
Qed.

Example witness_host_edge_forges_no_fingerprint :
  forall host next (roots : list nat) fingerprint,
    In (inl (next, roots)) (witness_host_edges host) ->
    In fingerprint (inert_fingerprints witness_data_occurrences witness_latent_occurrences
                      (witness_reify next)) ->
    In fingerprint (inert_fingerprints witness_data_occurrences witness_latent_occurrences
                      (witness_reify host)).
Proof.
  intros host next roots fingerprint Hedge Hin.
  destruct Hedge as [Hedge|[]]. injection Hedge as Hnext _. subst next.
  unfold inert_fingerprints, data_fingerprints, witness_data_occurrences,
    witness_latent_occurrences in *.
  cbn [witness_reify Multi.par_body witness_entries] in Hin |- *.
  rewrite (witness_entries_fingerprints true 1 0 host),
          (witness_entries_fingerprints false 1 0 host) in Hin.
  exact Hin.
Qed.

(** Revision r3: the instance makes no new inert root, so the premise
    [new_roots_granted] holds for every grant list. *)
Lemma witness_new_roots_granted :
  forall grants,
    new_roots_granted witness_reify witness_inject witness_host_edges
      witness_handle_fingerprint Nat.eq_dec Nat.eq_dec witness_grant_live
      witness_data_occurrences witness_latent_occurrences grants.
Proof.
  intros grants. split.
  - intros part host roots fingerprint Hinject Hin. left.
    exact (witness_inject_forges_no_fingerprint part host roots fingerprint Hinject Hin).
  - intros host next roots fingerprint Hedge Hin. left.
    exact (witness_host_edge_forges_no_fingerprint host next roots fingerprint Hedge Hin).
Qed.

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

(** The lookahead and the admission of the instance. *)
Definition witness_lookahead (grants : list nat) (claims : list (LatentClaim nat))
    (bound : nat) (subject : Multi.Par WitnessHost (option nat)) :=
  lookahead witness_reify witness_inject witness_host_edges witness_flt_root
    witness_embed witness_accept witness_term_root witness_guest_edges witness_marker
    witness_position witness_handle_fingerprint Nat.eq_dec Nat.eq_dec witness_grant_live
    witness_data_occurrences witness_latent_occurrences grants claims bound subject.

Definition witness_saturate (grants : list nat) (claims : list (LatentClaim nat))
    (subject : Multi.Par WitnessHost (option nat)) :=
  saturate (GuestError := unit) witness_inject witness_flt_root witness_accept
    witness_term_root witness_position witness_handle_fingerprint Nat.eq_dec Nat.eq_dec
    witness_grant_live witness_data_occurrences witness_latent_occurrences
    grants claims subject.

(** OQ19, explicit rule: a top-level root under the grant 0 is a capability
    error, and the request is one failure leaf. *)
Example witness_top_level_root_without_reduce :
  witness_lookahead [0] [] 3 (Multi.mkPar [] [Some 5]) =
    [Bounded.Failed [Multi.mkPar [] [Some 5]] (TopLevelLacksReduce 0 0)].
Proof. reflexivity. Qed.

(** OQ19, activation rule: the host COMM activates the root 1 under the
    grant 0.  The root stays inert, and the branch continues with no
    slot. *)
Example witness_inert_activation_continues :
  witness_lookahead [0] [] 1 (Multi.mkPar [] []) =
    [Bounded.Reached [Multi.mkPar [] []; Multi.mkPar [] []; Multi.mkPar [None] []]
       (Multi.mkConfiguration [None] [])].
Proof. reflexivity. Qed.

(** The same activation under the grant 1 becomes a slot. *)
Example witness_activation_becomes_slot :
  witness_lookahead [1] [] 1 (Multi.mkPar [] []) =
    [Bounded.Reached [Multi.mkPar [] []; Multi.mkPar [] []; Multi.mkPar [None] [Some 1]]
       (Multi.mkConfiguration [None] [Multi.mkSlot 1 1])].
Proof. reflexivity. Qed.

(** With no grant the admission refuses the activation, and the host edge
    aborts as one failure leaf (OQ3). *)
Example witness_activation_without_grant_aborts :
  witness_lookahead [] [] 1 (Multi.mkPar [] []) =
    [Bounded.Failed [Multi.mkPar [] []; Multi.mkPar [] []] (ActivationRefused tt)].
Proof. reflexivity. Qed.

(** Revision r2.  A Data root of fingerprint 2 and no grant: the subject is
    refused with [DataGrantNotUnique 2].  The top-level rule and the
    injection succeed and no activation is refused, so this is the
    counterexample to the r1 statements of [saturate_failure],
    [host_projection_of_failure], [host_projection_complete] and
    [zero_bound_activates_administrative_roots]. *)
Example witness_data_root_without_grant_refuses :
  witness_lookahead [] [] 0 (Multi.mkPar [Some (true, 2)] []) =
    [Bounded.Failed [Multi.mkPar [Some (true, 2)] []]
       (InertRootRefused (Multi.DataGrantNotUnique 2))].
Proof. reflexivity. Qed.

(** The grant 3 has the fingerprint 1 and is dead: [DataGrantNotLive 1]. *)
Example witness_data_root_with_dead_grant_refuses :
  witness_lookahead [3] [] 0 (Multi.mkPar [Some (true, 1)] []) =
    [Bounded.Failed [Multi.mkPar [Some (true, 1)] []]
       (InertRootRefused (Multi.DataGrantNotLive 1))].
Proof. reflexivity. Qed.

(** The live grant 4 has the fingerprint 2: the Data root is inert under
    it, and the request runs. *)
Example witness_data_root_with_live_grant_runs :
  witness_lookahead [4] [] 0 (Multi.mkPar [Some (true, 2)] []) =
    [Bounded.Reached [Multi.mkPar [Some (true, 2)] []; Multi.mkPar [Some (true, 2)] []]
       (Multi.mkConfiguration [Some (true, 2)] [])].
Proof. reflexivity. Qed.

(** A Latent root without a claim gets the same check. *)
Example witness_unclaimed_latent_root_needs_grant :
  witness_lookahead [] [] 0 (Multi.mkPar [Some (false, 2)] []) =
    [Bounded.Failed [Multi.mkPar [Some (false, 2)] []]
       (InertRootRefused (Multi.DataGrantNotUnique 2))].
Proof. reflexivity. Qed.

(** The counterexample to the r1 statements of
    [refused_subject_is_one_failure] and
    [inadmissible_subject_activation_is_one_failure]: the host process of
    the subject activates the root 1, which no grant admits, and the
    request fails with the refused Data root, not with the refused
    activation. *)
Example witness_inert_check_precedes_activation :
  witness_accept [] 1 = RootRefused tt /\
  witness_lookahead [] [] 1 (Multi.mkPar [Some (true, 2)] [None]) =
    [Bounded.Failed [Multi.mkPar [Some (true, 2)] [None]]
       (InertRootRefused (Multi.DataGrantNotUnique 2))].
Proof. split; reflexivity. Qed.

(** A v2 claim with the live handle 4 (fingerprint 2) admits the Latent
    root at the path [[0]] as inert, with no v4 grant.  The handle joins
    the grants of the activations, and the activation of the host COMM
    becomes a slot under it.  The handle 4 is no v4 grant: this is the
    counterexample to the r1 statement of [slot_grant_in_request]. *)
Example witness_claimed_latent_root_is_inert :
  witness_lookahead [] [mkLatentClaim [0] 4] 1 (Multi.mkPar [Some (false, 2)] []) =
    [Bounded.Reached
       [Multi.mkPar [Some (false, 2)] []; Multi.mkPar [Some (false, 2)] [];
        Multi.mkPar [None; Some (false, 2)] [Some 1]]
       (Multi.mkConfiguration [None; Some (false, 2)] [Multi.mkSlot 4 1])].
Proof. reflexivity. Qed.

(** Report 25 section 3.1: a v2 claim with the live handle 4 (fingerprint
    2) admits the Data root at the path [[0]] as inert data, with no v4
    grant.  The handle joins the grants of the activations, and the
    activation of the host COMM becomes a slot under it. *)
Example witness_claimed_data_root_is_inert :
  witness_lookahead [] [mkLatentClaim [0] 4] 1 (Multi.mkPar [Some (true, 2)] []) =
    [Bounded.Reached
       [Multi.mkPar [Some (true, 2)] []; Multi.mkPar [Some (true, 2)] [];
        Multi.mkPar [None; Some (true, 2)] [Some 1]]
       (Multi.mkConfiguration [None; Some (true, 2)] [Multi.mkSlot 4 1])].
Proof. reflexivity. Qed.

(** A claim on a Data root is checked as a claim on a Latent root: the
    handle 6 carries the fingerprint 3, not 2. *)
Example witness_claim_on_data_with_foreign_handle_refuses :
  witness_lookahead [] [mkLatentClaim [0] 6] 0 (Multi.mkPar [Some (true, 2)] []) =
    [Bounded.Failed [Multi.mkPar [Some (true, 2)] []] (LatentClaimRefused [0])].
Proof. reflexivity. Qed.

(** The handle 6 carries the fingerprint 3, not 2: the claim is
    refused. *)
Example witness_claim_with_foreign_handle_refuses :
  witness_lookahead [] [mkLatentClaim [0] 6] 0 (Multi.mkPar [Some (false, 2)] []) =
    [Bounded.Failed [Multi.mkPar [Some (false, 2)] []] (LatentClaimRefused [0])].
Proof. reflexivity. Qed.

(** The handle 3 is dead: the claim is refused. *)
Example witness_claim_with_dead_handle_refuses :
  witness_lookahead [] [mkLatentClaim [0] 3] 0 (Multi.mkPar [Some (false, 1)] []) =
    [Bounded.Failed [Multi.mkPar [Some (false, 1)] []] (LatentClaimRefused [0])].
Proof. reflexivity. Qed.

(** A claim on the path [[1]], where the host part holds no Latent root,
    refuses the request. *)
Example witness_misplaced_claim_refuses :
  witness_lookahead [] [mkLatentClaim [1] 4] 0 (Multi.mkPar [Some (false, 2)] []) =
    [Bounded.Failed [Multi.mkPar [Some (false, 2)] []] LatentClaimsMalformed].
Proof. reflexivity. Qed.

(** The counterexample to the r1 statement of [reroot_roundtrip_dynamic]
    with claims: after the host step of [witness_claimed_latent_root_is_inert]
    the Latent root sits at the path [[1]], so re-sending the claim refuses
    the view.  Re-sending the view with the grants of the activations and
    no claim, as the r2 statement does, gives the configuration back. *)
Example witness_claim_paths_do_not_survive :
  witness_saturate [] [mkLatentClaim [0] 4]
    (Multi.view witness_reify witness_embed
       (Multi.mkConfiguration [None; Some (false, 2)] [Multi.mkSlot 4 1])) =
    inr LatentClaimsMalformed /\
  witness_saturate (activation_grants [] [mkLatentClaim [0] 4]) []
    (Multi.view witness_reify witness_embed
       (Multi.mkConfiguration [None; Some (false, 2)] [Multi.mkSlot 4 1])) =
    inl (Multi.mkConfiguration [None; Some (false, 2)] [Multi.mkSlot 4 1]).
Proof. split; reflexivity. Qed.

(** The premise of the r2 statements of theorems 10 and 11 is needed: two
    claims with the live handles 4 and 5, which share the fingerprint 2,
    admit two Latent roots.  Re-rooting with the grants of the activations
    and no claim finds no unique grant for the fingerprint 2. *)
Example witness_ambiguous_claims_break_reroot :
  witness_lookahead [] [mkLatentClaim [0] 4; mkLatentClaim [1] 5] 0
    (Multi.mkPar [Some (false, 2); Some (false, 2)] []) =
    [Bounded.Reached
       [Multi.mkPar [Some (false, 2); Some (false, 2)] [];
        Multi.mkPar [Some (false, 2); Some (false, 2)] []]
       (Multi.mkConfiguration [Some (false, 2); Some (false, 2)] [])] /\
  witness_saturate (activation_grants [] [mkLatentClaim [0] 4; mkLatentClaim [1] 5]) []
    (Multi.view witness_reify witness_embed
       (Multi.mkConfiguration [Some (false, 2); Some (false, 2)]
          ([] : list (Multi.Slot nat nat)))) =
    inr (InertRootRefused (Multi.DataGrantNotUnique 2)).
Proof. split; reflexivity. Qed.

(** The premise [new_roots_granted] of theorems 10 and 11 is needed: with
    a host COMM that makes a Data root of fingerprint 2, which no grant
    covers, the run reaches the new host, and re-rooting its view
    refuses. *)
Definition forging_host_edges (host : WitnessHost)
    : list ((WitnessHost * list nat) + unit) :=
  [inl (Some (true, 2) :: host, [])].

Example forged_data_root_breaks_reroot :
  lookahead witness_reify witness_inject forging_host_edges witness_flt_root
    witness_embed witness_accept witness_term_root witness_guest_edges witness_marker
    witness_position witness_handle_fingerprint Nat.eq_dec Nat.eq_dec witness_grant_live
    witness_data_occurrences witness_latent_occurrences [] [] 1 (Multi.mkPar [] []) =
    [Bounded.Reached [Multi.mkPar [] []; Multi.mkPar [] []; Multi.mkPar [Some (true, 2)] []]
       (Multi.mkConfiguration [Some (true, 2)] [])] /\
  witness_saturate [] []
    (Multi.view witness_reify witness_embed
       (Multi.mkConfiguration [Some (true, 2)] ([] : list (Multi.Slot nat nat)))) =
    inr (InertRootRefused (Multi.DataGrantNotUnique 2)).
Proof. split; reflexivity. Qed.

(** Revision r3.  A construction into a datum under a granted handle: the
    same host COMM makes a Data root of fingerprint 2, and the live grant 4
    covers it.  The step violates the r2 hypothesis that no host step makes
    an inert root with a new fingerprint, it satisfies [new_roots_granted
    [4]], the run with the bound 1 reaches the datum, and re-rooting gives
    back every reached configuration. *)
Example witness_granted_construction_into_datum :
  ~ (forall host next (roots : list nat) fingerprint,
       In (inl (next, roots)) (forging_host_edges host) ->
       In fingerprint (inert_fingerprints witness_data_occurrences witness_latent_occurrences
                         (witness_reify next)) ->
       In fingerprint (inert_fingerprints witness_data_occurrences witness_latent_occurrences
                         (witness_reify host))) /\
  new_roots_granted witness_reify witness_inject forging_host_edges witness_handle_fingerprint
    Nat.eq_dec Nat.eq_dec witness_grant_live witness_data_occurrences witness_latent_occurrences
    [4] /\
  lookahead witness_reify witness_inject forging_host_edges witness_flt_root
    witness_embed witness_accept witness_term_root witness_guest_edges witness_marker
    witness_position witness_handle_fingerprint Nat.eq_dec Nat.eq_dec witness_grant_live
    witness_data_occurrences witness_latent_occurrences [4] [] 1 (Multi.mkPar [] []) =
    [Bounded.Reached [Multi.mkPar [] []; Multi.mkPar [] []; Multi.mkPar [Some (true, 2)] []]
       (Multi.mkConfiguration [Some (true, 2)] [])] /\
  (forall bound trace final,
     In (Bounded.Reached trace final)
       (lookahead witness_reify witness_inject forging_host_edges witness_flt_root
          witness_embed witness_accept witness_term_root witness_guest_edges witness_marker
          witness_position witness_handle_fingerprint Nat.eq_dec Nat.eq_dec witness_grant_live
          witness_data_occurrences witness_latent_occurrences [4] [] bound
          (Multi.mkPar [] [])) ->
     witness_saturate [4] [] (Multi.view witness_reify witness_embed final) = inl final).
Proof.
  assert (Hnew :
    new_roots_granted witness_reify witness_inject forging_host_edges witness_handle_fingerprint
      Nat.eq_dec Nat.eq_dec witness_grant_live witness_data_occurrences witness_latent_occurrences
      [4]).
  { split.
    - intros part host roots fingerprint Hinject Hin. left.
      exact (witness_inject_forges_no_fingerprint part host roots fingerprint Hinject Hin).
    - intros host next roots fingerprint Hedge Hin.
      destruct Hedge as [Hedge|[]]. injection Hedge as Hnext _. subst next.
      unfold inert_fingerprints, data_fingerprints, witness_data_occurrences,
        witness_latent_occurrences in Hin |- *.
      cbn [witness_reify Multi.par_body witness_entries Bool.eqb map snd app] in Hin |- *.
      destruct Hin as [Htwo|Hin].
      + subst fingerprint. right. exists 4. split; reflexivity.
      + left. rewrite (witness_entries_fingerprints true 1 0 host),
          (witness_entries_fingerprints false 1 0 host) in Hin.
        exact Hin. }
  assert (Hsettles :
    forall host next (roots : list nat),
      In (inl (next, roots)) (forging_host_edges host) ->
      witness_inject (witness_reify next) = inl (next, [])).
  { intros host next roots _. reflexivity. }
  split; [|split; [exact Hnew|split; [reflexivity|]]].
  - intros Hno.
    assert (Hedge :
      In (inl ([Some (true, 2)], ([] : list nat))) (forging_host_edges [])).
    { left. reflexivity. }
    assert (Hnext :
      In 2 (inert_fingerprints witness_data_occurrences witness_latent_occurrences
              (witness_reify [Some (true, 2)]))).
    { unfold inert_fingerprints, data_fingerprints, witness_data_occurrences,
        witness_latent_occurrences.
      simpl. left. reflexivity. }
    pose proof (Hno [] [Some (true, 2)] [] 2 Hedge Hnext) as Hbefore.
    unfold inert_fingerprints, data_fingerprints, witness_data_occurrences,
      witness_latent_occurrences in Hbefore.
    simpl in Hbefore. exact Hbefore.
  - intros bound trace final Hin.
    exact (reroot_roundtrip_dynamic witness_reify witness_inject forging_host_edges
             witness_flt_root witness_embed witness_accept witness_term_root
             witness_guest_edges witness_marker witness_position witness_handle_fingerprint
             Nat.eq_dec Nat.eq_dec witness_grant_live witness_data_occurrences
             witness_latent_occurrences
             witness_flt_root_embed witness_reify_holds_no_root
             witness_accepted_slot_accepts_again witness_guest_rewrite_accepts_again
             witness_inject_settles Hsettles
             witness_canonical_insert_keeps_order witness_canonical_order_ignores_terms
             [4] [] bound (Multi.mkPar [] []) trace final (or_introl eq_refl) Hnew Hin).
Qed.

(** The laws apply to the instance.  Each application below type-checks
    only if the examples above have the types of the section hypotheses. *)
Example witness_slot_grant_in_request :
  forall grants claims bound subject trace final slot,
    In (Bounded.Reached trace final) (witness_lookahead grants claims bound subject) ->
    In slot (Multi.configuration_slots final) ->
    In (Multi.slot_handle slot) (activation_grants grants claims).
Proof.
  intros grants claims bound subject trace final slot Hin Hslot.
  exact (slot_grant_in_request witness_reify witness_inject witness_host_edges
           witness_flt_root witness_embed witness_accept witness_term_root
           witness_guest_edges witness_marker witness_position witness_handle_fingerprint
           Nat.eq_dec Nat.eq_dec witness_grant_live witness_data_occurrences
           witness_latent_occurrences
           witness_accept_carries_request_grant witness_accepted_slot_accepts_again
           witness_guest_rewrite_accepts_again witness_inject_settles
           witness_host_edge_settles witness_canonical_insert_keeps_order
           witness_canonical_order_ignores_terms
           grants claims bound subject trace final slot Hin Hslot).
Qed.

Example witness_reroot_roundtrip :
  forall grants bound subject trace final,
    In (Bounded.Reached trace final) (witness_lookahead grants [] bound subject) ->
    witness_saturate grants [] (Multi.view witness_reify witness_embed final) = inl final.
Proof.
  intros grants bound subject trace final Hin.
  exact (reroot_roundtrip_dynamic witness_reify witness_inject witness_host_edges
           witness_flt_root witness_embed witness_accept witness_term_root
           witness_guest_edges witness_marker witness_position witness_handle_fingerprint
           Nat.eq_dec Nat.eq_dec witness_grant_live witness_data_occurrences
           witness_latent_occurrences
           witness_flt_root_embed witness_reify_holds_no_root
           witness_accepted_slot_accepts_again witness_guest_rewrite_accepts_again
           witness_inject_settles witness_host_edge_settles
           witness_canonical_insert_keeps_order witness_canonical_order_ignores_terms
           grants [] bound subject trace final (or_introl eq_refl)
           (witness_new_roots_granted grants) Hin).
Qed.

(** The same law with a claim: the grant list [[4]] of the request has one
    handle for each fingerprint. *)
Example witness_reroot_roundtrip_claimed :
  forall bound trace final,
    In (Bounded.Reached trace final)
      (witness_lookahead [] [mkLatentClaim [0] 4] bound
         (Multi.mkPar [Some (false, 2)] [])) ->
    witness_saturate [4] [] (Multi.view witness_reify witness_embed final) = inl final.
Proof.
  intros bound trace final Hin.
  assert (Hunambiguous :
    Multi.grants_unambiguous witness_handle_fingerprint
      (activation_grants [] [mkLatentClaim [0] 4])).
  { intros first second Hfirst Hsecond _.
    unfold activation_grants in Hfirst, Hsecond. cbn in Hfirst, Hsecond.
    destruct Hfirst as [Hfirst|[]]. destruct Hsecond as [Hsecond|[]].
    subst first second. reflexivity. }
  exact (reroot_roundtrip_dynamic witness_reify witness_inject witness_host_edges
           witness_flt_root witness_embed witness_accept witness_term_root
           witness_guest_edges witness_marker witness_position witness_handle_fingerprint
           Nat.eq_dec Nat.eq_dec witness_grant_live witness_data_occurrences
           witness_latent_occurrences
           witness_flt_root_embed witness_reify_holds_no_root
           witness_accepted_slot_accepts_again witness_guest_rewrite_accepts_again
           witness_inject_settles witness_host_edge_settles
           witness_canonical_insert_keeps_order witness_canonical_order_ignores_terms
           [] [mkLatentClaim [0] 4] bound (Multi.mkPar [Some (false, 2)] []) trace final
           (or_intror Hunambiguous) (witness_new_roots_granted _) Hin).
Qed.

Example witness_inert_root_is_ignored :
  forall (configuration : Multi.Configuration WitnessHost nat nat) next
         (prefix later : list nat),
    In 0 [0] /\
    fire (Fingerprint := nat) (HostError := unit) (GuestError := unit) witness_reify
      witness_accept witness_marker witness_position [0] configuration
      (DynamicHost (inl (next, prefix ++ 1 :: later))) =
    fire (Fingerprint := nat) (HostError := unit) (GuestError := unit) witness_reify
      witness_accept witness_marker witness_position [0] configuration
      (DynamicHost (inl (next, prefix ++ later))).
Proof.
  intros configuration next prefix later.
  exact (inert_activation_is_ignored (Fingerprint := nat) (HostError := unit)
           (GuestError := unit) witness_reify witness_accept witness_marker
           witness_position witness_inert_carries_request_grant [0] configuration next
           prefix 1 later 0 eq_refl).
Qed.

Print Assumptions forall2_reflexive.
Print Assumptions forall2_in_left.
Print Assumptions forall2_replace_nth_left.
Print Assumptions path_eqb_refl.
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
Print Assumptions activation_grants_without_claims.
Print Assumptions in_activation_grants.
Print Assumptions latent_claim_at_some.
Print Assumptions latent_claim_at_member.
Print Assumptions latent_claim_accepts_spec.
Print Assumptions first_refused_claim_none.
Print Assumptions in_unclaimed_fingerprints.
Print Assumptions inert_roots_check_none.
Print Assumptions inert_roots_check_without_claims.
Print Assumptions check_data_refuses_first.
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
Print Assumptions subject_refused_is_one_failure.
Print Assumptions inert_refusal_is_one_failure.
Print Assumptions data_root_needs_live_grant.
Print Assumptions unclaimed_latent_root_needs_live_grant.
Print Assumptions claimed_occurrence_is_inert.
Print Assumptions claimed_latent_root_is_inert.
Print Assumptions claimed_data_root_is_inert.
Print Assumptions refused_claim_refuses.
Print Assumptions misplaced_claim_refuses.
Print Assumptions claim_handles_are_checked.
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
Print Assumptions slot_grant_is_grant_or_claim.
Print Assumptions host_granted_initial.
Print Assumptions host_granted_step.
Print Assumptions reached_host_granted.
Print Assumptions inert_fingerprint_keeps_live_grant.
Print Assumptions reroot_of_settled.
Print Assumptions reroot_roundtrip_dynamic.
Print Assumptions continuation_law_dynamic.
Print Assumptions every_trace_dynamic.
Print Assumptions front_insert_breaks_rebuild.
Print Assumptions witness_entries_fingerprints.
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
Print Assumptions witness_inject_forges_no_fingerprint.
Print Assumptions witness_host_edge_forges_no_fingerprint.
Print Assumptions witness_new_roots_granted.
Print Assumptions witness_canonical_insert_keeps_order.
Print Assumptions witness_canonical_order_ignores_terms.
Print Assumptions witness_top_level_root_without_reduce.
Print Assumptions witness_inert_activation_continues.
Print Assumptions witness_activation_becomes_slot.
Print Assumptions witness_activation_without_grant_aborts.
Print Assumptions witness_data_root_without_grant_refuses.
Print Assumptions witness_data_root_with_dead_grant_refuses.
Print Assumptions witness_data_root_with_live_grant_runs.
Print Assumptions witness_unclaimed_latent_root_needs_grant.
Print Assumptions witness_inert_check_precedes_activation.
Print Assumptions witness_claimed_latent_root_is_inert.
Print Assumptions witness_claimed_data_root_is_inert.
Print Assumptions witness_claim_on_data_with_foreign_handle_refuses.
Print Assumptions witness_claim_with_foreign_handle_refuses.
Print Assumptions witness_claim_with_dead_handle_refuses.
Print Assumptions witness_misplaced_claim_refuses.
Print Assumptions witness_claim_paths_do_not_survive.
Print Assumptions witness_ambiguous_claims_break_reroot.
Print Assumptions forged_data_root_breaks_reroot.
Print Assumptions witness_granted_construction_into_datum.
Print Assumptions witness_slot_grant_in_request.
Print Assumptions witness_reroot_roundtrip.
Print Assumptions witness_reroot_roundtrip_claimed.
Print Assumptions witness_inert_root_is_ignored.
