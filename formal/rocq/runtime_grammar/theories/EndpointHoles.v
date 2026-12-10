(** * EndpointHoles: endpoint-typed holes and snapshot fills

    This file is the M0c model of design 25
    (docs/work-logs/f1r3lang-m1-takeover-20261209-25-multi-slot-holes-pathmap-design.md
    in the node checkout, sections 2.3, 3.3 and 3.6).  Revision r2 adds
    three decisions of the M1 takeover.  Each one applies a ruling or a FIPS
    text that already exists:
    - C2 (ruling 9290, design 25 section 3.6): the construction checks every
      fill for an unforgeable name before it converts any fill.
    - C5 (FLT FIPS 779): an inferred Foreign endpoint uses the unique
      applicable chain.
    - C6 (FLT FIPS 752-754): the capture conversion of a receive pattern
      mirrors the fill conversion, and every failure of it is a non-firing.

    ** Holes and fills

    A construction template has holes.  A hole has an own category, an
    endpoint and a conversion.  A fill is the term that goes into a hole.

    - Endpoint [Own] with conversion [Identity]: the fill is already a term
      of the own language.
    - Endpoint [Host endpoint] with conversion [Project name]: the fill is a
      host value.  One HostToGuest projection under the construction handle
      converts it.
    - Endpoint [Foreign grant category] with conversion
      [Chain first shared second]: the fill is a term of the language of the
      granted handle.  Two legs convert it with one budget: GuestToHost under
      the grant into the shared host endpoint, then HostToGuest under the
      construction handle.

    The record [HoleSpec] has no id field.  The position of a hole in the
    list is its id, because the fill-set check requires dense ids.  The
    field [hole_category] is the own category of the hole after the parse.
    A hole that is declared without a category gets the category that
    position-driven inference gives ([RuntimeTemplateHole] in
    grammar-core/src/runtime.rs).  This file models snapshot fills only: a
    fill converts once, at construction.  Live readings (PeekPort and
    Child) are the subject of RunningFills.v (model M0d).

    A hole that declares only its own category takes its endpoint from the
    kind of the fill ([infer_endpoint], ruling OQ1).  [convert_inferred_fill]
    converts such a fill.  Own uses the identity, and Host uses the unique
    applicable projection (FLT FIPS 779).  Foreign uses the unique
    applicable chain (decision C5): one first relation GuestToHost under the
    grant, one second relation HostToGuest under the construction handle,
    and a shared host endpoint for which the chain check holds.  When zero
    or more than one such pair applies, the fill aborts with [AbortSpec].

    ** Receive patterns

    A receive pattern captures subterms of the own language.  The capture
    conversion [capture_convert] mirrors [convert_fill] in the other
    direction (decision C6).  Own uses the identity.  Host uses one
    GuestToHost leg under the construction handle.  Foreign uses a
    GuestToHost leg under the construction handle into the shared endpoint,
    then a HostToGuest leg under the grant, with one budget.  The capture
    plan converts every captured subterm before it binds any, and every
    failure is a non-firing (FLT FIPS 752-754).

    ** Outcomes

    A projection run gives a family of results, each with its own receipt,
    or an undetermined run, or a refusal.  The policy UniqueValue selects a
    value only when the family is complete, nonempty and uniform: every
    output equals the first output.  All receipts of the family stay with
    the value.  An empty family is unmapped.  Exhaustion never becomes a
    conclusion.

    Owner ruling OQ3 (2026-12-09) classifies the failures.  A refusal, an
    undetermined run, an ambiguous family or an unforgeable name aborts the
    branch.  An unmapped value gives no edge.  Ruling 9290 refuses a fill
    that holds an unforgeable name with no condition, so the construction
    checks every fill before it converts any (decision C2).  A fill that
    holds a name aborts the construction even when an earlier fill is
    unmapped.

    ** Authority

    Owner ruling OQ1 (2026-12-09): a fingerprint selects one grant, and the
    root constructor of the fill gives the category.  A hole that names a
    grant is an explicit claim.  The fill must then carry the fingerprint of
    that grant and the named category.  Without a claim, [infer_endpoint]
    takes the endpoint from the kind of the fill.  It gives no endpoint for
    a fingerprint that two handles carry, so such a fill is refused.

    Owner ruling OQ6 (2026-12-09): for a value fill, the receipts of both
    legs of a chain are the checked evidence.  Interpolation without
    conversion stays M2, so a Foreign endpoint needs a chain.

    Owner ruling D9 (2026-12-08) applies.  The file states language
    semantics only.  The kernel, the installed images, the carrier domain of
    design 24, the name check, the parser, the fill-set check, the graft and
    the admission are section variables.  Two hypotheses constrain them: a
    named projection is a relation of its image, and a completed run never
    returns more budget than it got.

    ** Laws

    - [chain_well_formed_iff_shared_endpoint]: the chain check holds exactly
      when the output endpoint of the first leg is the input endpoint of the
      second leg, under one host signature and one codec profile.
    - [fill_accepted_iff_unique_complete]: a fill is accepted exactly when
      every leg that runs gives one uniform, complete, nonempty family.
      Design 25 calls this law fill_admitted_iff_unique_complete.  No
      identifier in this file contains the name of the banned tactic, so
      the model says accepted.
    - [chain_retains_both_receipts] and [chain_one_budget].
    - [fill_failure_aborts], [projection_failure_aborts],
      [named_output_aborts], [unmapped_fill_gives_no_edge] and
      [fill_outcome_cases]: ruling OQ3.
    - [mismatched_conversion_refused]: ruling OQ6.
    - [fill_holding_name_refused], [accepted_fill_holds_no_name] and
      [constructed_term_holds_no_name]: section 3.6 of design 25.  The last
      one has the explicit premise [GraftKeepsNoName]: the parser and the
      graft add no unforgeable name.
    - [out_of_domain_fill_refused] and [out_of_domain_middle_refused].
    - [fill_never_parses]: the construction depends on the parser only
      through its result on the template.
    - [pattern_conversion_non_firing] and [capture_plan_binds_every_capture]
      hold for every capture conversion.
    - [capture_conversion_non_firing], [accepted_capture_holds_no_name],
      [capture_host_one_projection], [capture_chain_retains_both_receipts],
      [capture_chain_one_budget] and [capture_convert_within_budget]:
      decision C6.
    - [construction_accepts_iff_every_fill_accepts],
      [construction_failure_aborts], [construction_unmapped_gives_no_edge],
      [construction_one_budget] and [constructed_fills_hold_no_name].  The
      failure laws have the premise that no fill holds a name.
    - [named_fill_aborts_construction] and [named_fill_construction_aborts]:
      decision C2.
    - [inferred_foreign_grant_unique], [two_grants_need_claim],
      [own_and_grant_need_claim], [inferred_own_iff], [inferred_host_iff],
      [inferred_foreign_iff], [inferred_none_iff] and
      [inferred_foreign_passes_grant_check]: ruling OQ1.
    - [applicable_chain_iff], [inferred_chain_selection_unique],
      [inferred_foreign_fill_uses_unique_chain] and
      [inferred_chain_not_unique_aborts]: decision C5. *)

From Stdlib Require Import List Lia PeanoNat Bool.
Import ListNotations.

(** The direction of a projection run. *)
Inductive Direction :=
| HostToGuest
| GuestToHost.

Lemma forallb_false_exists :
  forall (A : Type) (test : A -> bool) (items : list A),
    forallb test items = false -> exists item, In item items /\ test item = false.
Proof.
  intros A test items. induction items as [|item rest IH]; simpl; intros Hall.
  - discriminate Hall.
  - destruct (test item) eqn:Htest.
    + destruct (IH Hall) as (other & Hin & Hother).
      exists other. split; [right; exact Hin|exact Hother].
    + exists item. split; [left; reflexivity|exact Htest].
Qed.

(** The standard library has [existsb_exists] for a true result and no
    lemma for a false result, so this file states it. *)
Lemma existsb_false_iff_forall :
  forall (A : Type) (test : A -> bool) (items : list A),
    existsb test items = false <-> Forall (fun item => test item = false) items.
Proof.
  intros A test items. split.
  - intros Hnone. apply Forall_forall. intros item Hin.
    destruct (test item) eqn:Htest; [|reflexivity].
    exfalso.
    assert (Hsome : existsb test items = true).
    { apply existsb_exists. exists item. split; [exact Hin|exact Htest]. }
    rewrite Hnone in Hsome. discriminate Hsome.
  - intros Hall. destruct (existsb test items) eqn:Hsome; [|reflexivity].
    apply existsb_exists in Hsome as (item & Hin & Htest).
    rewrite Forall_forall in Hall. rewrite (Hall item Hin) in Htest. discriminate Htest.
Qed.

Section HoleFills.
  Context {Term Language Category HostEndpoint Handle Relation Receipt Signature Profile
           Fingerprint ProjectionName Template Skeleton : Type}.

  (** *** Decidable equality of language data *)
  Context (term_eq_dec : forall first second : Term, {first = second} + {first <> second})
          (language_eq_dec :
             forall first second : Language, {first = second} + {first <> second})
          (category_eq_dec :
             forall first second : Category, {first = second} + {first <> second})
          (endpoint_eq_dec :
             forall first second : HostEndpoint, {first = second} + {first <> second})
          (signature_eq_dec :
             forall first second : Signature, {first = second} + {first <> second})
          (profile_eq_dec :
             forall first second : Profile, {first = second} + {first <> second})
          (fingerprint_eq_dec :
             forall first second : Fingerprint, {first = second} + {first <> second}).

  (** *** Hole specifications *)

  Inductive Endpoint :=
  | Own
  | Host (endpoint : HostEndpoint)
  | Foreign (grant : nat) (category : Category).

  Inductive Conversion :=
  | Identity
  | Project (projection_name : option ProjectionName)
  | Chain (first_name : option ProjectionName) (shared : HostEndpoint)
          (second_name : option ProjectionName).

  Record HoleSpec := mkHoleSpec {
    hole_category : Category;
    hole_endpoint : Endpoint;
    hole_conversion : Conversion
  }.

  (** The two sides of a projection relation. *)
  Inductive Side :=
  | HostSide (endpoint : HostEndpoint)
  | GuestSide (language : Language) (category : Category).

  Definition side_eq_dec (first second : Side) : {first = second} + {first <> second}.
  Proof.
    destruct first as [endpoint|language category];
      destruct second as [endpoint'|language' category'].
    - destruct (endpoint_eq_dec endpoint endpoint') as [Hsame|Hdifferent].
      + left. rewrite Hsame. reflexivity.
      + right. intros Hside. apply Hdifferent. congruence.
    - right. discriminate.
    - right. discriminate.
    - destruct (language_eq_dec language language') as [Hlanguage|Hlanguage].
      + destruct (category_eq_dec category category') as [Hcategory|Hcategory].
        * left. rewrite Hlanguage, Hcategory. reflexivity.
        * right. intros Hside. apply Hcategory. congruence.
      + right. intros Hside. apply Hlanguage. congruence.
  Defined.

  (** *** Installed images

      A handle names an installed image.  [image_relations] lists the
      projection relations of the image.  [named_relation] finds a relation
      by its projection name.  A relation has an input side, an output side,
      and the host signature and codec profile that its image commits to. *)
  Context (handle_language : Handle -> Language)
          (handle_fingerprint : Handle -> Fingerprint)
          (image_relations : Handle -> list Relation)
          (named_relation : Handle -> ProjectionName -> option Relation)
          (relation_input relation_output : Relation -> Side)
          (relation_signature : Relation -> Signature)
          (relation_profile : Relation -> Profile).
  Context (named_relation_in_image :
             forall handle projection_name relation,
               named_relation handle projection_name = Some relation ->
               In relation (image_relations handle)).

  (** *** The kernel

      [run_projection handle direction relation input budget] runs one
      projection.  A completed run gives the original family of results:
      each output with its own receipt, and the budget that remains. *)
  Inductive ProjectionResult :=
  | Completed (family : list (Term * Receipt)) (remaining : nat)
  | Undetermined
  | ProjectionRefused.

  Context (run_projection : Handle -> Direction -> Relation -> Term -> nat -> ProjectionResult).
  Context (run_within_budget :
             forall handle direction relation input budget family remaining,
               run_projection handle direction relation input budget = Completed family remaining ->
               remaining <= budget).

  (** *** Checks on terms

      [holds_name term] is true when [term] holds an unforgeable name:
      GPrivate, GDeployId, GDeployerId or GSysAuthToken.  The reserved FLT
      tags are the only GPrivate values that guest terms may hold, so they
      do not count.  [in_carrier_domain endpoint term] is the carrier domain
      of design 24.  [reflected_root term] gives the fingerprint of the
      reflected tag and the category of the root constructor of a reflected
      FLT term.  [scalar_endpoint term] gives the host endpoint of a scalar
      fill (GString or GBool). *)
  Context (holds_name : Term -> bool)
          (in_carrier_domain : HostEndpoint -> Term -> bool)
          (reflected_root : Term -> option (Fingerprint * Category))
          (scalar_endpoint : Term -> option HostEndpoint).

  (** *** Construction

      [fill_set_ok] is the existing fill-set check.  [graft] splices the
      converted fills into the parsed template.  [admission_accepts own category
      value] is the existing admission of the owner and the category. *)
  Context (fill_set_ok : Skeleton -> list HoleSpec -> bool)
          (graft : Skeleton -> list Term -> Term)
          (admission_accepts : Handle -> Category -> Term -> bool).

  Definition own_side (own : Handle) (category : Category) : Side :=
    GuestSide (handle_language own) category.

  (** ** Selection of a relation *)

  Definition sides_match (relation : Relation) (input output : Side) : bool :=
    if side_eq_dec (relation_input relation) input
    then if side_eq_dec (relation_output relation) output then true else false
    else false.

  Lemma sides_match_true :
    forall relation input output,
      sides_match relation input output = true <->
      relation_input relation = input /\ relation_output relation = output.
  Proof.
    intros relation input output. unfold sides_match.
    destruct (side_eq_dec (relation_input relation) input) as [Hinput|Hinput].
    - destruct (side_eq_dec (relation_output relation) output) as [Houtput|Houtput].
      + split; intros _; [split; assumption|reflexivity].
      + split; intros Hmatch; [discriminate Hmatch|].
        destruct Hmatch as [_ Houtput']. contradiction.
    - split; intros Hmatch; [discriminate Hmatch|].
      destruct Hmatch as [Hinput' _]. contradiction.
  Qed.

  Definition applicable_relations (handle : Handle) (input output : Side) : list Relation :=
    filter (fun relation => sides_match relation input output) (image_relations handle).

  Lemma applicable_relations_in :
    forall handle input output relation,
      In relation (applicable_relations handle input output) <->
      In relation (image_relations handle) /\
      relation_input relation = input /\ relation_output relation = output.
  Proof.
    intros handle input output relation. unfold applicable_relations. rewrite filter_In. split.
    - intros [Hin Hmatch]. apply sides_match_true in Hmatch. split; [exact Hin|exact Hmatch].
    - intros [Hin Hsides]. split; [exact Hin|]. apply sides_match_true. exact Hsides.
  Qed.

  (** A named projection must have the requested sides.  Without a name,
      the selector takes the unique applicable relation (FLT FIPS 779). *)
  Definition select_relation (handle : Handle) (projection_name : option ProjectionName)
      (input output : Side) : option Relation :=
    match projection_name with
    | Some projection =>
        match named_relation handle projection with
        | Some relation => if sides_match relation input output then Some relation else None
        | None => None
        end
    | None =>
        match applicable_relations handle input output with
        | [relation] => Some relation
        | _ => None
        end
    end.

  Theorem selected_relation_in_image :
    forall handle projection_name input output relation,
      select_relation handle projection_name input output = Some relation ->
      In relation (image_relations handle) /\
      relation_input relation = input /\ relation_output relation = output.
  Proof.
    intros handle projection_name input output relation Hselect. unfold select_relation in Hselect.
    destruct projection_name as [projection|].
    - destruct (named_relation handle projection) as [named|] eqn:Hnamed; [|discriminate Hselect].
      destruct (sides_match named input output) eqn:Hmatch; [|discriminate Hselect].
      injection Hselect as <-.
      split; [exact (named_relation_in_image handle projection named Hnamed)|].
      apply sides_match_true. exact Hmatch.
    - destruct (applicable_relations handle input output) as [|only [|other rest]] eqn:Happlicable;
        try discriminate Hselect.
      injection Hselect as <-.
      apply applicable_relations_in. rewrite Happlicable. left. reflexivity.
  Qed.

  Theorem unnamed_selection_unique :
    forall handle input output relation,
      select_relation handle None input output = Some relation <->
      applicable_relations handle input output = [relation].
  Proof.
    intros handle input output relation. unfold select_relation. split.
    - intros Hselect.
      destruct (applicable_relations handle input output) as [|only [|other rest]] eqn:Happlicable;
        try discriminate Hselect.
      injection Hselect as <-. reflexivity.
    - intros Happlicable. rewrite Happlicable. reflexivity.
  Qed.

  (** ** The grant check of ruling OQ1 *)

  Definition grant_matches (foreign : Handle) (category : Category) (fill : Term) : bool :=
    match reflected_root fill with
    | Some (fingerprint, root_category) =>
        if fingerprint_eq_dec fingerprint (handle_fingerprint foreign)
        then if category_eq_dec root_category category then true else false
        else false
    | None => false
    end.

  Lemma grant_matches_true :
    forall foreign category fill,
      grant_matches foreign category fill = true <->
      reflected_root fill = Some (handle_fingerprint foreign, category).
  Proof.
    intros foreign category fill. unfold grant_matches.
    destruct (reflected_root fill) as [[fingerprint root_category]|] eqn:Hroot.
    - destruct (fingerprint_eq_dec fingerprint (handle_fingerprint foreign))
        as [Hfingerprint|Hfingerprint].
      + destruct (category_eq_dec root_category category) as [Hcategory|Hcategory].
        * split; intros _; [rewrite Hfingerprint, Hcategory; reflexivity|reflexivity].
        * split; intros Hmatch; [discriminate Hmatch|].
          exfalso. apply Hcategory. congruence.
      + split; intros Hmatch; [discriminate Hmatch|].
        exfalso. apply Hfingerprint. congruence.
    - split; intros Hmatch; discriminate Hmatch.
  Qed.

  (** ** The chain check *)

  Definition chain_check (first second : Relation) : bool :=
    match relation_output first, relation_input second with
    | HostSide output, HostSide input =>
        if endpoint_eq_dec output input
        then if signature_eq_dec (relation_signature first) (relation_signature second)
             then if profile_eq_dec (relation_profile first) (relation_profile second)
                  then true else false
             else false
        else false
    | _, _ => false
    end.

  Definition ChainWellFormed (first second : Relation) : Prop :=
    (exists shared,
       relation_output first = HostSide shared /\ relation_input second = HostSide shared) /\
    relation_signature first = relation_signature second /\
    relation_profile first = relation_profile second.

  (** Design 25 section 2.3, [chain_well_formed_iff_shared_endpoint]: the
      output endpoint of the first leg equals the input endpoint of the
      second leg, under one committed host signature and codec profile. *)
  Theorem chain_well_formed_iff_shared_endpoint :
    forall first second, chain_check first second = true <-> ChainWellFormed first second.
  Proof.
    intros first second. unfold chain_check, ChainWellFormed.
    destruct (relation_output first) as [output|output_language output_category] eqn:Houtput;
      destruct (relation_input second) as [input|input_language input_category] eqn:Hinput.
    - destruct (endpoint_eq_dec output input) as [Hendpoint|Hendpoint].
      + destruct (signature_eq_dec (relation_signature first) (relation_signature second))
          as [Hsignature|Hsignature].
        * destruct (profile_eq_dec (relation_profile first) (relation_profile second))
            as [Hprofile|Hprofile].
          -- split; intros _; [|reflexivity].
             split; [exists output; split; [reflexivity|rewrite Hendpoint; reflexivity]|].
             split; [exact Hsignature|exact Hprofile].
          -- split; intros Hcheck; [discriminate Hcheck|].
             destruct Hcheck as (_ & _ & Hprofile'). contradiction.
        * split; intros Hcheck; [discriminate Hcheck|].
          destruct Hcheck as (_ & Hsignature' & _). contradiction.
      + split; intros Hcheck; [discriminate Hcheck|].
        destruct Hcheck as ((shared & Hout & Hin) & _). exfalso. apply Hendpoint. congruence.
    - split; intros Hcheck; [discriminate Hcheck|].
      destruct Hcheck as ((shared & Hout & Hin) & _). discriminate Hin.
    - split; intros Hcheck; [discriminate Hcheck|].
      destruct Hcheck as ((shared & Hout & Hin) & _). discriminate Hout.
    - split; intros Hcheck; [discriminate Hcheck|].
      destruct Hcheck as ((shared & Hout & Hin) & _). discriminate Hout.
  Qed.

  (** ** Projection legs *)

  Inductive AbortReason :=
  | AbortUnforgeableName
  | AbortOutOfDomain
  | AbortNoRelation
  | AbortGrant
  | AbortSignatureMismatch
  | AbortSpec
  | AbortRefused
  | AbortUndetermined
  | AbortAmbiguous
  | AbortTemplate
  | AbortFillSet
  | AbortAdmission.

  Inductive LegOutcome :=
  | LegSelected (value : Term) (receipts : list Receipt) (remaining : nat)
  | LegUnmapped
  | LegAborts (reason : AbortReason).

  Definition term_eqb (first second : Term) : bool :=
    if term_eq_dec first second then true else false.

  (** The policy UniqueValue on a completed family. *)
  Definition unique_value (family : list (Term * Receipt)) (remaining : nat) : LegOutcome :=
    match family with
    | [] => LegUnmapped
    | (first, receipt) :: rest =>
        if forallb (fun entry => term_eqb (fst entry) first) rest
        then LegSelected first (receipt :: map snd rest) remaining
        else LegAborts AbortAmbiguous
    end.

  Definition run_leg (handle : Handle) (direction : Direction) (relation : Relation)
      (input : Term) (budget : nat) : LegOutcome :=
    match run_projection handle direction relation input budget with
    | Completed family remaining => unique_value family remaining
    | Undetermined => LegAborts AbortUndetermined
    | ProjectionRefused => LegAborts AbortRefused
    end.

  (** One uniform, complete, nonempty family selects [value]. *)
  Definition UniformComplete (handle : Handle) (direction : Direction) (relation : Relation)
      (input : Term) (budget : nat) (value : Term) (receipts : list Receipt) (remaining : nat)
      : Prop :=
    exists family,
      run_projection handle direction relation input budget = Completed family remaining /\
      family <> [] /\
      Forall (fun entry => fst entry = value) family /\
      receipts = map snd family.

  Definition Ambiguous (family : list (Term * Receipt)) : Prop :=
    exists one other, In one family /\ In other family /\ fst one <> fst other.

  Lemma uniform_rest_iff :
    forall (rest : list (Term * Receipt)) value,
      forallb (fun entry => term_eqb (fst entry) value) rest = true <->
      Forall (fun entry => fst entry = value) rest.
  Proof.
    intros rest value. rewrite forallb_forall, Forall_forall. split.
    - intros Hall entry Hin. specialize (Hall entry Hin). unfold term_eqb in Hall.
      destruct (term_eq_dec (fst entry) value) as [Hsame|Hdifferent];
        [exact Hsame|discriminate Hall].
    - intros Hall entry Hin. unfold term_eqb.
      destruct (term_eq_dec (fst entry) value) as [Hsame|Hdifferent]; [reflexivity|].
      exfalso. exact (Hdifferent (Hall entry Hin)).
  Qed.

  Lemma run_leg_selected_iff :
    forall handle direction relation input budget value receipts remaining,
      run_leg handle direction relation input budget = LegSelected value receipts remaining <->
      UniformComplete handle direction relation input budget value receipts remaining.
  Proof.
    intros handle direction relation input budget value receipts remaining.
    unfold run_leg, UniformComplete.
    destruct (run_projection handle direction relation input budget)
      as [family left_over| |] eqn:Hrun.
    - split.
      + intros Hselected. exists family. unfold unique_value in Hselected.
        destruct family as [|[first receipt] rest]; cbn beta iota in Hselected;
          [discriminate Hselected|].
        destruct (forallb (fun entry => term_eqb (fst entry) first) rest) eqn:Hall;
          [|discriminate Hselected].
        injection Hselected as <- <- <-.
        split; [reflexivity|]. split; [discriminate|]. split; [|reflexivity].
        apply Forall_cons_iff. split; [reflexivity|]. apply uniform_rest_iff. exact Hall.
      + intros (family' & Hsame & Hnonempty & Huniform & ->).
        injection Hsame as <- <-.
        destruct family as [|[first receipt] rest]; [exfalso; apply Hnonempty; reflexivity|].
        apply Forall_cons_iff in Huniform as [Hfirst Hrest]. simpl in Hfirst. subst first.
        assert (Hall : forallb (fun entry => term_eqb (fst entry) value) rest = true).
        { apply uniform_rest_iff. exact Hrest. }
        unfold unique_value. cbn beta iota. rewrite Hall. reflexivity.
    - split; [intros Hselected; discriminate Hselected|].
      intros (family & Hsame & _). discriminate Hsame.
    - split; [intros Hselected; discriminate Hselected|].
      intros (family & Hsame & _). discriminate Hsame.
  Qed.

  Lemma run_leg_unmapped_iff :
    forall handle direction relation input budget,
      run_leg handle direction relation input budget = LegUnmapped <->
      exists remaining,
        run_projection handle direction relation input budget = Completed [] remaining.
  Proof.
    intros handle direction relation input budget. unfold run_leg.
    destruct (run_projection handle direction relation input budget)
      as [family remaining| |] eqn:Hrun.
    - unfold unique_value. destruct family as [|[first receipt] rest]; cbn beta iota.
      + split; intros _; [exists remaining; reflexivity|reflexivity].
      + split.
        * destruct (forallb (fun entry => term_eqb (fst entry) first) rest);
            intros Hunmapped; discriminate Hunmapped.
        * intros (remaining' & Hsame). discriminate Hsame.
    - split; [intros Hunmapped; discriminate Hunmapped|].
      intros (remaining & Hsame). discriminate Hsame.
    - split; [intros Hunmapped; discriminate Hunmapped|].
      intros (remaining & Hsame). discriminate Hsame.
  Qed.

  (** Ruling OQ3 at one leg: a refusal, an undetermined run or an
      ambiguous family aborts, and nothing else does. *)
  Lemma run_leg_aborts_iff :
    forall handle direction relation input budget reason,
      run_leg handle direction relation input budget = LegAborts reason <->
      (run_projection handle direction relation input budget = ProjectionRefused /\
       reason = AbortRefused) \/
      (run_projection handle direction relation input budget = Undetermined /\
       reason = AbortUndetermined) \/
      (reason = AbortAmbiguous /\
       exists family remaining,
         run_projection handle direction relation input budget = Completed family remaining /\
         Ambiguous family).
  Proof.
    intros handle direction relation input budget reason. unfold run_leg.
    destruct (run_projection handle direction relation input budget)
      as [family remaining| |] eqn:Hrun.
    - unfold unique_value. destruct family as [|[first receipt] rest]; cbn beta iota.
      + split.
        * intros Habort. discriminate Habort.
        * intros [(Hsame & _)|[(Hsame & _)|(_ & family & remaining' & Hsame & Hambiguous)]];
            [discriminate Hsame|discriminate Hsame|].
          injection Hsame as <- _.
          destruct Hambiguous as (one & other & Hone & _). destruct Hone.
      + destruct (forallb (fun entry => term_eqb (fst entry) first) rest) eqn:Hall.
        * split.
          -- intros Habort. discriminate Habort.
          -- intros [(Hsame & _)|[(Hsame & _)|(_ & family & remaining' & Hsame & Hambiguous)]];
               [discriminate Hsame|discriminate Hsame|].
             injection Hsame as <- _. exfalso.
             destruct Hambiguous as (one & other & Hone & Hother & Hdifferent).
             apply uniform_rest_iff in Hall. rewrite Forall_forall in Hall.
             assert (Hfamily : forall entry, In entry ((first, receipt) :: rest) -> fst entry = first).
             { intros entry [Hhere|Hin]; [rewrite <- Hhere; reflexivity|exact (Hall entry Hin)]. }
             apply Hdifferent. rewrite (Hfamily one Hone), (Hfamily other Hother). reflexivity.
        * split.
          -- intros Habort. injection Habort as <-. right. right. split; [reflexivity|].
             exists ((first, receipt) :: rest), remaining. split; [reflexivity|].
             destruct (forallb_false_exists _ _ rest Hall) as (other & Hin & Hother).
             exists (first, receipt), other.
             split; [left; reflexivity|]. split; [right; exact Hin|].
             simpl. intros Hsame. unfold term_eqb in Hother.
             destruct (term_eq_dec (fst other) first) as [Hequal|Hequal];
               [discriminate Hother|].
             apply Hequal. symmetry. exact Hsame.
          -- intros [(Hsame & _)|[(Hsame & _)|(Hreason & _)]];
               [discriminate Hsame|discriminate Hsame|rewrite Hreason; reflexivity].
    - split.
      + intros Habort. injection Habort as <-. right. left. split; reflexivity.
      + intros [(Hsame & _)|[(_ & Hreason)|(_ & family & remaining & Hsame & _)]];
          [discriminate Hsame|rewrite Hreason; reflexivity|discriminate Hsame].
    - split.
      + intros Habort. injection Habort as <-. left. split; reflexivity.
      + intros [(_ & Hreason)|[(Hsame & _)|(_ & family & remaining & Hsame & _)]];
          [rewrite Hreason; reflexivity|discriminate Hsame|discriminate Hsame].
  Qed.

  Lemma uniform_complete_within_budget :
    forall handle direction relation input budget value receipts remaining,
      UniformComplete handle direction relation input budget value receipts remaining ->
      remaining <= budget.
  Proof.
    intros handle direction relation input budget value receipts remaining (family & Hrun & _).
    exact (run_within_budget handle direction relation input budget family remaining Hrun).
  Qed.

  (** ** Conversion of one fill *)

  Inductive FillOutcome :=
  | FillAccepted (value : Term) (receipts : list (list Receipt)) (remaining : nat)
  | FillNoEdge
  | FillAborts (reason : AbortReason).

  (** Close the last leg: the converted value must hold no unforgeable
      name.  [wrap] places the receipts of this leg after those of the
      earlier legs. *)
  Definition close_leg (outcome : LegOutcome) (wrap : list Receipt -> list (list Receipt))
      : FillOutcome :=
    match outcome with
    | LegSelected value receipts remaining =>
        if holds_name value then FillAborts AbortUnforgeableName
        else FillAccepted value (wrap receipts) remaining
    | LegUnmapped => FillNoEdge
    | LegAborts reason => FillAborts reason
    end.

  (** A Host fill: one HostToGuest projection under the construction
      handle. *)
  Definition host_fill (own : Handle) (budget : nat) (category : Category)
      (endpoint : HostEndpoint) (projection_name : option ProjectionName) (fill : Term)
      : FillOutcome :=
    if in_carrier_domain endpoint fill then
      match select_relation own projection_name (HostSide endpoint) (own_side own category) with
      | Some relation =>
          close_leg (run_leg own HostToGuest relation fill budget) (fun receipts => [receipts])
      | None => FillAborts AbortNoRelation
      end
    else FillAborts AbortOutOfDomain.

  (** The two legs of a chain with one budget: a GuestToHost leg under
      [guest_to_host_handle] into the shared endpoint, then a HostToGuest
      leg under [host_to_guest_handle].  The second leg starts with the
      budget that the first leg leaves.  A fill chain runs its first leg
      under the grant and its second leg under the construction handle.  A
      capture chain (decision C6) runs them with the two handles the other
      way round. *)
  Definition chain_legs (host_to_guest_handle guest_to_host_handle : Handle)
      (shared : HostEndpoint) (first second : Relation) (fill : Term) (budget : nat)
      : FillOutcome :=
    match run_leg guest_to_host_handle GuestToHost first fill budget with
    | LegSelected middle first_receipts middle_budget =>
        if holds_name middle then FillAborts AbortUnforgeableName
        else if in_carrier_domain shared middle
        then close_leg (run_leg host_to_guest_handle HostToGuest second middle middle_budget)
               (fun receipts => [first_receipts; receipts])
        else FillAborts AbortOutOfDomain
    | LegUnmapped => FillNoEdge
    | LegAborts reason => FillAborts reason
    end.

  (** A Foreign fill: the grant check of ruling OQ1, the selection of both
      relations and the chain check, then the two legs. *)
  Definition foreign_fill (own : Handle) (grants : list Handle) (budget : nat)
      (category : Category) (grant : nat) (foreign_category : Category)
      (first_name : option ProjectionName) (shared : HostEndpoint)
      (second_name : option ProjectionName) (fill : Term) : FillOutcome :=
    match nth_error grants grant with
    | None => FillAborts AbortGrant
    | Some foreign =>
        if grant_matches foreign foreign_category fill then
          match select_relation foreign first_name
                  (GuestSide (handle_language foreign) foreign_category) (HostSide shared) with
          | None => FillAborts AbortNoRelation
          | Some first =>
              match select_relation own second_name (HostSide shared) (own_side own category) with
              | None => FillAborts AbortNoRelation
              | Some second =>
                  if chain_check first second
                  then chain_legs own foreign shared first second fill budget
                  else FillAborts AbortSignatureMismatch
              end
          end
        else FillAborts AbortGrant
    end.

  (** Step 2 of the construction for one fill.  A fill that holds an
      unforgeable name is refused first (section 3.6).  The endpoint and the
      conversion must agree. *)
  Definition convert_fill (own : Handle) (grants : list Handle) (budget : nat) (hole : HoleSpec)
      (fill : Term) : FillOutcome :=
    if holds_name fill then FillAborts AbortUnforgeableName
    else
      match hole_endpoint hole with
      | Own =>
          match hole_conversion hole with
          | Identity => FillAccepted fill [] budget
          | _ => FillAborts AbortSpec
          end
      | Host endpoint =>
          match hole_conversion hole with
          | Project projection_name =>
              host_fill own budget (hole_category hole) endpoint projection_name fill
          | _ => FillAborts AbortSpec
          end
      | Foreign grant foreign_category =>
          match hole_conversion hole with
          | Chain first_name shared second_name =>
              foreign_fill own grants budget (hole_category hole) grant foreign_category
                first_name shared second_name fill
          | _ => FillAborts AbortSpec
          end
      end.

  (** *** Computation lemmas *)

  Lemma convert_fill_host :
    forall own grants budget hole fill endpoint projection_name,
      holds_name fill = false ->
      hole_endpoint hole = Host endpoint ->
      hole_conversion hole = Project projection_name ->
      convert_fill own grants budget hole fill =
        host_fill own budget (hole_category hole) endpoint projection_name fill.
  Proof.
    intros own grants budget hole fill endpoint projection_name Hname Hendpoint Hconversion.
    unfold convert_fill. rewrite Hname, Hendpoint, Hconversion. reflexivity.
  Qed.

  Lemma convert_fill_chain :
    forall own grants budget hole fill grant foreign_category first_name shared second_name,
      holds_name fill = false ->
      hole_endpoint hole = Foreign grant foreign_category ->
      hole_conversion hole = Chain first_name shared second_name ->
      convert_fill own grants budget hole fill =
        foreign_fill own grants budget (hole_category hole) grant foreign_category
          first_name shared second_name fill.
  Proof.
    intros own grants budget hole fill grant foreign_category first_name shared second_name
           Hname Hendpoint Hconversion.
    unfold convert_fill. rewrite Hname, Hendpoint, Hconversion. reflexivity.
  Qed.

  Lemma host_fill_selected :
    forall own budget category endpoint projection_name fill relation,
      in_carrier_domain endpoint fill = true ->
      select_relation own projection_name (HostSide endpoint) (own_side own category) =
        Some relation ->
      host_fill own budget category endpoint projection_name fill =
        close_leg (run_leg own HostToGuest relation fill budget) (fun receipts => [receipts]).
  Proof.
    intros own budget category endpoint projection_name fill relation Hdomain Hselect.
    unfold host_fill. rewrite Hdomain, Hselect. reflexivity.
  Qed.

  Lemma foreign_fill_selected :
    forall own grants budget category grant foreign_category first_name shared second_name fill
           foreign first second,
      nth_error grants grant = Some foreign ->
      grant_matches foreign foreign_category fill = true ->
      select_relation foreign first_name
        (GuestSide (handle_language foreign) foreign_category) (HostSide shared) = Some first ->
      select_relation own second_name (HostSide shared) (own_side own category) = Some second ->
      chain_check first second = true ->
      foreign_fill own grants budget category grant foreign_category first_name shared
        second_name fill =
        chain_legs own foreign shared first second fill budget.
  Proof.
    intros own grants budget category grant foreign_category first_name shared second_name fill
           foreign first second Hgrant Hmatches Hfirst Hsecond Hcheck.
    unfold foreign_fill. rewrite Hgrant. cbn beta iota.
    rewrite Hmatches, Hfirst, Hsecond. cbn beta iota. rewrite Hcheck. reflexivity.
  Qed.

  Lemma chain_legs_selected :
    forall own foreign shared first second fill budget middle first_receipts middle_budget,
      run_leg foreign GuestToHost first fill budget =
        LegSelected middle first_receipts middle_budget ->
      holds_name middle = false ->
      in_carrier_domain shared middle = true ->
      chain_legs own foreign shared first second fill budget =
        close_leg (run_leg own HostToGuest second middle middle_budget)
          (fun receipts => [first_receipts; receipts]).
  Proof.
    intros own foreign shared first second fill budget middle first_receipts middle_budget
           Hleg Hmiddle_name Hmiddle_domain.
    unfold chain_legs. rewrite Hleg. cbn beta iota.
    rewrite Hmiddle_name, Hmiddle_domain. reflexivity.
  Qed.

  Lemma close_leg_selected :
    forall outcome wrap value receipts remaining,
      outcome = LegSelected value receipts remaining ->
      holds_name value = false ->
      close_leg outcome wrap = FillAccepted value (wrap receipts) remaining.
  Proof.
    intros outcome wrap value receipts remaining -> Hname.
    unfold close_leg. cbn beta iota. rewrite Hname. reflexivity.
  Qed.

  (** ** Admission of one fill *)

  (** The conditions under which a fill is accepted, stated without the
      conversion function. *)
  Inductive FillAccepts (own : Handle) (grants : list Handle) (budget : nat) (hole : HoleSpec)
      (fill : Term) : Term -> list (list Receipt) -> nat -> Prop :=
  | own_fill_accepts :
      holds_name fill = false ->
      hole_endpoint hole = Own ->
      hole_conversion hole = Identity ->
      FillAccepts own grants budget hole fill fill [] budget
  | host_fill_accepts : forall endpoint projection_name relation value receipts remaining,
      holds_name fill = false ->
      hole_endpoint hole = Host endpoint ->
      hole_conversion hole = Project projection_name ->
      in_carrier_domain endpoint fill = true ->
      select_relation own projection_name (HostSide endpoint) (own_side own (hole_category hole))
        = Some relation ->
      UniformComplete own HostToGuest relation fill budget value receipts remaining ->
      holds_name value = false ->
      FillAccepts own grants budget hole fill value [receipts] remaining
  | chain_fill_accepts : forall grant foreign_category first_name shared second_name foreign first
                               second middle first_receipts middle_budget value second_receipts
                               remaining,
      holds_name fill = false ->
      hole_endpoint hole = Foreign grant foreign_category ->
      hole_conversion hole = Chain first_name shared second_name ->
      nth_error grants grant = Some foreign ->
      grant_matches foreign foreign_category fill = true ->
      select_relation foreign first_name (GuestSide (handle_language foreign) foreign_category)
        (HostSide shared) = Some first ->
      select_relation own second_name (HostSide shared) (own_side own (hole_category hole))
        = Some second ->
      chain_check first second = true ->
      UniformComplete foreign GuestToHost first fill budget middle first_receipts middle_budget ->
      holds_name middle = false ->
      in_carrier_domain shared middle = true ->
      UniformComplete own HostToGuest second middle middle_budget value second_receipts remaining ->
      holds_name value = false ->
      FillAccepts own grants budget hole fill value [first_receipts; second_receipts] remaining.

  (** Design 25 section 2.3, [fill_accepted_iff_unique_complete]: a fill is
      accepted exactly when every leg that runs gives one uniform, complete,
      nonempty family, and every check passes. *)
  Theorem fill_accepted_iff_unique_complete :
    forall own grants budget hole fill value receipts remaining,
      convert_fill own grants budget hole fill = FillAccepted value receipts remaining <->
      FillAccepts own grants budget hole fill value receipts remaining.
  Proof.
    intros own grants budget hole fill value receipts remaining. split.
    - intros Hconvert. unfold convert_fill in Hconvert.
      destruct (holds_name fill) eqn:Hname; cbn beta iota in Hconvert; [discriminate Hconvert|].
      destruct (hole_endpoint hole) as [|endpoint|grant foreign_category] eqn:Hendpoint;
        destruct (hole_conversion hole) as [|projection_name|first_name shared second_name]
          eqn:Hconversion;
        cbn beta iota in Hconvert; try discriminate Hconvert.
      + injection Hconvert as <- <- <-. apply own_fill_accepts; assumption.
      + unfold host_fill in Hconvert.
        destruct (in_carrier_domain endpoint fill) eqn:Hdomain; cbn beta iota in Hconvert;
          [|discriminate Hconvert].
        destruct (select_relation own projection_name (HostSide endpoint)
                    (own_side own (hole_category hole))) as [relation|] eqn:Hselect;
          cbn beta iota in Hconvert; [|discriminate Hconvert].
        unfold close_leg in Hconvert.
        destruct (run_leg own HostToGuest relation fill budget)
          as [selected leg_receipts leg_remaining| |reason] eqn:Hleg;
          cbn beta iota in Hconvert; try discriminate Hconvert.
        destruct (holds_name selected) eqn:Hselected_name; cbn beta iota in Hconvert;
          [discriminate Hconvert|].
        injection Hconvert as <- <- <-.
        eapply host_fill_accepts; try eassumption.
        apply run_leg_selected_iff. exact Hleg.
      + unfold foreign_fill in Hconvert.
        destruct (nth_error grants grant) as [foreign|] eqn:Hgrant; cbn beta iota in Hconvert;
          [|discriminate Hconvert].
        destruct (grant_matches foreign foreign_category fill) eqn:Hmatches;
          cbn beta iota in Hconvert; [|discriminate Hconvert].
        destruct (select_relation foreign first_name
                    (GuestSide (handle_language foreign) foreign_category) (HostSide shared))
          as [first|] eqn:Hfirst; cbn beta iota in Hconvert; [|discriminate Hconvert].
        destruct (select_relation own second_name (HostSide shared)
                    (own_side own (hole_category hole))) as [second|] eqn:Hsecond;
          cbn beta iota in Hconvert; [|discriminate Hconvert].
        destruct (chain_check first second) eqn:Hcheck; cbn beta iota in Hconvert;
          [|discriminate Hconvert].
        unfold chain_legs in Hconvert.
        destruct (run_leg foreign GuestToHost first fill budget)
          as [middle first_receipts middle_budget| |reason] eqn:Hfirst_leg;
          cbn beta iota in Hconvert; try discriminate Hconvert.
        destruct (holds_name middle) eqn:Hmiddle_name; cbn beta iota in Hconvert;
          [discriminate Hconvert|].
        destruct (in_carrier_domain shared middle) eqn:Hmiddle_domain; cbn beta iota in Hconvert;
          [|discriminate Hconvert].
        unfold close_leg in Hconvert.
        destruct (run_leg own HostToGuest second middle middle_budget)
          as [selected second_receipts final| |reason] eqn:Hsecond_leg;
          cbn beta iota in Hconvert; try discriminate Hconvert.
        destruct (holds_name selected) eqn:Hselected_name; cbn beta iota in Hconvert;
          [discriminate Hconvert|].
        injection Hconvert as <- <- <-.
        apply (chain_fill_accepts own grants budget hole fill grant foreign_category first_name
                 shared second_name foreign first second middle first_receipts middle_budget
                 selected second_receipts final); try assumption.
        * apply run_leg_selected_iff. exact Hfirst_leg.
        * apply run_leg_selected_iff. exact Hsecond_leg.
    - intros Haccepts.
      destruct Haccepts as
        [Hname Hendpoint Hconversion
        |endpoint projection_name relation value' receipts' remaining'
         Hname Hendpoint Hconversion Hdomain Hselect Huniform Hvalue_name
        |grant foreign_category first_name shared second_name foreign first second
         middle first_receipts middle_budget value' second_receipts remaining'
         Hname Hendpoint Hconversion Hgrant Hmatches Hfirst Hsecond Hcheck
         Hfirst_uniform Hmiddle_name Hmiddle_domain Hsecond_uniform Hvalue_name].
      + unfold convert_fill. rewrite Hname, Hendpoint, Hconversion. reflexivity.
      + rewrite (convert_fill_host own grants budget hole fill endpoint projection_name
                   Hname Hendpoint Hconversion),
                (host_fill_selected own budget (hole_category hole) endpoint projection_name fill
                   relation Hdomain Hselect).
        apply (close_leg_selected _ (fun receipts => [receipts]) value' receipts' remaining');
          [|exact Hvalue_name].
        apply run_leg_selected_iff. exact Huniform.
      + rewrite (convert_fill_chain own grants budget hole fill grant foreign_category first_name
                   shared second_name Hname Hendpoint Hconversion),
                (foreign_fill_selected own grants budget (hole_category hole) grant foreign_category
                   first_name shared second_name fill foreign first second
                   Hgrant Hmatches Hfirst Hsecond Hcheck).
        apply run_leg_selected_iff in Hfirst_uniform.
        rewrite (chain_legs_selected own foreign shared first second fill budget middle
                   first_receipts middle_budget Hfirst_uniform Hmiddle_name Hmiddle_domain).
        apply (close_leg_selected _ (fun receipts => [first_receipts; receipts]) value'
                 second_receipts remaining'); [|exact Hvalue_name].
        apply run_leg_selected_iff. exact Hsecond_uniform.
  Qed.

  (** Section 3.6: a fill that holds an unforgeable name is refused at
      construction, whatever its endpoint. *)
  Theorem fill_holding_name_refused :
    forall own grants budget hole fill,
      holds_name fill = true ->
      convert_fill own grants budget hole fill = FillAborts AbortUnforgeableName.
  Proof.
    intros own grants budget hole fill Hname. unfold convert_fill. rewrite Hname. reflexivity.
  Qed.

  (** The endpoint and the conversion of a hole agree: Own with Identity,
      Host with Project, Foreign with Chain. *)
  Definition ConversionAgrees (hole : HoleSpec) : Prop :=
    (hole_endpoint hole = Own /\ hole_conversion hole = Identity) \/
    (exists endpoint projection_name,
       hole_endpoint hole = Host endpoint /\ hole_conversion hole = Project projection_name) \/
    (exists grant foreign_category first_name shared second_name,
       hole_endpoint hole = Foreign grant foreign_category /\
       hole_conversion hole = Chain first_name shared second_name).

  (** Any other pair is refused.  In particular, a Foreign fill without a
      chain would be interpolation without conversion, which stays M2
      (ruling OQ6). *)
  Theorem mismatched_conversion_refused :
    forall own grants budget hole fill,
      holds_name fill = false ->
      ~ ConversionAgrees hole ->
      convert_fill own grants budget hole fill = FillAborts AbortSpec.
  Proof.
    intros own grants budget hole fill Hname Hdisagree. unfold convert_fill. rewrite Hname.
    cbn beta iota.
    destruct (hole_endpoint hole) as [|endpoint|grant foreign_category] eqn:Hendpoint;
      destruct (hole_conversion hole) as [|projection_name|first_name shared second_name]
        eqn:Hconversion; try reflexivity; exfalso; apply Hdisagree.
    - left. split; assumption.
    - right. left. exists endpoint, projection_name. split; assumption.
    - right. right. exists grant, foreign_category, first_name, shared, second_name.
      split; assumption.
  Qed.

  (** Section 3.6: neither an accepted fill nor its converted value holds an
      unforgeable name. *)
  Theorem accepted_fill_holds_no_name :
    forall own grants budget hole fill value receipts remaining,
      convert_fill own grants budget hole fill = FillAccepted value receipts remaining ->
      holds_name fill = false /\ holds_name value = false.
  Proof.
    intros own grants budget hole fill value receipts remaining Hconvert.
    apply fill_accepted_iff_unique_complete in Hconvert.
    destruct Hconvert; split; assumption.
  Qed.

  Theorem convert_fill_within_budget :
    forall own grants budget hole fill value receipts remaining,
      convert_fill own grants budget hole fill = FillAccepted value receipts remaining ->
      remaining <= budget.
  Proof.
    intros own grants budget hole fill value receipts remaining Hconvert.
    apply fill_accepted_iff_unique_complete in Hconvert.
    destruct Hconvert as
      [Hname Hendpoint Hconversion
      |endpoint projection_name relation value' receipts' remaining'
       Hname Hendpoint Hconversion Hdomain Hselect Huniform Hvalue_name
      |grant foreign_category first_name shared second_name foreign first second
       middle first_receipts middle_budget value' second_receipts remaining'
       Hname Hendpoint Hconversion Hgrant Hmatches Hfirst Hsecond Hcheck
       Hfirst_uniform Hmiddle_name Hmiddle_domain Hsecond_uniform Hvalue_name].
    - lia.
    - exact (uniform_complete_within_budget _ _ _ _ _ _ _ _ Huniform).
    - pose proof (uniform_complete_within_budget _ _ _ _ _ _ _ _ Hfirst_uniform).
      pose proof (uniform_complete_within_budget _ _ _ _ _ _ _ _ Hsecond_uniform). lia.
  Qed.

  (** A Host fill is one HostToGuest projection under the construction
      handle, with a relation of its image, and policy UniqueValue. *)
  Theorem host_fill_one_projection :
    forall own grants budget hole fill value receipts remaining endpoint,
      hole_endpoint hole = Host endpoint ->
      convert_fill own grants budget hole fill = FillAccepted value receipts remaining ->
      exists relation family,
        In relation (image_relations own) /\
        relation_input relation = HostSide endpoint /\
        relation_output relation = own_side own (hole_category hole) /\
        run_projection own HostToGuest relation fill budget = Completed family remaining /\
        family <> [] /\
        Forall (fun entry => fst entry = value) family /\
        receipts = [map snd family].
  Proof.
    intros own grants budget hole fill value receipts remaining endpoint Hhost Hconvert.
    apply fill_accepted_iff_unique_complete in Hconvert.
    destruct Hconvert as
      [Hname Hendpoint Hconversion
      |endpoint' projection_name relation value' receipts' remaining'
       Hname Hendpoint Hconversion Hdomain Hselect Huniform Hvalue_name
      |grant foreign_category first_name shared second_name foreign first second
       middle first_receipts middle_budget value' second_receipts remaining'
       Hname Hendpoint Hconversion Hgrant Hmatches Hfirst Hsecond Hcheck
       Hfirst_uniform Hmiddle_name Hmiddle_domain Hsecond_uniform Hvalue_name].
    - rewrite Hendpoint in Hhost. discriminate Hhost.
    - rewrite Hendpoint in Hhost. injection Hhost as <-.
      destruct (selected_relation_in_image _ _ _ _ _ Hselect) as (Hin & Hinput & Houtput).
      destruct Huniform as (family & Hrun & Hnonempty & Hforall & ->).
      exists relation, family.
      split; [exact Hin|]. split; [exact Hinput|]. split; [exact Houtput|].
      split; [exact Hrun|]. split; [exact Hnonempty|]. split; [exact Hforall|reflexivity].
    - rewrite Hendpoint in Hhost. discriminate Hhost.
  Qed.

  (** Ruling OQ1: an accepted Foreign fill carries the fingerprint of the
      named grant and the named category, and its first leg runs under the
      handle of that grant with a relation of its image. *)
  Theorem foreign_fill_uses_named_grant :
    forall own grants budget hole fill value receipts remaining grant foreign_category,
      hole_endpoint hole = Foreign grant foreign_category ->
      convert_fill own grants budget hole fill = FillAccepted value receipts remaining ->
      exists foreign first family middle_budget,
        nth_error grants grant = Some foreign /\
        reflected_root fill = Some (handle_fingerprint foreign, foreign_category) /\
        In first (image_relations foreign) /\
        relation_input first = GuestSide (handle_language foreign) foreign_category /\
        run_projection foreign GuestToHost first fill budget = Completed family middle_budget.
  Proof.
    intros own grants budget hole fill value receipts remaining grant foreign_category
           Hforeign Hconvert.
    apply fill_accepted_iff_unique_complete in Hconvert.
    destruct Hconvert as
      [Hname Hendpoint Hconversion
      |endpoint projection_name relation value' receipts' remaining'
       Hname Hendpoint Hconversion Hdomain Hselect Huniform Hvalue_name
      |grant' foreign_category' first_name shared second_name foreign first second
       middle first_receipts middle_budget value' second_receipts remaining'
       Hname Hendpoint Hconversion Hgrant Hmatches Hfirst Hsecond Hcheck
       Hfirst_uniform Hmiddle_name Hmiddle_domain Hsecond_uniform Hvalue_name].
    - rewrite Hendpoint in Hforeign. discriminate Hforeign.
    - rewrite Hendpoint in Hforeign. discriminate Hforeign.
    - rewrite Hendpoint in Hforeign. injection Hforeign as <- <-.
      destruct (selected_relation_in_image _ _ _ _ _ Hfirst) as (Hin & Hinput & _).
      destruct Hfirst_uniform as (family & Hrun & _).
      exists foreign, first, family, middle_budget.
      split; [exact Hgrant|]. split; [apply grant_matches_true; exact Hmatches|].
      split; [exact Hin|]. split; [exact Hinput|exact Hrun].
  Qed.

  (** Design 25 section 2.3, [chain_retains_both_receipts]: an accepted
      Foreign fill keeps the receipts of both legs: first the GuestToHost
      leg under the grant, then the HostToGuest leg under the construction
      handle (ruling OQ6). *)
  Theorem chain_retains_both_receipts :
    forall own grants budget hole fill value receipts remaining grant foreign_category,
      hole_endpoint hole = Foreign grant foreign_category ->
      convert_fill own grants budget hole fill = FillAccepted value receipts remaining ->
      exists foreign first second middle first_family middle_budget second_family,
        nth_error grants grant = Some foreign /\
        run_projection foreign GuestToHost first fill budget = Completed first_family middle_budget /\
        run_projection own HostToGuest second middle middle_budget =
          Completed second_family remaining /\
        first_family <> [] /\ second_family <> [] /\
        receipts = [map snd first_family; map snd second_family].
  Proof.
    intros own grants budget hole fill value receipts remaining grant foreign_category
           Hforeign Hconvert.
    apply fill_accepted_iff_unique_complete in Hconvert.
    destruct Hconvert as
      [Hname Hendpoint Hconversion
      |endpoint projection_name relation value' receipts' remaining'
       Hname Hendpoint Hconversion Hdomain Hselect Huniform Hvalue_name
      |grant' foreign_category' first_name shared second_name foreign first second
       middle first_receipts middle_budget value' second_receipts remaining'
       Hname Hendpoint Hconversion Hgrant Hmatches Hfirst Hsecond Hcheck
       Hfirst_uniform Hmiddle_name Hmiddle_domain Hsecond_uniform Hvalue_name].
    - rewrite Hendpoint in Hforeign. discriminate Hforeign.
    - rewrite Hendpoint in Hforeign. discriminate Hforeign.
    - rewrite Hendpoint in Hforeign. injection Hforeign as <- <-.
      destruct Hfirst_uniform as (first_family & Hfirst_run & Hfirst_nonempty & _ & ->).
      destruct Hsecond_uniform as (second_family & Hsecond_run & Hsecond_nonempty & _ & ->).
      exists foreign, first, second, middle, first_family, middle_budget, second_family.
      split; [exact Hgrant|]. split; [exact Hfirst_run|]. split; [exact Hsecond_run|].
      split; [exact Hfirst_nonempty|]. split; [exact Hsecond_nonempty|reflexivity].
  Qed.

  (** Design 25 section 2.3, [chain_one_budget]: the second leg starts with
      exactly the budget that the first leg leaves, so the two legs share
      one budget. *)
  Theorem chain_one_budget :
    forall own grants budget hole fill value receipts remaining grant foreign_category,
      hole_endpoint hole = Foreign grant foreign_category ->
      convert_fill own grants budget hole fill = FillAccepted value receipts remaining ->
      exists foreign first second middle first_family middle_budget second_family,
        nth_error grants grant = Some foreign /\
        run_projection foreign GuestToHost first fill budget = Completed first_family middle_budget /\
        run_projection own HostToGuest second middle middle_budget =
          Completed second_family remaining /\
        remaining <= middle_budget /\ middle_budget <= budget.
  Proof.
    intros own grants budget hole fill value receipts remaining grant foreign_category
           Hforeign Hconvert.
    destruct (chain_retains_both_receipts own grants budget hole fill value receipts remaining
                grant foreign_category Hforeign Hconvert)
      as (foreign & first & second & middle & first_family & middle_budget & second_family &
          Hgrant & Hfirst_run & Hsecond_run & _ & _ & _).
    exists foreign, first, second, middle, first_family, middle_budget, second_family.
    split; [exact Hgrant|]. split; [exact Hfirst_run|]. split; [exact Hsecond_run|].
    split.
    - exact (run_within_budget _ _ _ _ _ _ _ Hsecond_run).
    - exact (run_within_budget _ _ _ _ _ _ _ Hfirst_run).
  Qed.

  (** An accepted chain passed the chain check, so its relations meet at
      the shared endpoint of the hole under one signature and profile. *)
  Theorem accepted_chain_well_formed :
    forall own grants budget hole fill value receipts remaining grant foreign_category
           first_name shared second_name,
      hole_endpoint hole = Foreign grant foreign_category ->
      hole_conversion hole = Chain first_name shared second_name ->
      convert_fill own grants budget hole fill = FillAccepted value receipts remaining ->
      exists first second,
        relation_output first = HostSide shared /\
        relation_input second = HostSide shared /\
        ChainWellFormed first second.
  Proof.
    intros own grants budget hole fill value receipts remaining grant foreign_category
           first_name shared second_name Hforeign Hchain Hconvert.
    apply fill_accepted_iff_unique_complete in Hconvert.
    destruct Hconvert as
      [Hname Hendpoint Hconversion
      |endpoint projection_name relation value' receipts' remaining'
       Hname Hendpoint Hconversion Hdomain Hselect Huniform Hvalue_name
      |grant' foreign_category' first_name' shared' second_name' foreign first second
       middle first_receipts middle_budget value' second_receipts remaining'
       Hname Hendpoint Hconversion Hgrant Hmatches Hfirst Hsecond Hcheck
       Hfirst_uniform Hmiddle_name Hmiddle_domain Hsecond_uniform Hvalue_name].
    - rewrite Hendpoint in Hforeign. discriminate Hforeign.
    - rewrite Hendpoint in Hforeign. discriminate Hforeign.
    - rewrite Hconversion in Hchain. injection Hchain as _ Hshared _. subst shared'.
      destruct (selected_relation_in_image _ _ _ _ _ Hfirst) as (_ & _ & Hfirst_output).
      destruct (selected_relation_in_image _ _ _ _ _ Hsecond) as (_ & Hsecond_input & _).
      exists first, second.
      split; [exact Hfirst_output|]. split; [exact Hsecond_input|].
      apply chain_well_formed_iff_shared_endpoint. exact Hcheck.
  Qed.

  (** ** Failures (ruling OQ3) *)

  (** [ReachedLeg ... handle direction relation input leg_budget]: the
      conversion of [fill] passes every check before this leg and then runs
      it. *)
  Inductive ReachedLeg (own : Handle) (grants : list Handle) (budget : nat) (hole : HoleSpec)
      (fill : Term) : Handle -> Direction -> Relation -> Term -> nat -> Prop :=
  | host_leg_reached : forall endpoint projection_name relation,
      holds_name fill = false ->
      hole_endpoint hole = Host endpoint ->
      hole_conversion hole = Project projection_name ->
      in_carrier_domain endpoint fill = true ->
      select_relation own projection_name (HostSide endpoint) (own_side own (hole_category hole))
        = Some relation ->
      ReachedLeg own grants budget hole fill own HostToGuest relation fill budget
  | first_leg_reached : forall grant foreign_category first_name shared second_name foreign first
                               second,
      holds_name fill = false ->
      hole_endpoint hole = Foreign grant foreign_category ->
      hole_conversion hole = Chain first_name shared second_name ->
      nth_error grants grant = Some foreign ->
      grant_matches foreign foreign_category fill = true ->
      select_relation foreign first_name (GuestSide (handle_language foreign) foreign_category)
        (HostSide shared) = Some first ->
      select_relation own second_name (HostSide shared) (own_side own (hole_category hole))
        = Some second ->
      chain_check first second = true ->
      ReachedLeg own grants budget hole fill foreign GuestToHost first fill budget
  | second_leg_reached : forall grant foreign_category first_name shared second_name foreign first
                                second middle first_receipts middle_budget,
      holds_name fill = false ->
      hole_endpoint hole = Foreign grant foreign_category ->
      hole_conversion hole = Chain first_name shared second_name ->
      nth_error grants grant = Some foreign ->
      grant_matches foreign foreign_category fill = true ->
      select_relation foreign first_name (GuestSide (handle_language foreign) foreign_category)
        (HostSide shared) = Some first ->
      select_relation own second_name (HostSide shared) (own_side own (hole_category hole))
        = Some second ->
      chain_check first second = true ->
      run_leg foreign GuestToHost first fill budget =
        LegSelected middle first_receipts middle_budget ->
      holds_name middle = false ->
      in_carrier_domain shared middle = true ->
      ReachedLeg own grants budget hole fill own HostToGuest second middle middle_budget.

  Lemma reached_leg_decides :
    forall own grants budget hole fill handle direction relation input leg_budget,
      ReachedLeg own grants budget hole fill handle direction relation input leg_budget ->
      (forall reason,
         run_leg handle direction relation input leg_budget = LegAborts reason ->
         convert_fill own grants budget hole fill = FillAborts reason) /\
      (run_leg handle direction relation input leg_budget = LegUnmapped ->
       convert_fill own grants budget hole fill = FillNoEdge) /\
      (forall value receipts remaining,
         run_leg handle direction relation input leg_budget =
           LegSelected value receipts remaining ->
         holds_name value = true ->
         convert_fill own grants budget hole fill = FillAborts AbortUnforgeableName).
  Proof.
    intros own grants budget hole fill handle direction relation input leg_budget Hreached.
    destruct Hreached as
      [endpoint projection_name relation' Hname Hendpoint Hconversion Hdomain Hselect
      |grant foreign_category first_name shared second_name foreign first second
       Hname Hendpoint Hconversion Hgrant Hmatches Hfirst Hsecond Hcheck
      |grant foreign_category first_name shared second_name foreign first second
       middle first_receipts middle_budget
       Hname Hendpoint Hconversion Hgrant Hmatches Hfirst Hsecond Hcheck
       Hfirst_leg Hmiddle_name Hmiddle_domain].
    - rewrite (convert_fill_host own grants budget hole fill endpoint projection_name
                 Hname Hendpoint Hconversion),
              (host_fill_selected own budget (hole_category hole) endpoint projection_name fill
                 relation' Hdomain Hselect).
      unfold close_leg.
      split; [intros reason Hleg
             |split; [intros Hleg|intros value receipts remaining Hleg Hvalue_name]];
        rewrite Hleg; cbn beta iota; [reflexivity|reflexivity|rewrite Hvalue_name; reflexivity].
    - rewrite (convert_fill_chain own grants budget hole fill grant foreign_category first_name
                 shared second_name Hname Hendpoint Hconversion),
              (foreign_fill_selected own grants budget (hole_category hole) grant foreign_category
                 first_name shared second_name fill foreign first second
                 Hgrant Hmatches Hfirst Hsecond Hcheck).
      unfold chain_legs.
      split; [intros reason Hleg
             |split; [intros Hleg|intros value receipts remaining Hleg Hvalue_name]];
        rewrite Hleg; cbn beta iota; [reflexivity|reflexivity|rewrite Hvalue_name; reflexivity].
    - rewrite (convert_fill_chain own grants budget hole fill grant foreign_category first_name
                 shared second_name Hname Hendpoint Hconversion),
              (foreign_fill_selected own grants budget (hole_category hole) grant foreign_category
                 first_name shared second_name fill foreign first second
                 Hgrant Hmatches Hfirst Hsecond Hcheck),
              (chain_legs_selected own foreign shared first second fill budget middle
                 first_receipts middle_budget Hfirst_leg Hmiddle_name Hmiddle_domain).
      unfold close_leg.
      split; [intros reason Hleg
             |split; [intros Hleg|intros value receipts remaining Hleg Hvalue_name]];
        rewrite Hleg; cbn beta iota; [reflexivity|reflexivity|rewrite Hvalue_name; reflexivity].
  Qed.

  (** Ruling OQ3: a leg that the conversion reaches and that aborts makes
      the whole fill abort with the same reason. *)
  Theorem fill_failure_aborts :
    forall own grants budget hole fill handle direction relation input leg_budget reason,
      ReachedLeg own grants budget hole fill handle direction relation input leg_budget ->
      run_leg handle direction relation input leg_budget = LegAborts reason ->
      convert_fill own grants budget hole fill = FillAborts reason.
  Proof.
    intros own grants budget hole fill handle direction relation input leg_budget reason
           Hreached Hleg.
    destruct (reached_leg_decides own grants budget hole fill handle direction relation input
                leg_budget Hreached) as (Habort & _ & _).
    exact (Habort reason Hleg).
  Qed.

  (** Ruling OQ3 in terms of the kernel result: a refusal, an undetermined
      run and an ambiguous family each abort the fill. *)
  Theorem projection_failure_aborts :
    forall own grants budget hole fill handle direction relation input leg_budget,
      ReachedLeg own grants budget hole fill handle direction relation input leg_budget ->
      (run_projection handle direction relation input leg_budget = ProjectionRefused ->
       convert_fill own grants budget hole fill = FillAborts AbortRefused) /\
      (run_projection handle direction relation input leg_budget = Undetermined ->
       convert_fill own grants budget hole fill = FillAborts AbortUndetermined) /\
      (forall family remaining,
         run_projection handle direction relation input leg_budget = Completed family remaining ->
         Ambiguous family ->
         convert_fill own grants budget hole fill = FillAborts AbortAmbiguous).
  Proof.
    intros own grants budget hole fill handle direction relation input leg_budget Hreached.
    split; [|split].
    - intros Hrun.
      apply (fill_failure_aborts own grants budget hole fill handle direction relation input
               leg_budget AbortRefused Hreached).
      apply run_leg_aborts_iff. left. split; [exact Hrun|reflexivity].
    - intros Hrun.
      apply (fill_failure_aborts own grants budget hole fill handle direction relation input
               leg_budget AbortUndetermined Hreached).
      apply run_leg_aborts_iff. right. left. split; [exact Hrun|reflexivity].
    - intros family remaining Hrun Hambiguous.
      apply (fill_failure_aborts own grants budget hole fill handle direction relation input
               leg_budget AbortAmbiguous Hreached).
      apply run_leg_aborts_iff. right. right. split; [reflexivity|].
      exists family, remaining. split; [exact Hrun|exact Hambiguous].
  Qed.

  (** Ruling OQ3 and section 3.6: a converted value that holds an
      unforgeable name aborts the fill. *)
  Theorem named_output_aborts :
    forall own grants budget hole fill handle direction relation input leg_budget value receipts
           remaining,
      ReachedLeg own grants budget hole fill handle direction relation input leg_budget ->
      run_leg handle direction relation input leg_budget = LegSelected value receipts remaining ->
      holds_name value = true ->
      convert_fill own grants budget hole fill = FillAborts AbortUnforgeableName.
  Proof.
    intros own grants budget hole fill handle direction relation input leg_budget value receipts
           remaining Hreached Hleg Hname.
    destruct (reached_leg_decides own grants budget hole fill handle direction relation input
                leg_budget Hreached) as (_ & _ & Hnamed).
    exact (Hnamed value receipts remaining Hleg Hname).
  Qed.

  (** Ruling OQ3: a fill gives no edge exactly when a leg that the
      conversion reaches completes with an empty family. *)
  Theorem unmapped_fill_gives_no_edge :
    forall own grants budget hole fill,
      convert_fill own grants budget hole fill = FillNoEdge <->
      exists handle direction relation input leg_budget leg_remaining,
        ReachedLeg own grants budget hole fill handle direction relation input leg_budget /\
        run_projection handle direction relation input leg_budget = Completed [] leg_remaining.
  Proof.
    intros own grants budget hole fill. split.
    - intros Hconvert. unfold convert_fill in Hconvert.
      destruct (holds_name fill) eqn:Hname; cbn beta iota in Hconvert; [discriminate Hconvert|].
      destruct (hole_endpoint hole) as [|endpoint|grant foreign_category] eqn:Hendpoint;
        destruct (hole_conversion hole) as [|projection_name|first_name shared second_name]
          eqn:Hconversion;
        cbn beta iota in Hconvert; try discriminate Hconvert.
      + unfold host_fill in Hconvert.
        destruct (in_carrier_domain endpoint fill) eqn:Hdomain; cbn beta iota in Hconvert;
          [|discriminate Hconvert].
        destruct (select_relation own projection_name (HostSide endpoint)
                    (own_side own (hole_category hole))) as [relation|] eqn:Hselect;
          cbn beta iota in Hconvert; [|discriminate Hconvert].
        unfold close_leg in Hconvert.
        destruct (run_leg own HostToGuest relation fill budget)
          as [selected receipts remaining| |reason] eqn:Hleg; cbn beta iota in Hconvert.
        * destruct (holds_name selected); discriminate Hconvert.
        * apply run_leg_unmapped_iff in Hleg as (remaining & Hrun).
          exists own, HostToGuest, relation, fill, budget, remaining. split; [|exact Hrun].
          eapply host_leg_reached; eassumption.
        * discriminate Hconvert.
      + unfold foreign_fill in Hconvert.
        destruct (nth_error grants grant) as [foreign|] eqn:Hgrant; cbn beta iota in Hconvert;
          [|discriminate Hconvert].
        destruct (grant_matches foreign foreign_category fill) eqn:Hmatches;
          cbn beta iota in Hconvert; [|discriminate Hconvert].
        destruct (select_relation foreign first_name
                    (GuestSide (handle_language foreign) foreign_category) (HostSide shared))
          as [first|] eqn:Hfirst; cbn beta iota in Hconvert; [|discriminate Hconvert].
        destruct (select_relation own second_name (HostSide shared)
                    (own_side own (hole_category hole))) as [second|] eqn:Hsecond;
          cbn beta iota in Hconvert; [|discriminate Hconvert].
        destruct (chain_check first second) eqn:Hcheck; cbn beta iota in Hconvert;
          [|discriminate Hconvert].
        unfold chain_legs in Hconvert.
        destruct (run_leg foreign GuestToHost first fill budget)
          as [middle first_receipts middle_budget| |reason] eqn:Hfirst_leg;
          cbn beta iota in Hconvert.
        * destruct (holds_name middle) eqn:Hmiddle_name; cbn beta iota in Hconvert;
            [discriminate Hconvert|].
          destruct (in_carrier_domain shared middle) eqn:Hmiddle_domain;
            cbn beta iota in Hconvert; [|discriminate Hconvert].
          unfold close_leg in Hconvert.
          destruct (run_leg own HostToGuest second middle middle_budget)
            as [selected receipts remaining| |reason] eqn:Hsecond_leg; cbn beta iota in Hconvert.
          -- destruct (holds_name selected); discriminate Hconvert.
          -- apply run_leg_unmapped_iff in Hsecond_leg as (remaining & Hrun).
             exists own, HostToGuest, second, middle, middle_budget, remaining.
             split; [|exact Hrun].
             eapply second_leg_reached; eassumption.
          -- discriminate Hconvert.
        * apply run_leg_unmapped_iff in Hfirst_leg as (remaining & Hrun).
          exists foreign, GuestToHost, first, fill, budget, remaining. split; [|exact Hrun].
          eapply first_leg_reached; eassumption.
        * discriminate Hconvert.
    - intros (handle & direction & relation & input & leg_budget & leg_remaining & Hreached & Hrun).
      destruct (reached_leg_decides own grants budget hole fill handle direction relation input
                  leg_budget Hreached) as (_ & Hunmapped & _).
      apply Hunmapped. apply run_leg_unmapped_iff. exists leg_remaining. exact Hrun.
  Qed.

  (** Ruling OQ3, every case: a fill is accepted with the checked
      evidence, or a reached leg is unmapped and the fill gives no edge,
      or the fill aborts.  Nothing else can happen. *)
  Theorem fill_outcome_cases :
    forall own grants budget hole fill,
      (exists value receipts remaining,
         FillAccepts own grants budget hole fill value receipts remaining /\
         convert_fill own grants budget hole fill = FillAccepted value receipts remaining) \/
      ((exists handle direction relation input leg_budget leg_remaining,
          ReachedLeg own grants budget hole fill handle direction relation input leg_budget /\
          run_projection handle direction relation input leg_budget = Completed [] leg_remaining) /\
       convert_fill own grants budget hole fill = FillNoEdge) \/
      (exists reason, convert_fill own grants budget hole fill = FillAborts reason).
  Proof.
    intros own grants budget hole fill.
    destruct (convert_fill own grants budget hole fill) as [value receipts remaining| |reason]
      eqn:Hconvert.
    - left. exists value, receipts, remaining. split; [|reflexivity].
      apply fill_accepted_iff_unique_complete. exact Hconvert.
    - right. left. split; [|reflexivity].
      apply unmapped_fill_gives_no_edge. exact Hconvert.
    - right. right. exists reason. reflexivity.
  Qed.

  (** Design 25 section 2.3, [out_of_domain_fill_refused]: a Host fill
      outside the carrier domain of design 24 is refused before any
      projection runs. *)
  Theorem out_of_domain_fill_refused :
    forall own grants budget hole fill endpoint projection_name,
      holds_name fill = false ->
      hole_endpoint hole = Host endpoint ->
      hole_conversion hole = Project projection_name ->
      in_carrier_domain endpoint fill = false ->
      convert_fill own grants budget hole fill = FillAborts AbortOutOfDomain.
  Proof.
    intros own grants budget hole fill endpoint projection_name Hname Hendpoint Hconversion
           Hdomain.
    rewrite (convert_fill_host own grants budget hole fill endpoint projection_name
               Hname Hendpoint Hconversion).
    unfold host_fill. rewrite Hdomain. reflexivity.
  Qed.

  (** The middle value of a chain must also lie in the carrier domain of
      the shared endpoint. *)
  Theorem out_of_domain_middle_refused :
    forall own grants budget hole fill grant foreign_category first_name shared second_name
           foreign first second middle first_receipts middle_budget,
      holds_name fill = false ->
      hole_endpoint hole = Foreign grant foreign_category ->
      hole_conversion hole = Chain first_name shared second_name ->
      nth_error grants grant = Some foreign ->
      grant_matches foreign foreign_category fill = true ->
      select_relation foreign first_name (GuestSide (handle_language foreign) foreign_category)
        (HostSide shared) = Some first ->
      select_relation own second_name (HostSide shared) (own_side own (hole_category hole))
        = Some second ->
      chain_check first second = true ->
      run_leg foreign GuestToHost first fill budget =
        LegSelected middle first_receipts middle_budget ->
      holds_name middle = false ->
      in_carrier_domain shared middle = false ->
      convert_fill own grants budget hole fill = FillAborts AbortOutOfDomain.
  Proof.
    intros own grants budget hole fill grant foreign_category first_name shared second_name
           foreign first second middle first_receipts middle_budget
           Hname Hendpoint Hconversion Hgrant Hmatches Hfirst Hsecond Hcheck Hfirst_leg
           Hmiddle_name Hmiddle_domain.
    rewrite (convert_fill_chain own grants budget hole fill grant foreign_category first_name
               shared second_name Hname Hendpoint Hconversion),
            (foreign_fill_selected own grants budget (hole_category hole) grant foreign_category
               first_name shared second_name fill foreign first second
               Hgrant Hmatches Hfirst Hsecond Hcheck).
    unfold chain_legs. rewrite Hfirst_leg. cbn beta iota.
    rewrite Hmiddle_name, Hmiddle_domain. reflexivity.
  Qed.

  (** ** Conversion of every fill in order *)

  Inductive FillsOutcome :=
  | FillsAccepted (values : list Term) (receipts : list (list (list Receipt))) (remaining : nat)
  | FillsNoEdge
  | FillsAborts (reason : AbortReason).

  (** Convert the fills in hole order with one budget.  The first fill that
      is not accepted decides the outcome. *)
  Fixpoint convert_all (convert : nat -> HoleSpec -> Term -> FillOutcome) (budget : nat)
      (holes : list HoleSpec) (terms : list Term) : FillsOutcome :=
    match holes, terms with
    | [], [] => FillsAccepted [] [] budget
    | hole :: rest_holes, term :: rest_terms =>
        match convert budget hole term with
        | FillAccepted value receipts remaining =>
            match convert_all convert remaining rest_holes rest_terms with
            | FillsAccepted values more_receipts final =>
                FillsAccepted (value :: values) (receipts :: more_receipts) final
            | FillsNoEdge => FillsNoEdge
            | FillsAborts reason => FillsAborts reason
            end
        | FillNoEdge => FillsNoEdge
        | FillAborts reason => FillsAborts reason
        end
    | _, _ => FillsAborts AbortFillSet
    end.

  Inductive AllAccepted (convert : nat -> HoleSpec -> Term -> FillOutcome)
      : nat -> list HoleSpec -> list Term -> list Term -> list (list (list Receipt)) -> nat ->
        Prop :=
  | all_accepted_nil : forall budget, AllAccepted convert budget [] [] [] [] budget
  | all_accepted_cons : forall budget hole holes term terms value values receipts more_receipts
                               remaining final,
      convert budget hole term = FillAccepted value receipts remaining ->
      AllAccepted convert remaining holes terms values more_receipts final ->
      AllAccepted convert budget (hole :: holes) (term :: terms) (value :: values)
        (receipts :: more_receipts) final.

  Lemma all_accepted_convert_all :
    forall convert budget holes terms values receipts final,
      AllAccepted convert budget holes terms values receipts final ->
      convert_all convert budget holes terms = FillsAccepted values receipts final.
  Proof.
    induction 1 as [budget
                   |budget hole holes term terms value values receipts more_receipts remaining
                    final Hconvert Hrest IH]; simpl.
    - reflexivity.
    - rewrite Hconvert. cbn beta iota. rewrite IH. reflexivity.
  Qed.

  Lemma convert_all_all_accepted :
    forall convert holes terms budget values receipts final,
      convert_all convert budget holes terms = FillsAccepted values receipts final ->
      AllAccepted convert budget holes terms values receipts final.
  Proof.
    intros convert holes. induction holes as [|hole holes IH];
      intros terms budget values receipts final Hall;
      destruct terms as [|term terms]; simpl in Hall; try discriminate Hall.
    - injection Hall as <- <- <-. constructor.
    - destruct (convert budget hole term) as [value receipts' remaining| |reason] eqn:Hconvert;
        cbn beta iota in Hall; try discriminate Hall.
      destruct (convert_all convert remaining holes terms) as [values' more final'| |reason]
        eqn:Hrest; cbn beta iota in Hall; try discriminate Hall.
      injection Hall as <- <- <-.
      econstructor; [exact Hconvert|]. apply IH. exact Hrest.
  Qed.

  Lemma all_accepted_lengths :
    forall convert budget holes terms values receipts final,
      AllAccepted convert budget holes terms values receipts final ->
      length terms = length holes /\ length values = length holes /\
      length receipts = length holes.
  Proof.
    induction 1 as [budget
                   |budget hole holes term terms value values receipts more_receipts remaining
                    final Hconvert Hrest IH]; simpl.
    - split; [reflexivity|split; reflexivity].
    - destruct IH as (Hterms & Hvalues & Hreceipts).
      rewrite Hterms, Hvalues, Hreceipts. split; [reflexivity|split; reflexivity].
  Qed.

  Lemma all_accepted_within_budget :
    forall convert,
      (forall leg_budget hole term value receipts remaining,
         convert leg_budget hole term = FillAccepted value receipts remaining ->
         remaining <= leg_budget) ->
      forall budget holes terms values receipts final,
        AllAccepted convert budget holes terms values receipts final -> final <= budget.
  Proof.
    intros convert Hconvert.
    induction 1 as [budget
                   |budget hole holes term terms value values receipts more_receipts remaining
                    final Hone Hrest IH].
    - lia.
    - pose proof (Hconvert budget hole term value receipts remaining Hone). lia.
  Qed.

  (** [Reaches convert budget holes terms reached_budget hole term]: the
      sequential conversion accepts every earlier fill and then converts
      [term] in [hole] with [reached_budget]. *)
  Inductive Reaches (convert : nat -> HoleSpec -> Term -> FillOutcome)
      : nat -> list HoleSpec -> list Term -> nat -> HoleSpec -> Term -> Prop :=
  | reaches_here : forall budget hole holes term terms,
      Reaches convert budget (hole :: holes) (term :: terms) budget hole term
  | reaches_later : forall budget hole holes term terms value receipts remaining
                           reached_budget reached_hole reached_term,
      convert budget hole term = FillAccepted value receipts remaining ->
      Reaches convert remaining holes terms reached_budget reached_hole reached_term ->
      Reaches convert budget (hole :: holes) (term :: terms) reached_budget reached_hole
        reached_term.

  Lemma reached_failure_decides :
    forall convert budget holes terms reached_budget reached_hole reached_term,
      Reaches convert budget holes terms reached_budget reached_hole reached_term ->
      (convert reached_budget reached_hole reached_term = FillNoEdge ->
       convert_all convert budget holes terms = FillsNoEdge) /\
      (forall reason,
         convert reached_budget reached_hole reached_term = FillAborts reason ->
         convert_all convert budget holes terms = FillsAborts reason).
  Proof.
    induction 1 as [budget hole holes term terms
                   |budget hole holes term terms value receipts remaining reached_budget
                    reached_hole reached_term Hconvert Hreaches IH]; simpl.
    - split.
      + intros Hnone. rewrite Hnone. reflexivity.
      + intros reason Habort. rewrite Habort. reflexivity.
    - rewrite Hconvert. cbn beta iota. destruct IH as [Hnone Habort]. split.
      + intros Hreached. rewrite (Hnone Hreached). reflexivity.
      + intros reason Hreached. rewrite (Habort reason Hreached). reflexivity.
  Qed.

  (** ** Receive patterns *)

  (** The capture plan converts every captured subterm before it binds
      any.  [convert] is the capture conversion of one hole; the laws hold
      for every conversion function. *)
  Definition capture_plan (convert : nat -> HoleSpec -> Term -> FillOutcome) (budget : nat)
      (holes : list HoleSpec) (captured : list Term) : option (list Term) :=
    match convert_all convert budget holes captured with
    | FillsAccepted values _ _ => Some values
    | FillsNoEdge => None
    | FillsAborts _ => None
    end.

  (** Design 25 section 2.3, [pattern_conversion_non_firing]: a capture
      conversion that fails binds nothing.  The receive does not fire, and
      no partial binding vector exists. *)
  Theorem pattern_conversion_non_firing :
    forall convert budget holes captured reached_budget reached_hole reached_term,
      Reaches convert budget holes captured reached_budget reached_hole reached_term ->
      (forall value receipts remaining,
         convert reached_budget reached_hole reached_term <>
           FillAccepted value receipts remaining) ->
      capture_plan convert budget holes captured = None.
  Proof.
    intros convert budget holes captured reached_budget reached_hole reached_term Hreaches
           Hfailed.
    unfold capture_plan.
    destruct (convert reached_budget reached_hole reached_term)
      as [value receipts remaining| |reason] eqn:Hconvert.
    - exfalso. exact (Hfailed value receipts remaining eq_refl).
    - destruct (reached_failure_decides convert budget holes captured reached_budget reached_hole
                  reached_term Hreaches) as [Hnone _].
      rewrite (Hnone Hconvert). reflexivity.
    - destruct (reached_failure_decides convert budget holes captured reached_budget reached_hole
                  reached_term Hreaches) as [_ Habort].
      rewrite (Habort reason Hconvert). reflexivity.
  Qed.

  (** A capture plan that fires binds every capture, each with its accepted
      conversion, in order. *)
  Theorem capture_plan_binds_every_capture :
    forall convert budget holes captured values,
      capture_plan convert budget holes captured = Some values ->
      length values = length holes /\
      exists receipts final, AllAccepted convert budget holes captured values receipts final.
  Proof.
    intros convert budget holes captured values Hplan. unfold capture_plan in Hplan.
    destruct (convert_all convert budget holes captured) as [values' receipts final| |reason]
      eqn:Hall; try discriminate Hplan.
    injection Hplan as <-.
    pose proof (convert_all_all_accepted convert holes captured budget values' receipts final Hall)
      as Haccepted.
    split.
    - exact (proj1 (proj2 (all_accepted_lengths _ _ _ _ _ _ _ Haccepted))).
    - exists receipts, final. exact Haccepted.
  Qed.

  (** *** The capture conversion (decision C6)

      [capture_convert] mirrors [convert_fill] in the other direction.  The
      captured term is a term of the own language.
      - [Own] with [Identity]: the identity.
      - [Host endpoint] with [Project name]: one GuestToHost leg under the
        construction handle, from the own category of the hole to the
        endpoint.
      - [Foreign grant category] with [Chain first shared second]: a
        GuestToHost leg under the construction handle into the shared
        endpoint, then a HostToGuest leg under the grant, with one budget.
        This is [chain_legs] with the two handles the other way round.  The
        names keep their order: [first] names the relation of the leg that
        runs first, and [second] names the relation of the leg that runs
        second.
      The checks of [convert_fill] apply in the same places.  Neither the
      captured term nor a converted value may hold an unforgeable name
      (design 25 section 3.6).  A host value that a GuestToHost leg gives
      must lie in the carrier domain of its endpoint, as [chain_legs]
      checks for the middle value of a chain. *)
  Definition host_capture (own : Handle) (budget : nat) (category : Category)
      (endpoint : HostEndpoint) (projection_name : option ProjectionName) (captured : Term)
      : FillOutcome :=
    match select_relation own projection_name (own_side own category) (HostSide endpoint) with
    | Some relation =>
        match run_leg own GuestToHost relation captured budget with
        | LegSelected value receipts remaining =>
            if holds_name value then FillAborts AbortUnforgeableName
            else if in_carrier_domain endpoint value
            then FillAccepted value [receipts] remaining
            else FillAborts AbortOutOfDomain
        | LegUnmapped => FillNoEdge
        | LegAborts reason => FillAborts reason
        end
    | None => FillAborts AbortNoRelation
    end.

  Definition foreign_capture (own : Handle) (grants : list Handle) (budget : nat)
      (category : Category) (grant : nat) (foreign_category : Category)
      (first_name : option ProjectionName) (shared : HostEndpoint)
      (second_name : option ProjectionName) (captured : Term) : FillOutcome :=
    match nth_error grants grant with
    | None => FillAborts AbortGrant
    | Some foreign =>
        match select_relation own first_name (own_side own category) (HostSide shared) with
        | None => FillAborts AbortNoRelation
        | Some first =>
            match select_relation foreign second_name (HostSide shared)
                    (GuestSide (handle_language foreign) foreign_category) with
            | None => FillAborts AbortNoRelation
            | Some second =>
                if chain_check first second
                then chain_legs foreign own shared first second captured budget
                else FillAborts AbortSignatureMismatch
            end
        end
    end.

  Definition capture_convert (own : Handle) (grants : list Handle) (budget : nat)
      (hole : HoleSpec) (captured : Term) : FillOutcome :=
    if holds_name captured then FillAborts AbortUnforgeableName
    else
      match hole_endpoint hole with
      | Own =>
          match hole_conversion hole with
          | Identity => FillAccepted captured [] budget
          | _ => FillAborts AbortSpec
          end
      | Host endpoint =>
          match hole_conversion hole with
          | Project projection_name =>
              host_capture own budget (hole_category hole) endpoint projection_name captured
          | _ => FillAborts AbortSpec
          end
      | Foreign grant foreign_category =>
          match hole_conversion hole with
          | Chain first_name shared second_name =>
              foreign_capture own grants budget (hole_category hole) grant foreign_category
                first_name shared second_name captured
          | _ => FillAborts AbortSpec
          end
      end.

  (** Decision C6 and design 25 section 2.3: [pattern_conversion_non_firing]
      holds for the capture conversion.  A capture that the plan reaches and
      that is not accepted, whether it is unmapped or aborts, binds nothing,
      and the receive does not fire (FLT FIPS 752-754). *)
  Theorem capture_conversion_non_firing :
    forall own grants budget holes captured reached_budget reached_hole reached_term,
      Reaches (capture_convert own grants) budget holes captured reached_budget reached_hole
        reached_term ->
      (forall value receipts remaining,
         capture_convert own grants reached_budget reached_hole reached_term <>
           FillAccepted value receipts remaining) ->
      capture_plan (capture_convert own grants) budget holes captured = None.
  Proof.
    intros own grants budget holes captured reached_budget reached_hole reached_term Hreaches
           Hfailed.
    exact (pattern_conversion_non_firing (capture_convert own grants) budget holes captured
             reached_budget reached_hole reached_term Hreaches Hfailed).
  Qed.

  (** Section 3.6 for captures: neither an accepted capture nor its
      converted value holds an unforgeable name. *)
  Theorem accepted_capture_holds_no_name :
    forall own grants budget hole captured value receipts remaining,
      capture_convert own grants budget hole captured = FillAccepted value receipts remaining ->
      holds_name captured = false /\ holds_name value = false.
  Proof.
    intros own grants budget hole captured value receipts remaining Hconvert.
    unfold capture_convert in Hconvert.
    destruct (holds_name captured) eqn:Hname; cbn beta iota in Hconvert; [discriminate Hconvert|].
    split; [reflexivity|].
    destruct (hole_endpoint hole) as [|endpoint|grant foreign_category];
      destruct (hole_conversion hole) as [|projection_name|first_name shared second_name];
      cbn beta iota in Hconvert; try discriminate Hconvert.
    - injection Hconvert as <- _ _. exact Hname.
    - unfold host_capture in Hconvert.
      destruct (select_relation own projection_name (own_side own (hole_category hole))
                  (HostSide endpoint)) as [relation|]; cbn beta iota in Hconvert;
        [|discriminate Hconvert].
      destruct (run_leg own GuestToHost relation captured budget)
        as [selected leg_receipts leg_remaining| |reason]; cbn beta iota in Hconvert;
        try discriminate Hconvert.
      destruct (holds_name selected) eqn:Hselected_name; cbn beta iota in Hconvert;
        [discriminate Hconvert|].
      destruct (in_carrier_domain endpoint selected); cbn beta iota in Hconvert;
        [|discriminate Hconvert].
      injection Hconvert as <- _ _. exact Hselected_name.
    - unfold foreign_capture in Hconvert.
      destruct (nth_error grants grant) as [foreign|]; cbn beta iota in Hconvert;
        [|discriminate Hconvert].
      destruct (select_relation own first_name (own_side own (hole_category hole))
                  (HostSide shared)) as [first|]; cbn beta iota in Hconvert;
        [|discriminate Hconvert].
      destruct (select_relation foreign second_name (HostSide shared)
                  (GuestSide (handle_language foreign) foreign_category)) as [second|];
        cbn beta iota in Hconvert; [|discriminate Hconvert].
      destruct (chain_check first second); cbn beta iota in Hconvert; [|discriminate Hconvert].
      unfold chain_legs in Hconvert.
      destruct (run_leg own GuestToHost first captured budget)
        as [middle first_receipts middle_budget| |reason]; cbn beta iota in Hconvert;
        try discriminate Hconvert.
      destruct (holds_name middle); cbn beta iota in Hconvert; [discriminate Hconvert|].
      destruct (in_carrier_domain shared middle); cbn beta iota in Hconvert;
        [|discriminate Hconvert].
      unfold close_leg in Hconvert.
      destruct (run_leg foreign HostToGuest second middle middle_budget)
        as [selected second_receipts final| |reason]; cbn beta iota in Hconvert;
        try discriminate Hconvert.
      destruct (holds_name selected) eqn:Hselected_name; cbn beta iota in Hconvert;
        [discriminate Hconvert|].
      injection Hconvert as <- _ _. exact Hselected_name.
  Qed.

  (** Decision C6 for a Host hole: an accepted capture is one GuestToHost
      projection under the construction handle, with a relation of its
      image, and policy UniqueValue.  Its value lies in the carrier domain
      of the endpoint. *)
  Theorem capture_host_one_projection :
    forall own grants budget hole captured value receipts remaining endpoint,
      hole_endpoint hole = Host endpoint ->
      capture_convert own grants budget hole captured = FillAccepted value receipts remaining ->
      exists relation family,
        In relation (image_relations own) /\
        relation_input relation = own_side own (hole_category hole) /\
        relation_output relation = HostSide endpoint /\
        run_projection own GuestToHost relation captured budget = Completed family remaining /\
        family <> [] /\
        Forall (fun entry => fst entry = value) family /\
        receipts = [map snd family] /\
        in_carrier_domain endpoint value = true.
  Proof.
    intros own grants budget hole captured value receipts remaining endpoint Hhost Hconvert.
    unfold capture_convert in Hconvert.
    destruct (holds_name captured); cbn beta iota in Hconvert; [discriminate Hconvert|].
    rewrite Hhost in Hconvert. cbn beta iota in Hconvert.
    destruct (hole_conversion hole) as [|projection_name|first_name shared second_name];
      cbn beta iota in Hconvert; try discriminate Hconvert.
    unfold host_capture in Hconvert.
    destruct (select_relation own projection_name (own_side own (hole_category hole))
                (HostSide endpoint)) as [relation|] eqn:Hselect; cbn beta iota in Hconvert;
      [|discriminate Hconvert].
    destruct (run_leg own GuestToHost relation captured budget)
      as [selected leg_receipts leg_remaining| |reason] eqn:Hleg; cbn beta iota in Hconvert;
      try discriminate Hconvert.
    destruct (holds_name selected); cbn beta iota in Hconvert; [discriminate Hconvert|].
    destruct (in_carrier_domain endpoint selected) eqn:Hdomain; cbn beta iota in Hconvert;
      [|discriminate Hconvert].
    injection Hconvert as <- <- <-.
    destruct (selected_relation_in_image _ _ _ _ _ Hselect) as (Hin & Hinput & Houtput).
    apply run_leg_selected_iff in Hleg as (family & Hrun & Hnonempty & Hforall & ->).
    exists relation, family.
    split; [exact Hin|]. split; [exact Hinput|]. split; [exact Houtput|].
    split; [exact Hrun|]. split; [exact Hnonempty|]. split; [exact Hforall|].
    split; [reflexivity|exact Hdomain].
  Qed.

  (** Decision C6 for a Foreign hole: an accepted capture keeps the
      receipts of both legs, first the GuestToHost leg under the
      construction handle, then the HostToGuest leg under the grant. *)
  Theorem capture_chain_retains_both_receipts :
    forall own grants budget hole captured value receipts remaining grant foreign_category,
      hole_endpoint hole = Foreign grant foreign_category ->
      capture_convert own grants budget hole captured = FillAccepted value receipts remaining ->
      exists foreign first second middle first_family middle_budget second_family,
        nth_error grants grant = Some foreign /\
        run_projection own GuestToHost first captured budget =
          Completed first_family middle_budget /\
        run_projection foreign HostToGuest second middle middle_budget =
          Completed second_family remaining /\
        first_family <> [] /\ second_family <> [] /\
        receipts = [map snd first_family; map snd second_family].
  Proof.
    intros own grants budget hole captured value receipts remaining grant foreign_category
           Hforeign Hconvert.
    unfold capture_convert in Hconvert.
    destruct (holds_name captured); cbn beta iota in Hconvert; [discriminate Hconvert|].
    rewrite Hforeign in Hconvert. cbn beta iota in Hconvert.
    destruct (hole_conversion hole) as [|projection_name|first_name shared second_name];
      cbn beta iota in Hconvert; try discriminate Hconvert.
    unfold foreign_capture in Hconvert.
    destruct (nth_error grants grant) as [foreign|] eqn:Hgrant; cbn beta iota in Hconvert;
      [|discriminate Hconvert].
    destruct (select_relation own first_name (own_side own (hole_category hole))
                (HostSide shared)) as [first|]; cbn beta iota in Hconvert;
      [|discriminate Hconvert].
    destruct (select_relation foreign second_name (HostSide shared)
                (GuestSide (handle_language foreign) foreign_category)) as [second|];
      cbn beta iota in Hconvert; [|discriminate Hconvert].
    destruct (chain_check first second); cbn beta iota in Hconvert; [|discriminate Hconvert].
    unfold chain_legs in Hconvert.
    destruct (run_leg own GuestToHost first captured budget)
      as [middle first_receipts middle_budget| |reason] eqn:Hfirst_leg;
      cbn beta iota in Hconvert; try discriminate Hconvert.
    destruct (holds_name middle); cbn beta iota in Hconvert; [discriminate Hconvert|].
    destruct (in_carrier_domain shared middle); cbn beta iota in Hconvert;
      [|discriminate Hconvert].
    unfold close_leg in Hconvert.
    destruct (run_leg foreign HostToGuest second middle middle_budget)
      as [selected second_receipts final| |reason] eqn:Hsecond_leg;
      cbn beta iota in Hconvert; try discriminate Hconvert.
    destruct (holds_name selected); cbn beta iota in Hconvert; [discriminate Hconvert|].
    injection Hconvert as <- <- <-.
    apply run_leg_selected_iff in Hfirst_leg
      as (first_family & Hfirst_run & Hfirst_nonempty & _ & ->).
    apply run_leg_selected_iff in Hsecond_leg
      as (second_family & Hsecond_run & Hsecond_nonempty & _ & ->).
    exists foreign, first, second, middle, first_family, middle_budget, second_family.
    split; [first [exact Hgrant|reflexivity]|].
    split; [exact Hfirst_run|]. split; [exact Hsecond_run|].
    split; [exact Hfirst_nonempty|]. split; [exact Hsecond_nonempty|reflexivity].
  Qed.

  (** Decision C6, one budget: the second leg of a capture chain starts
      with exactly the budget that the first leg leaves. *)
  Theorem capture_chain_one_budget :
    forall own grants budget hole captured value receipts remaining grant foreign_category,
      hole_endpoint hole = Foreign grant foreign_category ->
      capture_convert own grants budget hole captured = FillAccepted value receipts remaining ->
      exists foreign first second middle first_family middle_budget second_family,
        nth_error grants grant = Some foreign /\
        run_projection own GuestToHost first captured budget =
          Completed first_family middle_budget /\
        run_projection foreign HostToGuest second middle middle_budget =
          Completed second_family remaining /\
        remaining <= middle_budget /\ middle_budget <= budget.
  Proof.
    intros own grants budget hole captured value receipts remaining grant foreign_category
           Hforeign Hconvert.
    destruct (capture_chain_retains_both_receipts own grants budget hole captured value receipts
                remaining grant foreign_category Hforeign Hconvert)
      as (foreign & first & second & middle & first_family & middle_budget & second_family &
          Hgrant & Hfirst_run & Hsecond_run & _ & _ & _).
    exists foreign, first, second, middle, first_family, middle_budget, second_family.
    split; [exact Hgrant|]. split; [exact Hfirst_run|]. split; [exact Hsecond_run|].
    split.
    - exact (run_within_budget _ _ _ _ _ _ _ Hsecond_run).
    - exact (run_within_budget _ _ _ _ _ _ _ Hfirst_run).
  Qed.

  Theorem capture_convert_within_budget :
    forall own grants budget hole captured value receipts remaining,
      capture_convert own grants budget hole captured = FillAccepted value receipts remaining ->
      remaining <= budget.
  Proof.
    intros own grants budget hole captured value receipts remaining Hconvert.
    destruct (hole_endpoint hole) as [|endpoint|grant foreign_category] eqn:Hendpoint.
    - unfold capture_convert in Hconvert.
      destruct (holds_name captured); cbn beta iota in Hconvert; [discriminate Hconvert|].
      rewrite Hendpoint in Hconvert. cbn beta iota in Hconvert.
      destruct (hole_conversion hole); cbn beta iota in Hconvert; try discriminate Hconvert.
      injection Hconvert as _ _ <-. lia.
    - destruct (capture_host_one_projection own grants budget hole captured value receipts
                  remaining endpoint Hendpoint Hconvert)
        as (relation & family & _ & _ & _ & Hrun & _).
      exact (run_within_budget _ _ _ _ _ _ _ Hrun).
    - destruct (capture_chain_one_budget own grants budget hole captured value receipts
                  remaining grant foreign_category Hendpoint Hconvert)
        as (foreign & first & second & middle & first_family & middle_budget & second_family &
            _ & _ & _ & Hsecond & Hfirst).
      lia.
  Qed.

  (** ** Construction *)

  Inductive ConstructOutcome :=
  | Constructed (term : Term) (receipts : list (list (list Receipt))) (remaining : nat)
  | ConstructNoEdge
  | ConstructAborts (reason : AbortReason).

  Fixpoint admission_accepts_all (own : Handle) (holes : list HoleSpec) (values : list Term) : bool :=
    match holes, values with
    | [], [] => true
    | hole :: rest_holes, value :: rest_values =>
        admission_accepts own (hole_category hole) value && admission_accepts_all own rest_holes rest_values
    | _, _ => false
    end.

  (** Every fill that the conversion accepts holds no unforgeable name, so
      a list of accepted fills passes the name check of [construct]. *)
  Lemma all_accepted_fills_hold_no_name :
    forall own grants budget holes fills values receipts final,
      AllAccepted (convert_fill own grants) budget holes fills values receipts final ->
      Forall (fun fill => holds_name fill = false) fills.
  Proof.
    intros own grants.
    induction 1 as [budget
                   |budget hole holes term terms value values receipts more_receipts remaining
                    final Hone Hrest IH].
    - constructor.
    - constructor; [|exact IH].
      exact (proj1 (accepted_fill_holds_no_name own grants budget hole term value receipts
                      remaining Hone)).
  Qed.

  (** The construction of design 25 section 3.3: parse the template, (1)
      the fill-set check, then the name check of every fill (decision C2,
      ruling 9290), (2) convert each fill, (3) the admission of the owner
      and the category, then graft.  The name check runs before any
      conversion, so its result does not depend on the order of the holes
      or on the conversion of any fill.  [parse] reads template text
      only. *)
  Definition construct (parse : Template -> option Skeleton) (own : Handle)
      (grants : list Handle) (budget : nat) (template : Template) (holes : list HoleSpec)
      (fills : list Term) : ConstructOutcome :=
    match parse template with
    | None => ConstructAborts AbortTemplate
    | Some skeleton =>
        if fill_set_ok skeleton holes then
          if existsb holds_name fills then ConstructAborts AbortUnforgeableName
          else
            match convert_all (convert_fill own grants) budget holes fills with
            | FillsAccepted values receipts remaining =>
                if admission_accepts_all own holes values
                then Constructed (graft skeleton values) receipts remaining
                else ConstructAborts AbortAdmission
            | FillsNoEdge => ConstructNoEdge
            | FillsAborts reason => ConstructAborts reason
            end
        else ConstructAborts AbortFillSet
    end.

  (** Design 25 section 2.3, [fill_never_parses]: the construction depends
      on the parser only through its result on the template.  No fill, and
      no text printed from a fill, reaches the parser. *)
  Theorem fill_never_parses :
    forall parse parse' own grants budget template holes fills,
      parse template = parse' template ->
      construct parse own grants budget template holes fills =
      construct parse' own grants budget template holes fills.
  Proof.
    intros parse parse' own grants budget template holes fills Hsame.
    unfold construct. rewrite Hsame. reflexivity.
  Qed.

  Theorem construction_accepts_iff_every_fill_accepts :
    forall parse own grants budget template holes fills term receipts remaining,
      construct parse own grants budget template holes fills = Constructed term receipts remaining <->
      exists skeleton values,
        parse template = Some skeleton /\
        fill_set_ok skeleton holes = true /\
        AllAccepted (convert_fill own grants) budget holes fills values receipts remaining /\
        admission_accepts_all own holes values = true /\
        term = graft skeleton values.
  Proof.
    intros parse own grants budget template holes fills term receipts remaining.
    unfold construct. split.
    - intros Hconstruct.
      destruct (parse template) as [skeleton|] eqn:Hparse; cbn beta iota in Hconstruct;
        [|discriminate Hconstruct].
      destruct (fill_set_ok skeleton holes) eqn:Hfill_set; cbn beta iota in Hconstruct;
        [|discriminate Hconstruct].
      destruct (existsb holds_name fills) eqn:Hnames; cbn beta iota in Hconstruct;
        [discriminate Hconstruct|].
      destruct (convert_all (convert_fill own grants) budget holes fills)
        as [values receipts' remaining'| |reason] eqn:Hall; cbn beta iota in Hconstruct;
        try discriminate Hconstruct.
      destruct (admission_accepts_all own holes values) eqn:Hadmission; cbn beta iota in Hconstruct;
        [|discriminate Hconstruct].
      injection Hconstruct as <- <- <-.
      exists skeleton, values. split; [reflexivity|]. split; [exact Hfill_set|].
      split; [apply convert_all_all_accepted; exact Hall|]. split; [exact Hadmission|reflexivity].
    - intros (skeleton & values & Hparse & Hfill_set & Hall & Hadmission & ->).
      rewrite Hparse. cbn beta iota. rewrite Hfill_set. cbn beta iota.
      rewrite (proj2 (existsb_false_iff_forall _ holds_name fills)
                 (all_accepted_fills_hold_no_name own grants budget holes fills values receipts
                    remaining Hall)).
      cbn beta iota.
      rewrite (all_accepted_convert_all _ _ _ _ _ _ _ Hall). cbn beta iota.
      rewrite Hadmission. reflexivity.
  Qed.

  (** Ruling OQ3 for a construction: when no fill holds an unforgeable
      name, a fill that the conversion reaches and that aborts makes the
      construction abort with its reason.  The premise on names is needed
      since decision C2: a fill that holds a name aborts the construction
      first, wherever it is ([named_fill_aborts_construction]). *)
  Theorem construction_failure_aborts :
    forall parse own grants budget template holes fills skeleton reached_budget hole fill reason,
      parse template = Some skeleton ->
      fill_set_ok skeleton holes = true ->
      Forall (fun term => holds_name term = false) fills ->
      Reaches (convert_fill own grants) budget holes fills reached_budget hole fill ->
      convert_fill own grants reached_budget hole fill = FillAborts reason ->
      construct parse own grants budget template holes fills = ConstructAborts reason.
  Proof.
    intros parse own grants budget template holes fills skeleton reached_budget hole fill reason
           Hparse Hfill_set Hnames Hreaches Hfill.
    destruct (reached_failure_decides (convert_fill own grants) budget holes fills reached_budget
                hole fill Hreaches) as [_ Habort].
    unfold construct. rewrite Hparse. cbn beta iota. rewrite Hfill_set. cbn beta iota.
    rewrite (proj2 (existsb_false_iff_forall _ holds_name fills) Hnames). cbn beta iota.
    rewrite (Habort reason Hfill). reflexivity.
  Qed.

  (** Ruling OQ3 for a construction: when no fill holds an unforgeable
      name, an unmapped fill that the conversion reaches gives no edge.
      Without that premise, a later fill that holds a name makes the
      construction abort instead (decision C2). *)
  Theorem construction_unmapped_gives_no_edge :
    forall parse own grants budget template holes fills skeleton reached_budget hole fill,
      parse template = Some skeleton ->
      fill_set_ok skeleton holes = true ->
      Forall (fun term => holds_name term = false) fills ->
      Reaches (convert_fill own grants) budget holes fills reached_budget hole fill ->
      convert_fill own grants reached_budget hole fill = FillNoEdge ->
      construct parse own grants budget template holes fills = ConstructNoEdge.
  Proof.
    intros parse own grants budget template holes fills skeleton reached_budget hole fill
           Hparse Hfill_set Hnames Hreaches Hfill.
    destruct (reached_failure_decides (convert_fill own grants) budget holes fills reached_budget
                hole fill Hreaches) as [Hnone _].
    unfold construct. rewrite Hparse. cbn beta iota. rewrite Hfill_set. cbn beta iota.
    rewrite (proj2 (existsb_false_iff_forall _ holds_name fills) Hnames). cbn beta iota.
    rewrite (Hnone Hfill). reflexivity.
  Qed.

  (** Decision C2 (ruling 9290, design 25 section 3.6): a fill that holds an
      unforgeable name aborts the construction with [AbortUnforgeableName].
      The premise [In fill fills] allows every position among the holes, so
      the law holds for every hole order.  The conversion of the other
      fills does not matter: an earlier fill that is unmapped, or that
      aborts for another reason, does not hide the name. *)
  Theorem named_fill_aborts_construction :
    forall parse own grants budget template holes fills skeleton fill,
      parse template = Some skeleton ->
      fill_set_ok skeleton holes = true ->
      In fill fills ->
      holds_name fill = true ->
      construct parse own grants budget template holes fills =
        ConstructAborts AbortUnforgeableName.
  Proof.
    intros parse own grants budget template holes fills skeleton fill Hparse Hfill_set Hin Hname.
    assert (Hsome : existsb holds_name fills = true).
    { apply existsb_exists. exists fill. split; [exact Hin|exact Hname]. }
    unfold construct. rewrite Hparse. cbn beta iota. rewrite Hfill_set. cbn beta iota.
    rewrite Hsome. reflexivity.
  Qed.

  (** Decision C2 without premises on the template: a fill that holds an
      unforgeable name never lets a construction succeed or end without an
      edge.  A template that does not parse, or a fill set that the check
      refuses, aborts with its own reason first. *)
  Theorem named_fill_construction_aborts :
    forall parse own grants budget template holes fills fill,
      In fill fills ->
      holds_name fill = true ->
      exists reason,
        construct parse own grants budget template holes fills = ConstructAborts reason.
  Proof.
    intros parse own grants budget template holes fills fill Hin Hname.
    destruct (parse template) as [skeleton|] eqn:Hparse.
    - destruct (fill_set_ok skeleton holes) eqn:Hfill_set.
      + exists AbortUnforgeableName.
        exact (named_fill_aborts_construction parse own grants budget template holes fills
                 skeleton fill Hparse Hfill_set Hin Hname).
      + exists AbortFillSet. unfold construct. rewrite Hparse. cbn beta iota.
        rewrite Hfill_set. reflexivity.
    - exists AbortTemplate. unfold construct. rewrite Hparse. reflexivity.
  Qed.

  (** One budget covers every conversion of a construction. *)
  Theorem construction_one_budget :
    forall parse own grants budget template holes fills term receipts remaining,
      construct parse own grants budget template holes fills = Constructed term receipts remaining ->
      remaining <= budget.
  Proof.
    intros parse own grants budget template holes fills term receipts remaining Hconstruct.
    apply construction_accepts_iff_every_fill_accepts in Hconstruct
      as (skeleton & values & _ & _ & Hall & _ & _).
    exact (all_accepted_within_budget (convert_fill own grants)
             (convert_fill_within_budget own grants) budget holes fills values receipts remaining
             Hall).
  Qed.

  Lemma all_accepted_no_names :
    forall own grants budget holes fills values receipts final,
      AllAccepted (convert_fill own grants) budget holes fills values receipts final ->
      Forall (fun value => holds_name value = false) values.
  Proof.
    intros own grants.
    induction 1 as [budget
                   |budget hole holes term terms value values receipts more_receipts remaining
                    final Hone Hrest IH].
    - constructor.
    - constructor; [|exact IH].
      exact (proj2 (accepted_fill_holds_no_name own grants budget hole term value receipts
                      remaining Hone)).
  Qed.

  (** Section 3.6: the grafted fills of a construction hold no unforgeable
      name. *)
  Theorem constructed_fills_hold_no_name :
    forall parse own grants budget template holes fills term receipts remaining,
      construct parse own grants budget template holes fills = Constructed term receipts remaining ->
      exists skeleton values,
        term = graft skeleton values /\ Forall (fun value => holds_name value = false) values.
  Proof.
    intros parse own grants budget template holes fills term receipts remaining Hconstruct.
    apply construction_accepts_iff_every_fill_accepts in Hconstruct
      as (skeleton & values & _ & _ & Hall & _ & Hterm).
    exists skeleton, values. split; [exact Hterm|].
    exact (all_accepted_no_names own grants budget holes fills values receipts remaining Hall).
  Qed.

  (** The parser and the graft add no unforgeable name: template text
      cannot denote one.  This is an explicit premise of the next theorem,
      not a section hypothesis. *)
  Definition GraftKeepsNoName (parse : Template -> option Skeleton) : Prop :=
    forall template skeleton values,
      parse template = Some skeleton ->
      Forall (fun value => holds_name value = false) values ->
      holds_name (graft skeleton values) = false.

  (** Section 3.6: when the parser and the graft add no unforgeable name,
      the constructed term holds none. *)
  Theorem constructed_term_holds_no_name :
    forall parse own grants budget template holes fills term receipts remaining,
      GraftKeepsNoName parse ->
      construct parse own grants budget template holes fills = Constructed term receipts remaining ->
      holds_name term = false.
  Proof.
    intros parse own grants budget template holes fills term receipts remaining Hgraft
           Hconstruct.
    apply construction_accepts_iff_every_fill_accepts in Hconstruct
      as (skeleton & values & Hparse & _ & Hall & _ & ->).
    apply (Hgraft template skeleton values Hparse).
    exact (all_accepted_no_names own grants budget holes fills values receipts remaining Hall).
  Qed.

  (** ** Endpoints from the fill kind (ruling OQ1) *)

  (** The indexes of the grants whose handle carries [fingerprint]. *)
  Fixpoint grant_indexes (fingerprint : Fingerprint) (index : nat) (grants : list Handle)
      : list nat :=
    match grants with
    | [] => []
    | handle :: rest =>
        if fingerprint_eq_dec (handle_fingerprint handle) fingerprint
        then index :: grant_indexes fingerprint (S index) rest
        else grant_indexes fingerprint (S index) rest
    end.

  (** Without new syntax, the kind of the fill gives the endpoint.  A
      reflected tag selects the one handle that carries its fingerprint: the
      construction handle gives [Own], one grant gives [Foreign].  A scalar
      gives [Host].  Any other fill, and a fingerprint that two handles
      carry, gives no endpoint. *)
  Definition infer_endpoint (own : Handle) (grants : list Handle) (fill : Term)
      : option Endpoint :=
    match reflected_root fill with
    | Some (fingerprint, category) =>
        if fingerprint_eq_dec (handle_fingerprint own) fingerprint
        then match grant_indexes fingerprint 0 grants with
             | [] => Some Own
             | _ => None
             end
        else match grant_indexes fingerprint 0 grants with
             | [grant] => Some (Foreign grant category)
             | _ => None
             end
    | None =>
        match scalar_endpoint fill with
        | Some endpoint => Some (Host endpoint)
        | None => None
        end
    end.

  Lemma grant_indexes_in :
    forall fingerprint grants start index,
      In index (grant_indexes fingerprint start grants) <->
      exists offset handle,
        index = start + offset /\ nth_error grants offset = Some handle /\
        handle_fingerprint handle = fingerprint.
  Proof.
    intros fingerprint grants. induction grants as [|handle rest IH]; intros start index; simpl.
    - split; [intros []|].
      intros (offset & handle & _ & Hnth & _). destruct offset; discriminate Hnth.
    - destruct (fingerprint_eq_dec (handle_fingerprint handle) fingerprint) as [Hmatch|Hmatch].
      + simpl. split.
        * intros [Hhere|Hin].
          -- exists 0, handle. split; [lia|]. split; [reflexivity|exact Hmatch].
          -- apply IH in Hin as (offset & handle' & Hindex & Hnth & Hfingerprint).
             exists (S offset), handle'. split; [lia|]. split; [exact Hnth|exact Hfingerprint].
        * intros (offset & handle' & Hindex & Hnth & Hfingerprint).
          destruct offset as [|offset].
          -- left. lia.
          -- right. apply IH. exists offset, handle'.
             split; [lia|]. split; [exact Hnth|exact Hfingerprint].
      + split.
        * intros Hin. apply IH in Hin as (offset & handle' & Hindex & Hnth & Hfingerprint).
          exists (S offset), handle'. split; [lia|]. split; [exact Hnth|exact Hfingerprint].
        * intros (offset & handle' & Hindex & Hnth & Hfingerprint).
          destruct offset as [|offset].
          -- simpl in Hnth. injection Hnth as <-. contradiction.
          -- apply IH. exists offset, handle'.
             split; [lia|]. split; [exact Hnth|exact Hfingerprint].
  Qed.

  (** Ruling OQ1: an inferred Foreign endpoint names the one grant whose
      handle carries the fingerprint of the fill, and the category of its
      root constructor. *)
  Theorem inferred_foreign_grant_unique :
    forall own grants fill grant category,
      infer_endpoint own grants fill = Some (Foreign grant category) ->
      exists fingerprint foreign,
        reflected_root fill = Some (fingerprint, category) /\
        handle_fingerprint own <> fingerprint /\
        nth_error grants grant = Some foreign /\
        handle_fingerprint foreign = fingerprint /\
        (forall other other_handle,
           nth_error grants other = Some other_handle ->
           handle_fingerprint other_handle = fingerprint -> other = grant).
  Proof.
    intros own grants fill grant category Hinfer. unfold infer_endpoint in Hinfer.
    destruct (reflected_root fill) as [[fingerprint root_category]|] eqn:Hroot.
    - destruct (fingerprint_eq_dec (handle_fingerprint own) fingerprint) as [Hown|Hown];
        cbn beta iota in Hinfer.
      + destruct (grant_indexes fingerprint 0 grants); discriminate Hinfer.
      + destruct (grant_indexes fingerprint 0 grants) as [|only [|other rest]] eqn:Hindexes;
          try discriminate Hinfer.
        injection Hinfer as <- <-.
        assert (Hin : In only (grant_indexes fingerprint 0 grants)).
        { rewrite Hindexes. left. reflexivity. }
        apply grant_indexes_in in Hin as (offset & foreign & Hindex & Hnth & Hfingerprint).
        simpl in Hindex. subst only.
        exists fingerprint, foreign. split; [reflexivity|]. split; [exact Hown|].
        split; [exact Hnth|]. split; [exact Hfingerprint|].
        intros other other_handle Hother Hother_fingerprint.
        assert (Hother_in : In other (grant_indexes fingerprint 0 grants)).
        { apply grant_indexes_in. exists other, other_handle.
          split; [reflexivity|]. split; [exact Hother|exact Hother_fingerprint]. }
        rewrite Hindexes in Hother_in. destruct Hother_in as [Hsame|[]].
        symmetry. exact Hsame.
    - destruct (scalar_endpoint fill); discriminate Hinfer.
  Qed.

  (** Ruling OQ1: two grants that carry the fingerprint of a fill need an
      explicit claim, so the kind of the fill gives no endpoint. *)
  Theorem two_grants_need_claim :
    forall own grants fill fingerprint category first second first_handle second_handle,
      reflected_root fill = Some (fingerprint, category) ->
      first <> second ->
      nth_error grants first = Some first_handle ->
      nth_error grants second = Some second_handle ->
      handle_fingerprint first_handle = fingerprint ->
      handle_fingerprint second_handle = fingerprint ->
      infer_endpoint own grants fill = None.
  Proof.
    intros own grants fill fingerprint category first second first_handle second_handle
           Hroot Hdifferent Hfirst Hsecond Hfirst_fingerprint Hsecond_fingerprint.
    assert (Hfirst_in : In first (grant_indexes fingerprint 0 grants)).
    { apply grant_indexes_in. exists first, first_handle.
      split; [reflexivity|]. split; [exact Hfirst|exact Hfirst_fingerprint]. }
    assert (Hsecond_in : In second (grant_indexes fingerprint 0 grants)).
    { apply grant_indexes_in. exists second, second_handle.
      split; [reflexivity|]. split; [exact Hsecond|exact Hsecond_fingerprint]. }
    unfold infer_endpoint. rewrite Hroot. cbn beta iota.
    destruct (fingerprint_eq_dec (handle_fingerprint own) fingerprint) as [Hown|Hown];
      cbn beta iota;
      destruct (grant_indexes fingerprint 0 grants) as [|only [|other rest]];
      try reflexivity; try (destruct Hfirst_in; fail).
    exfalso. destruct Hfirst_in as [Hfirst_only|[]]. destruct Hsecond_in as [Hsecond_only|[]].
    apply Hdifferent. rewrite <- Hfirst_only, <- Hsecond_only. reflexivity.
  Qed.

  (** Ruling OQ1: a grant that carries the fingerprint of the construction
      handle also needs an explicit claim. *)
  Theorem own_and_grant_need_claim :
    forall own grants fill category grant foreign,
      reflected_root fill = Some (handle_fingerprint own, category) ->
      nth_error grants grant = Some foreign ->
      handle_fingerprint foreign = handle_fingerprint own ->
      infer_endpoint own grants fill = None.
  Proof.
    intros own grants fill category grant foreign Hroot Hgrant Hfingerprint.
    assert (Hin : In grant (grant_indexes (handle_fingerprint own) 0 grants)).
    { apply grant_indexes_in. exists grant, foreign.
      split; [reflexivity|]. split; [exact Hgrant|exact Hfingerprint]. }
    unfold infer_endpoint. rewrite Hroot. cbn beta iota.
    destruct (fingerprint_eq_dec (handle_fingerprint own) (handle_fingerprint own))
      as [_|Hdifferent]; [|exfalso; apply Hdifferent; reflexivity].
    cbn beta iota.
    destruct (grant_indexes (handle_fingerprint own) 0 grants) as [|only rest];
      [destruct Hin|reflexivity].
  Qed.

  Theorem inferred_own_iff :
    forall own grants fill,
      infer_endpoint own grants fill = Some Own <->
      exists category,
        reflected_root fill = Some (handle_fingerprint own, category) /\
        grant_indexes (handle_fingerprint own) 0 grants = [].
  Proof.
    intros own grants fill. split.
    - intros Hinfer. unfold infer_endpoint in Hinfer.
      destruct (reflected_root fill) as [[fingerprint category]|] eqn:Hroot.
      + destruct (fingerprint_eq_dec (handle_fingerprint own) fingerprint) as [Hown|Hown];
          cbn beta iota in Hinfer.
        * destruct (grant_indexes fingerprint 0 grants) as [|only rest] eqn:Hindexes;
            [|discriminate Hinfer].
          exists category. rewrite Hown. split; [reflexivity|exact Hindexes].
        * destruct (grant_indexes fingerprint 0 grants) as [|only [|other rest]];
            discriminate Hinfer.
      + destruct (scalar_endpoint fill); discriminate Hinfer.
    - intros (category & Hroot & Hindexes). unfold infer_endpoint. rewrite Hroot. cbn beta iota.
      destruct (fingerprint_eq_dec (handle_fingerprint own) (handle_fingerprint own))
        as [_|Hdifferent]; [|exfalso; apply Hdifferent; reflexivity].
      cbn beta iota. rewrite Hindexes. reflexivity.
  Qed.

  Theorem inferred_host_iff :
    forall own grants fill endpoint,
      infer_endpoint own grants fill = Some (Host endpoint) <->
      reflected_root fill = None /\ scalar_endpoint fill = Some endpoint.
  Proof.
    intros own grants fill endpoint. unfold infer_endpoint. split.
    - intros Hinfer.
      destruct (reflected_root fill) as [[fingerprint category]|] eqn:Hroot.
      + destruct (fingerprint_eq_dec (handle_fingerprint own) fingerprint);
          destruct (grant_indexes fingerprint 0 grants) as [|only [|other rest]];
          discriminate Hinfer.
      + destruct (scalar_endpoint fill) as [found|] eqn:Hscalar; [|discriminate Hinfer].
        injection Hinfer as <-. split; reflexivity.
    - intros [Hroot Hscalar]. rewrite Hroot, Hscalar. reflexivity.
  Qed.

  Theorem inferred_foreign_iff :
    forall own grants fill grant category,
      infer_endpoint own grants fill = Some (Foreign grant category) <->
      exists fingerprint,
        reflected_root fill = Some (fingerprint, category) /\
        handle_fingerprint own <> fingerprint /\
        grant_indexes fingerprint 0 grants = [grant].
  Proof.
    intros own grants fill grant category. unfold infer_endpoint. split.
    - intros Hinfer.
      destruct (reflected_root fill) as [[fingerprint root_category]|] eqn:Hroot.
      + destruct (fingerprint_eq_dec (handle_fingerprint own) fingerprint) as [Hown|Hown];
          cbn beta iota in Hinfer.
        * destruct (grant_indexes fingerprint 0 grants); discriminate Hinfer.
        * destruct (grant_indexes fingerprint 0 grants) as [|only [|other rest]] eqn:Hindexes;
            try discriminate Hinfer.
          injection Hinfer as <- <-.
          exists fingerprint. split; [reflexivity|]. split; [exact Hown|exact Hindexes].
      + destruct (scalar_endpoint fill); discriminate Hinfer.
    - intros (fingerprint & Hroot & Hown & Hindexes). rewrite Hroot. cbn beta iota.
      destruct (fingerprint_eq_dec (handle_fingerprint own) fingerprint) as [Hsame|_];
        [contradiction|].
      cbn beta iota. rewrite Hindexes. reflexivity.
  Qed.

  (** Ruling OQ1, every case without an endpoint.  The kind of the fill
      gives no endpoint exactly when the fill is neither reflected nor a
      scalar, or its fingerprint does not select exactly one handle.  A
      fill without an explicit claim is then refused. *)
  Theorem inferred_none_iff :
    forall own grants fill,
      infer_endpoint own grants fill = None <->
      (reflected_root fill = None /\ scalar_endpoint fill = None) \/
      (exists fingerprint category,
         reflected_root fill = Some (fingerprint, category) /\
         ((handle_fingerprint own = fingerprint /\ grant_indexes fingerprint 0 grants <> []) \/
          (handle_fingerprint own <> fingerprint /\
           length (grant_indexes fingerprint 0 grants) <> 1))).
  Proof.
    intros own grants fill. unfold infer_endpoint.
    destruct (reflected_root fill) as [[fingerprint category]|] eqn:Hroot.
    - destruct (fingerprint_eq_dec (handle_fingerprint own) fingerprint) as [Hown|Hown];
        cbn beta iota.
      + destruct (grant_indexes fingerprint 0 grants) as [|only rest] eqn:Hindexes.
        * split; [intros Hnone; discriminate Hnone|].
          intros [(Hsame & _)
                 |(fingerprint' & category' & Hsame & [(_ & Hnonempty)|(Hdifferent & _)])].
          -- discriminate Hsame.
          -- injection Hsame as <- <-. exfalso. apply Hnonempty. exact Hindexes.
          -- injection Hsame as <- <-. exfalso. apply Hdifferent. exact Hown.
        * split; [intros _|intros _; reflexivity].
          right. exists fingerprint, category. split; [reflexivity|].
          left. split; [exact Hown|rewrite Hindexes; discriminate].
      + destruct (grant_indexes fingerprint 0 grants) as [|only [|other rest]] eqn:Hindexes.
        * split; [intros _|intros _; reflexivity].
          right. exists fingerprint, category. split; [reflexivity|].
          right. split; [exact Hown|rewrite Hindexes; simpl; discriminate].
        * split; [intros Hnone; discriminate Hnone|].
          intros [(Hsame & _)
                 |(fingerprint' & category' & Hsame & [(Hsame_own & _)|(_ & Hlength)])].
          -- discriminate Hsame.
          -- injection Hsame as <- <-. exfalso. apply Hown. exact Hsame_own.
          -- injection Hsame as <- <-. exfalso. rewrite Hindexes in Hlength.
             apply Hlength. reflexivity.
        * split; [intros _|intros _; reflexivity].
          right. exists fingerprint, category. split; [reflexivity|].
          right. split; [exact Hown|rewrite Hindexes; simpl; discriminate].
    - destruct (scalar_endpoint fill) as [endpoint|] eqn:Hscalar.
      + split; [intros Hnone; discriminate Hnone|].
        intros [(_ & Hsame)|(fingerprint & category & Hsame & _)]; discriminate Hsame.
      + split; [intros _; left; split; reflexivity|intros _; reflexivity].
  Qed.

  (** Ruling OQ1: an inferred Foreign endpoint passes the grant check of
      the conversion. *)
  Theorem inferred_foreign_passes_grant_check :
    forall own grants fill grant category,
      infer_endpoint own grants fill = Some (Foreign grant category) ->
      exists foreign,
        nth_error grants grant = Some foreign /\ grant_matches foreign category fill = true.
  Proof.
    intros own grants fill grant category Hinfer.
    destruct (inferred_foreign_grant_unique own grants fill grant category Hinfer)
      as (fingerprint & foreign & Hroot & _ & Hgrant & Hfingerprint & _).
    exists foreign. split; [exact Hgrant|].
    apply grant_matches_true. rewrite Hroot, Hfingerprint. reflexivity.
  Qed.

  (** ** The conversion of an inferred endpoint (decision C5) *)

  (** [chain_applies foreign own foreign_category category (first, second)]:
      [first] starts at the foreign category, [second] ends at the own
      category, and the chain check holds, so [first] ends and [second]
      starts at one shared host endpoint under one host signature and one
      codec profile. *)
  Definition chain_applies (foreign own : Handle) (foreign_category category : Category)
      (candidate : Relation * Relation) : bool :=
    if side_eq_dec (relation_input (fst candidate))
         (GuestSide (handle_language foreign) foreign_category)
    then if side_eq_dec (relation_output (snd candidate)) (own_side own category)
         then chain_check (fst candidate) (snd candidate)
         else false
    else false.

  (** The applicable chains: each pair of a relation of the grant and a
      relation of the construction handle that [chain_applies] accepts. *)
  Definition applicable_chains (foreign own : Handle) (foreign_category category : Category)
      : list (Relation * Relation) :=
    filter (chain_applies foreign own foreign_category category)
      (list_prod (image_relations foreign) (image_relations own)).

  (** Decision C5 (FLT FIPS 779): an inferred Foreign endpoint uses the
      unique applicable chain, as [select_relation] uses the unique
      applicable relation when no projection is named. *)
  Definition select_chain (foreign own : Handle) (foreign_category category : Category)
      : option (Relation * Relation) :=
    match applicable_chains foreign own foreign_category category with
    | [chain] => Some chain
    | _ => None
    end.

  (** A pair applies exactly when its first relation is an applicable
      relation of the grant from the foreign category to some shared host
      endpoint, its second relation is an applicable relation of the
      construction handle from that endpoint to the own category, and the
      chain is well formed. *)
  Theorem applicable_chain_iff :
    forall foreign own foreign_category category first second,
      In (first, second) (applicable_chains foreign own foreign_category category) <->
      exists shared,
        In first (applicable_relations foreign
                    (GuestSide (handle_language foreign) foreign_category) (HostSide shared)) /\
        In second (applicable_relations own (HostSide shared) (own_side own category)) /\
        ChainWellFormed first second.
  Proof.
    intros foreign own foreign_category category first second. unfold applicable_chains. split.
    - intros Hin. apply filter_In in Hin as (Hpair & Happlies).
      apply in_prod_iff in Hpair as (Hfirst_in & Hsecond_in).
      unfold chain_applies in Happlies. cbn [fst snd] in Happlies.
      destruct (side_eq_dec (relation_input first)
                  (GuestSide (handle_language foreign) foreign_category)) as [Hinput|Hinput];
        [|discriminate Happlies].
      destruct (side_eq_dec (relation_output second) (own_side own category))
        as [Houtput|Houtput]; [|discriminate Happlies].
      pose proof (proj1 (chain_well_formed_iff_shared_endpoint first second) Happlies)
        as Hwell_formed.
      destruct Hwell_formed as ((shared & Hshared_output & Hshared_input) & Hsignature & Hprofile).
      exists shared. split; [|split].
      + apply applicable_relations_in. split; [exact Hfirst_in|]. split; assumption.
      + apply applicable_relations_in. split; [exact Hsecond_in|]. split; assumption.
      + split; [exists shared; split; assumption|]. split; assumption.
    - intros (shared & Hfirst & Hsecond & Hwell_formed).
      apply applicable_relations_in in Hfirst as (Hfirst_in & Hinput & _).
      apply applicable_relations_in in Hsecond as (Hsecond_in & _ & Houtput).
      apply filter_In. split; [apply in_prod_iff; split; assumption|].
      unfold chain_applies. cbn [fst snd].
      destruct (side_eq_dec (relation_input first)
                  (GuestSide (handle_language foreign) foreign_category)) as [_|Hinput'];
        [|contradiction].
      destruct (side_eq_dec (relation_output second) (own_side own category)) as [_|Houtput'];
        [|contradiction].
      apply chain_well_formed_iff_shared_endpoint. exact Hwell_formed.
  Qed.

  (** Decision C5, the uniqueness theorem.  It mirrors
      [unnamed_selection_unique]: the selection gives a chain exactly when
      that chain is the only applicable one. *)
  Theorem inferred_chain_selection_unique :
    forall foreign own foreign_category category first second,
      select_chain foreign own foreign_category category = Some (first, second) <->
      applicable_chains foreign own foreign_category category = [(first, second)].
  Proof.
    intros foreign own foreign_category category first second. unfold select_chain. split.
    - intros Hselect.
      destruct (applicable_chains foreign own foreign_category category)
        as [|only [|other rest]]; try discriminate Hselect.
      injection Hselect as ->. reflexivity.
    - intros Happlicable. rewrite Happlicable. reflexivity.
  Qed.

  Lemma selected_chain_shares_endpoint :
    forall foreign own foreign_category category first second,
      select_chain foreign own foreign_category category = Some (first, second) ->
      exists shared,
        relation_output first = HostSide shared /\ relation_input second = HostSide shared.
  Proof.
    intros foreign own foreign_category category first second Hselect.
    apply inferred_chain_selection_unique in Hselect.
    assert (Hin : In (first, second) (applicable_chains foreign own foreign_category category)).
    { rewrite Hselect. left. reflexivity. }
    apply applicable_chain_iff in Hin as (shared & _ & _ & Hwell_formed).
    destruct Hwell_formed as ((shared' & Houtput & Hinput) & _).
    exists shared'. split; [exact Houtput|exact Hinput].
  Qed.

  (** A fill whose kind gives [Foreign grant foreign_category]: the grant
      check of ruling OQ1, the unique applicable chain, then the two legs
      of [chain_legs] with one budget.  No applicable pair, or more than
      one, aborts with [AbortSpec].  The [GuestSide] branch cannot be
      taken, because the chain check needs a host output
      ([selected_chain_shares_endpoint]). *)
  Definition inferred_chain_fill (own : Handle) (grants : list Handle) (budget : nat)
      (category : Category) (grant : nat) (foreign_category : Category) (fill : Term)
      : FillOutcome :=
    match nth_error grants grant with
    | None => FillAborts AbortGrant
    | Some foreign =>
        if grant_matches foreign foreign_category fill then
          match select_chain foreign own foreign_category category with
          | Some (first, second) =>
              match relation_output first with
              | HostSide shared => chain_legs own foreign shared first second fill budget
              | GuestSide _ _ => FillAborts AbortSpec
              end
          | None => FillAborts AbortSpec
          end
        else FillAborts AbortGrant
    end.

  (** The conversion of a fill into a hole that declares only its own
      [category]: the name check of section 3.6, then the endpoint that the
      kind of the fill gives (ruling OQ1).  Own uses the identity.  Host
      uses the unique applicable projection (FLT FIPS 779).  Foreign uses
      the unique applicable chain (decision C5).  A fill whose kind gives no
      endpoint is refused ([inferred_none_iff]).  The design names no reason
      for that refusal, and the model uses [AbortSpec]. *)
  Definition convert_inferred_fill (own : Handle) (grants : list Handle) (budget : nat)
      (category : Category) (fill : Term) : FillOutcome :=
    if holds_name fill then FillAborts AbortUnforgeableName
    else
      match infer_endpoint own grants fill with
      | Some Own => FillAccepted fill [] budget
      | Some (Host endpoint) => host_fill own budget category endpoint None fill
      | Some (Foreign grant foreign_category) =>
          inferred_chain_fill own grants budget category grant foreign_category fill
      | None => FillAborts AbortSpec
      end.

  (** Decision C5 at the fill: an accepted fill with an inferred Foreign
      endpoint used the only applicable chain.  It keeps the receipts of
      both legs, and the second leg starts with the budget that the first
      leg leaves. *)
  Theorem inferred_foreign_fill_uses_unique_chain :
    forall own grants budget category fill value receipts remaining grant foreign_category,
      infer_endpoint own grants fill = Some (Foreign grant foreign_category) ->
      convert_inferred_fill own grants budget category fill =
        FillAccepted value receipts remaining ->
      exists foreign first second middle first_family middle_budget second_family,
        nth_error grants grant = Some foreign /\
        applicable_chains foreign own foreign_category category = [(first, second)] /\
        run_projection foreign GuestToHost first fill budget =
          Completed first_family middle_budget /\
        run_projection own HostToGuest second middle middle_budget =
          Completed second_family remaining /\
        first_family <> [] /\ second_family <> [] /\
        receipts = [map snd first_family; map snd second_family].
  Proof.
    intros own grants budget category fill value receipts remaining grant foreign_category
           Hinfer Hconvert.
    unfold convert_inferred_fill in Hconvert.
    destruct (holds_name fill); cbn beta iota in Hconvert; [discriminate Hconvert|].
    rewrite Hinfer in Hconvert. cbn beta iota in Hconvert.
    unfold inferred_chain_fill in Hconvert.
    destruct (nth_error grants grant) as [foreign|] eqn:Hgrant; cbn beta iota in Hconvert;
      [|discriminate Hconvert].
    destruct (grant_matches foreign foreign_category fill); cbn beta iota in Hconvert;
      [|discriminate Hconvert].
    destruct (select_chain foreign own foreign_category category) as [[first second]|]
      eqn:Hselect; cbn beta iota in Hconvert; [|discriminate Hconvert].
    destruct (relation_output first) as [shared|output_language output_category];
      cbn beta iota in Hconvert; [|discriminate Hconvert].
    unfold chain_legs in Hconvert.
    destruct (run_leg foreign GuestToHost first fill budget)
      as [middle first_receipts middle_budget| |reason] eqn:Hfirst_leg;
      cbn beta iota in Hconvert; try discriminate Hconvert.
    destruct (holds_name middle); cbn beta iota in Hconvert; [discriminate Hconvert|].
    destruct (in_carrier_domain shared middle); cbn beta iota in Hconvert;
      [|discriminate Hconvert].
    unfold close_leg in Hconvert.
    destruct (run_leg own HostToGuest second middle middle_budget)
      as [selected second_receipts final| |reason] eqn:Hsecond_leg;
      cbn beta iota in Hconvert; try discriminate Hconvert.
    destruct (holds_name selected); cbn beta iota in Hconvert; [discriminate Hconvert|].
    injection Hconvert as <- <- <-.
    apply inferred_chain_selection_unique in Hselect.
    apply run_leg_selected_iff in Hfirst_leg
      as (first_family & Hfirst_run & Hfirst_nonempty & _ & ->).
    apply run_leg_selected_iff in Hsecond_leg
      as (second_family & Hsecond_run & Hsecond_nonempty & _ & ->).
    exists foreign, first, second, middle, first_family, middle_budget, second_family.
    split; [first [exact Hgrant|reflexivity]|].
    split; [exact Hselect|]. split; [exact Hfirst_run|]. split; [exact Hsecond_run|].
    split; [exact Hfirst_nonempty|]. split; [exact Hsecond_nonempty|reflexivity].
  Qed.

  (** Decision C5, the abort theorem: when no chain applies, or more than
      one, a fill with an inferred Foreign endpoint aborts with
      [AbortSpec]. *)
  Theorem inferred_chain_not_unique_aborts :
    forall own grants budget category fill grant foreign_category foreign,
      holds_name fill = false ->
      infer_endpoint own grants fill = Some (Foreign grant foreign_category) ->
      nth_error grants grant = Some foreign ->
      length (applicable_chains foreign own foreign_category category) <> 1 ->
      convert_inferred_fill own grants budget category fill = FillAborts AbortSpec.
  Proof.
    intros own grants budget category fill grant foreign_category foreign Hname Hinfer Hgrant
           Hlength.
    destruct (inferred_foreign_passes_grant_check own grants fill grant foreign_category Hinfer)
      as (foreign' & Hgrant' & Hmatches).
    rewrite Hgrant in Hgrant'. injection Hgrant' as <-.
    unfold convert_inferred_fill. rewrite Hname, Hinfer. cbn beta iota.
    unfold inferred_chain_fill. rewrite Hgrant. cbn beta iota. rewrite Hmatches. cbn beta iota.
    unfold select_chain.
    destruct (applicable_chains foreign own foreign_category category)
      as [|only [|other rest]];
      [reflexivity|exfalso; apply Hlength; reflexivity|reflexivity].
  Qed.
End HoleFills.

Print Assumptions existsb_false_iff_forall.

Print Assumptions chain_well_formed_iff_shared_endpoint.
Print Assumptions selected_relation_in_image.
Print Assumptions unnamed_selection_unique.
Print Assumptions run_leg_selected_iff.
Print Assumptions run_leg_unmapped_iff.
Print Assumptions run_leg_aborts_iff.
Print Assumptions fill_accepted_iff_unique_complete.
Print Assumptions fill_holding_name_refused.
Print Assumptions mismatched_conversion_refused.
Print Assumptions accepted_fill_holds_no_name.
Print Assumptions convert_fill_within_budget.
Print Assumptions host_fill_one_projection.
Print Assumptions foreign_fill_uses_named_grant.
Print Assumptions chain_retains_both_receipts.
Print Assumptions chain_one_budget.
Print Assumptions accepted_chain_well_formed.
Print Assumptions fill_failure_aborts.
Print Assumptions projection_failure_aborts.
Print Assumptions named_output_aborts.
Print Assumptions unmapped_fill_gives_no_edge.
Print Assumptions fill_outcome_cases.
Print Assumptions out_of_domain_fill_refused.
Print Assumptions out_of_domain_middle_refused.
Print Assumptions pattern_conversion_non_firing.
Print Assumptions capture_plan_binds_every_capture.
Print Assumptions capture_conversion_non_firing.
Print Assumptions accepted_capture_holds_no_name.
Print Assumptions capture_host_one_projection.
Print Assumptions capture_chain_retains_both_receipts.
Print Assumptions capture_chain_one_budget.
Print Assumptions capture_convert_within_budget.
Print Assumptions fill_never_parses.
Print Assumptions construction_accepts_iff_every_fill_accepts.
Print Assumptions construction_failure_aborts.
Print Assumptions construction_unmapped_gives_no_edge.
Print Assumptions named_fill_aborts_construction.
Print Assumptions named_fill_construction_aborts.
Print Assumptions construction_one_budget.
Print Assumptions constructed_fills_hold_no_name.
Print Assumptions constructed_term_holds_no_name.
Print Assumptions inferred_foreign_grant_unique.
Print Assumptions two_grants_need_claim.
Print Assumptions own_and_grant_need_claim.
Print Assumptions inferred_own_iff.
Print Assumptions inferred_host_iff.
Print Assumptions inferred_foreign_iff.
Print Assumptions inferred_none_iff.
Print Assumptions inferred_foreign_passes_grant_check.
Print Assumptions applicable_chain_iff.
Print Assumptions inferred_chain_selection_unique.
Print Assumptions selected_chain_shares_endpoint.
Print Assumptions inferred_foreign_fill_uses_unique_chain.
Print Assumptions inferred_chain_not_unique_aborts.
