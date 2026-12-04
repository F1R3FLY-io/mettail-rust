From Stdlib Require Import List Bool Arith.
Import ListNotations.
Set Implicit Arguments.

Module AccountedSelectedComparison.

Inductive Site :=
| InspectPair | InspectLeaf | InspectVectorPair
| NativeLeaf (work : nat)
| ReservePairs (count : nat)
| PushPair | PopPair | CompareEventTag | CompareStreamLength.

Definition byte_equality_work left right :=
  6 + if Nat.eqb left right then left + right else 0.
Definition logical_pair_bytes count := 16 * count.

Inductive LeafProfile := PrimitiveProfile
| BytesProfile (left right : nat)
| RecordProfile (fixed_groups : nat) (byte_ranges : list (nat * nat))
    (paired_vector_inspections : nat).

Definition profile_work profile :=
  match profile with
  | PrimitiveProfile => 2
  | BytesProfile left right => byte_equality_work left right
  | RecordProfile fixed ranges _ => fixed +
      fold_right (fun pair rest => byte_equality_work (fst pair) (snd pair) + rest) 0 ranges
  end.

Definition profile_metadata profile :=
  match profile with
  | RecordProfile _ _ inspections => repeat InspectVectorPair inspections
  | _ => []
  end.

Section OriginalLeaves.
Context {Leaf : Type}.
Variable original_leaf_eq : Leaf -> Leaf -> bool.
Variable original_profile : Leaf -> Leaf -> LeafProfile.
Definition leaf_metadata left right := profile_metadata (original_profile left right).
Definition leaf_work left right := profile_work (original_profile left right).

Inductive Predicate :=
| Relation (name args negated : Leaf)
| Quantified (quantifier variable domain : Leaf) (body : Predicate)
| AcMatch (bag elements rest : Leaf)
| And (left right : Predicate)
| Or (left right : Predicate)
| Not (body : Predicate)
| Implies (left right : Predicate)
| Top.

Inductive ComparisonProgram :=
| Done (answer : bool)
| Visit (site : Site) (next : ComparisonProgram)
| CompareLeaf (left right : Leaf) (yes no : ComparisonProgram).

Fixpoint sequence first next :=
  match first with
  | Done answer => if answer then next else Done false
  | Visit site rest => Visit site (sequence rest next)
  | CompareLeaf left right yes no =>
      CompareLeaf left right (sequence yes next) (sequence no next)
  end.

Fixpoint visits sites next :=
  match sites with [] => next | site :: rest => Visit site (visits rest next) end.

Definition compare_leaf left right :=
  Visit InspectLeaf (visits (leaf_metadata left right)
    (CompareLeaf left right (Done true) (Done false))).

Definition leaf_fields a b c x y z next :=
  sequence (compare_leaf a x)
    (sequence (compare_leaf b y) (sequence (compare_leaf c z) next)).

Definition push_one next := Visit (ReservePairs 1) (Visit PushPair next).
Definition push_two next :=
  Visit (ReservePairs 2) (Visit PushPair (Visit PushPair next)).

Fixpoint predicate_body left right : ComparisonProgram :=
  Visit PopPair (Visit InspectPair
    (match left, right with
    | Top, Top => Done true
    | Relation a b c, Relation x y z => leaf_fields a b c x y z (Done true)
    | Quantified a b c body, Quantified x y z other =>
        leaf_fields a b c x y z (push_one (predicate_body body other))
    | AcMatch a b c, AcMatch x y z => leaf_fields a b c x y z (Done true)
    | And a b, And x y
    | Or a b, Or x y
    | Implies a b, Implies x y =>
        push_two (sequence (predicate_body a x) (predicate_body b y))
    | Not body, Not other => push_one (predicate_body body other)
    | _, _ => Done false
    end)).

Definition predicate_program left right := push_one (predicate_body left right).

Inductive Event :=
| Fields (tag : nat) (fields : list Leaf)
| PredicateEvent (predicate : Predicate).

Fixpoint fields_program left right :=
  Visit CompareStreamLength
    (match left, right with
    | [], [] => Done true
    | l :: ls, r :: rs => sequence (compare_leaf l r) (fields_program ls rs)
    | _, _ => Done false
    end).

Definition event_program left right := Visit CompareEventTag
  (match left, right with
  | Fields tag fields, Fields other_tag others =>
      if Nat.eqb tag other_tag then fields_program fields others else Done false
  | PredicateEvent predicate, PredicateEvent other => predicate_program predicate other
  | _, _ => Done false
  end).

Fixpoint original_result program :=
  match program with
  | Done answer => answer
  | Visit _ next => original_result next
  | CompareLeaf left right yes no =>
      if original_leaf_eq left right then original_result yes else original_result no
  end.

Inductive Call := Observe (site : Site) | OriginalLeaf (left right : Leaf).

Fixpoint original_calls program :=
  match program with
  | Done _ => []
  | Visit site next => Observe site :: original_calls next
  | CompareLeaf left right yes no => OriginalLeaf left right ::
      (if original_leaf_eq left right then original_calls yes else original_calls no)
  end.

Inductive Attempt := Paid (site : Site) | Effect (call : Call) | Refused (site : Site).
Definition paid_call call :=
  match call with
  | Observe site => [Paid site; Effect call]
  | OriginalLeaf left right => [Paid (NativeLeaf (leaf_work left right)); Effect call]
  end.

Definition paid_calls calls := flat_map paid_call calls.

Fixpoint effect_calls attempts :=
  match attempts with
  | [] => []
  | Effect call :: rest => call :: effect_calls rest
  | _ :: rest => effect_calls rest
  end.

Context {AdmissionState : Type}.
Variable admit : Site -> AdmissionState -> option AdmissionState.

Inductive Outcome := Answer (answer : bool) | Failure.

Inductive Guarded : ComparisonProgram -> AdmissionState -> list Attempt -> Outcome -> AdmissionState -> Prop :=
| done : forall answer context, Guarded (Done answer) context [] (Answer answer) context
| visit_refused : forall site next context,
    admit site context = None ->
    Guarded (Visit site next) context [Refused site] Failure context
| visit_paid : forall site next context middle attempts outcome final,
    admit site context = Some middle ->
    Guarded next middle attempts outcome final ->
    Guarded (Visit site next) context (Paid site :: Effect (Observe site) :: attempts) outcome final
| leaf_refused : forall left right yes no context,
    admit (NativeLeaf (leaf_work left right)) context = None ->
    Guarded (CompareLeaf left right yes no) context
      [Refused (NativeLeaf (leaf_work left right))] Failure context
| leaf_paid : forall left right yes no context middle attempts outcome final,
    admit (NativeLeaf (leaf_work left right)) context = Some middle ->
    Guarded (if original_leaf_eq left right then yes else no) middle attempts outcome final ->
    Guarded (CompareLeaf left right yes no) context
      (Paid (NativeLeaf (leaf_work left right)) :: Effect (OriginalLeaf left right) :: attempts)
      outcome final.

Theorem guarded_predicate_event_preserves_original_result_and_calls :
  forall program context attempts answer final,
  Guarded program context attempts (Answer answer) final ->
  answer = original_result program /\ attempts = paid_calls (original_calls program).
Proof.
  intros program context attempts answer final H.
  remember (Answer answer) as outcome eqn:E.
  induction H; inversion E; subst; simpl in *.
  - split; reflexivity.
  - destruct (IHGuarded eq_refl) as [Hanswer Hcalls].
    split; [exact Hanswer|]. now rewrite Hcalls.
  - destruct (IHGuarded eq_refl) as [Hanswer Hcalls].
    destruct (original_leaf_eq left right); simpl in *;
      split; [exact Hanswer|now rewrite Hcalls|exact Hanswer|now rewrite Hcalls].
Qed.

Inductive PaidPrefix : list Attempt -> Prop :=
| prefix_empty : PaidPrefix []
| prefix_visit : forall site rest,
    PaidPrefix rest -> PaidPrefix (Paid site :: Effect (Observe site) :: rest)
| prefix_leaf : forall left right rest,
    PaidPrefix rest ->
    PaidPrefix (Paid (NativeLeaf (leaf_work left right)) :: Effect (OriginalLeaf left right) :: rest).

Theorem first_refusal_keeps_only_the_paid_prefix :
  forall program context attempts final,
  Guarded program context attempts Failure final ->
  exists prefix site suffix,
    attempts = prefix ++ [Refused site] /\ PaidPrefix prefix /\
    original_calls program = effect_calls prefix ++ suffix.
Proof.
  intros program context attempts final H.
  remember Failure as outcome eqn:E.
  induction H; inversion E; subst.
  - exists [], site, (original_calls (Visit site next)).
    repeat split; try reflexivity. constructor.
  - destruct (IHGuarded eq_refl) as [prefix [last [suffix [Hcalls [Hpaid Hprefix]]]]].
    exists (Paid site :: Effect (Observe site) :: prefix), last, suffix.
    split; [simpl; now rewrite Hcalls|]. split; [constructor; exact Hpaid|].
    simpl. now rewrite Hprefix.
  - exists [], (NativeLeaf (leaf_work left right)),
      (original_calls (CompareLeaf left right yes no)).
    repeat split; try reflexivity. constructor.
  - destruct (IHGuarded eq_refl) as [prefix [last [suffix [Hcalls [Hpaid Hprefix]]]]].
    exists (Paid (NativeLeaf (leaf_work left right)) :: Effect (OriginalLeaf left right) :: prefix), last, suffix.
    split; [simpl; now rewrite Hcalls|]. split; [constructor; exact Hpaid|].
    simpl. destruct (original_leaf_eq left right); simpl in *; now rewrite Hprefix.
Qed.

Variable paid_view_pair : option Event -> option Event -> AdmissionState -> AdmissionState -> Prop.

Inductive PairedStreams : list Event -> list Event -> AdmissionState -> bool -> AdmissionState -> Prop :=
| streams_empty : forall context final,
    paid_view_pair None None context final -> PairedStreams [] [] context true final
| streams_left_only : forall head rest context final,
    paid_view_pair (Some head) None context final ->
    PairedStreams (head :: rest) [] context false final
| streams_right_only : forall head rest context final,
    paid_view_pair None (Some head) context final ->
    PairedStreams [] (head :: rest) context false final
| streams_different : forall left right ls rs context observed calls final,
    paid_view_pair (Some left) (Some right) context observed ->
    Guarded (event_program left right) observed calls (Answer false) final ->
    PairedStreams (left :: ls) (right :: rs) context false final
| streams_equal_next : forall left right ls rs context observed calls middle answer final,
    paid_view_pair (Some left) (Some right) context observed ->
    Guarded (event_program left right) observed calls (Answer true) middle ->
    PairedStreams ls rs middle answer final ->
    PairedStreams (left :: ls) (right :: rs) context answer final.

Theorem successful_stream_pairing_is_exact_prefill_agreement :
  forall left right context answer final,
  PairedStreams left right context answer final ->
  (answer = true <->
    Forall2 (fun l r => original_result (event_program l r) = true) left right).
Proof.
  intros left right context answer final H. induction H.
  - split; [intro; constructor|intro; reflexivity].
  - split; [discriminate|intro Hpairs; inversion Hpairs].
  - split; [discriminate|intro Hpairs; inversion Hpairs].
  - destruct (guarded_predicate_event_preserves_original_result_and_calls H0) as [Heq _].
    split; [discriminate|intro Hpairs; inversion Hpairs; congruence].
  - destruct (guarded_predicate_event_preserves_original_result_and_calls H0) as [Heq _].
    split.
    + intro Hanswer. constructor; [symmetry; exact Heq|]. now apply IHPairedStreams.
    + intro Hpairs. inversion Hpairs; subst. apply IHPairedStreams. assumption.
Qed.

End OriginalLeaves.
End AccountedSelectedComparison.
