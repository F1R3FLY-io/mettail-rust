(** * Exact structural semantic keys for recursive collections

    Generated semantic metadata advertises the StructuralV2 key ABI.  A
    collection implementation that first reduces each recursive element to a
    finite digest cannot implement that contract: a digest collision erases
    the element, map-pair, or multiplicity witness before the mandatory exact
    comparison can run.

    This model gives each collection entry an exact, framed structural field.
    The concrete byte encoder represents [WireUnary], [WirePair], and
    [WireCounted] with domain tags and length-framed exact child streams.  The
    model keeps those frames as constructors so that the proof addresses the
    collection algebra independently of the already-proved byte-framing
    codec.  Canonical sorting is a representation concern established by
    [CanonicalSemanticArena]; it never replaces exact entry equality here. *)

From Stdlib Require Import List Arith.PeanoNat.
Import ListNotations.

Module ExactCollectionSemanticKey.

  Definition Byte := nat.
  Definition ExactKey := list Byte.

  (** A deliberately colliding finite accelerator.  It is sufficient to
      exhibit why a digest-only collection carrier cannot establish exact
      identity; production accelerators remain legal only before an exact
      fallback. *)
  Definition legacy_digest (_key : ExactKey) : nat := 0.

  Theorem digest_only_observation_is_not_injective :
      exists left right,
        left <> right /\ legacy_digest left = legacy_digest right.
  Proof.
    exists [0], [1]. split; [discriminate | reflexivity].
  Qed.

  Inductive ExactCollection : Type :=
  | ExactSet : list ExactKey -> ExactCollection
  | ExactMap : list (ExactKey * ExactKey) -> ExactCollection
  | ExactBag : nat -> list (ExactKey * nat) -> ExactCollection
  | ExactPathNeutral : ExactCollection
  | ExactPathSet : list ExactKey -> ExactCollection
  | ExactPathMap : list (ExactKey * ExactKey) -> ExactCollection.

  Inductive WireKind : Type :=
  | WireSet
  | WireMap
  | WireBag
  | WirePathNeutral
  | WirePathSet
  | WirePathMap.

  (** These constructors are the typed form of the runtime's domain-separated
      length-framed child writes.  Pair boundaries and bag multiplicities are
      therefore data, never inferred from a digest or display string. *)
  Inductive WireEntry : Type :=
  | WireUnary : ExactKey -> WireEntry
  | WirePair : ExactKey -> ExactKey -> WireEntry
  | WireCounted : ExactKey -> nat -> WireEntry.

  Definition WireCollection : Type :=
    (nat * WireKind * nat * list WireEntry)%type.

  Definition wire_total (wire : WireCollection) : nat :=
    let '(_, _, total, _) := wire in total.

  Definition wire_entries (wire : WireCollection) : list WireEntry :=
    let '(_, _, _, entries) := wire in entries.

  Definition map_unary (keys : list ExactKey) : list WireEntry :=
    map WireUnary keys.

  Definition map_pair (entries : list (ExactKey * ExactKey))
      : list WireEntry :=
    map (fun entry => WirePair (fst entry) (snd entry)) entries.

  Definition map_counted (entries : list (ExactKey * nat))
      : list WireEntry :=
    map (fun entry => WireCounted (fst entry) (snd entry)) entries.

  Definition encode_collection (collection : ExactCollection)
      : WireCollection :=
    match collection with
    | ExactSet keys => (2, WireSet, length keys, map_unary keys)
    | ExactMap entries => (2, WireMap, length entries, map_pair entries)
    | ExactBag total entries =>
        (2, WireBag, total, map_counted entries)
    | ExactPathNeutral => (2, WirePathNeutral, 0, [])
    | ExactPathSet keys =>
        (2, WirePathSet, length keys, map_unary keys)
    | ExactPathMap entries =>
        (2, WirePathMap, length entries, map_pair entries)
    end.

  Lemma map_unary_injective : forall left right,
      map_unary left = map_unary right -> left = right.
  Proof.
    induction left as [|left_key left IH]; destruct right as [|right_key right];
      simpl; intros Hequal; try discriminate; try reflexivity.
    assert (Hhead : WireUnary left_key = WireUnary right_key).
    { exact (f_equal (hd (WireUnary [])) Hequal). }
    assert (Htail : map_unary left = map_unary right).
    { exact (f_equal (@tl WireEntry) Hequal). }
    inversion Hhead. subst right_key. f_equal. now apply IH.
  Qed.

  Lemma map_pair_injective : forall left right,
      map_pair left = map_pair right -> left = right.
  Proof.
    induction left as [|[left_key left_value] left IH];
      destruct right as [|[right_key right_value] right];
      simpl; intros Hequal; try discriminate; try reflexivity.
    assert (Hhead : WirePair left_key left_value =
                    WirePair right_key right_value).
    { exact (f_equal (hd (WireUnary [])) Hequal). }
    assert (Htail : map_pair left = map_pair right).
    { exact (f_equal (@tl WireEntry) Hequal). }
    inversion Hhead. subst right_key right_value. f_equal. now apply IH.
  Qed.

  Lemma map_counted_injective : forall left right,
      map_counted left = map_counted right -> left = right.
  Proof.
    induction left as [|[left_key left_count] left IH];
      destruct right as [|[right_key right_count] right];
      simpl; intros Hequal; try discriminate; try reflexivity.
    assert (Hhead : WireCounted left_key left_count =
                    WireCounted right_key right_count).
    { exact (f_equal (hd (WireUnary [])) Hequal). }
    assert (Htail : map_counted left = map_counted right).
    { exact (f_equal (@tl WireEntry) Hequal). }
    inversion Hhead. subst right_key right_count. f_equal. now apply IH.
  Qed.

  Theorem encode_collection_injective : forall left right,
      encode_collection left = encode_collection right -> left = right.
  Proof.
    intros left right Hequal.
    destruct left; destruct right; simpl in Hequal; try discriminate.
    - f_equal. apply map_unary_injective.
      exact (f_equal wire_entries Hequal).
    - f_equal. apply map_pair_injective.
      exact (f_equal wire_entries Hequal).
    - assert (Htotal := f_equal wire_total Hequal).
      simpl in Htotal. subst n0. f_equal.
      apply map_counted_injective.
      exact (f_equal wire_entries Hequal).
    - reflexivity.
    - f_equal. apply map_unary_injective.
      exact (f_equal wire_entries Hequal).
    - f_equal. apply map_pair_injective.
      exact (f_equal wire_entries Hequal).
  Qed.

  Theorem digest_collision_cannot_merge_exact_collections :
      forall left right,
        left <> right ->
        legacy_digest (concat (map (fun _ => [0])
          (let '(_, _, _, entries) := encode_collection left in entries))) =
        legacy_digest (concat (map (fun _ => [0])
          (let '(_, _, _, entries) := encode_collection right in entries))) ->
        encode_collection left <> encode_collection right.
  Proof.
    intros left right Hdistinct _ Hequal.
    apply Hdistinct. now apply encode_collection_injective.
  Qed.

  Theorem path_modes_are_domain_separated :
      encode_collection ExactPathNeutral <>
        encode_collection (ExactPathSet []) /\
      encode_collection ExactPathNeutral <>
        encode_collection (ExactPathMap []) /\
      encode_collection (ExactPathSet []) <>
        encode_collection (ExactPathMap []).
  Proof. repeat split; discriminate. Qed.

  Print Assumptions digest_only_observation_is_not_injective.
  Print Assumptions map_unary_injective.
  Print Assumptions map_pair_injective.
  Print Assumptions map_counted_injective.
  Print Assumptions encode_collection_injective.
  Print Assumptions digest_collision_cannot_merge_exact_collections.
  Print Assumptions path_modes_are_domain_separated.

End ExactCollectionSemanticKey.

From Stdlib Require Import List Arith.PeanoNat Lia Sorting.Permutation.
From RuntimeGrammar Require Import CanonicalSemanticArena.
Import ListNotations.

Module BagSemanticKeyNormalization.

Definition Key := list nat.
Definition Entry := (Key * nat)%type.
Definition key_eq_dec := list_eq_dec Nat.eq_dec.
Global Opaque key_eq_dec.

Definition push (entry : Entry) (entries : list Entry) : list Entry :=
  match entries with
  | [] => [entry]
  | (key, count) :: tail =>
      if key_eq_dec (fst entry) key
      then (key, snd entry + count) :: tail
      else entry :: entries
  end.

Fixpoint coalesce (entries : list Entry) : list Entry :=
  match entries with
  | [] => []
  | entry :: tail => push entry (coalesce tail)
  end.

Fixpoint expand (entries : list Entry) : list Key :=
  match entries with
  | [] => []
  | (key, count) :: tail => repeat key count ++ expand tail
  end.

Fixpoint total (entries : list Entry) : nat :=
  match entries with
  | [] => 0
  | (_, count) :: tail => count + total tail
  end.

Fixpoint separated (entries : list Entry) : Prop :=
  match entries with
  | [] => True
  | (key, _) :: tail =>
      match tail with
      | [] => True
      | (next, _) :: _ => key <> next /\ separated tail
      end
  end.

Lemma repeat_plus : forall (key : Key) left right,
    repeat key (left + right) = repeat key left ++ repeat key right.
Proof.
  intros key left right. induction left; cbn; [reflexivity |].
  now rewrite IHleft.
Qed.

Lemma expand_push : forall entry entries,
    expand (push entry entries) = repeat (fst entry) (snd entry) ++ expand entries.
Proof.
  intros [key count] entries. destruct entries as [|[next amount] tail]; cbn.
  - reflexivity.
  - destruct (key_eq_dec key next) as [Hequal | Hdifferent]; cbn.
    + subst next. rewrite repeat_plus, app_assoc. reflexivity.
    + reflexivity.
Qed.

Theorem coalesce_preserves_expansion : forall entries,
    expand (coalesce entries) = expand entries.
Proof.
  induction entries as [|[key count] tail IH]; cbn; [reflexivity |].
  rewrite expand_push, IH. reflexivity.
Qed.

Lemma expansion_length : forall entries, length (expand entries) = total entries.
Proof.
  induction entries as [|[key count] tail IH]; cbn; [reflexivity |].
  now rewrite length_app, repeat_length, IH.
Qed.

Theorem coalesce_preserves_total : forall entries,
    total (coalesce entries) = total entries.
Proof.
  intro entries. rewrite <- !expansion_length.
  now rewrite coalesce_preserves_expansion.
Qed.

Theorem coalesce_preserves_each_multiplicity : forall entries key,
    count_occ key_eq_dec (expand (coalesce entries)) key =
    count_occ key_eq_dec (expand entries) key.
Proof. intros. now rewrite coalesce_preserves_expansion. Qed.

Lemma push_twice : forall key left right entries,
    push (key, left) (push (key, right) entries) =
    push (key, left + right) entries.
Proof.
  intros key left right entries. destruct entries as [|[next count] tail]; cbn.
  - destruct (key_eq_dec key key); [reflexivity | contradiction].
  - destruct (key_eq_dec key next) as [Hequal | Hdifferent]; cbn.
    + subst next. destruct (key_eq_dec key key); [|contradiction].
      f_equal. f_equal. lia.
    + destruct (key_eq_dec key key); [reflexivity | contradiction].
Qed.

Theorem adjacent_split_merge : forall prefix key left right tail,
    coalesce (prefix ++ (key, left) :: (key, right) :: tail) =
    coalesce (prefix ++ (key, left + right) :: tail).
Proof.
  induction prefix as [|entry prefix IH]; intros; cbn.
  - apply push_twice.
  - now rewrite IH.
Qed.

Theorem separated_entries_are_unchanged : forall entries,
    separated entries -> coalesce entries = entries.
Proof.
  induction entries as [|[key count] tail IH]; intro H; cbn; [reflexivity |].
  destruct tail as [|[next amount] rest].
  - reflexivity.
  - cbn in H. destruct H as [Hdifferent Htail].
    change (push (key, count) (coalesce ((next, amount) :: rest)) = (key, count) :: (next, amount) :: rest).
    transitivity (push (key, count) ((next, amount) :: rest)).
    + apply f_equal. apply IH. exact Htail.
    + cbn. destruct (key_eq_dec key next); [contradiction | reflexivity].
Qed.

Theorem coalesce_preserves_positive_counts : forall entries,
    Forall (fun entry => 0 < snd entry) entries ->
    Forall (fun entry => 0 < snd entry) (coalesce entries).
Proof.
  intros entries H. induction H as [|[key count] tail Hcount Htail IH]; cbn.
  - constructor.
  - destruct (coalesce tail) as [|[next amount] rest] eqn:Hresult; cbn in *.
    + constructor; [exact Hcount | constructor].
    + inversion IH; subst. destruct (key_eq_dec key next); cbn.
      * constructor; [cbn; lia | assumption].
      * constructor; assumption.
Qed.

Theorem coalesced_count_fits_admitted_total : forall entries key count maximum,
    In (key, count) (coalesce entries) -> total entries <= maximum -> count <= maximum.
Proof.
  intros entries key count maximum Hin Htotal.
  rewrite <- coalesce_preserves_total in Htotal.
  induction (coalesce entries) as [|[head amount] tail IH]; cbn in *.
  - contradiction.
  - destruct Hin as [Hequal | Hin].
    + inversion Hequal; subst. lia.
    + apply IH; [exact Hin | lia].
Qed.

Theorem coalesce_separates_adjacent_keys : forall entries,
    separated (coalesce entries).
Proof.
  induction entries as [|[key count] tail IH]; cbn; [exact I |].
  destruct (coalesce tail) as [|[next amount] rest] eqn:Hresult; cbn.
  - exact I.
  - destruct (key_eq_dec key next) as [Hequal | Hdifferent]; cbn.
    + destruct rest as [|[later number] rest]; cbn in *; exact IH.
    + split; [exact Hdifferent | exact IH].
Qed.

Theorem coalesce_idempotent : forall entries,
    coalesce (coalesce entries) = coalesce entries.
Proof.
  intro entries. apply separated_entries_are_unchanged.
  apply coalesce_separates_adjacent_keys.
Qed.

Lemma push_length_bound : forall entry entries,
    length (push entry entries) <= S (length entries).
Proof.
  intros [key count] entries. destruct entries as [|[next amount] tail]; cbn.
  - lia.
  - destruct (key_eq_dec key next); cbn; lia.
Qed.

Theorem coalesce_does_not_expand_rows : forall entries,
    length (coalesce entries) <= length entries.
Proof.
  induction entries as [|entry tail IH]; cbn; [lia |].
  pose proof (push_length_bound entry (coalesce tail)). lia.
Qed.

Lemma positive_rows_fit_total : forall entries,
    Forall (fun entry => 0 < snd entry) entries -> length entries <= total entries.
Proof.
  intros entries H. induction H as [|[key count] tail Hcount Htail IH]; cbn in *; lia.
Qed.

Theorem normalized_row_count_fits : forall entries maximum,
    Forall (fun entry => 0 < snd entry) entries -> total entries <= maximum ->
    length (coalesce entries) <= maximum.
Proof.
  intros entries maximum Hpositive Hbound.
  pose proof (coalesce_preserves_positive_counts entries Hpositive) as H.
  apply positive_rows_fit_total in H.
  rewrite coalesce_preserves_total in H. exact (Nat.le_trans _ _ _ H Hbound).
Qed.

Theorem equal_child_observations_preserve_coalescing : forall
    (Source : Type) (observe : Source -> Key) left right count prefix tail,
    observe left = observe right ->
    coalesce (prefix ++ (observe left, count) :: tail) =
    coalesce (prefix ++ (observe right, count) :: tail).
Proof. intros. now rewrite H. Qed.

Fixpoint mass (key : Key) (entries : list Entry) : nat :=
  match entries with
  | [] => 0
  | (next, count) :: tail =>
      (if key_eq_dec key next then count else 0) + mass key tail
  end.

Lemma mass_push : forall key entry entries,
    mass key (push entry entries) =
    (if key_eq_dec key (fst entry) then snd entry else 0) + mass key entries.
Proof.
  intros key [next count] entries.
  destruct entries as [|[head amount] tail]; cbn.
  - reflexivity.
  - destruct (key_eq_dec next head) as [Hequal | Hdifferent]; cbn.
    + subst head. destruct (key_eq_dec key next); cbn; lia.
    + reflexivity.
Qed.

Lemma mass_coalesce : forall entries key, mass key (coalesce entries) = mass key entries.
Proof.
  induction entries as [|[head count] tail IH]; intro key; cbn; [reflexivity |].
  rewrite mass_push, IH. reflexivity.
Qed.

Lemma mass_permutation : forall left right,
    Permutation left right -> forall key, mass key left = mass key right.
Proof.
  intros left right H. induction H; intro key; cbn.
  - reflexivity.
  - destruct x as [head count]. cbn. now rewrite IHPermutation.
  - destruct x as [xkey xcount], y as [ykey ycount]. cbn. lia.
  - transitivity (mass key l'); [apply IHPermutation1 | apply IHPermutation2].
Qed.

Lemma total_permutation : forall left right,
    Permutation left right -> total left = total right.
Proof.
  intros left right H. induction H; cbn.
  - reflexivity.
  - destruct x as [key count]. cbn. now rewrite IHPermutation.
  - destruct x as [xkey xcount], y as [ykey ycount]. cbn. lia.
  - now transitivity (total l').
Qed.

Lemma mass_absent : forall entries key,
    ~ In key (map fst entries) -> mass key entries = 0.
Proof.
  induction entries as [|[head count] tail IH]; intros key H; cbn in *; [reflexivity |].
  destruct (key_eq_dec key head) as [Hequal | Hdifferent].
  - subst head. exfalso. apply H. left. reflexivity.
  - cbn. apply IH. intro Hin. apply H. right. exact Hin.
Qed.

Lemma positive_mass_membership : forall entries,
    Forall (fun entry => 0 < snd entry) entries ->
    forall key, 0 < mass key entries <-> In key (map fst entries).
Proof.
  intros entries H. induction H as [|[head count] tail Hcount Htail IH]; intro key; cbn in *.
  - split; [lia | contradiction].
  - destruct (key_eq_dec key head) as [Hequal | Hdifferent].
    + subst head. split; [intro; left; reflexivity | intro; lia].
    + cbn. rewrite IH. split; [intro; right; assumption |].
      intros [Hequal | Hin]; [symmetry in Hequal; contradiction | exact Hin].
Qed.

Lemma coalesce_key_forall : forall (predicate : Key -> Prop) entries,
    Forall (fun entry => predicate (fst entry)) entries ->
    Forall (fun entry => predicate (fst entry)) (coalesce entries).
Proof.
  intros predicate entries H. induction H as [|[key count] tail Hkey Htail IH]; cbn.
  - constructor.
  - destruct (coalesce tail) as [|[next amount] rest]; cbn in *.
    + constructor; [exact Hkey | constructor].
    + inversion IH; subst. destruct (key_eq_dec key next); cbn;
        constructor; assumption.
Qed.

Section OrderedKeys.
Variable key_le : Key -> Key -> bool.
Hypothesis key_le_total : forall left right,
    key_le left right = true \/ key_le right left = true.
Hypothesis key_le_trans : forall left middle right,
    key_le left middle = true -> key_le middle right = true -> key_le left right = true.
Hypothesis key_le_antisym : forall left right,
    key_le left right = true -> key_le right left = true -> left = right.

Definition row_le (left right : Entry) := key_le (fst left) (fst right).
Definition sorted := CanonicalSemanticArena.SSorted row_le.
Definition sort_rows := CanonicalSemanticArena.sort row_le.
Definition normalize (entries : list Entry) := coalesce (sort_rows entries).

Lemma key_le_refl : forall key, key_le key key = true.
Proof. intro key. destruct (key_le_total key key); assumption. Qed.

Lemma sort_rows_permutation : forall entries, Permutation entries (sort_rows entries).
Proof. intro entries. apply CanonicalSemanticArena.sort_permutation. Qed.

Lemma sort_rows_sorted : forall entries, sorted (sort_rows entries).
Proof.
  intro entries. apply CanonicalSemanticArena.sort_sorted.
  - intros left right. apply key_le_total.
  - intros left middle right. apply key_le_trans.
Qed.

Lemma push_sorted : forall entry entries,
    sorted entries -> Forall (fun other => row_le entry other = true) entries ->
    sorted (push entry entries).
Proof.
  intros [key count] entries Hsorted Hhead.
  destruct entries as [|[next amount] tail]; cbn.
  - constructor; constructor.
  - destruct (key_eq_dec key next) as [Hequal | Hdifferent].
    + inversion Hsorted; subst. constructor; assumption.
    + constructor; assumption.
Qed.

Theorem coalesce_preserves_key_order : forall entries,
    sorted entries -> sorted (coalesce entries).
Proof.
  intros entries H. induction H as [|[key count] tail Hhead Htail IH]; cbn.
  - constructor.
  - apply push_sorted; [exact IH |].
    apply (coalesce_key_forall (fun next => key_le key next = true)). exact Hhead.
Qed.

Theorem normalize_sorted : forall entries, sorted (normalize entries).
Proof. intro entries. apply coalesce_preserves_key_order. apply sort_rows_sorted. Qed.

Theorem normalize_mass : forall entries key, mass key (normalize entries) = mass key entries.
Proof.
  intros entries key. unfold normalize. rewrite mass_coalesce.
  symmetry. apply mass_permutation. apply sort_rows_permutation.
Qed.

Theorem normalize_positive : forall entries,
    Forall (fun entry => 0 < snd entry) entries ->
    Forall (fun entry => 0 < snd entry) (normalize entries).
Proof.
  intros entries H. apply coalesce_preserves_positive_counts.
  eapply Permutation_Forall; [apply sort_rows_permutation | exact H].
Qed.

Theorem normalize_membership : forall entries,
    Forall (fun entry => 0 < snd entry) entries ->
    forall key, In key (map fst (normalize entries)) <-> In key (map fst entries).
Proof.
  intros entries H key.
  rewrite <- (positive_mass_membership _ (normalize_positive _ H)).
  rewrite normalize_mass. apply positive_mass_membership. exact H.
Qed.

Lemma sorted_head_key_minimum : forall head tail key,
    sorted (head :: tail) -> In key (map fst (head :: tail)) ->
    key_le (fst head) key = true.
Proof.
  intros head tail key Hsorted Hin.
  inversion Hsorted as [|? ? Hhead Htail]; subst.
  cbn in Hin. destruct Hin as [Hequal | Hin].
  - subst key. apply key_le_refl.
  - apply in_map_iff in Hin. destruct Hin as [entry [Hequal Hin]].
    rewrite Forall_forall in Hhead. subst key. apply Hhead. exact Hin.
Qed.

Lemma sorted_separated_unique : forall entries,
    sorted entries -> separated entries -> NoDup (map fst entries).
Proof.
  induction entries as [|[key count] tail IH]; intros Hsorted Hseparated; cbn.
  - constructor.
  - inversion Hsorted as [|? ? Hhead Htail]; subst. constructor.
    + intro Hin. destruct tail as [|[next amount] rest]; [contradiction |].
      cbn in Hseparated. destruct Hseparated as [Hdifferent Hrest].
      assert (Hforward : key_le key next = true).
      { inversion Hhead; assumption. }
      assert (Hback : key_le next key = true).
      { exact (sorted_head_key_minimum (next, amount) rest key Htail Hin). }
      apply Hdifferent. now apply key_le_antisym.
    + apply IH; [exact Htail |].
      destruct tail as [|[next amount] rest]; cbn in *; tauto.
Qed.

Theorem normalize_unique_keys : forall entries, NoDup (map fst (normalize entries)).
Proof.
  intro entries. apply sorted_separated_unique.
  - apply normalize_sorted.
  - apply coalesce_separates_adjacent_keys.
Qed.

Lemma canonical_mass_unique : forall left right,
    sorted left -> NoDup (map fst left) ->
    Forall (fun entry => 0 < snd entry) left ->
    sorted right -> NoDup (map fst right) ->
    Forall (fun entry => 0 < snd entry) right ->
    (forall key, mass key left = mass key right) -> left = right.
Proof.
  intro left. induction left as [|[left_key left_count] left_tail IH];
    intros right Hls Hlu Hlp Hrs Hru Hrp Hsame.
  - destruct right as [|[right_key right_count] right_tail]; [reflexivity |].
    pose proof (proj2 (positive_mass_membership _ Hrp right_key) (or_introl eq_refl)) as Hpositive.
    specialize (Hsame right_key). rewrite <- Hsame in Hpositive. cbn in Hpositive. lia.
  - destruct right as [|[right_key right_count] right_tail].
    + pose proof (proj2 (positive_mass_membership _ Hlp left_key) (or_introl eq_refl)) as Hpositive.
      specialize (Hsame left_key). rewrite Hsame in Hpositive. cbn in Hpositive. lia.
    + assert (Hmembers : forall key,
          In key (map fst ((left_key, left_count) :: left_tail)) <->
          In key (map fst ((right_key, right_count) :: right_tail))).
      { intro key. rewrite <- (positive_mass_membership _ Hlp key),
          <- (positive_mass_membership _ Hrp key), Hsame. reflexivity. }
      assert (Hforward : key_le left_key right_key = true).
      { apply (sorted_head_key_minimum (left_key, left_count) left_tail right_key Hls).
        apply Hmembers. left. reflexivity. }
      assert (Hback : key_le right_key left_key = true).
      { apply (sorted_head_key_minimum (right_key, right_count) right_tail left_key Hrs).
        apply Hmembers. left. reflexivity. }
      assert (Hequal : left_key = right_key) by (now apply key_le_antisym).
      subst right_key.
      inversion Hls as [|? ? Hlhead Hltail]; subst.
      inversion Hrs as [|? ? Hrhead Hrtail]; subst.
      inversion Hlu as [|? ? Hlfresh Hlu_tail]; subst.
      inversion Hru as [|? ? Hrfresh Hru_tail]; subst.
      inversion Hlp as [|? ? Hlpositive Hlp_tail]; subst.
      inversion Hrp as [|? ? Hrpositive Hrp_tail]; subst.
      assert (Hcount : left_count = right_count).
      { specialize (Hsame left_key). cbn in Hsame.
        destruct (key_eq_dec left_key left_key); [|contradiction].
        rewrite (mass_absent _ _ Hlfresh), (mass_absent _ _ Hrfresh) in Hsame.
        now rewrite !Nat.add_0_r in Hsame. }
      subst right_count. f_equal. apply IH; try assumption.
      intro key. specialize (Hsame key). cbn in Hsame.
      destruct (key_eq_dec key left_key); cbn in Hsame.
      * exact (proj1 (Nat.add_cancel_l _ _ _) Hsame).
      * exact Hsame.
Qed.

Theorem normalized_rows_equal_iff_masses_equal : forall left right,
    Forall (fun entry => 0 < snd entry) left ->
    Forall (fun entry => 0 < snd entry) right ->
    (normalize left = normalize right <-> forall key, mass key left = mass key right).
Proof.
  intros left right Hl Hr. split.
  - intros Hequal key. rewrite <- (normalize_mass left key), <- (normalize_mass right key).
    now rewrite Hequal.
  - intro Hsame. apply canonical_mass_unique.
    + apply normalize_sorted.
    + apply normalize_unique_keys.
    + now apply normalize_positive.
    + apply normalize_sorted.
    + apply normalize_unique_keys.
    + now apply normalize_positive.
    + intro key. rewrite !normalize_mass. apply Hsame.
Qed.

Theorem normalization_permutation_invariant : forall left right,
    Forall (fun entry => 0 < snd entry) left -> Permutation left right ->
    normalize left = normalize right.
Proof.
  intros left right Hpositive Hpermutation.
  apply normalized_rows_equal_iff_masses_equal.
  - exact Hpositive.
  - eapply Permutation_Forall; eassumption.
  - now apply mass_permutation.
Qed.

Theorem canonical_rows_are_unchanged : forall entries,
    sorted entries -> NoDup (map fst entries) ->
    Forall (fun entry => 0 < snd entry) entries -> normalize entries = entries.
Proof.
  intros entries Hsorted Hunique Hpositive. apply canonical_mass_unique.
  - apply normalize_sorted.
  - apply normalize_unique_keys.
  - now apply normalize_positive.
  - exact Hsorted.
  - exact Hunique.
  - exact Hpositive.
  - intro key. apply normalize_mass.
Qed.

Theorem normalization_idempotent : forall entries,
    Forall (fun entry => 0 < snd entry) entries ->
    normalize (normalize entries) = normalize entries.
Proof.
  intros entries H. apply canonical_rows_are_unchanged.
  - apply normalize_sorted.
  - apply normalize_unique_keys.
  - now apply normalize_positive.
Qed.

Theorem normalization_distinct_count : forall entries,
    Forall (fun entry => 0 < snd entry) entries ->
    length (normalize entries) = length (nodup key_eq_dec (map fst entries)).
Proof.
  intros entries Hpositive.
  transitivity (length (map fst (normalize entries))).
  - symmetry. apply length_map.
  - apply Permutation_length.
    apply NoDup_Permutation.
    + apply normalize_unique_keys.
    + apply NoDup_nodup.
    + intro key. rewrite nodup_In. now apply normalize_membership.
Qed.

Theorem normalization_preserves_total : forall entries,
    total (normalize entries) = total entries.
Proof.
  intro entries. unfold normalize. rewrite coalesce_preserves_total.
  symmetry. apply total_permutation. apply sort_rows_permutation.
Qed.

Theorem normalization_split_merge : forall prefix key left right tail,
    Forall (fun entry => 0 < snd entry) (prefix ++ (key, left) :: (key, right) :: tail) ->
    Forall (fun entry => 0 < snd entry) (prefix ++ (key, left + right) :: tail) ->
    normalize (prefix ++ (key, left) :: (key, right) :: tail) =
    normalize (prefix ++ (key, left + right) :: tail).
Proof.
  intros prefix key left right tail Hl Hr.
  apply normalized_rows_equal_iff_masses_equal; try assumption.
  intro query. rewrite <- (mass_coalesce (prefix ++ (key, left) :: (key, right) :: tail) query).
  rewrite adjacent_split_merge. apply mass_coalesce.
Qed.

Theorem normalization_count_fits : forall entries key count maximum,
    In (key, count) (normalize entries) -> total entries <= maximum -> count <= maximum.
Proof.
  intros entries key count maximum Hin Hbound.
  eapply coalesced_count_fits_admitted_total; [exact Hin |].
  rewrite <- (total_permutation _ _ (sort_rows_permutation entries)). exact Hbound.
Qed.

Theorem normalization_row_count_fits : forall entries maximum,
    Forall (fun entry => 0 < snd entry) entries -> total entries <= maximum ->
    length (normalize entries) <= maximum.
Proof.
  intros entries maximum Hpositive Hbound.
  pose proof (positive_rows_fit_total _ (normalize_positive _ Hpositive)) as H.
  rewrite normalization_preserves_total in H.
  exact (Nat.le_trans _ _ _ H Hbound).
Qed.

Definition normalized_wire (entries : list Entry) :=
  ExactCollectionSemanticKey.encode_collection
    (ExactCollectionSemanticKey.ExactBag (total entries) (normalize entries)).

Theorem normalized_wire_equal_iff_masses_equal : forall left right,
    Forall (fun entry => 0 < snd entry) left ->
    Forall (fun entry => 0 < snd entry) right ->
    (normalized_wire left = normalized_wire right <->
      forall key, mass key left = mass key right).
Proof.
  intros left right Hl Hr. split.
  - intro Hequal. unfold normalized_wire in Hequal.
    apply ExactCollectionSemanticKey.encode_collection_injective in Hequal.
    injection Hequal as Htotal Hrows.
    now apply (proj1 (normalized_rows_equal_iff_masses_equal _ _ Hl Hr)).
  - intro Hmass.
    assert (Hrows : normalize left = normalize right).
    { now apply normalized_rows_equal_iff_masses_equal. }
    assert (Htotal : total left = total right).
    { rewrite <- (normalization_preserves_total left),
        <- (normalization_preserves_total right). now rewrite Hrows. }
    unfold normalized_wire. now rewrite Hrows, Htotal.
Qed.

Theorem canonical_wire_is_unchanged : forall entries,
    sorted entries -> NoDup (map fst entries) ->
    Forall (fun entry => 0 < snd entry) entries ->
    normalized_wire entries = ExactCollectionSemanticKey.encode_collection
      (ExactCollectionSemanticKey.ExactBag (total entries) entries).
Proof.
  intros entries Hsorted Hunique Hpositive. unfold normalized_wire.
  now rewrite (canonical_rows_are_unchanged entries Hsorted Hunique Hpositive).
Qed.

Theorem equal_child_observations_preserve_wire : forall
    (Source : Type) (observe : Source -> Key) left right count prefix tail,
    observe left = observe right ->
    normalized_wire (prefix ++ (observe left, count) :: tail) =
    normalized_wire (prefix ++ (observe right, count) :: tail).
Proof. intros. now rewrite H. Qed.

End OrderedKeys.

Fixpoint scan (pending : Entry) (entries : list Entry) : list Entry :=
  match entries with
  | [] => [pending]
  | (key, count) :: tail =>
      if key_eq_dec (fst pending) key
      then scan (key, snd pending + count) tail
      else pending :: scan (key, count) tail
  end.

Lemma push_different_key : forall left right entries,
    fst left <> fst right -> push left (push right entries) = left :: push right entries.
Proof.
  intros [left count] [right amount] entries Hdifferent.
  cbn in Hdifferent. destruct entries as [|[head number] tail]; cbn.
  - destruct (key_eq_dec left right); [contradiction | reflexivity].
  - destruct (key_eq_dec right head) as [Hequal | Hother]; cbn.
    + subst head. destruct (key_eq_dec left right); [contradiction | reflexivity].
    + destruct (key_eq_dec left right); [contradiction | reflexivity].
Qed.

Theorem scan_refines_coalescing : forall entries pending,
    scan pending entries = push pending (coalesce entries).
Proof.
  induction entries as [|[key count] tail IH]; intros [head amount]; cbn; [reflexivity |].
  destruct (key_eq_dec head key) as [Hequal | Hdifferent].
  - subst head. rewrite IH, push_twice. reflexivity.
  - rewrite IH. symmetry. apply push_different_key. exact Hdifferent.
Qed.

Definition scan_rows (entries : list Entry) :=
  match entries with [] => [] | head :: tail => scan head tail end.

Theorem scan_rows_refines_coalescing : forall entries,
    scan_rows entries = coalesce entries.
Proof. intros [|head tail]; [reflexivity | apply scan_refines_coalescing]. Qed.

Lemma total_app : forall left right,
    total (left ++ right) = total left + total right.
Proof.
  induction left as [|[key count] tail IH]; intro right; cbn; [reflexivity |].
  rewrite IH. lia.
Qed.

Definition scan_invariant original written (pending : Entry) unread :=
  total written + snd pending + total unread = original.

Theorem scan_merge_preserves_invariant : forall original written key count next tail,
    scan_invariant original written (key, count) ((key, next) :: tail) ->
    scan_invariant original written (key, count + next) tail.
Proof. unfold scan_invariant. intros. cbn in *. lia. Qed.

Theorem scan_emit_preserves_invariant : forall original written pending next tail,
    scan_invariant original written pending (next :: tail) ->
    scan_invariant original (written ++ [pending]) next tail.
Proof.
  unfold scan_invariant. intros original written [key count] [next amount] tail H.
  rewrite total_app. cbn in *. lia.
Qed.

Theorem scan_group_sum_fits : forall original maximum written pending next tail,
    scan_invariant original written pending (next :: tail) -> original <= maximum ->
    snd pending + snd next <= maximum.
Proof.
  unfold scan_invariant. intros original maximum written [key count] [next amount] tail H Hbound.
  cbn in *. lia.
Qed.

Theorem scan_merge_preserves_result : forall written key count next tail,
    written ++ scan (key, count) ((key, next) :: tail) =
    written ++ scan (key, count + next) tail.
Proof.
  intros. cbn. destruct (key_eq_dec key key); [reflexivity | contradiction].
Qed.

Theorem scan_emit_preserves_result : forall written pending next tail,
    fst pending <> fst next ->
    written ++ scan pending (next :: tail) =
    (written ++ [pending]) ++ scan next tail.
Proof.
  intros written [key count] [next amount] tail H. cbn in *.
  destruct (key_eq_dec key next); [contradiction |]. now rewrite <- app_assoc.
Qed.

Fixpoint checked_scan maximum (pending : Entry) (entries : list Entry) : option (list Entry) :=
  match entries with
  | [] => Some [pending]
  | (key, count) :: tail =>
      if key_eq_dec (fst pending) key then
        if Nat.leb (snd pending + count) maximum
        then checked_scan maximum (key, snd pending + count) tail
        else None
      else option_map (cons pending) (checked_scan maximum (key, count) tail)
  end.

Theorem checked_scan_refines_scan : forall entries pending maximum,
    snd pending + total entries <= maximum ->
    checked_scan maximum pending entries = Some (scan pending entries).
Proof.
  induction entries as [|[key count] tail IH]; intros [head amount] maximum Hbound;
    cbn in *; [reflexivity |].
  destruct (key_eq_dec head key); cbn.
  - assert (Hfits : Nat.leb (amount + count) maximum = true).
    { apply Nat.leb_le. lia. }
    rewrite Hfits. apply IH. cbn. lia.
  - rewrite IH; [reflexivity | cbn; lia].
Qed.

Definition checked_rows maximum (entries : list Entry) :=
  match entries with [] => Some [] | head :: tail => checked_scan maximum head tail end.

Theorem checked_rows_refine_coalescing : forall maximum entries,
    total entries <= maximum -> checked_rows maximum entries = Some (coalesce entries).
Proof.
  intros maximum [|[key count] tail] Hbound; [reflexivity |].
  unfold checked_rows. rewrite checked_scan_refines_scan; [|exact Hbound].
  rewrite scan_refines_coalescing. reflexivity.
Qed.

Section CheckedNormalization.

Variable key_le : Key -> Key -> bool.
Hypothesis key_le_total : forall left right,
    key_le left right = true \/ key_le right left = true.
Hypothesis key_le_trans : forall left middle right,
    key_le left middle = true -> key_le middle right = true -> key_le left right = true.
Hypothesis key_le_antisym : forall left right,
    key_le left right = true -> key_le right left = true -> left = right.

Theorem sorted_permutation_normalizes : forall entries ordered,
    Permutation entries ordered -> sorted key_le ordered ->
    Forall (fun entry => 0 < snd entry) entries ->
    coalesce ordered = normalize key_le entries.
Proof.
  intros entries ordered Hpermutation Hsorted Hpositive.
  apply (canonical_mass_unique key_le key_le_total key_le_antisym).
  - now apply coalesce_preserves_key_order.
  - apply (sorted_separated_unique key_le key_le_total key_le_antisym).
    + now apply coalesce_preserves_key_order.
    + apply coalesce_separates_adjacent_keys.
  - apply coalesce_preserves_positive_counts.
    eapply Permutation_Forall; eassumption.
  - now apply normalize_sorted.
  - now apply normalize_unique_keys.
  - now apply normalize_positive.
  - intro key. rewrite mass_coalesce, normalize_mass.
    symmetry. now apply mass_permutation.
Qed.

Theorem checked_sorted_rows_normalize : forall maximum entries ordered,
    Permutation entries ordered -> sorted key_le ordered ->
    Forall (fun entry => 0 < snd entry) entries -> total entries <= maximum ->
    checked_rows maximum ordered = Some (normalize key_le entries).
Proof.
  intros maximum entries ordered Hpermutation Hsorted Hpositive Hbound.
  rewrite checked_rows_refine_coalescing.
  - f_equal. now apply sorted_permutation_normalizes.
  - rewrite <- (total_permutation _ _ Hpermutation). exact Hbound.
Qed.

End CheckedNormalization.

End BagSemanticKeyNormalization.
