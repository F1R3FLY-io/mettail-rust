From Stdlib Require Import List Arith Bool Lia.
From RuntimeGrammar Require Import JuxtapositionPrecedence.
From RhoBridge Require Import RholangCostSurface.
Import ListNotations.
Import RholangCostSurface.RholangCostSurface.

Module RholangCostPrecedence.

Inductive RootClass := AtomicRoot | CompoundRoot | TransferRoot.
Definition observed_power (transfer_power compound_power : nat) (root : RootClass) :=
  match root with
  | AtomicRoot => None
  | CompoundRoot => Some compound_power
  | TransferRoot => Some transfer_power
  end.

Theorem transfer_admission_is_the_factored_signature_rule :
  forall transfer_power compound_power lhs rhs,
  transfer_power < compound_power ->
  binary_admission Right transfer_power
    (observed_power transfer_power compound_power lhs)
    (observed_power transfer_power compound_power rhs) =
    match lhs with TransferRoot => false | _ => true end.
Proof.
  intros t c lhs rhs Order.
  assert (TC : (t <? c) = true) by (apply Nat.ltb_lt; lia).
  destruct lhs, rhs; unfold observed_power, binary_admission, tighter;
    rewrite ?TC, ?Nat.ltb_irrefl, ?Nat.eqb_refl; reflexivity.
Qed.

Theorem compound_admission_is_the_factored_compound_rule :
  forall transfer_power compound_power lhs rhs,
  transfer_power < compound_power ->
  binary_admission Left compound_power
    (observed_power transfer_power compound_power lhs)
    (observed_power transfer_power compound_power rhs) =
    match lhs, rhs with
    | AtomicRoot, AtomicRoot | CompoundRoot, AtomicRoot => true
    | _, _ => false
    end.
Proof.
  intros t c lhs rhs Order.
  assert (CT : (c <? t) = false) by (apply Nat.ltb_ge; lia).
  assert (NE : (t =? c) = false) by (apply Nat.eqb_neq; lia).
  destruct lhs, rhs; unfold observed_power, binary_admission, tighter;
    rewrite ?CT, ?NE, ?Nat.ltb_irrefl, ?Nat.eqb_refl; reflexivity.
Qed.

Theorem higher_prefix_atom_has_the_same_binary_admission : forall parent atom_power assoc other,
  parent < atom_power ->
  binary_admission assoc parent (Some atom_power) other =
    binary_admission assoc parent None other /\
  binary_admission assoc parent other (Some atom_power) =
    binary_admission assoc parent other None.
Proof.
  intros parent atom_power assoc other Higher.
  assert (Above : (parent <? atom_power) = true) by (apply Nat.ltb_lt; exact Higher).
  destruct assoc; unfold binary_admission, tighter; rewrite Above; split; reflexivity.
Qed.

Inductive RankedSignature :=
| SignatureCompound (value : RankedCompound)
| SignatureTransfer (source : RankedCompound) (target : RankedSignature)
with RankedCompound :=
| CompoundAtom (value : RankedAtom)
| CompoundProduct (lhs : RankedCompound) (rhs : RankedAtom)
with RankedAtom :=
| GroundAtom (principal : nat)
| NameQuoteAtom (process : nat)
| HashAtom (process : nat)
| GroupAtom (inner : RankedSignature).

Scheme signature_induction := Induction for RankedSignature Sort Prop
with compound_induction := Induction for RankedCompound Sort Prop
with atom_induction := Induction for RankedAtom Sort Prop.
Combined Scheme ranked_induction from signature_induction, compound_induction, atom_induction.

Inductive Word :=
| GroundWord (principal : nat)
| NameQuoteWord (process : nat)
| HashWord (process : nat)
| GroupWord (inner : list Word)
| CompoundWord
| TransferWord.

Fixpoint signature_words (sig : RankedSignature) : list Word :=
  match sig with
  | SignatureCompound value => compound_words value
  | SignatureTransfer source target =>
      compound_words source ++ TransferWord :: signature_words target
  end
with compound_words (value : RankedCompound) : list Word :=
  match value with
  | CompoundAtom atom => [atom_word atom]
  | CompoundProduct lhs rhs => compound_words lhs ++ [CompoundWord; atom_word rhs]
  end
with atom_word (atom : RankedAtom) : Word :=
  match atom with
  | GroundAtom principal => GroundWord principal
  | NameQuoteAtom process => NameQuoteWord process
  | HashAtom process => HashWord process
  | GroupAtom inner => GroupWord (signature_words inner)
  end.

Fixpoint erase_signature (sig : RankedSignature) : Signature :=
  match sig with
  | SignatureCompound value => erase_compound value
  | SignatureTransfer source target => Transfer (erase_compound source) (erase_signature target)
  end
with erase_compound (value : RankedCompound) : Signature :=
  match value with
  | CompoundAtom atom => erase_atom atom
  | CompoundProduct lhs rhs => Compound (erase_compound lhs) (erase_atom rhs)
  end
with erase_atom (atom : RankedAtom) : Signature :=
  match atom with
  | GroundAtom principal => Ground principal
  | NameQuoteAtom process => NameQuote process
  | HashAtom process => Quote process
  | GroupAtom inner => erase_signature inner
  end.

Lemma atom_is_not_a_transfer_separator : forall atom, atom_word atom <> TransferWord.
Proof. intros []; discriminate. Qed.

Lemma compound_has_no_top_level_transfer : forall value,
  ~ In TransferWord (compound_words value).
Proof.
  induction value as [atom|lhs IH rhs]; simpl.
  - intros [Equal|[]]. now apply (atom_is_not_a_transfer_separator atom).
  - rewrite in_app_iff. intros [Member|[Equal|[Equal|[]]]].
    + contradiction.
    + discriminate.
    + now apply (atom_is_not_a_transfer_separator rhs).
Qed.

Lemma compound_words_are_nonempty : forall value, 1 <= length (compound_words value).
Proof. intros [atom|lhs rhs]; simpl; [lia|rewrite length_app; simpl; lia]. Qed.

Lemma transfer_separator_is_present : forall source target,
  In TransferWord (signature_words (SignatureTransfer source target)).
Proof. intros; simpl; apply in_or_app; right; now left. Qed.

Lemma first_separator_has_unique_split : forall A (separator : A) prefix suffix other_prefix other_suffix,
  ~ In separator prefix -> ~ In separator other_prefix ->
  prefix ++ separator :: suffix = other_prefix ++ separator :: other_suffix ->
  prefix = other_prefix /\ suffix = other_suffix.
Proof.
  intros A separator prefix. induction prefix as [|head tail IH];
    intros suffix [|other_head other_tail] other_suffix Absent OtherAbsent Equal; simpl in Equal.
  - inversion Equal. auto.
  - inversion Equal; subst. exfalso. apply OtherAbsent. now left.
  - inversion Equal; subst. exfalso. apply Absent. now left.
  - inversion Equal; subst other_head.
    assert (TailAbsent : ~ In separator tail) by (intro Member; apply Absent; now right).
    assert (OtherTailAbsent : ~ In separator other_tail) by
      (intro Member; apply OtherAbsent; now right).
    destruct (IH suffix other_tail other_suffix TailAbsent OtherTailAbsent H1) as [SameTail SameSuffix].
    subst. auto.
Qed.

Theorem ranked_signature_yield_is_injective :
  (forall sig other, signature_words sig = signature_words other -> sig = other) /\
  (forall value other, compound_words value = compound_words other -> value = other) /\
  (forall atom other, atom_word atom = atom_word other -> atom = other).
Proof.
  apply ranked_induction.
  - intros value IH [other|source target] Equal; cbn [signature_words] in Equal.
    + f_equal. now apply IH.
    + exfalso. apply (compound_has_no_top_level_transfer value).
      rewrite Equal. apply transfer_separator_is_present.
  - intros source IHsource target IHtarget [other|other_source other_target] Equal;
      cbn [signature_words] in Equal.
    + exfalso. apply (compound_has_no_top_level_transfer other).
      rewrite <- Equal. apply transfer_separator_is_present.
    + simpl in Equal.
      destruct (first_separator_has_unique_split Word TransferWord
        (compound_words source) (signature_words target)
        (compound_words other_source) (signature_words other_target)
        (compound_has_no_top_level_transfer source)
        (compound_has_no_top_level_transfer other_source) Equal) as [Source Target].
      f_equal; auto.
  - intros atom IH [other|lhs rhs] Equal.
    + simpl in Equal. inversion Equal. f_equal. now apply IH.
    + pose proof (f_equal (@length Word) Equal) as Size.
      simpl in Size. rewrite length_app in Size. simpl in Size. lia.
  - intros lhs IHlhs rhs IHrhs [other|other_lhs other_rhs] Equal.
    + pose proof (f_equal (@length Word) Equal) as Size.
      simpl in Size. rewrite length_app in Size. simpl in Size. lia.
    + change (compound_words lhs ++ [CompoundWord; atom_word rhs] =
        compound_words other_lhs ++ [CompoundWord; atom_word other_rhs]) in Equal.
      replace (compound_words lhs ++ [CompoundWord; atom_word rhs]) with
        ((compound_words lhs ++ [CompoundWord]) ++ [atom_word rhs]) in Equal by now rewrite <- app_assoc.
      replace (compound_words other_lhs ++ [CompoundWord; atom_word other_rhs]) with
        ((compound_words other_lhs ++ [CompoundWord]) ++ [atom_word other_rhs]) in Equal by now rewrite <- app_assoc.
      apply app_inj_tail in Equal. destruct Equal as [Prefix Last].
      apply app_inv_tail in Prefix. f_equal; auto.
  - intros principal []; simpl; intro Equal; try discriminate.
    now inversion Equal.
  - intros process []; simpl; intro Equal; try discriminate.
    now inversion Equal.
  - intros process []; simpl; intro Equal; try discriminate.
    now inversion Equal.
  - intros inner IH []; simpl; intro Equal; try discriminate.
    inversion Equal. f_equal. now apply IH.
Qed.

Inductive SignatureReading : list Word -> Signature -> Prop :=
| ReadSignature : forall ranked,
    SignatureReading (signature_words ranked) (erase_signature ranked).

Theorem admitted_signature_shape_is_unique : forall words first second,
  SignatureReading words first -> SignatureReading words second -> first = second.
Proof.
  intros words first second First Second.
  destruct First as [ranked]. inversion Second as [other Equal Yield].
  destruct ranked_signature_yield_is_injective as [Unique _].
  assert (ranked = other) by (apply Unique; congruence). subst. reflexivity.
Qed.

Definition ranked_root (sig : RankedSignature) :=
  match sig with
  | SignatureCompound (CompoundAtom _) => AtomicRoot
  | SignatureCompound (CompoundProduct _ _) => CompoundRoot
  | SignatureTransfer _ _ => TransferRoot
  end.

Lemma nontransfer_has_compound_view : forall sig,
  ranked_root sig <> TransferRoot -> exists compound, sig = SignatureCompound compound.
Proof. intros [compound|source target] Nontransfer; [eauto|contradiction]. Qed.

Lemma atomic_has_atom_view : forall sig,
  ranked_root sig = AtomicRoot -> exists atom, sig = SignatureCompound (CompoundAtom atom).
Proof. intros [[atom|lhs rhs]|source target] Atomic; try discriminate; eauto. Qed.

Section Admission.
Variables transfer_power compound_power : nat.
Hypothesis ordered_powers : transfer_power < compound_power.

Inductive AdmittedReading : list Word -> Signature -> RootClass -> Prop :=
| AdmitGround : forall principal,
    AdmittedReading [GroundWord principal] (Ground principal) AtomicRoot
| AdmitNameQuote : forall process,
    AdmittedReading [NameQuoteWord process] (NameQuote process) AtomicRoot
| AdmitHash : forall process,
    AdmittedReading [HashWord process] (Quote process) AtomicRoot
| AdmitGroup : forall words value root,
    AdmittedReading words value root ->
    AdmittedReading [GroupWord words] value AtomicRoot
| AdmitCompound : forall lhs_words rhs_words lhs rhs lhs_root rhs_root,
    AdmittedReading lhs_words lhs lhs_root ->
    AdmittedReading rhs_words rhs rhs_root ->
    binary_admission Left compound_power
      (observed_power transfer_power compound_power lhs_root)
      (observed_power transfer_power compound_power rhs_root) = true ->
    AdmittedReading (lhs_words ++ CompoundWord :: rhs_words) (Compound lhs rhs) CompoundRoot
| AdmitTransfer : forall lhs_words rhs_words lhs rhs lhs_root rhs_root,
    AdmittedReading lhs_words lhs lhs_root ->
    AdmittedReading rhs_words rhs rhs_root ->
    binary_admission Right transfer_power
      (observed_power transfer_power compound_power lhs_root)
      (observed_power transfer_power compound_power rhs_root) = true ->
    AdmittedReading (lhs_words ++ TransferWord :: rhs_words) (Transfer lhs rhs) TransferRoot.

Theorem admitted_reading_factors_without_changing_words_or_shape : forall words value root,
  AdmittedReading words value root ->
  exists ranked, signature_words ranked = words /\ erase_signature ranked = value /\
    ranked_root ranked = root.
Proof.
  intros words value root Reading. induction Reading as
    [principal|process|process|words value root Inner IH|
     lhs_words rhs_words lhs rhs lhs_root rhs_root LeftReading IHleft RightReading IHright Allowed|
     lhs_words rhs_words lhs rhs lhs_root rhs_root LeftReading IHleft RightReading IHright Allowed].
  - exists (SignatureCompound (CompoundAtom (GroundAtom principal))). repeat split; reflexivity.
  - exists (SignatureCompound (CompoundAtom (NameQuoteAtom process))). repeat split; reflexivity.
  - exists (SignatureCompound (CompoundAtom (HashAtom process))). repeat split; reflexivity.
  - destruct IH as [inner [Words [Shape Root]]].
    exists (SignatureCompound (CompoundAtom (GroupAtom inner))). simpl. repeat split; congruence.
  - destruct IHleft as [left_ranked [LeftWords [LeftShape LeftRoot]]].
    destruct IHright as [right_ranked [RightWords [RightShape RightRoot]]].
    rewrite (compound_admission_is_the_factored_compound_rule _ _ _ _ ordered_powers) in Allowed.
    assert (LeftNotTransfer : lhs_root <> TransferRoot) by
      (destruct lhs_root, rhs_root; simpl in Allowed; congruence).
    assert (RightAtomic : rhs_root = AtomicRoot) by
      (destruct lhs_root, rhs_root; simpl in Allowed; congruence).
    destruct (nontransfer_has_compound_view left_ranked) as [left_compound LeftView]; [congruence|].
    destruct (atomic_has_atom_view right_ranked) as [right_atom RightView]; [congruence|].
    subst left_ranked right_ranked.
    exists (SignatureCompound (CompoundProduct left_compound right_atom)).
    simpl in *. repeat split; congruence.
  - destruct IHleft as [left_ranked [LeftWords [LeftShape LeftRoot]]].
    destruct IHright as [right_ranked [RightWords [RightShape RightRoot]]].
    rewrite (transfer_admission_is_the_factored_signature_rule _ _ _ _ ordered_powers) in Allowed.
    assert (LeftNotTransfer : lhs_root <> TransferRoot) by
      (destruct lhs_root; simpl in Allowed; congruence).
    destruct (nontransfer_has_compound_view left_ranked) as [left_compound LeftView]; [congruence|].
    subst left_ranked.
    exists (SignatureTransfer left_compound right_ranked). simpl in *. repeat split; congruence.
Qed.

Corollary independently_admitted_signature_shape_is_unique : forall words first second first_root second_root,
  AdmittedReading words first first_root -> AdmittedReading words second second_root -> first = second.
Proof.
  intros words first second first_root second_root First Second.
  destruct (admitted_reading_factors_without_changing_words_or_shape _ _ _ First)
    as [first_ranked [FirstWords [FirstShape FirstRoot]]].
  destruct (admitted_reading_factors_without_changing_words_or_shape _ _ _ Second)
    as [second_ranked [SecondWords [SecondShape SecondRoot]]].
  destruct ranked_signature_yield_is_injective as [Unique _].
  assert (first_ranked = second_ranked) by (apply Unique; congruence). congruence.
Qed.

End Admission.

Theorem transfer_associates_to_the_right : forall first second third,
  erase_signature (SignatureTransfer first (SignatureTransfer second third)) =
    Transfer (erase_compound first) (Transfer (erase_compound second) (erase_signature third)).
Proof. reflexivity. Qed.

Theorem compound_associates_to_the_left : forall first second third,
  erase_compound (CompoundProduct (CompoundProduct first second) third) =
    Compound (Compound (erase_compound first) (erase_atom second)) (erase_atom third).
Proof. reflexivity. Qed.

Theorem grouping_preserves_the_inner_cost_shape : forall inner,
  erase_atom (GroupAtom inner) = erase_signature inner.
Proof. reflexivity. Qed.

Lemma last_separator_has_unique_split : forall A (separator : A) prefix suffix other_prefix other_suffix,
  ~ In separator suffix -> ~ In separator other_suffix ->
  prefix ++ separator :: suffix = other_prefix ++ separator :: other_suffix ->
  prefix = other_prefix /\ suffix = other_suffix.
Proof.
  intros A separator prefix suffix other_prefix other_suffix Absent OtherAbsent Equal.
  assert (Reversed : rev suffix ++ separator :: rev prefix =
      rev other_suffix ++ separator :: rev other_prefix).
  { apply (f_equal (@rev A)) in Equal. rewrite !rev_app_distr in Equal.
    simpl in Equal. now rewrite <- !app_assoc in Equal. }
  assert (ReverseAbsent : ~ In separator (rev suffix)) by (now rewrite <- in_rev).
  assert (OtherReverseAbsent : ~ In separator (rev other_suffix)) by (now rewrite <- in_rev).
  destruct (first_separator_has_unique_split A separator
    (rev suffix) (rev prefix) (rev other_suffix) (rev other_prefix)
    ReverseAbsent OtherReverseAbsent Reversed) as [Suffix Prefix].
  apply (f_equal (@rev A)) in Prefix, Suffix.
  rewrite !rev_involutive in Prefix, Suffix. auto.
Qed.

Inductive StackWord :=
| SignatureWord (sig : Signature)
| EmptyWord
| ConsWord
| ParallelWord
| StackGroupWord (inner : list StackWord).

Fixpoint stack_words (stack : FactoredStack) : list StackWord :=
  match stack with
  | StackLift chain => chain_words chain
  | StackJoin lhs rhs => stack_words lhs ++ ParallelWord :: chain_words rhs
  end
with chain_words (chain : FactoredChain) : list StackWord :=
  match chain with
  | ChainEmpty => [EmptyWord]
  | ChainCons head tail => SignatureWord head :: ConsWord :: chain_words tail
  | ChainGroup inner => [StackGroupWord (stack_words inner)]
  end.

Lemma chain_has_no_top_level_parallel : forall chain,
  ~ In ParallelWord (chain_words chain).
Proof.
  fix IH 1. intros [|head tail|inner]; simpl.
  - intros [Equal|[]]. discriminate.
  - intros [Equal|[Equal|Member]]; try discriminate. exact (IH tail Member).
  - intros [Equal|[]]. discriminate.
Qed.

Lemma joined_stack_has_parallel_separator : forall lhs rhs,
  In ParallelWord (stack_words (StackJoin lhs rhs)).
Proof. intros; simpl; apply in_or_app; right; now left. Qed.

Scheme stack_induction := Induction for FactoredStack Sort Prop
with chain_induction := Induction for FactoredChain Sort Prop.
Combined Scheme factored_induction from stack_induction, chain_induction.

Theorem factored_stack_yield_is_injective :
  (forall stack other, stack_words stack = stack_words other -> stack = other) /\
  (forall chain other, chain_words chain = chain_words other -> chain = other).
Proof.
  apply factored_induction.
  - intros chain IH [other|lhs rhs] Equal; cbn [stack_words] in Equal.
    + f_equal. now apply IH.
    + exfalso. apply (chain_has_no_top_level_parallel chain).
      rewrite Equal. apply joined_stack_has_parallel_separator.
  - intros lhs IHlhs rhs IHrhs [other|other_lhs other_rhs] Equal; cbn [stack_words] in Equal.
    + exfalso. apply (chain_has_no_top_level_parallel other).
      rewrite <- Equal. apply joined_stack_has_parallel_separator.
    + simpl in Equal.
      destruct (last_separator_has_unique_split StackWord ParallelWord
        (stack_words lhs) (chain_words rhs) (stack_words other_lhs) (chain_words other_rhs)
        (chain_has_no_top_level_parallel rhs) (chain_has_no_top_level_parallel other_rhs)
        Equal) as [Left Right]. f_equal; auto.
  - intros []; simpl; intro Equal; try discriminate. reflexivity.
  - intros head tail IH []; simpl; intro Equal; try discriminate.
    inversion Equal. f_equal. now apply IH.
  - intros inner IH []; simpl; intro Equal; try discriminate.
    inversion Equal. f_equal. now apply IH.
Qed.

Inductive StackReading : list StackWord -> StackSyntax -> Prop :=
| ReadStack : forall factored,
    StackReading (stack_words factored) (erase_factored_stack factored).

Theorem admitted_stack_shape_is_unique : forall words first second,
  StackReading words first -> StackReading words second -> first = second.
Proof.
  intros words first second First Second.
  destruct First as [factored]. inversion Second as [other Equal Yield].
  destruct factored_stack_yield_is_injective as [Unique _].
  assert (factored = other) by (apply Unique; congruence). subst. reflexivity.
Qed.

Theorem chain_precedes_parallel : forall head tail rhs,
  erase_factored_stack (StackJoin (StackLift (ChainCons head tail)) rhs) =
    StackParallel (StackCons head (erase_factored_chain tail)) (erase_factored_chain rhs).
Proof. reflexivity. Qed.

Theorem grouping_keeps_a_single_shared_prefix : forall head lhs rhs,
  erase_factored_stack (StackLift (ChainCons head (ChainGroup (StackJoin lhs rhs)))) =
    StackCons head (StackParallel (erase_factored_stack lhs) (erase_factored_chain rhs)).
Proof. reflexivity. Qed.

End RholangCostPrecedence.
