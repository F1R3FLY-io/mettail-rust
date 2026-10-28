(** Exact tagged-list transport of the existing complete neutral receipts.

    This is the structural wire layer, not a second semantic verifier. UInt
    and Blob are admitted scalar atoms: their finite-width, signed BigInt,
    commitment-length and concrete Par-envelope refinements are separate.
    The schema has fixed nesting depth; variable rosters are traversed once
    per enclosing level. No embedded syntax is parsed and no record is pruned.

    Each layer has an executable partial decoder and a proved left inverse.
    Malformed tags, arities and scalar kinds are refused. The all-roster law
    retains order and multiplicity, including all exhaustive proofs. It does
    not establish canonical sorting, semantic evidence validity, resource
    bounds or authority to publish the decoded records. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From RuntimeGrammar Require Import SemanticReceiptTransport.
Import ListNotations.

Module SemanticReceiptWire.
Module R := SemanticReceiptTransport.SemanticReceiptTransport.

Inductive Value := UInt (n : nat) | Blob (bytes : R.Bytes) | Tuple (fields : list Value).

Fixpoint decode_all {A B : Type} (decode : A -> option B) (items : list A)
    : option (list B) :=
  match items with
  | [] => Some []
  | item :: rest =>
      match decode item, decode_all decode rest with
      | Some value, Some values => Some (value :: values)
      | _, _ => None
      end
  end.

Lemma decode_all_map : forall (A B : Type) (encode : A -> B) decode,
  (forall x, decode (encode x) = Some x) ->
  forall xs, decode_all decode (map encode xs) = Some xs.
Proof.
  intros A B encode decode inverse xs. induction xs as [|x rest IH].
  - reflexivity.
  - cbn. now rewrite inverse, IH.
Qed.

Definition decode_blob value := match value with Blob b => Some b | _ => None end.
Lemma blob_inverse : forall b, decode_blob (Blob b) = Some b.
Proof. reflexivity. Qed.

(** Optional activation and premise coordinates use a tagged tuple. The
    explicit tag keeps None distinct from Some 0; malformed arities fail. *)
Definition encode_option_nat coordinate := Tuple (match coordinate with
  | None => [UInt 0] | Some n => [UInt 1; UInt n] end).
Definition decode_option_nat value := match value with
  | Tuple [UInt 0] => Some None
  | Tuple [UInt 1; UInt n] => Some (Some n)
  | _ => None end.
Lemma option_nat_inverse : forall coordinate,
  decode_option_nat (encode_option_nat coordinate) = Some coordinate.
Proof. destruct coordinate; reflexivity. Qed.

Definition encode_judgment_proof_step step := Tuple [
  UInt (R.proof_activation step); UInt (R.proof_rule step);
  encode_option_nat (R.proof_parent_activation step);
  encode_option_nat (R.proof_premise_index step)].
Definition decode_judgment_proof_step value := match value with
  | Tuple [UInt activation; UInt rule; parent; premise] =>
      match decode_option_nat parent, decode_option_nat premise with
      | Some parent', Some premise' =>
          Some (R.judgment_proof_step activation rule parent' premise')
      | _, _ => None end
  | _ => None end.
Theorem judgment_proof_step_inverse : forall step,
  decode_judgment_proof_step (encode_judgment_proof_step step) = Some step.
Proof.
  intros [activation rule parent premise]. cbn -[decode_option_nat encode_option_nat].
  now rewrite !option_nat_inverse.
Qed.

Definition encode_judgment_proof proof := Tuple [
  Blob (R.proof_language proof); Blob (R.proof_theory proof);
  Blob (R.proof_image proof); UInt (R.proof_judgment proof);
  Tuple (map Blob (R.proof_arguments proof));
  Tuple (map encode_judgment_proof_step (R.proof_steps proof));
  UInt (R.proof_work proof)].
Definition decode_judgment_proof value := match value with
  | Tuple [Blob language; Blob theory; Blob image; UInt judgment;
           Tuple arguments; Tuple steps; UInt work] =>
      match decode_all decode_blob arguments,
            decode_all decode_judgment_proof_step steps with
      | Some args, Some proof_steps =>
          Some (R.judgment_proof_witness language theory image judgment
            args proof_steps work)
      | _, _ => None end
  | _ => None end.
Theorem judgment_proof_inverse : forall proof,
  decode_judgment_proof (encode_judgment_proof proof) = Some proof.
Proof.
  intros [language theory image judgment arguments steps work]. cbn.
  rewrite (decode_all_map _ _ Blob decode_blob blob_inverse).
  rewrite (decode_all_map _ _ encode_judgment_proof_step
    decode_judgment_proof_step judgment_proof_step_inverse).
  reflexivity.
Qed.

Theorem judgment_proof_encoding_is_injective : forall a b,
  encode_judgment_proof a = encode_judgment_proof b -> a = b.
Proof.
  intros a b H. apply (f_equal decode_judgment_proof) in H.
  rewrite !judgment_proof_inverse in H. now inversion H.
Qed.

Definition encode_opcode opcode := UInt (match opcode with
  | R.ExactTermEq => 0 | R.Utf8AtEnd => 1 | R.Utf8ScalarAt => 2
  | R.Utf8Slice => 3 | R.CheckedNatAdd => 4 | R.Utf8ConcatMany => 5 end).
Definition decode_opcode value := match value with
  | UInt 0 => Some R.ExactTermEq | UInt 1 => Some R.Utf8AtEnd
  | UInt 2 => Some R.Utf8ScalarAt | UInt 3 => Some R.Utf8Slice
  | UInt 4 => Some R.CheckedNatAdd | UInt 5 => Some R.Utf8ConcatMany
  | _ => None end.
Theorem opcode_inverse : forall opcode, decode_opcode (encode_opcode opcode) = Some opcode.
Proof. destruct opcode; reflexivity. Qed.

Definition encode_premise premise := Tuple (match premise with
  | R.Freshness rule index => [UInt 0; UInt rule; UInt index]
  | R.Transition rule index child => [UInt 1; UInt rule; UInt index; UInt child]
  | R.Judgment rule index judgment proofs steps =>
      [UInt 2; UInt rule; UInt index; UInt judgment; UInt proofs; UInt steps]
  | R.ForAll rule index elements => [UInt 3; UInt rule; UInt index; UInt elements]
  | R.Intrinsic rule index opcode inputs outputs work =>
      [UInt 4; UInt rule; UInt index; encode_opcode opcode;
       Tuple (map Blob inputs); Tuple (map Blob outputs); UInt work]
  | R.Guard rule index guard evidence =>
      [UInt 5; UInt rule; UInt index; Blob guard; Blob evidence]
  | R.JudgmentProof rule index proof =>
      [UInt 6; UInt rule; UInt index; encode_judgment_proof proof]
  end).

Definition decode_premise value := match value with
  | Tuple [UInt 0; UInt rule; UInt index] => Some (R.Freshness rule index)
  | Tuple [UInt 1; UInt rule; UInt index; UInt child] => Some (R.Transition rule index child)
  | Tuple [UInt 2; UInt rule; UInt index; UInt judgment; UInt proofs; UInt steps] =>
      Some (R.Judgment rule index judgment proofs steps)
  | Tuple [UInt 3; UInt rule; UInt index; UInt elements] => Some (R.ForAll rule index elements)
  | Tuple [UInt 4; UInt rule; UInt index; opcode; Tuple inputs; Tuple outputs; UInt work] =>
      match decode_opcode opcode, decode_all decode_blob inputs, decode_all decode_blob outputs with
      | Some op, Some ins, Some outs => Some (R.Intrinsic rule index op ins outs work)
      | _, _, _ => None end
  | Tuple [UInt 5; UInt rule; UInt index; Blob guard; Blob evidence] =>
      Some (R.Guard rule index guard evidence)
  | Tuple [UInt 6; UInt rule; UInt index; proof] =>
      option_map (R.JudgmentProof rule index) (decode_judgment_proof proof)
  | _ => None end.

Theorem premise_inverse : forall premise,
  decode_premise (encode_premise premise) = Some premise.
Proof.
  destruct premise;
    cbn -[encode_opcode decode_opcode encode_judgment_proof decode_judgment_proof];
    try reflexivity.
  - rewrite opcode_inverse.
    repeat rewrite (decode_all_map _ _ Blob decode_blob blob_inverse).
    reflexivity.
  - now rewrite judgment_proof_inverse.
Qed.

Definition encode_step step := Tuple [UInt (R.step_rule step); Blob (R.step_before step);
  Blob (R.step_after step); Tuple (map encode_premise (R.step_premises step))].
Definition decode_step value := match value with
  | Tuple [UInt rule; Blob before; Blob after; Tuple premises] =>
      option_map (fun ps => R.step rule before after ps) (decode_all decode_premise premises)
  | _ => None end.
Theorem step_inverse : forall step, decode_step (encode_step step) = Some step.
Proof.
  intros [rule before after premises]. cbn.
  rewrite (decode_all_map _ _ encode_premise decode_premise premise_inverse).
  reflexivity.
Qed.

Definition encode_hop hop := Tuple [Blob (R.hop_before hop); Blob (R.hop_after hop);
  Tuple (map encode_step (R.hop_proofs hop)); UInt (R.hop_work hop)].
Definition decode_hop value := match value with
  | Tuple [Blob before; Blob after; Tuple proofs; UInt work] =>
      option_map (fun ps => R.hop before after ps work) (decode_all decode_step proofs)
  | _ => None end.
Theorem hop_inverse : forall hop, decode_hop (encode_hop hop) = Some hop.
Proof.
  intros [before after proofs work]. cbn.
  rewrite (decode_all_map _ _ encode_step decode_step step_inverse).
  reflexivity.
Qed.

Definition encode_resource resource := Tuple (match resource with
  | R.NoGrade => [UInt 0]
  | R.CheckedGrade sort grade image => [UInt 1; UInt sort; Blob grade; Blob image] end).
Definition decode_resource value := match value with
  | Tuple [UInt 0] => Some R.NoGrade
  | Tuple [UInt 1; UInt sort; Blob grade; Blob image] => Some (R.CheckedGrade sort grade image)
  | _ => None end.
Theorem resource_inverse : forall resource,
  decode_resource (encode_resource resource) = Some resource.
Proof. destruct resource; reflexivity. Qed.

Definition encode_effect effect := UInt (match effect with
  | R.Pure => 0 | R.Structural => 1 | R.Behavioral => 2
  | R.ResourceEffect => 3 | R.External => 4 end).
Definition decode_effect value := match value with
  | UInt 0 => Some R.Pure | UInt 1 => Some R.Structural | UInt 2 => Some R.Behavioral
  | UInt 3 => Some R.ResourceEffect | UInt 4 => Some R.External | _ => None end.
Theorem effect_inverse : forall effect, decode_effect (encode_effect effect) = Some effect.
Proof. destruct effect; reflexivity. Qed.

Definition encode_receipt r := Tuple [Blob (R.language r); Blob (R.theory r); Blob (R.image r);
  UInt (R.action r); UInt (R.rule r); Blob (R.input r); Blob (R.output r);
  UInt (R.effect r); encode_effect (R.effect_class r); encode_resource (R.resource r);
  Tuple (map encode_premise (R.premises r)); Tuple (map encode_hop (R.hops r)); UInt (R.work r)].
Definition decode_receipt value := match value with
  | Tuple [Blob language; Blob theory; Blob image; UInt action; UInt rule;
           Blob input; Blob output; UInt effect; effect_class; resource;
           Tuple premises; Tuple hops; UInt work] =>
      match decode_effect effect_class, decode_resource resource,
            decode_all decode_premise premises, decode_all decode_hop hops with
      | Some ec, Some res, Some ps, Some hs =>
          Some (R.receipt language theory image action rule input output effect ec res ps hs work)
      | _, _, _, _ => None end
  | _ => None end.

Theorem receipt_inverse : forall receipt,
  decode_receipt (encode_receipt receipt) = Some receipt.
Proof.
  intros [language theory image action rule input output effect effect_class resource premises hops work].
  cbn -[encode_effect decode_effect encode_resource decode_resource].
  rewrite effect_inverse, resource_inverse.
  rewrite (decode_all_map _ _ encode_premise decode_premise premise_inverse).
  rewrite (decode_all_map _ _ encode_hop decode_hop hop_inverse).
  reflexivity.
Qed.

Theorem receipt_encoding_is_injective : forall a b,
  encode_receipt a = encode_receipt b -> a = b.
Proof.
  intros a b equality. apply (f_equal decode_receipt) in equality.
  rewrite !receipt_inverse in equality. now inversion equality.
Qed.

Definition encode_roster receipts := Tuple (map encode_receipt receipts).
Definition decode_roster value := match value with
  | Tuple receipts => decode_all decode_receipt receipts | _ => None end.
Theorem roster_inverse : forall receipts,
  decode_roster (encode_roster receipts) = Some receipts.
Proof.
  intros. apply (decode_all_map _ _ encode_receipt decode_receipt receipt_inverse).
Qed.

Theorem roster_preserves_every_occurrence : forall receipts decoded,
  decode_roster (encode_roster receipts) = Some decoded -> decoded = receipts.
Proof. intros. rewrite roster_inverse in H. now inversion H. Qed.

(** A reflected term is transported intact next to its complete receipt. This
    wrapper does not inspect the term, prove its closure, or validate its
    semantic relation to the receipt; the installed service owns those facts. *)
Definition encode_result (result : Value * R.Receipt) :=
  Tuple [fst result; encode_receipt (snd result)].
Definition decode_result value := match value with
  | Tuple [term; receipt] => option_map (fun r => (term, r)) (decode_receipt receipt)
  | _ => None end.
Theorem result_inverse : forall result,
  decode_result (encode_result result) = Some result.
Proof.
  intros [term receipt]. cbn -[encode_receipt decode_receipt].
  now rewrite receipt_inverse.
Qed.

Definition encode_results results := Tuple (map encode_result results).
Definition decode_results value := match value with
  | Tuple results => decode_all decode_result results | _ => None end.
Theorem results_inverse : forall results,
  decode_results (encode_results results) = Some results.
Proof. apply (decode_all_map _ _ encode_result decode_result result_inverse). Qed.

Theorem results_retain_pairing_order_and_multiplicity : forall results decoded,
  decode_results (encode_results results) = Some decoded -> decoded = results.
Proof. intros. rewrite results_inverse in H. now inversion H. Qed.

Theorem result_encoding_is_injective : forall a b,
  encode_results a = encode_results b -> a = b.
Proof.
  intros a b H. apply (f_equal decode_results) in H.
  rewrite !results_inverse in H. now inversion H.
Qed.

Example absent_grade_is_not_zero_grade :
  encode_resource R.NoGrade <> encode_resource (R.CheckedGrade 0 [] []).
Proof. discriminate. Qed.
Example unknown_premise_tag_is_refused : decode_premise (Tuple [UInt 6; UInt 0; UInt 0]) = None.
Proof. reflexivity. Qed.
Example extra_premise_field_is_refused :
  decode_premise (Tuple [UInt 0; UInt 0; UInt 0; UInt 0]) = None.
Proof. reflexivity. Qed.
Example old_judgment_tag_is_stable :
  encode_premise (R.Judgment 1 2 3 4 5) =
    Tuple [UInt 2; UInt 1; UInt 2; UInt 3; UInt 4; UInt 5].
Proof. reflexivity. Qed.
Example judgment_proof_tag_is_distinct :
  decode_premise (Tuple [UInt 6; UInt 0; UInt 0; Tuple []]) = None.
Proof. reflexivity. Qed.

Module IncrementalTuple.

Definition push (arity : nat) (fields : list Value) (field : Value) :=
  if Nat.ltb (length fields) arity then Some (fields ++ [field]) else None.

Definition finish (arity : nat) (fields : list Value) :=
  if Nat.eqb (length fields) arity then Some (Tuple fields) else None.

Fixpoint emit (arity : nat) (fields : list Value) (children : list (option Value)) :=
  match children with
  | [] => finish arity fields
  | None :: _ => None
  | Some field :: rest =>
      match push arity fields field with
      | None => None
      | Some fields => emit arity fields rest end
  end.

Theorem successful_push_preserves_order_and_capacity : forall arity fields field next,
  push arity fields field = Some next ->
  next = fields ++ [field] /\ length next <= arity.
Proof.
  intros arity fields field next H. unfold push in H.
  destruct (length fields <? arity) eqn:L; try discriminate.
  inversion H; subst. split; [reflexivity|].
  rewrite app_length. cbn. apply Nat.ltb_lt in L. lia.
Qed.

Theorem full_tuple_refuses_an_additional_field : forall arity fields field,
  arity <= length fields -> push arity fields field = None.
Proof. intros. unfold push. apply Nat.ltb_ge in H. now rewrite H. Qed.

Theorem finishing_requires_exact_arity : forall arity fields value,
  finish arity fields = Some value -> length fields = arity /\ value = Tuple fields.
Proof.
  intros arity fields value H. unfold finish in H.
  destruct (length fields =? arity) eqn:L; try discriminate.
  apply Nat.eqb_eq in L. inversion H; auto.
Qed.

Theorem wrong_arity_cannot_finish : forall arity fields,
  length fields <> arity -> finish arity fields = None.
Proof. intros. unfold finish. apply Nat.eqb_neq in H. now rewrite H. Qed.

Lemma emit_exact_children : forall children fields arity,
  length fields + length children = arity ->
  emit arity fields (map (@Some Value) children) = Some (Tuple (fields ++ children)).
Proof.
  induction children as [|field rest IH]; intros fields arity Size; cbn in Size |- *.
  - unfold finish. rewrite app_nil_r. assert (L : length fields = arity) by lia.
    now rewrite L, Nat.eqb_refl.
  - unfold push. assert (L : (length fields <? arity) = true) by (apply Nat.ltb_lt; lia).
    rewrite L, IH.
    + now rewrite <- app_assoc.
    + rewrite app_length. cbn. lia.
Qed.

Theorem incremental_tuple_matches_batch_tuple : forall fields,
  emit (length fields) [] (map (@Some Value) fields) = Some (Tuple fields).
Proof. intros. apply emit_exact_children. reflexivity. Qed.

Theorem child_failure_never_returns_a_prefix : forall prefix fields arity suffix,
  emit arity fields (map (@Some Value) prefix ++ None :: suffix) = None.
Proof.
  induction prefix as [|field prefix IH]; intros fields arity suffix; cbn; [reflexivity|].
  destruct (push arity fields field) as [next|]; [apply IH|reflexivity].
Qed.

Record State := state {
  reserved_arity : nat;
  retained_fields : list Value;
  charged_work : nat;
  charged_payload : nat
}.

Definition push_state state field :=
  option_map (fun fields =>
    {| reserved_arity := reserved_arity state; retained_fields := fields;
       charged_work := charged_work state; charged_payload := charged_payload state |})
    (push (reserved_arity state) (retained_fields state) field).

Theorem field_move_never_recharges_or_refunds : forall before field after,
  push_state before field = Some after ->
  charged_work after = charged_work before /\
  charged_payload after = charged_payload before /\
  reserved_arity after = reserved_arity before /\
  length (retained_fields after) <= reserved_arity before.
Proof.
  intros before field after H. unfold push_state in H.
  destruct (push (reserved_arity before) (retained_fields before) field) as [fields|] eqn:P; try discriminate.
  apply successful_push_preserves_order_and_capacity in P.
  inversion H; subst. cbn. tauto.
Qed.

Definition tuple_events (children : list (list R.Event)) :=
  (1, 16 + 8 * length children) :: concat children.

Theorem incremental_children_preserve_the_prepaid_trace : forall children,
  tuple_events children = (1, 16 + 8 * length children) :: flat_map (fun events => events) children.
Proof. intros. unfold tuple_events. now rewrite flat_map_concat_map, map_id. Qed.

Theorem exact_tuple_preserves_every_existing_decoder :
  forall (Result : Type) (decode : Value -> option Result) fields value,
  decode (Tuple fields) = Some value ->
  match emit (length fields) [] (map (@Some Value) fields) with
  | Some encoded => decode encoded | None => None end = Some value.
Proof. intros. now rewrite incremental_tuple_matches_batch_tuple. Qed.

Section EvaluationTrace.
Variables BudgetState Error : Type.
Variable arity_error : Error.
Definition Action := BudgetState -> ((Error + Value) * BudgetState * list R.Event)%type.

Fixpoint evaluate_fields (actions : list Action) (before : BudgetState)
    : ((Error + list Value) * BudgetState * list R.Event)%type :=
  match actions with
  | [] => (inr [], before, [])
  | action :: rest =>
      match action before with
      | (inl error, after, events) => (inl error, after, events)
      | (inr value, after, events) =>
          match evaluate_fields rest after with
          | (inl error, final, later) => (inl error, final, events ++ later)
          | (inr values, final, later) => (inr (value :: values), final, events ++ later)
          end
      end
  end.

Fixpoint evaluate_incremental arity fields (actions : list Action) (before : BudgetState)
    : ((Error + Value) * BudgetState * list R.Event)%type :=
  match actions with
  | [] =>
      (match finish arity fields with Some value => inr value | None => inl arity_error end, before, [])
  | action :: rest =>
      match action before with
      | (inl error, after, events) => (inl error, after, events)
      | (inr value, after, events) =>
          match push arity fields value with
          | None => (inl arity_error, after, events)
          | Some fields =>
              match evaluate_incremental arity fields rest after with
              | (result, final, later) => (result, final, events ++ later) end
          end
      end
  end.

Theorem incremental_evaluation_preserves_values_state_and_trace :
  forall actions fields arity before,
  length fields + length actions = arity ->
  evaluate_incremental arity fields actions before =
    match evaluate_fields actions before with
    | (inl error, after, events) => (inl error, after, events)
    | (inr values, after, events) => (inr (Tuple (fields ++ values)), after, events)
    end.
Proof.
  induction actions as [|action rest IH]; intros fields arity before Size; cbn in Size |- *.
  - unfold finish. assert (L : (length fields =? arity) = true) by (apply Nat.eqb_eq; lia).
    now rewrite L, app_nil_r.
  - destruct (action before) as [[result after] events]. destruct result as [error|value]; [reflexivity|].
    unfold push. assert (L : (length fields <? arity) = true) by (apply Nat.ltb_lt; lia).
    rewrite L, IH.
    + destruct (evaluate_fields rest after) as [[result final] later].
      destruct result; [reflexivity|]. now rewrite <- app_assoc.
    + rewrite app_length. cbn. lia.
Qed.

Theorem first_child_error_preserves_exact_error_state_and_trace :
  forall action rest arity fields before error after events,
  action before = (inl error, after, events) ->
  evaluate_incremental arity fields (action :: rest) before = (inl error, after, events).
Proof. intros. cbn. now rewrite H. Qed.

Theorem complete_tuple_evaluation_refines_independent_sequence : forall actions before,
  evaluate_incremental (length actions) [] actions before =
    match evaluate_fields actions before with
    | (inl error, after, events) => (inl error, after, events)
    | (inr values, after, events) => (inr (Tuple values), after, events)
    end.
Proof.
  intros. rewrite incremental_evaluation_preserves_values_state_and_trace; [reflexivity|reflexivity].
Qed.

End EvaluationTrace.

End IncrementalTuple.

End SemanticReceiptWire.

Print Assumptions SemanticReceiptWire.opcode_inverse.
Print Assumptions SemanticReceiptWire.option_nat_inverse.
Print Assumptions SemanticReceiptWire.judgment_proof_step_inverse.
Print Assumptions SemanticReceiptWire.judgment_proof_inverse.
Print Assumptions SemanticReceiptWire.judgment_proof_encoding_is_injective.
Print Assumptions SemanticReceiptWire.premise_inverse.
Print Assumptions SemanticReceiptWire.step_inverse.
Print Assumptions SemanticReceiptWire.hop_inverse.
Print Assumptions SemanticReceiptWire.resource_inverse.
Print Assumptions SemanticReceiptWire.effect_inverse.
Print Assumptions SemanticReceiptWire.receipt_inverse.
Print Assumptions SemanticReceiptWire.receipt_encoding_is_injective.
Print Assumptions SemanticReceiptWire.roster_inverse.
Print Assumptions SemanticReceiptWire.roster_preserves_every_occurrence.
Print Assumptions SemanticReceiptWire.result_inverse.
Print Assumptions SemanticReceiptWire.results_inverse.
Print Assumptions SemanticReceiptWire.results_retain_pairing_order_and_multiplicity.
Print Assumptions SemanticReceiptWire.result_encoding_is_injective.
Print Assumptions SemanticReceiptWire.absent_grade_is_not_zero_grade.
Print Assumptions SemanticReceiptWire.unknown_premise_tag_is_refused.
Print Assumptions SemanticReceiptWire.extra_premise_field_is_refused.
Print Assumptions SemanticReceiptWire.old_judgment_tag_is_stable.
Print Assumptions SemanticReceiptWire.judgment_proof_tag_is_distinct.
