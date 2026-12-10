(** * Inert withheld leaves, the complete host profile and the checked raise

    This theory is the Rocq part of batch B0 of design 24, the complete
    Rholang host profile
    (docs/work-logs/f1r3lang-m1-takeover-20261209-24-complete-host-profile-design.md
    in the node checkout, section 2.5). It proves language semantics only
    (ruling D9). It models no Rust code. A theory that relies on a Rust
    check keeps that check as an explicit section hypothesis; see
    [HostProfileLifecycle].

    Terminology.
    - An operator [f] has fields of sorts [s_1, ..., s_n] and a result sort
      [s]. A position is a pair of an operator and a field index.
    - An inert edge is a position that is not an evaluation context. Design
      24 section 2.1 names three cases: declared withholding ([~/>]), a field
      of a closed data sort under an operator whose result sort is not a
      data sort, and every edge of a host term inside a projected image.
    - The inert payload of a subterm is its canonical byte encoding. The
      machine realizes an inert edge as one leaf that carries this payload,
      not as a child edge.

    Contents.
    1. Terms: ground rose trees with native payload leaves, and their
       nested induction principle [term_induction].
    2. Signatures: the well-formedness rule [inert_positions_withheld] and
       its checker.
    3. Steps: [step], the closure of root rules under evaluation contexts
       whose hole is never at a withheld position; the redex-path view
       [step_at]; [no_step_below_inert_edge].
    4. Inert payloads: [inert_payload], [decode_payload],
       [inert_payload_injective] and its converse
       [decode_payload_is_canonical].
    5. Machine image: [inert_payload_context_free].
    6. E-graph keys: theorem W1 restated, and
       [inert_key_ignores_union_find].
    7. Complete profiles: [complete_profile_is_total] and
       [complete_profile_injective].
    8. Host codec: [host_codec_round_trip] and
       [host_codec_no_false_inverse].
    9. ABI append: [v1_signature_bytes_preserved].
    10. Checked raise: [checked_section_is_section].
    11. Examples for the scoped checks of work item 8717: a malformed
        payload, a wrong category, a sequence in a different order, and a
        step below a withheld edge that the relation cannot derive.

    Reuse.
    - [term_induction] and [step] follow [SourceEquationSection.term_induction]
      and [SourceEquationSection.Step]. That theory uses
      [SemanticTransitionKernel.LogicTerm], which has variables and no
      native payload leaves, so this theory defines its own ground term.
    - Section 6 restates theorem W1 of the dovetail theory
      [Dovetail.Lowering.CongruenceWithholding]
      ([withholding_requires_severance] and [severed_payload_key_injective]).
      The runtime-grammar build does not compile that theory, so it is not
      imported.
    - The two codec laws of section 8 have the shape of
      [GeneratedSemanticAdapter.ExactCodec], here over terms.

    Not claimed. This theory does not show that the Rust serializer
    (postcard) is a tag-indexed encoding, that the Rust inert codec or the
    generated Rust codec computes the functions below, or any resource
    bound. Golden tests and property tests of batches B0 and B1 check those
    refinements. *)

From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
Import ListNotations.

Module HostProfileInertLeaf.

(** ** 1. Terms *)

(** A term is ground. [Native sort payload] is a value of a native sort,
    for example an integer or a string, with its canonical payload bytes.
    [Node operator fields] applies an operator to its ordered fields. An
    ordered sequence is a spine of Nil and Cons operators, as in the neutral
    machine and in [CheckedCostImage.HostSequence]. *)
Inductive Term : Type :=
| Native (sort : nat) (payload : list nat)
| Node (operator : nat) (fields : list Term).

(** The automatic induction principle of [Term] gives no hypothesis for the
    fields of a node. This principle gives one hypothesis for every field. *)
Definition term_induction (P : Term -> Prop)
    (native_case : forall sort payload, P (Native sort payload))
    (node_case : forall operator fields,
        Forall P fields -> P (Node operator fields))
    : forall term, P term :=
  fix visit (term : Term) : P term :=
    match term with
    | Native sort payload => native_case sort payload
    | Node operator fields =>
        node_case operator fields
          ((fix visit_fields (rest : list Term) : Forall P rest :=
              match rest with
              | [] => Forall_nil P
              | field :: more =>
                  Forall_cons field (visit field) (visit_fields more)
              end) fields)
    end.

Fixpoint term_eq_dec (left right : Term) : {left = right} + {left <> right}.
Proof.
  decide equality;
    first [ apply Nat.eq_dec
          | apply (list_eq_dec Nat.eq_dec)
          | apply (list_eq_dec term_eq_dec) ].
Defined.

Lemma nth_error_at_length : forall (A : Type) (before after : list A) item,
  nth_error (before ++ item :: after) (length before) = Some item.
Proof.
  intros A before. induction before as [|head tail IH]; intros after item;
    simpl; auto.
Qed.

(** ** 2. Signatures *)

(** - [operators]: the roster of semantic operators.
    - [arity], [field_sort] and [result_sort]: the operator types
      [f : s_1 * ... * s_n -> s].
    - [withheld operator position]: the position is inert. Declared
      withholding and the closed-data rule below set it.
    - [inert_sort sort]: the sort is a closed data category. Data
      categories have no semantic transit capability
      ([DataCategoryCapabilities]).
    - [native_valid sort payload]: the payload is a canonical value of the
      native sort.

    Design 24 section 2.5 names [arity], [field_sort], [withheld] and
    [inert_sort]. The other three fields are needed to state the rest: the
    roster for totality of a profile, the result sort for the closed-data
    rule ("s_i is a closed data category, and s is not", section 2.1), and
    the native check for the refusal of an invalid native payload. *)
Record Signature : Type := signature {
  operators : list nat;
  arity : nat -> nat;
  field_sort : nat -> nat -> nat;
  result_sort : nat -> nat;
  withheld : nat -> nat -> bool;
  inert_sort : nat -> bool;
  native_valid : nat -> list nat -> bool
}.

(** Well-formedness rule of design 24 section 2.1 (closed data): under an
    operator whose result sort is not inert, a field of inert sort is
    withheld. *)
Definition inert_positions_withheld (sig : Signature) : Prop :=
  forall operator position,
    In operator (operators sig) ->
    position < arity sig operator ->
    inert_sort sig (result_sort sig operator) = false ->
    inert_sort sig (field_sort sig operator position) = true ->
    withheld sig operator position = true.

Definition inert_position_okb (sig : Signature) (operator position : nat)
    : bool :=
  negb (negb (inert_sort sig (result_sort sig operator)) &&
        inert_sort sig (field_sort sig operator position)) ||
  withheld sig operator position.

Definition inert_positions_withheldb (sig : Signature) : bool :=
  forallb
    (fun operator =>
       forallb (inert_position_okb sig operator) (seq 0 (arity sig operator)))
    (operators sig).

Theorem inert_positions_withheldb_spec : forall sig,
  inert_positions_withheldb sig = true <-> inert_positions_withheld sig.
Proof.
  intros sig. unfold inert_positions_withheldb, inert_positions_withheld.
  split.
  - intros Checked operator position Member Bound Object Data.
    rewrite forallb_forall in Checked. specialize (Checked operator Member).
    rewrite forallb_forall in Checked.
    assert (Range : In position (seq 0 (arity sig operator)))
      by (apply in_seq; lia).
    specialize (Checked position Range). unfold inert_position_okb in Checked.
    rewrite Object, Data in Checked. exact Checked.
  - intros Rule. apply forallb_forall. intros operator Member.
    apply forallb_forall. intros position Range. apply in_seq in Range.
    unfold inert_position_okb.
    destruct (inert_sort sig (result_sort sig operator)) eqn:Object;
      [reflexivity|].
    destruct (inert_sort sig (field_sort sig operator position)) eqn:Data;
      [|reflexivity].
    simpl. apply Rule; [exact Member|lia|exact Object|exact Data].
Qed.

(** A well-sorted term uses roster operators at their arity, every field
    has the declared sort, and every native payload is valid. *)
Inductive WellSorted (sig : Signature) : Term -> nat -> Prop :=
| well_sorted_native : forall sort payload,
    native_valid sig sort payload = true ->
    WellSorted sig (Native sort payload) sort
| well_sorted_node : forall operator fields,
    In operator (operators sig) ->
    length fields = arity sig operator ->
    (forall position field,
        nth_error fields position = Some field ->
        WellSorted sig field (field_sort sig operator position)) ->
    WellSorted sig (Node operator fields) (result_sort sig operator).

(** ** 3. Steps *)

Section Steps.
Variable sig : Signature.
(** [rules] is the root relation of the language: its base rewrite rules. *)
Variable rules : Term -> Term -> Prop.

(** The one-step relation is the closure of the root rules under evaluation
    contexts. A context hole can occupy a position only when the position
    is not withheld (design 24 section 2.1). *)
Inductive step : Term -> Term -> Prop :=
| step_root : forall source target,
    rules source target -> step source target
| step_context : forall operator before field result after,
    withheld sig operator (length before) = false ->
    step field result ->
    step (Node operator (before ++ field :: after))
         (Node operator (before ++ result :: after)).

(** The same relation, indexed by the path from the root to the redex. *)
Inductive step_at : list nat -> Term -> Term -> Prop :=
| step_at_root : forall source target,
    rules source target -> step_at [] source target
| step_at_field : forall operator before field result after path,
    withheld sig operator (length before) = false ->
    step_at path field result ->
    step_at (length before :: path)
            (Node operator (before ++ field :: after))
            (Node operator (before ++ result :: after)).

Lemma step_has_a_redex_path : forall source target,
  step source target <-> exists path, step_at path source target.
Proof.
  intros source target. split.
  - intros Step.
    induction Step as [source target Rule
                      |operator before field result after Open Inner [path IH]].
    + exists []. apply step_at_root. exact Rule.
    + exists (length before :: path). apply step_at_field; assumption.
  - intros [path Step].
    induction Step as [source target Rule
                      |operator before field result after path Open Inner IH].
    + apply step_root. exact Rule.
    + apply step_context; assumption.
Qed.

Fixpoint subterm_at (term : Term) (path : list nat) : option Term :=
  match path with
  | [] => Some term
  | position :: rest =>
      match term with
      | Native _ _ => None
      | Node _ fields =>
          match nth_error fields position with
          | Some field => subterm_at field rest
          | None => None
          end
      end
  end.

(** A path crosses a withheld edge when a prefix of the path reaches a node
    whose next position on the path is withheld. *)
Definition crosses_withheld_edge (term : Term) (path : list nat) : Prop :=
  exists prefix position rest operator fields,
    path = prefix ++ position :: rest /\
    subterm_at term prefix = Some (Node operator fields) /\
    withheld sig operator position = true.

(** No rewrite occurs below an inert edge: the path of every redex crosses
    no withheld edge. *)
Theorem no_step_below_inert_edge : forall path source target,
  step_at path source target -> ~ crosses_withheld_edge source path.
Proof.
  intros path source target Step.
  induction Step as [source target Rule
                    |operator before field result after path Open Inner IH].
  - intros [prefix [position [rest [operator [fields [Path _]]]]]].
    destruct prefix; discriminate.
  - intros [prefix [position [rest [parent [fields [Path [Sub Withheld]]]]]]].
    destruct prefix as [|first prefix].
    + simpl in Path. inversion Path; subst position rest.
      simpl in Sub. inversion Sub; subst parent fields. congruence.
    + simpl in Path. inversion Path; subst first path.
      apply IH. exists prefix, position, rest, parent, fields.
      split; [reflexivity|]. split; [|exact Withheld].
      simpl in Sub. rewrite nth_error_at_length in Sub. exact Sub.
Qed.

(** One-level form: a step either rewrites the whole node by a root rule or
    keeps the field at every withheld position. *)
Theorem withheld_field_survives_every_context_step :
  forall operator fields target position,
    withheld sig operator position = true ->
    step (Node operator fields) target ->
    rules (Node operator fields) target \/
    exists results, target = Node operator results /\
                    nth_error results position = nth_error fields position.
Proof.
  intros operator fields target position Withheld Step.
  inversion Step as [source target' Rule Source Target
                    |operator' before field result after Open Inner Source Target];
    subst.
  - left. exact Rule.
  - right. exists (before ++ result :: after). split; [reflexivity|].
    destruct (Nat.lt_total position (length before))
      as [Less|[Equal|Greater]].
    + rewrite !nth_error_app1 by exact Less. reflexivity.
    + subst position. congruence.
    + rewrite !nth_error_app2 by lia.
      destruct (position - length before) as [|offset] eqn:Offset;
        [lia|reflexivity].
Qed.

(** Closed data under an object operator is never rewritten. This is the
    closed-data case of design 24 section 2.1, derived from the
    well-formedness rule and [no_step_below_inert_edge]. *)
Corollary closed_data_below_an_object_is_never_rewritten :
  inert_positions_withheld sig ->
  forall operator fields position path target,
    In operator (operators sig) ->
    length fields = arity sig operator ->
    inert_sort sig (result_sort sig operator) = false ->
    inert_sort sig (field_sort sig operator position) = true ->
    ~ step_at (position :: path) (Node operator fields) target.
Proof.
  intros Rule operator fields position path target Member Arity Object Data
    Step.
  assert (Bound : position < arity sig operator).
  { inversion Step as [|operator' before field result after path' Open Inner];
      subst.
    rewrite <- Arity, length_app. simpl. lia. }
  apply (no_step_below_inert_edge _ _ _ Step).
  exists [], position, path, operator, fields.
  split; [reflexivity|]. split; [reflexivity|].
  apply Rule; assumption.
Qed.

End Steps.

(** Host terms. A host signature carries only sorts and constructors, and
    the elaborator refuses a host sort that has rewrites (design 24 section
    2.1). With no root rule, the step relation is empty, so every host edge
    is inert inside a projected image. *)
Theorem a_signature_without_rules_has_no_step : forall sig source target,
  ~ step sig (fun _ _ => False) source target.
Proof.
  intros sig source target Step.
  induction Step as [source target Rule|]; [exact Rule|assumption].
Qed.

(** ** 4. Inert payloads *)

(** Canonical bytes of a term, in preorder. A native leaf is
    [0; sort; length payload] followed by the payload. A node is
    [1; operator; length fields] followed by the bytes of its fields.

    This layout belongs to the model. The Rust payload is
    [subterm_canonical_bytes], a post-order arena encoding (design 24
    section 3.2). The theorems below use only the round trip and the
    canonicity of the encoding. The Rust payload must have both properties,
    and the golden tests of batch B0 check them. *)
Fixpoint encode_term (term : Term) : list nat :=
  match term with
  | Native sort payload => 0 :: sort :: length payload :: payload
  | Node operator fields =>
      1 :: operator :: length fields :: flat_map encode_term fields
  end.

(** The payload of an inert leaf: the canonical bytes of the subterm. *)
Definition inert_payload (term : Term) : list nat := encode_term term.

Fixpoint take_payload (count : nat) (input : list nat)
    : option (list nat * list nat) :=
  match count with
  | 0 => Some ([], input)
  | S count' =>
      match input with
      | [] => None
      | value :: rest =>
          match take_payload count' rest with
          | Some (taken, remaining) => Some (value :: taken, remaining)
          | None => None
          end
      end
  end.

Section DecodeFields.
Variable decode_one : list nat -> option (Term * list nat).

Fixpoint decode_fields (count : nat) (input : list nat)
    : option (list Term * list nat) :=
  match count with
  | 0 => Some ([], input)
  | S count' =>
      match decode_one input with
      | Some (field, after) =>
          match decode_fields count' after with
          | Some (fields, remaining) => Some (field :: fields, remaining)
          | None => None
          end
      | None => None
      end
  end.
End DecodeFields.

(** [fuel] bounds the nesting depth. [decode_payload] uses the length of the
    input, which is enough because every level consumes three bytes. *)
Fixpoint decode_term (fuel : nat) (input : list nat)
    : option (Term * list nat) :=
  match fuel with
  | 0 => None
  | S fuel' =>
      match input with
      | 0 :: sort :: count :: rest =>
          match take_payload count rest with
          | Some (payload, remaining) => Some (Native sort payload, remaining)
          | None => None
          end
      | 1 :: operator :: count :: rest =>
          match decode_fields (decode_term fuel') count rest with
          | Some (fields, remaining) => Some (Node operator fields, remaining)
          | None => None
          end
      | _ => None
      end
  end.

(** The decoder refuses trailing bytes. *)
Definition decode_payload (bytes : list nat) : option Term :=
  match decode_term (length bytes) bytes with
  | Some (term, []) => Some term
  | _ => None
  end.

Lemma take_payload_app : forall payload rest,
  take_payload (length payload) (payload ++ rest) = Some (payload, rest).
Proof.
  intros payload. induction payload as [|value tail IH]; intros rest; simpl.
  - reflexivity.
  - now rewrite IH.
Qed.

Lemma take_payload_sound : forall count input taken remaining,
  take_payload count input = Some (taken, remaining) ->
  input = taken ++ remaining /\ length taken = count.
Proof.
  intros count. induction count as [|count IH];
    intros input taken remaining Taken; simpl in Taken.
  - inversion Taken; subst. split; reflexivity.
  - destruct input as [|value rest]; [discriminate|].
    destruct (take_payload count rest) as [[prefix suffix]|] eqn:Rest;
      [|discriminate].
    inversion Taken; subst taken remaining.
    apply IH in Rest as [Input Length]. subst rest.
    split; [reflexivity|simpl; now rewrite Length].
Qed.

Lemma decode_fields_app : forall decode_one fields rest,
  (forall field, In field fields -> forall suffix,
      decode_one (encode_term field ++ suffix) = Some (field, suffix)) ->
  decode_fields decode_one (length fields)
    (flat_map encode_term fields ++ rest) = Some (fields, rest).
Proof.
  intros decode_one fields. induction fields as [|field more IH];
    intros rest Decode; simpl.
  - reflexivity.
  - rewrite <- app_assoc. rewrite (Decode field (or_introl eq_refl)).
    rewrite IH; [reflexivity|].
    intros other Member. apply Decode. right. exact Member.
Qed.

Lemma encode_member_length : forall field fields,
  In field fields ->
  length (encode_term field) <= length (flat_map encode_term fields).
Proof.
  intros field fields Member. induction fields as [|head tail IH];
    [contradiction|].
  simpl. rewrite length_app. destruct Member as [Head|Tail].
  - subst head. lia.
  - specialize (IH Tail). lia.
Qed.

Lemma decode_encode_term : forall term fuel rest,
  length (encode_term term) <= fuel ->
  decode_term fuel (encode_term term ++ rest) = Some (term, rest).
Proof.
  intros term.
  induction term as [sort payload|operator fields IH] using term_induction;
    intros fuel rest Fuel.
  - destruct fuel as [|fuel]; [simpl in Fuel; lia|].
    simpl. now rewrite take_payload_app.
  - destruct fuel as [|fuel]; [simpl in Fuel; lia|].
    simpl. rewrite decode_fields_app; [reflexivity|].
    intros field Member suffix. rewrite Forall_forall in IH.
    apply IH; [exact Member|].
    simpl in Fuel. pose proof (encode_member_length field fields Member).
    lia.
Qed.

(** Design name: decode after encode gives [Some] of the subterm. *)
Theorem inert_payload_injective : forall term,
  decode_payload (inert_payload term) = Some term.
Proof.
  intros term. unfold decode_payload, inert_payload.
  pose proof (decode_encode_term term (length (encode_term term)) []
    (le_n _)) as Decoded.
  rewrite app_nil_r in Decoded. rewrite Decoded. reflexivity.
Qed.

Corollary equal_inert_payloads_are_equal_terms : forall left right,
  inert_payload left = inert_payload right -> left = right.
Proof.
  intros left right Equal. apply (f_equal decode_payload) in Equal.
  rewrite !inert_payload_injective in Equal. now inversion Equal.
Qed.

Lemma decode_fields_sound : forall fuel count input fields remaining,
  (forall input' term remaining',
      decode_term fuel input' = Some (term, remaining') ->
      input' = encode_term term ++ remaining') ->
  decode_fields (decode_term fuel) count input = Some (fields, remaining) ->
  input = flat_map encode_term fields ++ remaining /\ length fields = count.
Proof.
  intros fuel count. induction count as [|count IH];
    intros input fields remaining Sound Decoded; simpl in Decoded.
  - inversion Decoded; subst. split; reflexivity.
  - destruct (decode_term fuel input) as [[field after]|] eqn:First;
      [|discriminate].
    destruct (decode_fields (decode_term fuel) count after)
      as [[more final]|] eqn:Rest; [|discriminate].
    inversion Decoded; subst fields remaining.
    apply Sound in First. apply IH in Rest as [After Length]; [|exact Sound].
    subst input after. split.
    + simpl. now rewrite app_assoc.
    + simpl. now rewrite Length.
Qed.

Lemma decode_term_sound : forall fuel input term remaining,
  decode_term fuel input = Some (term, remaining) ->
  input = encode_term term ++ remaining.
Proof.
  intros fuel. induction fuel as [|fuel IH];
    intros input term remaining Decoded; [discriminate|].
  simpl in Decoded.
  destruct input as [|tag [|head [|count rest]]];
    [discriminate
    |destruct tag as [|[|tag]]; discriminate
    |destruct tag as [|[|tag]]; discriminate
    |].
  destruct tag as [|[|tag]]; [| |discriminate].
  - destruct (take_payload count rest) as [[payload after]|] eqn:Taken;
      [|discriminate].
    inversion Decoded; subst term remaining.
    apply take_payload_sound in Taken as [Rest Length].
    subst rest count. reflexivity.
  - destruct (decode_fields (decode_term fuel) count rest)
      as [[fields after]|] eqn:Fields; [|discriminate].
    inversion Decoded; subst term remaining.
    apply decode_fields_sound in Fields as [Rest Length]; [|exact IH].
    subst rest count. reflexivity.
Qed.

(** Only canonical bytes decode: a decoded payload is exactly the payload
    of the decoded term. *)
Theorem decode_payload_is_canonical : forall bytes term,
  decode_payload bytes = Some term -> bytes = inert_payload term.
Proof.
  intros bytes term Decoded. unfold decode_payload in Decoded.
  destruct (decode_term (length bytes) bytes)
    as [[decoded [|extra rest]]|] eqn:Bytes; try discriminate.
  inversion Decoded; subst decoded.
  apply decode_term_sound in Bytes. rewrite app_nil_r in Bytes. exact Bytes.
Qed.

(** ** 5. Machine image *)

(** A withheld field becomes one leaf that carries the declared category of
    the position and the inert payload of the subterm. An open field
    becomes the image of the subterm, whose root the e-graph stores as a
    child e-node. *)
Inductive MachineTree : Type :=
| MachineNative (sort : nat) (payload : list nat)
| MachineInertLeaf (category : nat) (payload : list nat)
| MachineNode (operator : nat) (children : list MachineTree).

Section FieldImages.
Variable sig : Signature.
Variable render : Term -> MachineTree.
Variable operator : nat.

Fixpoint field_images (position : nat) (fields : list Term)
    : list MachineTree :=
  match fields with
  | [] => []
  | field :: rest =>
      (if withheld sig operator position
       then MachineInertLeaf (field_sort sig operator position)
              (inert_payload field)
       else render field) :: field_images (S position) rest
  end.
End FieldImages.

Fixpoint machine_image (sig : Signature) (term : Term) : MachineTree :=
  match term with
  | Native sort payload => MachineNative sort payload
  | Node operator fields =>
      MachineNode operator (field_images sig (machine_image sig) operator 0 fields)
  end.

Lemma field_images_at : forall sig render operator start fields position,
  nth_error (field_images sig render operator start fields) position =
  option_map
    (fun field =>
       if withheld sig operator (start + position)
       then MachineInertLeaf (field_sort sig operator (start + position))
              (inert_payload field)
       else render field)
    (nth_error fields position).
Proof.
  intros sig render operator start fields. revert start.
  induction fields as [|field rest IH]; intros start [|position]; simpl;
    try reflexivity.
  - now rewrite Nat.add_0_r.
  - rewrite IH, Nat.add_succ_r. reflexivity.
Qed.

(** A one-hole context. *)
Inductive TermContext : Type :=
| Hole
| Frame (operator : nat) (before : list Term) (inside : TermContext)
        (after : list Term).

Fixpoint plug (context : TermContext) (term : Term) : Term :=
  match context with
  | Hole => term
  | Frame operator before inside after =>
      Node operator (before ++ plug inside term :: after)
  end.

Fixpoint hole_path (context : TermContext) : list nat :=
  match context with
  | Hole => []
  | Frame _ before inside _ => length before :: hole_path inside
  end.

Fixpoint machine_at (tree : MachineTree) (path : list nat)
    : option MachineTree :=
  match path with
  | [] => Some tree
  | position :: rest =>
      match tree with
      | MachineNode _ children =>
          match nth_error children position with
          | Some child => machine_at child rest
          | None => None
          end
      | _ => None
      end
  end.

(** [InertHole sig context category]: the hole of [context] sits at a
    withheld position of declared category [category], and every edge above
    it is open. *)
Inductive InertHole (sig : Signature) : TermContext -> nat -> Prop :=
| inert_hole_here : forall operator before after,
    withheld sig operator (length before) = true ->
    InertHole sig (Frame operator before Hole after)
      (field_sort sig operator (length before))
| inert_hole_below : forall operator before inside after category,
    withheld sig operator (length before) = false ->
    InertHole sig inside category ->
    InertHole sig (Frame operator before inside after) category.

(** The payload is context-free: at the hole, the machine image holds the
    leaf of the subterm, whose payload depends on the subterm alone. *)
Theorem inert_payload_context_free : forall sig context category subterm,
  InertHole sig context category ->
  machine_at (machine_image sig (plug context subterm)) (hole_path context) =
    Some (MachineInertLeaf category (inert_payload subterm)).
Proof.
  intros sig context category subterm Hole.
  induction Hole as [operator before after Withheld
                    |operator before inside after category Open Inner IH].
  - simpl. rewrite field_images_at, nth_error_at_length. simpl.
    now rewrite Withheld.
  - simpl. rewrite field_images_at, nth_error_at_length. simpl.
    rewrite Open. exact IH.
Qed.

Corollary inert_payload_ignores_the_enclosing_term :
  forall sig left right category subterm,
    InertHole sig left category ->
    InertHole sig right category ->
    machine_at (machine_image sig (plug left subterm)) (hole_path left) =
    machine_at (machine_image sig (plug right subterm)) (hole_path right).
Proof.
  intros sig left right category subterm Left Right.
  rewrite (inert_payload_context_free sig left category subterm Left),
    (inert_payload_context_free sig right category subterm Right).
  reflexivity.
Qed.

(** The same subterm at an open position keeps its own image, and so its
    own e-node. *)
Theorem open_field_keeps_the_subterm_image :
  forall sig operator fields position field,
    withheld sig operator position = false ->
    nth_error fields position = Some field ->
    machine_at (machine_image sig (Node operator fields)) [position] =
      Some (machine_image sig field).
Proof.
  intros sig operator fields position field Open Field. simpl.
  rewrite field_images_at, Field. simpl. now rewrite Open.
Qed.

(** ** 6. E-graph keys *)

(** Theorem W1 of design 24 section 2.2: an e-graph can withhold propagation
    at a position only if the position holds no child e-class id. The
    carriers and keys below restate [CongruenceWithholding] with a byte-list
    payload and a category. *)
Inductive FieldCarrier : Type :=
| ChildClass (class : nat)
| InertCarrier (category : nat) (payload : list nat).

Inductive FieldKey : Type :=
| ClassKey (canonical : nat)
| PayloadKey (category : nat) (payload : list nat).

Definition field_key (find : nat -> nat) (carrier : FieldCarrier)
    : FieldKey :=
  match carrier with
  | ChildClass class => ClassKey (find class)
  | InertCarrier category payload => PayloadKey category payload
  end.

Definition enode_key (find : nat -> nat) (operator : nat)
    (carriers : list FieldCarrier) : nat * list FieldKey :=
  (operator, map (field_key find) carriers).

(** Restated from [CongruenceWithholding.withholding_requires_severance]
    (dovetail, lines 57-66), at any position: if the union-find merges two
    child classes, the enclosing keys become equal. *)
Theorem withholding_requires_severance :
  forall find operator before after left right,
    find left = find right ->
    enode_key find operator (before ++ ChildClass left :: after) =
    enode_key find operator (before ++ ChildClass right :: after).
Proof.
  intros find operator before after left right Merged.
  unfold enode_key. rewrite !map_app. simpl. now rewrite Merged.
Qed.

(** Restated from [CongruenceWithholding.severed_payload_key_injective]
    (dovetail, lines 70-79): an inert carrier keeps its category and
    payload in the key. *)
Theorem severed_payload_key_injective :
  forall find operator before after left_category left right_category right,
    enode_key find operator
      (before ++ InertCarrier left_category left :: after) =
    enode_key find operator
      (before ++ InertCarrier right_category right :: after) ->
    left_category = right_category /\ left = right.
Proof.
  intros find operator before after left_category left right_category right
    Equal.
  unfold enode_key in Equal. inversion Equal as [Keys].
  rewrite !map_app in Keys. apply app_inv_head in Keys. simpl in Keys.
  inversion Keys. split; reflexivity.
Qed.

(** The carriers of a node: a withheld field becomes an inert carrier, an
    open field becomes the e-class id of its subterm. [class_of] assigns the
    e-class at insertion; [find] is the union-find at a later time. *)
Section Carriers.
Variable sig : Signature.
Variable class_of : Term -> nat.
Variable operator : nat.

Fixpoint field_carriers (position : nat) (fields : list Term)
    : list FieldCarrier :=
  match fields with
  | [] => []
  | field :: rest =>
      (if withheld sig operator position
       then InertCarrier (field_sort sig operator position) (inert_payload field)
       else ChildClass (class_of field)) :: field_carriers (S position) rest
  end.
End Carriers.

Definition node_key (sig : Signature) (class_of : Term -> nat)
    (find : nat -> nat) (operator : nat) (fields : list Term)
    : nat * list FieldKey :=
  enode_key find operator (field_carriers sig class_of operator 0 fields).

Lemma field_carriers_at : forall sig class_of operator start fields position,
  nth_error (field_carriers sig class_of operator start fields) position =
  option_map
    (fun field =>
       if withheld sig operator (start + position)
       then InertCarrier (field_sort sig operator (start + position))
              (inert_payload field)
       else ChildClass (class_of field))
    (nth_error fields position).
Proof.
  intros sig class_of operator start fields. revert start.
  induction fields as [|field rest IH]; intros start [|position]; simpl;
    try reflexivity.
  - now rewrite Nat.add_0_r.
  - rewrite IH, Nat.add_succ_r. reflexivity.
Qed.

Lemma field_carrier_keys_agree :
  forall sig class_of find_before find_after operator fields start,
    (forall position field,
        nth_error fields position = Some field ->
        withheld sig operator (start + position) = false ->
        find_before (class_of field) = find_after (class_of field)) ->
    map (field_key find_before) (field_carriers sig class_of operator start fields) =
    map (field_key find_after) (field_carriers sig class_of operator start fields).
Proof.
  intros sig class_of find_before find_after operator fields.
  induction fields as [|field rest IH]; intros start Agree; simpl;
    [reflexivity|].
  f_equal.
  - destruct (withheld sig operator start) eqn:Withheld; simpl;
      [reflexivity|].
    f_equal. apply (Agree 0 field); [reflexivity|].
    now rewrite Nat.add_0_r.
  - apply IH. intros position other Member Open.
    apply (Agree (S position) other); [exact Member|].
    rewrite Nat.add_succ_r. exact Open.
Qed.

(** A union-find change that keeps the canonical ids of the open children
    keeps the key of the parent. A merge of the class of a withheld subterm
    therefore cannot change the key of the parent. *)
Theorem inert_key_ignores_union_find :
  forall sig class_of find_before find_after operator fields,
    (forall position field,
        nth_error fields position = Some field ->
        withheld sig operator position = false ->
        find_before (class_of field) = find_after (class_of field)) ->
    node_key sig class_of find_before operator fields =
    node_key sig class_of find_after operator fields.
Proof.
  intros sig class_of find_before find_after operator fields Agree.
  unfold node_key, enode_key. f_equal.
  apply field_carrier_keys_agree. exact Agree.
Qed.

(** Equal keys mean syntactically equal withheld subterms, whatever the
    union-find state: inert content is equal only when the canonical terms
    are equal (design 24 section 2.1). *)
Theorem inert_key_separates_withheld_subterms :
  forall sig class_of find_left find_right operator left_fields right_fields
         position left right,
    node_key sig class_of find_left operator left_fields =
    node_key sig class_of find_right operator right_fields ->
    withheld sig operator position = true ->
    nth_error left_fields position = Some left ->
    nth_error right_fields position = Some right ->
    left = right.
Proof.
  intros sig class_of find_left find_right operator left_fields right_fields
    position left right Equal Withheld Left Right.
  unfold node_key, enode_key in Equal. inversion Equal as [Keys].
  apply (f_equal (fun keys => nth_error keys position)) in Keys.
  rewrite !nth_error_map, !field_carriers_at, Left, Right in Keys.
  simpl in Keys. rewrite Withheld in Keys. simpl in Keys.
  inversion Keys as [Payload].
  apply equal_inert_payloads_are_equal_terms. exact Payload.
Qed.

(** ** 7. Complete profiles *)

Fixpoint nat_nodupb (values : list nat) : bool :=
  match values with
  | [] => true
  | value :: rest => negb (existsb (Nat.eqb value) rest) && nat_nodupb rest
  end.

Lemma nat_nodupb_spec : forall values,
  nat_nodupb values = true <-> NoDup values.
Proof.
  intros values. induction values as [|value rest IH]; simpl.
  - split; [constructor|reflexivity].
  - rewrite andb_true_iff, negb_true_iff, IH. split.
    + intros [Absent Rest]. constructor; [|exact Rest].
      intros Member.
      assert (Found : existsb (Nat.eqb value) rest = true).
      { apply existsb_exists. exists value.
        split; [exact Member|apply Nat.eqb_refl]. }
      congruence.
    + intros Distinct. inversion Distinct as [|value' rest' Absent Rest];
        subst value' rest'.
      split; [|exact Rest].
      destruct (existsb (Nat.eqb value) rest) eqn:Found; [|reflexivity].
      apply existsb_exists in Found as [other [Member Same]].
      apply Nat.eqb_eq in Same. subst other. contradiction.
Qed.

(** A route maps a semantic operator of the guest language to a host
    constructor. *)
Fixpoint route_of (routes : list (nat * nat)) (operator : nat) : option nat :=
  match routes with
  | [] => None
  | (guest, host) :: rest =>
      if Nat.eqb guest operator then Some host else route_of rest operator
  end.

Fixpoint operator_of (routes : list (nat * nat)) (constructor : nat)
    : option nat :=
  match routes with
  | [] => None
  | (guest, host) :: rest =>
      if Nat.eqb host constructor then Some guest else operator_of rest constructor
  end.

Definition routed (routes : list (nat * nat)) (operator : nat) : bool :=
  match route_of routes operator with Some _ => true | None => false end.

(** The V3 validation of design 24 section 2.3: every roster operator has a
    route, no route names an operator outside the roster, each operator has
    one route, and distinct operators have distinct host constructors. V2
    selects routes with a filter instead ([HostCompoundFragment]). *)
Definition complete_profileb (roster : list nat) (routes : list (nat * nat))
    : bool :=
  forallb (routed routes) roster &&
  forallb (fun route => existsb (Nat.eqb (fst route)) roster) routes &&
  nat_nodupb (map fst routes) &&
  nat_nodupb (map snd routes).

Record CompleteProfileFacts (roster : list nat) (routes : list (nat * nat))
    : Prop := complete_profile_facts {
  every_operator_routed : forall operator,
    In operator roster -> routed routes operator = true;
  every_route_in_roster : forall route,
    In route routes -> In (fst route) roster;
  operators_distinct : NoDup (map fst routes);
  constructors_distinct : NoDup (map snd routes)
}.

Lemma complete_profileb_sound : forall roster routes,
  complete_profileb roster routes = true ->
  CompleteProfileFacts roster routes.
Proof.
  intros roster routes Checked. unfold complete_profileb in Checked.
  repeat rewrite andb_true_iff in Checked.
  destruct Checked as [[[Routed InRoster] Operators] Constructors].
  constructor.
  - intros operator Member. rewrite forallb_forall in Routed. auto.
  - intros route Member. rewrite forallb_forall in InRoster.
    specialize (InRoster route Member).
    apply existsb_exists in InRoster as [operator [Present Same]].
    apply Nat.eqb_eq in Same. now rewrite Same.
  - now apply nat_nodupb_spec.
  - now apply nat_nodupb_spec.
Qed.

Lemma route_of_sound : forall routes operator host,
  route_of routes operator = Some host -> In (operator, host) routes.
Proof.
  intros routes. induction routes as [|[guest target] rest IH];
    intros operator host Route; simpl in Route; [discriminate|].
  destruct (Nat.eqb guest operator) eqn:Same.
  - apply Nat.eqb_eq in Same. inversion Route. subst. now left.
  - right. now apply IH.
Qed.

Lemma operator_of_sound : forall routes host operator,
  operator_of routes host = Some operator -> In (operator, host) routes.
Proof.
  intros routes. induction routes as [|[guest target] rest IH];
    intros host operator Found; simpl in Found; [discriminate|].
  destruct (Nat.eqb target host) eqn:Same.
  - apply Nat.eqb_eq in Same. inversion Found. subst. now left.
  - right. now apply IH.
Qed.

Lemma route_of_complete : forall routes operator host,
  NoDup (map fst routes) -> In (operator, host) routes ->
  route_of routes operator = Some host.
Proof.
  intros routes. induction routes as [|[guest target] rest IH];
    intros operator host Distinct Member; [contradiction|].
  simpl in Distinct. inversion Distinct as [|guest' rest' Absent Rest];
    subst guest' rest'.
  simpl. destruct Member as [Head|Tail].
  - inversion Head; subst. now rewrite Nat.eqb_refl.
  - destruct (Nat.eqb guest operator) eqn:Same.
    + apply Nat.eqb_eq in Same. subst guest. exfalso. apply Absent.
      apply (in_map fst rest (operator, host)). exact Tail.
    + now apply IH.
Qed.

Lemma operator_of_complete : forall routes operator host,
  NoDup (map snd routes) -> In (operator, host) routes ->
  operator_of routes host = Some operator.
Proof.
  intros routes. induction routes as [|[guest target] rest IH];
    intros operator host Distinct Member; [contradiction|].
  simpl in Distinct. inversion Distinct as [|target' rest' Absent Rest];
    subst target' rest'.
  simpl. destruct Member as [Head|Tail].
  - inversion Head; subst. now rewrite Nat.eqb_refl.
  - destruct (Nat.eqb target host) eqn:Same.
    + apply Nat.eqb_eq in Same. subst target. exfalso. apply Absent.
      apply (in_map snd rest (operator, host)). exact Tail.
    + now apply IH.
Qed.

Theorem complete_profile_is_total : forall roster routes,
  complete_profileb roster routes = true ->
  forall operator, In operator roster ->
    exists host, route_of routes operator = Some host.
Proof.
  intros roster routes Checked operator Member.
  pose proof (every_operator_routed _ _ (complete_profileb_sound _ _ Checked)
    operator Member) as Routed.
  unfold routed in Routed.
  destruct (route_of routes operator) as [host|]; [now exists host|discriminate].
Qed.

Theorem complete_profile_injective : forall roster routes,
  complete_profileb roster routes = true ->
  forall left right host,
    route_of routes left = Some host ->
    route_of routes right = Some host ->
    left = right.
Proof.
  intros roster routes Checked left right host Left Right.
  pose proof (constructors_distinct _ _ (complete_profileb_sound _ _ Checked))
    as Distinct.
  apply route_of_sound in Left, Right.
  pose proof (operator_of_complete routes left host Distinct Left) as First.
  rewrite (operator_of_complete routes right host Distinct Right) in First.
  now inversion First.
Qed.

Theorem complete_profile_routes_only_roster_operators : forall roster routes,
  complete_profileb roster routes = true ->
  forall operator host, route_of routes operator = Some host ->
    In operator roster.
Proof.
  intros roster routes Checked operator host Route.
  apply route_of_sound in Route.
  exact (every_route_in_roster _ _ (complete_profileb_sound _ _ Checked)
    (operator, host) Route).
Qed.

Theorem complete_profile_inverse_route : forall roster routes,
  complete_profileb roster routes = true ->
  forall operator host,
    route_of routes operator = Some host <-> operator_of routes host = Some operator.
Proof.
  intros roster routes Checked operator host.
  pose proof (complete_profileb_sound _ _ Checked) as Facts. split.
  - intros Route. apply route_of_sound in Route.
    exact (operator_of_complete _ _ _ (constructors_distinct _ _ Facts) Route).
  - intros Found. apply operator_of_sound in Found.
    exact (route_of_complete _ _ _ (operators_distinct _ _ Facts) Found).
Qed.

(** V3 is a map: an omitted route is a validation error. *)
Theorem an_omitted_route_is_refused : forall roster routes operator,
  In operator roster -> route_of routes operator = None ->
  complete_profileb roster routes = false.
Proof.
  intros roster routes operator Member Missing.
  destruct (complete_profileb roster routes) eqn:Checked; [|reflexivity].
  destruct (complete_profile_is_total _ _ Checked operator Member)
    as [host Route].
  congruence.
Qed.

(** ** 8. Host codec *)

(** The two codec laws of design 24 section 2.3, for any value and image
    types. *)
Definition CodecRoundTrip {Value Image : Type} (domain : Value -> Prop)
    (forward : Value -> option Image) (inverse : Image -> option Value)
    : Prop :=
  forall value, domain value ->
    exists image, forward value = Some image /\ inverse image = Some value.

Definition CodecNoFalseInverse {Value Image : Type}
    (forward : Value -> option Image) (inverse : Image -> option Value)
    : Prop :=
  forall image value, inverse image = Some value -> forward value = Some image.

(** Under the round-trip law, a decoded encoding is the input itself. *)
Lemma round_trip_decodes_the_input :
  forall (Value Image : Type) (domain : Value -> Prop)
         (forward : Value -> option Image) (inverse : Image -> option Value)
         value image output,
    CodecRoundTrip domain forward inverse ->
    domain value ->
    forward value = Some image ->
    inverse image = Some output ->
    output = value.
Proof.
  intros Value Image domain forward inverse value image output RoundTrip
    Domain Forward Inverse.
  destruct (RoundTrip value Domain) as [image' [Forward' Inverse']].
  rewrite Forward in Forward'. inversion Forward'; subst image'.
  congruence.
Qed.

Section Traverse.
Variables (A B : Type) (transform : A -> option B).

Fixpoint traverse_option (items : list A) : option (list B) :=
  match items with
  | [] => Some []
  | item :: rest =>
      match transform item, traverse_option rest with
      | Some value, Some values => Some (value :: values)
      | _, _ => None
      end
  end.
End Traverse.

Arguments traverse_option {A B} transform items.

Lemma traverse_option_some : forall (A B : Type) (transform : A -> option B)
    items values,
  traverse_option transform items = Some values ->
  length values = length items /\
  forall position item value,
    nth_error items position = Some item ->
    nth_error values position = Some value ->
    transform item = Some value.
Proof.
  intros A B transform items. induction items as [|item rest IH];
    intros values Traversed; simpl in Traversed.
  - inversion Traversed; subst. split; [reflexivity|].
    intros [|position] item value Item; discriminate Item.
  - destruct (transform item) as [value|] eqn:Head; [|discriminate].
    destruct (traverse_option transform rest) as [values'|] eqn:Rest;
      [|discriminate].
    inversion Traversed; subst values.
    (* [destruct ... eqn:Rest] also rewrote the conclusion of [IH], so [IH]
       now reads [forall values, Some values' = Some values -> ...]. *)
    destruct (IH values' eq_refl) as [Length Pointwise].
    split; [simpl; now rewrite Length|].
    intros [|position] item' value' Item Value; simpl in Item, Value.
    + inversion Item; inversion Value; subst. exact Head.
    + exact (Pointwise position item' value' Item Value).
Qed.

Lemma traverse_option_total : forall (A B : Type) (transform : A -> option B)
    items,
  (forall item, In item items -> exists value, transform item = Some value) ->
  exists values, traverse_option transform items = Some values.
Proof.
  intros A B transform items. induction items as [|item rest IH];
    intros Total; simpl.
  - now exists [].
  - destruct (Total item (or_introl eq_refl)) as [value Value].
    destruct IH as [values Values].
    { intros other Member. apply Total. now right. }
    rewrite Value, Values. now exists (value :: values).
Qed.

Lemma traverse_option_pointwise : forall (A B : Type)
    (transform : A -> option B) items values,
  length values = length items ->
  (forall position item value,
      nth_error items position = Some item ->
      nth_error values position = Some value ->
      transform item = Some value) ->
  traverse_option transform items = Some values.
Proof.
  intros A B transform items. induction items as [|item rest IH];
    intros values Length Pointwise.
  - destruct values; [reflexivity|discriminate].
  - destruct values as [|value more]; [discriminate|]. simpl.
    rewrite (Pointwise 0 item value eq_refl eq_refl).
    rewrite (IH more); [reflexivity|simpl in Length; lia|].
    intros position item' value' Item Value.
    exact (Pointwise (S position) item' value' Item Value).
Qed.

Lemma traverse_option_ext_in : forall (A B : Type)
    (first second : A -> option B) items,
  (forall item, In item items -> first item = second item) ->
  traverse_option first items = traverse_option second items.
Proof.
  intros A B first second items. induction items as [|item rest IH];
    intros Same; simpl; [reflexivity|].
  rewrite (Same item (or_introl eq_refl)).
  rewrite IH; [reflexivity|]. intros other Member. apply Same. now right.
Qed.

Section InverseFields.
Variable sig : Signature.
Variable decode_field : nat -> Term -> option Term.
Variable operator : nat.

(** Decodes the host fields of [operator], each at the declared guest sort
    of its position. *)
Fixpoint inverse_fields (position : nat) (fields : list Term)
    : option (list Term) :=
  match fields with
  | [] => Some []
  | field :: rest =>
      match decode_field (field_sort sig operator position) field,
            inverse_fields (S position) rest with
      | Some value, Some values => Some (value :: values)
      | _, _ => None
      end
  end.
End InverseFields.

Section HostCodec.
Variable sig : Signature.
Variable routes : list (nat * nat).
(** [host_domain] is the fixed function delta of design 24 section 2.3: the
    host domain of a guest sort. Two guest sorts can share one host domain,
    for example [Bool] and [Flag] with the carrier [bool]
    ([SameCarrierCategoryIdentity]). *)
Variable host_domain : nat -> nat.

(** The generated forward codec relabels each operator with its route and
    each native sort with its host domain. *)
Fixpoint host_forward (term : Term) : option Term :=
  match term with
  | Native sort payload => Some (Native (host_domain sort) payload)
  | Node operator fields =>
      match route_of routes operator, traverse_option host_forward fields with
      | Some constructor, Some images => Some (Node constructor images)
      | _, _ => None
      end
  end.

(** The inverse is type-directed: the expected guest sort selects the guest
    category, so a shared host domain is not ambiguous. It refuses a wrong
    category, a wrong arity, an unknown constructor and an invalid native
    payload. *)
Fixpoint host_inverse (expected : nat) (host : Term) {struct host}
    : option Term :=
  match host with
  | Native host_sort payload =>
      if Nat.eqb (host_domain expected) host_sort &&
         native_valid sig expected payload
      then Some (Native expected payload)
      else None
  | Node constructor fields =>
      match operator_of routes constructor with
      | Some operator =>
          if Nat.eqb (result_sort sig operator) expected &&
             Nat.eqb (length fields) (arity sig operator)
          then option_map (Node operator)
                 (inverse_fields sig host_inverse operator 0 fields)
          else None
      | None => None
      end
  end.
End HostCodec.

Lemma inverse_fields_complete : forall sig decode_field operator images
    fields start,
  length images = length fields ->
  (forall position field image,
      nth_error fields position = Some field ->
      nth_error images position = Some image ->
      decode_field (field_sort sig operator (start + position)) image =
        Some field) ->
  inverse_fields sig decode_field operator start images = Some fields.
Proof.
  intros sig decode_field operator images.
  induction images as [|image rest IH]; intros fields start Length Decode.
  - destruct fields; [reflexivity|discriminate].
  - destruct fields as [|field more]; [discriminate|]. simpl.
    pose proof (Decode 0 field image eq_refl eq_refl) as Head.
    rewrite Nat.add_0_r in Head. rewrite Head.
    rewrite (IH more (S start)); [reflexivity|simpl in Length; lia|].
    intros position other img Other Img.
    specialize (Decode (S position) other img Other Img).
    rewrite Nat.add_succ_r in Decode. exact Decode.
Qed.

Lemma inverse_fields_sound : forall sig decode_field operator images start
    values,
  inverse_fields sig decode_field operator start images = Some values ->
  length values = length images /\
  forall position image value,
    nth_error images position = Some image ->
    nth_error values position = Some value ->
    decode_field (field_sort sig operator (start + position)) image =
      Some value.
Proof.
  intros sig decode_field operator images.
  induction images as [|image rest IH]; intros start values Decoded;
    simpl in Decoded.
  - inversion Decoded; subst. split; [reflexivity|].
    intros [|position] image value Image; discriminate Image.
  - destruct (decode_field (field_sort sig operator start) image)
      as [value|] eqn:Head; [|discriminate].
    destruct (inverse_fields sig decode_field operator (S start) rest)
      as [values'|] eqn:Rest; [|discriminate].
    inversion Decoded; subst values.
    apply IH in Rest as [Length Pointwise].
    split; [simpl; now rewrite Length|].
    intros [|position] img val Img Val; simpl in Img, Val.
    + inversion Img; inversion Val; subst. rewrite Nat.add_0_r. exact Head.
    + rewrite Nat.add_succ_r. exact (Pointwise position img val Img Val).
Qed.

Lemma host_codec_round_trip_at_every_sort : forall sig routes host_domain,
  complete_profileb (operators sig) routes = true ->
  forall term sort, WellSorted sig term sort ->
    exists image, host_forward routes host_domain term = Some image /\
                  host_inverse sig routes host_domain sort image = Some term.
Proof.
  intros sig routes host_domain Complete term sort Sorted.
  induction Sorted as [sort payload Valid|operator fields Member Arity Fields IH].
  - exists (Native (host_domain sort) payload). split; [reflexivity|].
    simpl. now rewrite Nat.eqb_refl, Valid.
  - destruct (complete_profile_is_total _ _ Complete operator Member)
      as [constructor Route].
    destruct (traverse_option_total _ _ (host_forward routes host_domain) fields)
      as [images Images].
    { intros field Present. apply In_nth_error in Present as [position Position].
      destruct (IH position field Position) as [image [Forward _]].
      now exists image. }
    exists (Node constructor images). split.
    + simpl. now rewrite Route, Images.
    + pose proof Images as Traversed.
      apply traverse_option_some in Traversed as [Length Pointwise].
      simpl.
      rewrite (proj1 (complete_profile_inverse_route _ _ Complete operator
        constructor) Route).
      rewrite Nat.eqb_refl, Length, Arity, Nat.eqb_refl. simpl.
      rewrite (inverse_fields_complete sig (host_inverse sig routes host_domain)
        operator images fields 0); [reflexivity|exact Length|].
      intros position field image Field Image. simpl.
      destruct (IH position field Field) as [image' [Forward Inverse]].
      rewrite (Pointwise position field image Field Image) in Forward.
      inversion Forward; subst image'. exact Inverse.
Qed.

(** Round trip: [host_inverse] after [host_forward] gives back every
    well-sorted guest term. *)
Theorem host_codec_round_trip : forall sig routes host_domain sort,
  complete_profileb (operators sig) routes = true ->
  CodecRoundTrip (fun term => WellSorted sig term sort)
    (host_forward routes host_domain)
    (host_inverse sig routes host_domain sort).
Proof.
  intros sig routes host_domain sort Complete term Sorted.
  exact (host_codec_round_trip_at_every_sort sig routes host_domain Complete
    term sort Sorted).
Qed.

Lemma host_inverse_sound : forall sig routes host_domain,
  complete_profileb (operators sig) routes = true ->
  forall image sort term,
    host_inverse sig routes host_domain sort image = Some term ->
    host_forward routes host_domain term = Some image /\
    WellSorted sig term sort.
Proof.
  intros sig routes host_domain Complete image.
  induction image as [host_sort payload|constructor images IH]
    using term_induction; intros sort term Decoded; simpl in Decoded.
  - destruct (Nat.eqb (host_domain sort) host_sort &&
              native_valid sig sort payload) eqn:Checks; [|discriminate].
    apply andb_true_iff in Checks as [Domain Valid].
    apply Nat.eqb_eq in Domain. inversion Decoded; subst term host_sort.
    split; [reflexivity|]. now apply well_sorted_native.
  - destruct (operator_of routes constructor) as [operator|] eqn:Operator;
      [|discriminate].
    destruct (Nat.eqb (result_sort sig operator) sort &&
              Nat.eqb (length images) (arity sig operator)) eqn:Checks;
      [|discriminate].
    apply andb_true_iff in Checks as [Result Arity].
    apply Nat.eqb_eq in Result, Arity.
    destruct (inverse_fields sig (host_inverse sig routes host_domain)
                operator 0 images) as [values|] eqn:Fields; [|discriminate].
    simpl in Decoded. inversion Decoded; subst term. clear Decoded.
    apply inverse_fields_sound in Fields as [Length Pointwise].
    rewrite Forall_forall in IH.
    assert (Each : forall position image value,
               nth_error images position = Some image ->
               nth_error values position = Some value ->
               host_forward routes host_domain value = Some image /\
               WellSorted sig value (field_sort sig operator position)).
    { intros position img val Img Val.
      apply (IH img (nth_error_In _ _ Img)).
      exact (Pointwise position img val Img Val). }
    pose proof (proj2 (complete_profile_inverse_route _ _ Complete operator
      constructor) Operator) as Route.
    split.
    + simpl. rewrite Route.
      rewrite (traverse_option_pointwise _ _ (host_forward routes host_domain)
        values images); [reflexivity|symmetry; exact Length|].
      intros position value img Val Img.
      exact (proj1 (Each position img value Img Val)).
    + subst sort. apply well_sorted_node.
      * exact (complete_profile_routes_only_roster_operators _ _ Complete
          operator constructor Route).
      * now rewrite Length.
      * intros position value Val.
        destruct (nth_error images position) as [img|] eqn:Img.
        -- exact (proj2 (Each position img value Img Val)).
        -- exfalso. apply nth_error_None in Img.
           assert (Bound : position < length values).
           { apply nth_error_Some. now rewrite Val. }
           lia.
Qed.

(** No false inverse: a decoded host term is the forward image of what it
    decodes to. *)
Theorem host_codec_no_false_inverse : forall sig routes host_domain sort,
  complete_profileb (operators sig) routes = true ->
  CodecNoFalseInverse (host_forward routes host_domain)
    (host_inverse sig routes host_domain sort).
Proof.
  intros sig routes host_domain sort Complete image term Decoded.
  exact (proj1 (host_inverse_sound sig routes host_domain Complete image sort
    term Decoded)).
Qed.

(** The inverse never yields a term of another category. *)
Theorem host_inverse_yields_well_sorted_terms : forall sig routes host_domain,
  complete_profileb (operators sig) routes = true ->
  forall sort image term,
    host_inverse sig routes host_domain sort image = Some term ->
    WellSorted sig term sort.
Proof.
  intros sig routes host_domain Complete sort image term Decoded.
  exact (proj2 (host_inverse_sound sig routes host_domain Complete image sort
    term Decoded)).
Qed.

(** ** 9. ABI append *)

(** A value of a tag-indexed sum type: a variant tag and the field values
    of that variant. The layout of variant [tag] is the [tag]-th entry of
    the layout list. Appending a variant appends one layout. *)
Record TaggedValue : Type := tagged_value {
  value_tag : nat;
  value_fields : list nat
}.

Definition Layout : Type := list nat -> list nat.

Definition encode_tagged (layouts : list Layout) (value : TaggedValue)
    : option (list nat) :=
  match nth_error layouts (value_tag value) with
  | Some layout => Some (value_tag value :: layout (value_fields value))
  | None => None
  end.

(** Signature bytes: for each operator, its identifier, the number of its
    field schemas and the bytes of each schema. *)
Definition encode_operator_row (layouts : list Layout)
    (row : nat * list TaggedValue) : option (list nat) :=
  match traverse_option (encode_tagged layouts) (snd row) with
  | Some parts => Some (fst row :: length (snd row) :: concat parts)
  | None => None
  end.

Definition encode_signature (layouts : list Layout)
    (rows : list (nat * list TaggedValue)) : option (list nat) :=
  match traverse_option (encode_operator_row layouts) rows with
  | Some parts => Some (length rows :: concat parts)
  | None => None
  end.

Lemma appended_layout_keeps_other_tags : forall layouts appended value,
  value_tag value <> length layouts ->
  encode_tagged (layouts ++ [appended]) value = encode_tagged layouts value.
Proof.
  intros layouts appended value Different. unfold encode_tagged.
  destruct (Nat.lt_ge_cases (value_tag value) (length layouts))
    as [Known|Unknown].
  - now rewrite nth_error_app1 by exact Known.
  - assert (Old : nth_error layouts (value_tag value) = None)
      by (apply nth_error_None; exact Unknown).
    assert (New : nth_error (layouts ++ [appended]) (value_tag value) = None).
    { apply nth_error_None. rewrite length_app. simpl. lia. }
    now rewrite Old, New.
Qed.

(** An encoder with an appended tag gives the V1 bytes for every signature
    that does not use the appended tag. *)
Theorem v1_signature_bytes_preserved : forall layouts appended rows,
  (forall row value,
      In row rows -> In value (snd row) -> value_tag value <> length layouts) ->
  encode_signature (layouts ++ [appended]) rows = encode_signature layouts rows.
Proof.
  intros layouts appended rows Without. unfold encode_signature.
  rewrite (traverse_option_ext_in _ _ (encode_operator_row (layouts ++ [appended]))
    (encode_operator_row layouts) rows); [reflexivity|].
  intros row Member. unfold encode_operator_row.
  rewrite (traverse_option_ext_in _ _ (encode_tagged (layouts ++ [appended]))
    (encode_tagged layouts) (snd row)); [reflexivity|].
  intros value Present. apply appended_layout_keeps_other_tags.
  exact (Without row value Member Present).
Qed.

(** The ABI gate of design 24 decision 3: a signature needs ABI 2 only when
    it uses the appended variant. *)
Definition uses_appended_tag (layouts : list Layout)
    (rows : list (nat * list TaggedValue)) : bool :=
  existsb
    (fun row => existsb (fun value => Nat.eqb (value_tag value) (length layouts))
                        (snd row))
    rows.

Definition required_abi (layouts : list Layout)
    (rows : list (nat * list TaggedValue)) : nat :=
  if uses_appended_tag layouts rows then 2 else 1.

Corollary abi_1_signature_keeps_its_v1_bytes : forall layouts appended rows,
  required_abi layouts rows = 1 ->
  encode_signature (layouts ++ [appended]) rows = encode_signature layouts rows.
Proof.
  intros layouts appended rows Abi. apply v1_signature_bytes_preserved.
  intros row value Member Present Same.
  unfold required_abi in Abi.
  destruct (uses_appended_tag layouts rows) eqn:Uses; [discriminate|].
  assert (Found : uses_appended_tag layouts rows = true).
  { apply existsb_exists. exists row. split; [exact Member|].
    apply existsb_exists. exists value. split; [exact Present|].
    now apply Nat.eqb_eq. }
  congruence.
Qed.

(** ** 10. Checked raise *)

(** Lowering from a typed process to a runtime process is many-to-one, so
    raise is a partial section of lowering. The checked raise lowers its
    candidate again and compares the result before it returns (design 24
    section 2.4). *)
Section CheckedRaise.
Variables Source Target : Type.
Variable target_eq_dec : forall left right : Target,
  {left = right} + {left <> right}.
Variable lower : Source -> option Target.
Variable candidate : Target -> option Source.

Definition checked_raise (runtime : Target) : option Source :=
  match candidate runtime with
  | Some source =>
      match lower source with
      | Some lowered =>
          if target_eq_dec lowered runtime then Some source else None
      | None => None
      end
  | None => None
  end.

(** Soundness by construction: [raise p = Some q] implies [lower q = p]. *)
Theorem checked_section_is_section : forall runtime source,
  checked_raise runtime = Some source -> lower source = Some runtime.
Proof.
  intros runtime source Raised. unfold checked_raise in Raised.
  destruct (candidate runtime) as [proposed|]; [|discriminate].
  destruct (lower proposed) as [lowered|] eqn:Lowered; [|discriminate].
  destruct (target_eq_dec lowered runtime) as [Same|]; [|discriminate].
  inversion Raised; subst. exact Lowered.
Qed.

(** The check never discards a correct candidate. *)
Theorem checked_raise_keeps_every_sound_candidate : forall runtime source,
  candidate runtime = Some source -> lower source = Some runtime ->
  checked_raise runtime = Some source.
Proof.
  intros runtime source Proposed Lowered. unfold checked_raise.
  rewrite Proposed, Lowered.
  destruct (target_eq_dec runtime runtime) as [_|Different];
    [reflexivity|contradiction].
Qed.

Theorem checked_raise_refuses_a_wrong_candidate : forall runtime source,
  candidate runtime = Some source -> lower source <> Some runtime ->
  checked_raise runtime = None.
Proof.
  intros runtime source Proposed Wrong.
  destruct (checked_raise runtime) as [raised|] eqn:Raised; [|reflexivity].
  pose proof (checked_section_is_section runtime raised Raised) as Lowered.
  unfold checked_raise in Raised. rewrite Proposed in Raised.
  destruct (lower source) as [lowered|]; [|discriminate].
  destruct (target_eq_dec lowered runtime); [|discriminate].
  inversion Raised; subst. contradiction.
Qed.

(** Raising a lowered process and lowering again gives the same runtime
    process. *)
Corollary checked_raise_after_lowering_is_stable : forall source raised runtime,
  lower source = Some runtime ->
  checked_raise runtime = Some raised ->
  lower raised = lower source.
Proof.
  intros source raised runtime Lowered Raised.
  rewrite Lowered. exact (checked_section_is_section runtime raised Raised).
Qed.
End CheckedRaise.

Arguments checked_raise {Source Target} target_eq_dec lower candidate runtime.

(** ** 11. Examples for the scoped checks of work item 8717 *)

Module Examples.

(** A small signature with the shape of the Rholang cases of design 24
    section 2.1.
    - Sorts: 0 process, 1 string, 2 argument sequence, 3 module item
      (closed data), 4 integer.
    - 10 [lit : int -> proc], 11 [plus : proc * proc -> proc].
    - 12 [call : proc * string * args -> proc]. The receiver is declared
      withheld, as the MethodCall receiver of Rholang.
    - 13 [args_nil : args], 14 [args_cons : proc * args -> args].
    - 15 [item : proc -> module_item] (a data operator that holds a
      process), 16 [module : module_item -> proc]. Position 0 of [module] is
      a closed-data field under an object operator. *)
Definition example_arity (operator : nat) : nat :=
  match operator with
  | 10 => 1 | 11 => 2 | 12 => 3 | 13 => 0 | 14 => 2 | 15 => 1 | 16 => 1
  | _ => 0
  end.

Definition example_field_sort (operator position : nat) : nat :=
  match operator, position with
  | 10, _ => 4
  | 12, 1 => 1
  | 12, 2 => 2
  | 14, 1 => 2
  | 16, _ => 3
  | _, _ => 0
  end.

Definition example_result_sort (operator : nat) : nat :=
  match operator with
  | 13 | 14 => 2
  | 15 => 3
  | _ => 0
  end.

Definition example_withheld (operator position : nat) : bool :=
  match operator, position with
  | 12, 0 => true
  | 16, 0 => true
  | _, _ => false
  end.

Definition example_native_valid (sort : nat) (payload : list nat) : bool :=
  match sort with
  | 1 => true
  | 4 => Nat.eqb (length payload) 1
  | _ => false
  end.

Definition example_signature : Signature :=
  signature [10; 11; 12; 13; 14; 15; 16] example_arity example_field_sort
    example_result_sort example_withheld (Nat.eqb 3) example_native_valid.

Example example_signature_withholds_closed_data :
  inert_positions_withheldb example_signature = true.
Proof. reflexivity. Qed.

Definition int (value : nat) : Term := Node 10 [Native 4 [value]].
Definition plus (left right : Term) : Term := Node 11 [left; right].
Definition call (receiver : Term) (method : list nat) (arguments : Term)
    : Term :=
  Node 12 [receiver; Native 1 method; arguments].
Definition no_arguments : Term := Node 13 [].
Definition argument (head tail : Term) : Term := Node 14 [head; tail].
Definition foo : list nat := [102; 111; 111].

Inductive add_rule : Term -> Term -> Prop :=
| add_literals : forall left right,
    add_rule (plus (int left) (int right)) (int (left + right)).

(** [(1 + 2).foo(3 + 4)] *)
Definition receiver_redex : Term := plus (int 1) (int 2).
Definition argument_redex : Term := plus (int 3) (int 4).
Definition method_call : Term :=
  call receiver_redex foo (argument argument_redex no_arguments).

Example method_call_is_well_sorted : WellSorted example_signature method_call 0.
Proof.
  assert (Int : forall value, WellSorted example_signature (int value) 0).
  { intros value. apply (well_sorted_node example_signature 10);
      [simpl; tauto|reflexivity|].
    intros [|[|position]] field Field; try discriminate.
    inversion Field; subst. now apply well_sorted_native. }
  assert (Plus : forall left right,
             WellSorted example_signature left 0 ->
             WellSorted example_signature right 0 ->
             WellSorted example_signature (plus left right) 0).
  { intros left right Left Right.
    apply (well_sorted_node example_signature 11); [simpl; tauto|reflexivity|].
    intros [|[|[|position]]] field Field; try discriminate;
      inversion Field; subst; assumption. }
  assert (Nil : WellSorted example_signature no_arguments 2).
  { apply (well_sorted_node example_signature 13); [simpl; tauto|reflexivity|].
    intros [|position] field Field; discriminate. }
  assert (Cons : WellSorted example_signature
                   (argument argument_redex no_arguments) 2).
  { apply (well_sorted_node example_signature 14); [simpl; tauto|reflexivity|].
    intros [|[|[|position]]] field Field; try discriminate;
      inversion Field; subst; [apply Plus; apply Int|exact Nil]. }
  apply (well_sorted_node example_signature 12); [simpl; tauto|reflexivity|].
  intros [|[|[|[|position]]]] field Field; try discriminate;
    inversion Field; subst.
  - apply Plus; apply Int.
  - now apply well_sorted_native.
  - exact Cons.
Qed.

(** Scoped check 4: a step below a withheld edge. The redex [1 + 2] in the
    withheld receiver cannot be reduced, while the redex [3 + 4] in the
    argument sequence can. *)
Example no_step_reduces_the_withheld_receiver :
  ~ step example_signature add_rule method_call
      (call (int 3) foo (argument argument_redex no_arguments)).
Proof.
  intros Step.
  destruct (withheld_field_survives_every_context_step example_signature
    add_rule 12 _ _ 0 eq_refl Step) as [Root|[results [Target Same]]].
  - inversion Root.
  - unfold call in Target. inversion Target; subst results.
    simpl in Same. discriminate Same.
Qed.

Example the_argument_redex_is_reducible :
  step example_signature add_rule method_call
    (call receiver_redex foo (argument (int 7) no_arguments)).
Proof.
  apply (step_context example_signature add_rule 12
    [receiver_redex; Native 1 foo] (argument argument_redex no_arguments)
    (argument (int 7) no_arguments) []); [reflexivity|].
  apply (step_context example_signature add_rule 14 [] argument_redex
    (int 7) [no_arguments]); [reflexivity|].
  apply step_root. exact (add_literals 3 4).
Qed.

(** Scoped check 3: a sequence in a different order has another payload,
    and the host codec keeps the order. *)
Example a_reordered_sequence_has_another_payload :
  inert_payload (argument (int 1) (argument (int 2) no_arguments)) <>
  inert_payload (argument (int 2) (argument (int 1) no_arguments)).
Proof. intros Equal. vm_compute in Equal. discriminate Equal. Qed.

Definition example_routes : list (nat * nat) :=
  [(10, 110); (11, 111); (12, 112); (13, 113); (14, 114); (15, 115);
   (16, 116)].

Definition example_domain (sort : nat) : nat := 100 + sort.

Example example_profile_is_complete :
  complete_profileb (operators example_signature) example_routes = true.
Proof. reflexivity. Qed.

Example the_codec_keeps_the_argument_order :
  host_forward example_routes example_domain
    (argument (int 1) (argument (int 2) no_arguments)) <>
  host_forward example_routes example_domain
    (argument (int 2) (argument (int 1) no_arguments)).
Proof. intros Equal. vm_compute in Equal. discriminate Equal. Qed.

Example the_method_call_round_trips :
  match host_forward example_routes example_domain method_call with
  | Some image =>
      host_inverse example_signature example_routes example_domain 0 image =
        Some method_call
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

(** Scoped check 2: a wrong category. The host image of an integer process
    is refused where a module item is expected, and a host string is
    refused where an integer is expected. *)
Example a_process_is_refused_as_a_module_item :
  host_inverse example_signature example_routes example_domain 3
    (Node 110 [Native 104 [5]]) = None.
Proof. reflexivity. Qed.

Example a_host_string_is_refused_as_an_integer :
  host_inverse example_signature example_routes example_domain 4
    (Native 101 [5]) = None.
Proof. reflexivity. Qed.

Example the_right_category_is_accepted :
  host_inverse example_signature example_routes example_domain 0
    (Node 110 [Native 104 [5]]) = Some (int 5).
Proof. reflexivity. Qed.

(** Scoped check 1: malformed payloads. *)
Example a_truncated_payload_is_refused :
  decode_payload [1; 14; 2; 1; 10; 1] = None.
Proof. reflexivity. Qed.

Example a_payload_with_trailing_bytes_is_refused :
  decode_payload (inert_payload (int 5) ++ [0]) = None.
Proof. reflexivity. Qed.

Example an_unknown_payload_tag_is_refused :
  decode_payload [2; 10; 0] = None.
Proof. reflexivity. Qed.

Example an_invalid_native_payload_is_refused :
  host_inverse example_signature example_routes example_domain 0
    (Node 110 [Native 104 [5; 6]]) = None.
Proof. reflexivity. Qed.

(** An incomplete V3 profile is refused, where a V2 filter would drop the
    route silently. *)
Example a_profile_without_the_module_route_is_refused :
  complete_profileb (operators example_signature)
    [(10, 110); (11, 111); (12, 112); (13, 113); (14, 114); (15, 115)] = false.
Proof. reflexivity. Qed.

Example a_profile_with_a_shared_constructor_is_refused :
  complete_profileb (operators example_signature)
    [(10, 110); (11, 110); (12, 112); (13, 113); (14, 114); (15, 115);
     (16, 116)] = false.
Proof. reflexivity. Qed.

(** ABI append: the V1 layouts have no layout for the appended tag. *)
Example the_v1_layouts_refuse_the_appended_tag :
  encode_tagged [fun fields => fields; fun fields => fields]
    (tagged_value 2 [7]) = None.
Proof. reflexivity. Qed.

(** Checked raise: lowering [Nat.div2] is many-to-one. A wrong candidate is
    refused and a correct candidate passes. *)
Example a_wrong_raise_candidate_is_refused :
  checked_raise Nat.eq_dec (fun source => Some (Nat.div2 source))
    (fun runtime => Some (S runtime)) 3 = None.
Proof. reflexivity. Qed.

Example a_correct_raise_candidate_passes :
  checked_raise Nat.eq_dec (fun source => Some (Nat.div2 source))
    (fun runtime => Some (2 * runtime)) 3 = Some 6.
Proof. reflexivity. Qed.

End Examples.

End HostProfileInertLeaf.

Print Assumptions HostProfileInertLeaf.inert_positions_withheldb_spec.
Print Assumptions HostProfileInertLeaf.step_has_a_redex_path.
Print Assumptions HostProfileInertLeaf.no_step_below_inert_edge.
Print Assumptions HostProfileInertLeaf.withheld_field_survives_every_context_step.
Print Assumptions HostProfileInertLeaf.closed_data_below_an_object_is_never_rewritten.
Print Assumptions HostProfileInertLeaf.a_signature_without_rules_has_no_step.
Print Assumptions HostProfileInertLeaf.inert_payload_injective.
Print Assumptions HostProfileInertLeaf.equal_inert_payloads_are_equal_terms.
Print Assumptions HostProfileInertLeaf.decode_payload_is_canonical.
Print Assumptions HostProfileInertLeaf.inert_payload_context_free.
Print Assumptions HostProfileInertLeaf.inert_payload_ignores_the_enclosing_term.
Print Assumptions HostProfileInertLeaf.open_field_keeps_the_subterm_image.
Print Assumptions HostProfileInertLeaf.withholding_requires_severance.
Print Assumptions HostProfileInertLeaf.severed_payload_key_injective.
Print Assumptions HostProfileInertLeaf.inert_key_ignores_union_find.
Print Assumptions HostProfileInertLeaf.inert_key_separates_withheld_subterms.
Print Assumptions HostProfileInertLeaf.complete_profile_is_total.
Print Assumptions HostProfileInertLeaf.complete_profile_injective.
Print Assumptions HostProfileInertLeaf.complete_profile_routes_only_roster_operators.
Print Assumptions HostProfileInertLeaf.complete_profile_inverse_route.
Print Assumptions HostProfileInertLeaf.an_omitted_route_is_refused.
Print Assumptions HostProfileInertLeaf.round_trip_decodes_the_input.
Print Assumptions HostProfileInertLeaf.host_codec_round_trip.
Print Assumptions HostProfileInertLeaf.host_codec_no_false_inverse.
Print Assumptions HostProfileInertLeaf.host_inverse_yields_well_sorted_terms.
Print Assumptions HostProfileInertLeaf.v1_signature_bytes_preserved.
Print Assumptions HostProfileInertLeaf.abi_1_signature_keeps_its_v1_bytes.
Print Assumptions HostProfileInertLeaf.checked_section_is_section.
Print Assumptions HostProfileInertLeaf.checked_raise_keeps_every_sound_candidate.
Print Assumptions HostProfileInertLeaf.checked_raise_refuses_a_wrong_candidate.
Print Assumptions HostProfileInertLeaf.checked_raise_after_lowering_is_stable.
Print Assumptions HostProfileInertLeaf.Examples.no_step_reduces_the_withheld_receiver.
Print Assumptions HostProfileInertLeaf.Examples.method_call_is_well_sorted.
