(** * LookaheadOccurrencePaths: occurrence paths through PathMaps and zippers

    This file is the M0a model of design 25
    (docs/work-logs/f1r3lang-m1-takeover-20261209-25-multi-slot-holes-pathmap-design.md
    in the node checkout, sections 2.1 and 3.1).  The installed-occurrence
    scan of a lookahead subject visits every child of a process term.  Design
    25 adds three kinds of children that the scan refused before:

    - the entries of a PathMap: first the decoded key, then the value in map
      mode, in canonical trie order;
    - the entries of a zipper, then one child for each cursor element;
    - one synthesized child for each reflected list expression of a nested
      composite process.

    The model also gives each occurrence a class: [TopLevel], [Latent],
    [Pattern] or [Data] (record 12034).  The class of an occurrence comes
    from the innermost field that holds it.  The class assignment does not
    depend on admission.  Owner ruling OQ7 (2026-12-09) puts latent
    activation in M1, and this file states nothing about what admission does
    with a class.

    Owner ruling D9 (2026-12-08) applies.  The file states language
    semantics only and models no Rust code.  The par codec, the cursor codec,
    the view of a term and the size measure are section variables with
    explicit hypotheses.  No hypothesis is an axiom.

    ** The abstract term

    [Node] is a process term.  [shape term] is the view of one level of a
    term:

    - [shape_installed] is [Some fingerprint] when the term is an installed
      reflected root: an exact list whose head is an installed reflected tag;
    - [shape_before] lists the process fields that come before the
      expressions (sends, receives and news), with the role of each field;
    - [shape_exprs] lists the expressions;
    - [shape_after] lists the process fields after the expressions (matches,
      bundles, connectives and conditionals).

    An expression is a reflected list ([ReflectedExpr]), an expression with
    operands ([OperandExpr]), a PathMap ([PathMapExpr]) or a zipper
    ([ZipperExpr]).  A PathMap entry holds key bytes and an optional value.
    A zipper holds entries and one cursor: a wire kind and a list of
    segments.

    ** Children and paths

    [expand at_root term] lists the children of [term] in the canonical
    order: the fields before the expressions, the children of each
    expression, then the fields after the expressions.  The children of an
    expression are its operands, or the decoded key and the value of each
    entry, then the cursor elements.  A reflected list expression gives one
    synthesized child below the root.  At the root the scan skips it: the
    root reports it with the locator [AtExpr index] of its expression slot.

    A path is a [list nat]: the index of a child in [expand], then the
    index of a grandchild, and so on.  A [Selector] names a child by its
    meaning, for example "the key of entry 3 of expression 1".  [Walk]
    relates a list of selectors (a position) to its numeric path.

    ** Laws

    - [child_path_functional]: one path names one position.
    - [child_path_injective]: one position has one path.  Together the two
      laws make the numbering a bijection between positions and paths.
    - [scan_sound] and [scan_complete]: the scan reports exactly the maximal
      installed roots, including roots in keys, values, cursor elements and
      synthesized children.
    - [scan_strictly_sorted], [scan_paths_strictly_increasing] and
      [scan_prefix_free]: the reported paths increase strictly, as the Rust
      debug assertion of the scanner requires, and no reported path is a
      prefix of another.
    - [malformed_refuses_whole_scan]: one undecodable key, unknown cursor
      kind, bad Bare cursor arity, bad segment or undecodable cursor path in
      a visited term gives an error and no roster.
    - [encoded_subject_scan_total]: if the encoder made every visited key
      and cursor, no codec error occurs.
    - [scan_fuel_sufficient]: fuel above the size of the subject is enough.
      [exhausted_scan_never_partial]: a scan that runs out of fuel returns an
      error, never a partial roster.
    - [occurrence_class_is_innermost_field],
      [occurrence_class_top_level_iff] and [data_field_root_reported]: the
      class assignment of record 12034. *)

From Stdlib Require Import List Lia PeanoNat Bool.
From Stdlib Require Import Sorting.Sorted.
Import ListNotations.

(** ** Field roles and occurrence classes *)

(** The role of a field of a process term.  Design 25 section 3.1 gives
    the table: a receive body, a [new] body, a match case body and an [if]
    branch are [LatentField]; a receive pattern, a match pattern and a
    connective are [PatternField]; every other field is [DataField].  The
    view of a term carries the role of each field, so the laws below hold
    for any role table. *)
Inductive FieldRole :=
| LatentField
| PatternField
| DataField.

Inductive OccurrenceClass :=
| TopLevel
| Latent
| Pattern
| Data.

Definition role_class (role : FieldRole) : OccurrenceClass :=
  match role with
  | LatentField => Latent
  | PatternField => Pattern
  | DataField => Data
  end.

Lemma role_class_not_top_level :
  forall role, role_class role <> TopLevel.
Proof.
  intros role. destruct role; discriminate.
Qed.

(** ** Selectors

    A selector names one child of a term by its meaning.  [selector_code]
    writes a selector as a list of numbers in the canonical child order. *)
Inductive Selector :=
| SelectBefore (field : nat)
| SelectOperand (expr operand : nat)
| SelectReflected (expr : nat)
| SelectKey (expr entry : nat)
| SelectValue (expr entry : nat)
| SelectCursorElement (expr element : nat)
| SelectAfter (field : nat).

Definition selector_code (selector : Selector) : list nat :=
  match selector with
  | SelectBefore field => [0; field]
  | SelectOperand expr operand => [1; expr; 0; operand]
  | SelectReflected expr => [1; expr; 1]
  | SelectKey expr entry => [1; expr; 2; entry; 0]
  | SelectValue expr entry => [1; expr; 2; entry; 1]
  | SelectCursorElement expr element => [1; expr; 3; element]
  | SelectAfter field => [2; field]
  end.

Lemma selector_code_injective :
  forall first second, selector_code first = selector_code second -> first = second.
Proof.
  intros first second Hcode.
  destruct first, second; simpl in Hcode; inversion Hcode; subst; reflexivity.
Qed.

(** ** Locators and scan errors *)

(** [AtExpr index] names an expression slot of the subject root.  It is the
    locator [["expr", index]] of the Rust code.  [AtPath path] names a child
    position by its numeric path. *)
Inductive Locator :=
| AtExpr (index : nat)
| AtPath (path : list nat).

(** [FuelExhausted] stands for every resource refusal of the scan, for
    example an exhausted reflected codec budget. *)
Inductive ScanError :=
| MalformedPathMapKey
| MalformedZipper
| FuelExhausted.

(** ** Path orders *)

(** [lex_lt] is the order of a Rust [Vec<u32>]: a proper prefix is smaller,
    and otherwise the first different index decides. *)
Inductive lex_lt : list nat -> list nat -> Prop :=
| lex_lt_nil : forall head tail, lex_lt [] (head :: tail)
| lex_lt_head : forall low high low_tail high_tail,
    low < high -> lex_lt (low :: low_tail) (high :: high_tail)
| lex_lt_tail : forall head first_tail second_tail,
    lex_lt first_tail second_tail -> lex_lt (head :: first_tail) (head :: second_tail).

Definition is_prefix (prefix path : list nat) : Prop :=
  exists rest, path = prefix ++ rest.

(** [diverges_before first second]: the two paths share a stem, and then
    [first] continues with a smaller index than [second].  Such paths are
    strictly ordered and neither is a prefix of the other. *)
Definition diverges_before (first second : list nat) : Prop :=
  exists stem low high first_rest second_rest,
    low < high /\
    first = stem ++ low :: first_rest /\
    second = stem ++ high :: second_rest.

Lemma diverges_before_branch :
  forall stem low high first_rest second_rest,
    low < high ->
    diverges_before (stem ++ low :: first_rest) (stem ++ high :: second_rest).
Proof.
  intros stem low high first_rest second_rest Hlt.
  exists stem, low, high, first_rest, second_rest.
  split; [exact Hlt|split; reflexivity].
Qed.

Lemma diverges_before_head :
  forall low high first_rest second_rest,
    low < high -> diverges_before (low :: first_rest) (high :: second_rest).
Proof.
  intros low high first_rest second_rest Hlt.
  exact (diverges_before_branch [] low high first_rest second_rest Hlt).
Qed.

Lemma diverges_before_lex_lt :
  forall first second, diverges_before first second -> lex_lt first second.
Proof.
  intros first second (stem & low & high & first_rest & second_rest & Hlt & -> & ->).
  induction stem as [|head stem IH]; simpl.
  - apply lex_lt_head. exact Hlt.
  - apply lex_lt_tail. exact IH.
Qed.

Lemma diverges_before_not_prefix :
  forall first second,
    diverges_before first second -> ~ is_prefix first second /\ ~ is_prefix second first.
Proof.
  intros first second (stem & low & high & first_rest & second_rest & Hlt & -> & ->).
  split; intros (rest & Heq); rewrite <- app_assoc in Heq;
    apply app_inv_head in Heq; simpl in Heq; injection Heq as Hsame _; lia.
Qed.

Lemma diverges_before_irreflexive :
  forall path, ~ diverges_before path path.
Proof.
  intros path Hdiverges.
  apply diverges_before_not_prefix in Hdiverges as [Hnot _].
  apply Hnot. exists []. rewrite app_nil_r. reflexivity.
Qed.

(** ** Strongly sorted lists *)

Lemma strongly_sorted_app :
  forall (A : Type) (R : A -> A -> Prop) (front back : list A),
    StronglySorted R front -> StronglySorted R back ->
    (forall first second, In first front -> In second back -> R first second) ->
    StronglySorted R (front ++ back).
Proof.
  intros A R front back Hfront Hback.
  induction Hfront as [|head rest Hrest IH Hhead]; intros Hcross; simpl; [exact Hback|].
  constructor.
  - apply IH. intros first second Hfirst Hsecond.
    apply Hcross; [right; exact Hfirst|exact Hsecond].
  - apply Forall_app. split; [exact Hhead|].
    apply Forall_forall. intros second Hsecond.
    apply Hcross; [left; reflexivity|exact Hsecond].
Qed.

Lemma strongly_sorted_map :
  forall (A B : Type) (f : A -> B) (R : B -> B -> Prop) (items : list A),
    StronglySorted (fun first second => R (f first) (f second)) items ->
    StronglySorted R (map f items).
Proof.
  intros A B f R items Hsorted.
  induction Hsorted as [|head rest Hrest IH Hhead]; simpl; constructor; [exact IH|].
  apply Forall_map. exact Hhead.
Qed.

Lemma strongly_sorted_weaken :
  forall (A : Type) (R Q : A -> A -> Prop) (items : list A),
    (forall first second, R first second -> Q first second) ->
    StronglySorted R items -> StronglySorted Q items.
Proof.
  intros A R Q items Himplies Hsorted.
  induction Hsorted as [|head rest Hrest IH Hhead]; constructor; [exact IH|].
  rewrite Forall_forall in Hhead |- *. intros second Hsecond.
  apply Himplies. apply Hhead. exact Hsecond.
Qed.

Lemma strongly_sorted_nodup :
  forall (A : Type) (R : A -> A -> Prop) (items : list A),
    (forall item, ~ R item item) -> StronglySorted R items -> NoDup items.
Proof.
  intros A R items Hirreflexive Hsorted.
  induction Hsorted as [|head rest Hrest IH Hhead]; constructor; [|exact IH].
  intros Hin. rewrite Forall_forall in Hhead.
  exact (Hirreflexive head (Hhead head Hin)).
Qed.

Lemma strongly_sorted_nth :
  forall (A : Type) (R : A -> A -> Prop) (items : list A) low high first second,
    StronglySorted R items -> low < high ->
    nth_error items low = Some first -> nth_error items high = Some second ->
    R first second.
Proof.
  intros A R items.
  induction items as [|head rest IH]; intros low high first second Hsorted Hlt Hlow Hhigh.
  - destruct low; discriminate Hlow.
  - apply StronglySorted_inv in Hsorted as [Hrest Hhead].
    destruct high as [|high]; [lia|].
    destruct low as [|low]; simpl in Hlow, Hhigh.
    + injection Hlow as <-. rewrite Forall_forall in Hhead.
      apply Hhead. eapply nth_error_In. exact Hhigh.
    + apply (IH low high); [exact Hrest|lia|exact Hlow|exact Hhigh].
Qed.

Lemma strongly_sorted_flat_map :
  forall (A B : Type) (R : A -> A -> Prop) (Q : B -> B -> Prop)
         (f : A -> list B) (items : list A),
    StronglySorted R items ->
    (forall item, In item items -> StronglySorted Q (f item)) ->
    (forall first second x y, R first second -> In x (f first) -> In y (f second) -> Q x y) ->
    StronglySorted Q (flat_map f items).
Proof.
  intros A B R Q f items Hsorted.
  induction Hsorted as [|head rest Hrest IH Hhead]; intros Heach Hcross; simpl; [constructor|].
  apply strongly_sorted_app.
  - apply Heach. left. reflexivity.
  - apply IH; [intros item Hin; apply Heach; right; exact Hin|exact Hcross].
  - intros x y Hx Hy. apply in_flat_map in Hy as (item & Hitem & Hy).
    rewrite Forall_forall in Hhead.
    exact (Hcross head item x y (Hhead item Hitem) Hx Hy).
Qed.

(** [locator_before] is the order of the reported locators: expression
    slots of the root first, in slot order, then child paths. *)
Definition locator_before (first second : Locator) : Prop :=
  match first, second with
  | AtExpr low, AtExpr high => low < high
  | AtExpr _, AtPath _ => True
  | AtPath _, AtExpr _ => False
  | AtPath low, AtPath high => diverges_before low high
  end.

Definition locator_paths (locator : Locator) : list (list nat) :=
  match locator with
  | AtExpr _ => []
  | AtPath path => [path]
  end.

Section OccurrencePaths.
  Context {Bytes Node Fingerprint CursorWire CursorKind : Type}.

  (** *** The par codec

      [decode] reads the key bytes of a PathMap entry.  [encode] is the
      canonical writer.  [encode_decode] says that the bytes of a decodable
      key are canonical. *)
  Context (decode : Bytes -> option Node)
          (encode : Node -> Bytes).
  Context (decode_encode : forall term, decode (encode term) = Some term)
          (encode_decode : forall bytes term, decode bytes = Some term -> encode term = bytes).

  (** *** The cursor codec

      [cursor_kind_of] is [CursorKind::from_wire].  [cursor_is_bare] tells a
      Bare cursor.  [segment_well_formed segment] is the check
      [segment_extent(segment) == Some(segment.len())].
      [decode_cursor_path segments] is
      [decode_trie_path(concat(segments) ++ [0x00])].  The encoder side
      ([cursor_kind_wire] and [encode_cursor_path]) is needed only for the
      totality law. *)
  Context (cursor_kind_of : CursorWire -> option CursorKind)
          (cursor_is_bare : CursorKind -> bool)
          (segment_well_formed : Bytes -> bool)
          (decode_cursor_path : list Bytes -> option (list Node)).
  Context (cursor_kind_wire : CursorKind -> CursorWire)
          (encode_cursor_path : list Node -> list Bytes).
  Context (cursor_kind_roundtrip :
             forall kind, cursor_kind_of (cursor_kind_wire kind) = Some kind)
          (cursor_path_roundtrip :
             forall elements, decode_cursor_path (encode_cursor_path elements) = Some elements)
          (encoded_segments_well_formed :
             forall elements, forallb segment_well_formed (encode_cursor_path elements) = true)
          (encoded_segment_count :
             forall elements, length (encode_cursor_path elements) = length elements).

  (** *** The view of a term *)

  Record Entry := mkEntry {
    entry_key : Bytes;
    entry_value : option Node
  }.

  Record Cursor := mkCursor {
    cursor_wire : CursorWire;
    cursor_segments : list Bytes
  }.

  Inductive Expr :=
  | ReflectedExpr (fingerprint : Fingerprint) (root : Node)
  | OperandExpr (operands : list (FieldRole * Node))
  | PathMapExpr (entries : list Entry)
  | ZipperExpr (entries : list Entry) (cursor : Cursor).

  Record Shape := mkShape {
    shape_installed : option Fingerprint;
    shape_before : list (FieldRole * Node);
    shape_exprs : list Expr;
    shape_after : list (FieldRole * Node)
  }.

  Context (shape : Node -> Shape).

  Definition entries_of (expr : Expr) : option (list Entry) :=
    match expr with
    | PathMapExpr entries => Some entries
    | ZipperExpr entries _ => Some entries
    | _ => None
    end.

  (** *** The size measure

      Each child that the scan can enter is smaller than its parent.
      [decoded_key_smaller] is the size bound for decoded keys of design 25
      section 2.1.  A synthesized child is always an installed root, and the
      scan never enters it, so it needs no bound. *)
  Context (size : Node -> nat).
  Context (field_smaller :
             forall term role child,
               In (role, child) (shape_before (shape term)) \/
               In (role, child) (shape_after (shape term)) ->
               size child < size term)
          (operand_smaller :
             forall term operands role child,
               In (OperandExpr operands) (shape_exprs (shape term)) ->
               In (role, child) operands -> size child < size term)
          (entry_value_smaller :
             forall term expr entries entry value,
               In expr (shape_exprs (shape term)) -> entries_of expr = Some entries ->
               In entry entries -> entry_value entry = Some value -> size value < size term)
          (decoded_key_smaller :
             forall term expr entries entry key,
               In expr (shape_exprs (shape term)) -> entries_of expr = Some entries ->
               In entry entries -> decode (entry_key entry) = Some key -> size key < size term)
          (cursor_element_smaller :
             forall term entries cursor elements element,
               In (ZipperExpr entries cursor) (shape_exprs (shape term)) ->
               decode_cursor_path (cursor_segments cursor) = Some elements ->
               In element elements -> size element < size term).

  (** *** Children *)

  (** A child is reached by a [Held role] step through a field with that
      role, or by a [Synthesized fingerprint] step from a reflected list
      expression below the root. *)
  Inductive Step :=
  | Held (role : FieldRole)
  | Synthesized (fingerprint : Fingerprint).

  Record Child := mkChild {
    child_selector : Selector;
    child_step : Step;
    child_node : Node
  }.

  Definition child_before (first second : Child) : Prop :=
    diverges_before (selector_code (child_selector first)) (selector_code (child_selector second)).

  Fixpoint field_children (select : nat -> Selector) (index : nat)
      (fields : list (FieldRole * Node)) : list Child :=
    match fields with
    | [] => []
    | (role, term) :: rest =>
        mkChild (select index) (Held role) term :: field_children select (S index) rest
    end.

  Definition value_children (expr index : nat) (entry : Entry) : list Child :=
    match entry_value entry with
    | Some value => [mkChild (SelectValue expr index) (Held DataField) value]
    | None => []
    end.

  (** The children of the entries of expression [expr]: for each entry, the
      decoded key, then the value.  The first undecodable key refuses. *)
  Fixpoint entry_children (expr index : nat) (entries : list Entry)
      : list Child + ScanError :=
    match entries with
    | [] => inl []
    | entry :: rest =>
        match decode (entry_key entry) with
        | None => inr MalformedPathMapKey
        | Some key =>
            match entry_children expr (S index) rest with
            | inr error => inr error
            | inl more =>
                inl (mkChild (SelectKey expr index) (Held DataField) key
                       :: value_children expr index entry ++ more)
            end
        end
    end.

  (** Design 25 section 3.1: get the kind from the wire or refuse, refuse a
      Bare cursor unless it has exactly one segment, check every segment,
      then decode the elements. *)
  Definition decode_cursor (cursor : Cursor) : list Node + ScanError :=
    match cursor_kind_of (cursor_wire cursor) with
    | None => inr MalformedZipper
    | Some kind =>
        if cursor_is_bare kind && negb (Nat.eqb (length (cursor_segments cursor)) 1)
        then inr MalformedZipper
        else if forallb segment_well_formed (cursor_segments cursor)
        then match decode_cursor_path (cursor_segments cursor) with
             | Some elements => inl elements
             | None => inr MalformedZipper
             end
        else inr MalformedZipper
    end.

  Definition element_children (expr : nat) (elements : list Node) : list Child :=
    field_children (SelectCursorElement expr) 0
      (map (fun element => (DataField, element)) elements).

  Definition expr_children (at_root : bool) (expr_index : nat) (expr : Expr)
      : list Child + ScanError :=
    match expr with
    | ReflectedExpr fingerprint root =>
        if at_root then inl []
        else inl [mkChild (SelectReflected expr_index) (Synthesized fingerprint) root]
    | OperandExpr operands => inl (field_children (SelectOperand expr_index) 0 operands)
    | PathMapExpr entries => entry_children expr_index 0 entries
    | ZipperExpr entries cursor =>
        match entry_children expr_index 0 entries with
        | inr error => inr error
        | inl entry_list =>
            match decode_cursor cursor with
            | inr error => inr error
            | inl elements => inl (entry_list ++ element_children expr_index elements)
            end
        end
    end.

  Fixpoint exprs_children (at_root : bool) (expr_index : nat) (exprs : list Expr)
      : list Child + ScanError :=
    match exprs with
    | [] => inl []
    | expr :: rest =>
        match expr_children at_root expr_index expr with
        | inr error => inr error
        | inl here =>
            match exprs_children at_root (S expr_index) rest with
            | inr error => inr error
            | inl more => inl (here ++ more)
            end
        end
    end.

  (** The children of a term in the canonical order. *)
  Definition expand (at_root : bool) (term : Node) : list Child + ScanError :=
    match exprs_children at_root 0 (shape_exprs (shape term)) with
    | inr error => inr error
    | inl expr_list =>
        inl (field_children SelectBefore 0 (shape_before (shape term))
               ++ expr_list
               ++ field_children SelectAfter 0 (shape_after (shape term)))
    end.

  Definition held_field (field : option (FieldRole * Node)) : option (Step * Node) :=
    match field with
    | Some (role, term) => Some (Held role, term)
    | None => None
    end.

  (** [selected at_root term selector] is the child that [selector] names,
      read from the view of [term] without the numbering. *)
  Definition selected (at_root : bool) (term : Node) (selector : Selector)
      : option (Step * Node) :=
    match selector with
    | SelectBefore field => held_field (nth_error (shape_before (shape term)) field)
    | SelectAfter field => held_field (nth_error (shape_after (shape term)) field)
    | SelectOperand expr_index operand =>
        match nth_error (shape_exprs (shape term)) expr_index with
        | Some (OperandExpr operands) => held_field (nth_error operands operand)
        | _ => None
        end
    | SelectReflected expr_index =>
        match nth_error (shape_exprs (shape term)) expr_index with
        | Some (ReflectedExpr fingerprint root) =>
            if at_root then None else Some (Synthesized fingerprint, root)
        | _ => None
        end
    | SelectKey expr_index entry_index =>
        match nth_error (shape_exprs (shape term)) expr_index with
        | Some expr =>
            match entries_of expr with
            | Some entries =>
                match nth_error entries entry_index with
                | Some entry =>
                    match decode (entry_key entry) with
                    | Some key => Some (Held DataField, key)
                    | None => None
                    end
                | None => None
                end
            | None => None
            end
        | None => None
        end
    | SelectValue expr_index entry_index =>
        match nth_error (shape_exprs (shape term)) expr_index with
        | Some expr =>
            match entries_of expr with
            | Some entries =>
                match nth_error entries entry_index with
                | Some entry =>
                    match entry_value entry with
                    | Some value => Some (Held DataField, value)
                    | None => None
                    end
                | None => None
                end
            | None => None
            end
        | None => None
        end
    | SelectCursorElement expr_index element_index =>
        match nth_error (shape_exprs (shape term)) expr_index with
        | Some (ZipperExpr _ cursor) =>
            match decode_cursor cursor with
            | inl elements =>
                match nth_error elements element_index with
                | Some element => Some (Held DataField, element)
                | None => None
                end
            | inr _ => None
            end
        | _ => None
        end
    end.

  (** *** Lemmas on the children of fields *)

  Lemma field_children_in :
    forall select fields start child,
      In child (field_children select start fields) <->
      exists offset role term,
        nth_error fields offset = Some (role, term) /\
        child = mkChild (select (start + offset)) (Held role) term.
  Proof.
    intros select fields.
    induction fields as [|[role term] rest IH]; intros start child; simpl.
    - split; [intros []|].
      intros (offset & role & term & Hnth & _). destruct offset; discriminate Hnth.
    - split.
      + intros [Hchild|Hin].
        * exists 0, role, term. split; [reflexivity|].
          rewrite Nat.add_0_r. symmetry. exact Hchild.
        * apply IH in Hin as (offset & role' & term' & Hnth & Hchild).
          exists (S offset), role', term'. split; [exact Hnth|].
          rewrite Hchild. replace (start + S offset) with (S start + offset) by lia.
          reflexivity.
      + intros (offset & role' & term' & Hnth & Hchild).
        destruct offset as [|offset]; simpl in Hnth.
        * injection Hnth as <- <-. left. rewrite Hchild, Nat.add_0_r. reflexivity.
        * right. apply IH. exists offset, role', term'. split; [exact Hnth|].
          rewrite Hchild. replace (start + S offset) with (S start + offset) by lia.
          reflexivity.
  Qed.

  Lemma field_children_selectors :
    forall select fields start child,
      In child (field_children select start fields) ->
      exists offset role, child_selector child = select (start + offset) /\
                          child_step child = Held role.
  Proof.
    intros select fields start child Hin.
    apply field_children_in in Hin as (offset & role & term & _ & ->).
    exists offset, role. split; reflexivity.
  Qed.

  Lemma field_children_sorted :
    forall select fields start,
      (forall low high, low < high ->
         diverges_before (selector_code (select low)) (selector_code (select high))) ->
      StronglySorted child_before (field_children select start fields).
  Proof.
    intros select fields.
    induction fields as [|[role term] rest IH]; intros start Hmonotone; simpl; constructor.
    - apply IH. exact Hmonotone.
    - apply Forall_forall. intros child Hin.
      apply field_children_selectors in Hin as (offset & role' & Hselector & _).
      unfold child_before. simpl. rewrite Hselector. apply Hmonotone. lia.
  Qed.

  Lemma element_children_in :
    forall expr_index elements child,
      In child (element_children expr_index elements) <->
      exists offset element,
        nth_error elements offset = Some element /\
        child = mkChild (SelectCursorElement expr_index offset) (Held DataField) element.
  Proof.
    intros expr_index elements child. unfold element_children.
    rewrite field_children_in. split.
    - intros (offset & role & term & Hnth & ->).
      rewrite nth_error_map in Hnth.
      destruct (nth_error elements offset) as [element|] eqn:Helement; [|discriminate Hnth].
      simpl in Hnth. injection Hnth as <- <-.
      exists offset, element. split; [exact Helement|reflexivity].
    - intros (offset & element & Hnth & ->).
      exists offset, DataField, element. split; [|reflexivity].
      rewrite nth_error_map, Hnth. reflexivity.
  Qed.

  Lemma element_children_sorted :
    forall expr_index elements,
      StronglySorted child_before (element_children expr_index elements).
  Proof.
    intros expr_index elements. apply field_children_sorted.
    intros low high Hlt. simpl.
    exact (diverges_before_branch [1; expr_index; 3] low high [] [] Hlt).
  Qed.

  (** *** Lemmas on the children of entries *)

  Lemma entry_children_error :
    forall expr_index entries start error,
      entry_children expr_index start entries = inr error -> error = MalformedPathMapKey.
  Proof.
    intros expr_index entries.
    induction entries as [|entry rest IH]; intros start error Hentries; simpl in Hentries.
    - discriminate Hentries.
    - destruct (decode (entry_key entry)) as [key|].
      + destruct (entry_children expr_index (S start) rest) as [more|inner] eqn:Hrest.
        * discriminate Hentries.
        * injection Hentries as <-. exact (IH (S start) inner Hrest).
      + injection Hentries as <-. reflexivity.
  Qed.

  Lemma entry_children_members :
    forall expr_index entries start children child,
      entry_children expr_index start entries = inl children -> In child children ->
      exists offset entry,
        nth_error entries offset = Some entry /\
        ((exists key, decode (entry_key entry) = Some key /\
                      child = mkChild (SelectKey expr_index (start + offset)) (Held DataField) key) \/
         (exists value, entry_value entry = Some value /\
                        child = mkChild (SelectValue expr_index (start + offset)) (Held DataField) value)).
  Proof.
    intros expr_index entries.
    induction entries as [|entry rest IH]; intros start children child Hentries Hin;
      simpl in Hentries.
    - injection Hentries as <-. destruct Hin.
    - destruct (decode (entry_key entry)) as [key|] eqn:Hkey; [|discriminate Hentries].
      destruct (entry_children expr_index (S start) rest) as [more|error] eqn:Hrest;
        [|discriminate Hentries].
      injection Hentries as <-.
      destruct Hin as [<-|Hin].
      + exists 0, entry. split; [reflexivity|]. left.
        exists key. split; [exact Hkey|]. rewrite Nat.add_0_r. reflexivity.
      + apply in_app_or in Hin as [Hvalue|Hmore].
        * unfold value_children in Hvalue.
          destruct (entry_value entry) as [value|] eqn:Hvalue_some; [|destruct Hvalue].
          destruct Hvalue as [<-|[]].
          exists 0, entry. split; [reflexivity|]. right.
          exists value. split; [exact Hvalue_some|]. rewrite Nat.add_0_r. reflexivity.
        * destruct (IH (S start) more child Hrest Hmore) as (offset & entry' & Hnth & Hcase).
          exists (S offset), entry'. split; [exact Hnth|].
          replace (start + S offset) with (S start + offset) by lia. exact Hcase.
  Qed.

  Lemma entry_children_complete :
    forall expr_index entries start children offset entry,
      entry_children expr_index start entries = inl children ->
      nth_error entries offset = Some entry ->
      (exists key, decode (entry_key entry) = Some key /\
         In (mkChild (SelectKey expr_index (start + offset)) (Held DataField) key) children) /\
      (forall value, entry_value entry = Some value ->
         In (mkChild (SelectValue expr_index (start + offset)) (Held DataField) value) children).
  Proof.
    intros expr_index entries.
    induction entries as [|first rest IH]; intros start children offset entry Hentries Hnth.
    - destruct offset; discriminate Hnth.
    - simpl in Hentries.
      destruct (decode (entry_key first)) as [key|] eqn:Hkey; [|discriminate Hentries].
      destruct (entry_children expr_index (S start) rest) as [more|error] eqn:Hrest;
        [|discriminate Hentries].
      injection Hentries as <-.
      destruct offset as [|offset]; simpl in Hnth.
      + injection Hnth as <-. rewrite Nat.add_0_r. split.
        * exists key. split; [exact Hkey|]. left. reflexivity.
        * intros value Hvalue. right. apply in_or_app. left.
          unfold value_children. rewrite Hvalue. left. reflexivity.
      + destruct (IH (S start) more offset entry Hrest Hnth) as [(key' & Hkey' & Hin) Hvalues].
        replace (start + S offset) with (S start + offset) by lia. split.
        * exists key'. split; [exact Hkey'|]. right. apply in_or_app. right. exact Hin.
        * intros value Hvalue. right. apply in_or_app. right. apply Hvalues. exact Hvalue.
  Qed.

  Lemma entry_children_all_ok :
    forall expr_index entries start,
      (forall entry, In entry entries -> exists key, decode (entry_key entry) = Some key) ->
      exists children, entry_children expr_index start entries = inl children.
  Proof.
    intros expr_index entries.
    induction entries as [|entry rest IH]; intros start Hall; simpl.
    - eexists. reflexivity.
    - destruct (Hall entry (or_introl eq_refl)) as (key & Hkey). rewrite Hkey.
      destruct (IH (S start)) as (more & Hmore).
      { intros entry' Hin. apply Hall. right. exact Hin. }
      rewrite Hmore. eexists. reflexivity.
  Qed.

  Lemma entry_children_keys_decode :
    forall expr_index entries start children entry,
      entry_children expr_index start entries = inl children -> In entry entries ->
      exists key, decode (entry_key entry) = Some key.
  Proof.
    intros expr_index entries start children entry Hentries Hin.
    apply In_nth_error in Hin as (offset & Hnth).
    destruct (entry_children_complete expr_index entries start children offset entry Hentries Hnth)
      as [(key & Hkey & _) _].
    exists key. exact Hkey.
  Qed.

  Lemma entry_children_codes :
    forall expr_index entries start children child,
      entry_children expr_index start entries = inl children -> In child children ->
      exists offset last,
        selector_code (child_selector child) = [1; expr_index; 2; start + offset; last] /\
        child_step child = Held DataField.
  Proof.
    intros expr_index entries start children child Hentries Hin.
    destruct (entry_children_members expr_index entries start children child Hentries Hin)
      as (offset & entry & _ & [(key & _ & ->)|(value & _ & ->)]).
    - exists offset, 0. split; reflexivity.
    - exists offset, 1. split; reflexivity.
  Qed.

  Lemma entry_children_sorted :
    forall expr_index entries start children,
      entry_children expr_index start entries = inl children ->
      StronglySorted child_before children.
  Proof.
    intros expr_index entries.
    induction entries as [|entry rest IH]; intros start children Hentries; simpl in Hentries.
    - injection Hentries as <-. constructor.
    - destruct (decode (entry_key entry)) as [key|] eqn:Hkey; [|discriminate Hentries].
      destruct (entry_children expr_index (S start) rest) as [more|error] eqn:Hrest;
        [|discriminate Hentries].
      injection Hentries as <-.
      assert (Hlater : forall child, In child more ->
                exists offset last,
                  selector_code (child_selector child) = [1; expr_index; 2; S start + offset; last]).
      { intros child Hin.
        destruct (entry_children_codes expr_index rest (S start) more child Hrest Hin)
          as (offset & last & Hcode & _).
        exists offset, last. exact Hcode. }
      constructor.
      + apply strongly_sorted_app.
        * unfold value_children. destruct (entry_value entry); repeat constructor.
        * exact (IH (S start) more Hrest).
        * intros first second Hfirst Hsecond.
          unfold value_children in Hfirst.
          destruct (entry_value entry) as [value|]; [|destruct Hfirst].
          destruct Hfirst as [<-|[]].
          destruct (Hlater second Hsecond) as (offset & last & Hcode).
          unfold child_before. rewrite Hcode. simpl.
          apply (diverges_before_branch [1; expr_index; 2] start (S start + offset) [1] [last]).
          lia.
      + apply Forall_forall. intros second Hsecond.
        apply in_app_or in Hsecond as [Hvalue|Hmore].
        * unfold value_children in Hvalue.
          destruct (entry_value entry) as [value|]; [|destruct Hvalue].
          destruct Hvalue as [<-|[]]. unfold child_before. simpl.
          apply (diverges_before_branch [1; expr_index; 2; start] 0 1 [] []). lia.
        * destruct (Hlater second Hmore) as (offset & last & Hcode).
          unfold child_before. rewrite Hcode. simpl.
          apply (diverges_before_branch [1; expr_index; 2] start (S start + offset) [0] [last]).
          lia.
  Qed.

  (** *** Lemmas on cursors *)

  Lemma decode_cursor_error :
    forall cursor error, decode_cursor cursor = inr error -> error = MalformedZipper.
  Proof.
    intros cursor error Hdecode. unfold decode_cursor in Hdecode.
    destruct (cursor_kind_of (cursor_wire cursor)) as [kind|];
      [|injection Hdecode as <-; reflexivity].
    destruct (cursor_is_bare kind && negb (length (cursor_segments cursor) =? 1));
      [injection Hdecode as <-; reflexivity|].
    destruct (forallb segment_well_formed (cursor_segments cursor));
      [|injection Hdecode as <-; reflexivity].
    destruct (decode_cursor_path (cursor_segments cursor));
      [discriminate Hdecode|injection Hdecode as <-; reflexivity].
  Qed.

  Lemma decode_cursor_ok :
    forall cursor elements,
      decode_cursor cursor = inl elements <->
      exists kind,
        cursor_kind_of (cursor_wire cursor) = Some kind /\
        (cursor_is_bare kind = true -> length (cursor_segments cursor) = 1) /\
        forallb segment_well_formed (cursor_segments cursor) = true /\
        decode_cursor_path (cursor_segments cursor) = Some elements.
  Proof.
    intros cursor elements. unfold decode_cursor. split.
    - intros Hdecode.
      destruct (cursor_kind_of (cursor_wire cursor)) as [kind|] eqn:Hkind;
        [|discriminate Hdecode].
      destruct (cursor_is_bare kind && negb (length (cursor_segments cursor) =? 1)) eqn:Hbare;
        [discriminate Hdecode|].
      destruct (forallb segment_well_formed (cursor_segments cursor)) eqn:Hsegments;
        [|discriminate Hdecode].
      destruct (decode_cursor_path (cursor_segments cursor)) as [decoded|] eqn:Hpath;
        [|discriminate Hdecode].
      injection Hdecode as <-.
      exists kind. split; [reflexivity|]. split; [|split; reflexivity].
      intros Hbare_kind. rewrite Hbare_kind in Hbare. simpl in Hbare.
      apply negb_false_iff in Hbare. apply Nat.eqb_eq. exact Hbare.
    - intros (kind & Hkind & Hbare & Hsegments & Hpath).
      rewrite Hkind.
      destruct (cursor_is_bare kind) eqn:Hbare_kind; simpl.
      + rewrite (Hbare eq_refl). simpl. rewrite Hsegments, Hpath. reflexivity.
      + rewrite Hsegments, Hpath. reflexivity.
  Qed.

  (** *** Lemmas on the children of expressions *)

  Lemma expr_children_error :
    forall at_root expr_index expr error,
      expr_children at_root expr_index expr = inr error ->
      error = MalformedPathMapKey \/ error = MalformedZipper.
  Proof.
    intros at_root expr_index expr error Hexpr.
    destruct expr as [fingerprint root|operands|entries|entries cursor]; simpl in Hexpr.
    - destruct at_root; discriminate Hexpr.
    - discriminate Hexpr.
    - left. exact (entry_children_error expr_index entries 0 error Hexpr).
    - destruct (entry_children expr_index 0 entries) as [entry_list|inner] eqn:Hentries.
      + destruct (decode_cursor cursor) as [elements|inner] eqn:Hcursor; [discriminate Hexpr|].
        injection Hexpr as <-. right. exact (decode_cursor_error cursor inner Hcursor).
      + injection Hexpr as <-. left. exact (entry_children_error expr_index entries 0 inner Hentries).
  Qed.

  Lemma expr_children_codes :
    forall at_root expr_index expr here child,
      expr_children at_root expr_index expr = inl here -> In child here ->
      exists tail, selector_code (child_selector child) = 1 :: expr_index :: tail.
  Proof.
    intros at_root expr_index expr here child Hexpr Hin.
    destruct expr as [fingerprint root|operands|entries|entries cursor]; simpl in Hexpr.
    - destruct at_root; injection Hexpr as <-; [destruct Hin|].
      destruct Hin as [<-|[]]. exists [1]. reflexivity.
    - injection Hexpr as <-.
      apply field_children_selectors in Hin as (offset & role & Hselector & _).
      rewrite Hselector. exists [0; 0 + offset]. reflexivity.
    - destruct (entry_children_codes expr_index entries 0 here child Hexpr Hin)
        as (offset & last & Hcode & _).
      rewrite Hcode. exists [2; 0 + offset; last]. reflexivity.
    - destruct (entry_children expr_index 0 entries) as [entry_list|error] eqn:Hentries;
        [|discriminate Hexpr].
      destruct (decode_cursor cursor) as [elements|error]; [|discriminate Hexpr].
      injection Hexpr as <-. apply in_app_or in Hin as [Hin|Hin].
      + destruct (entry_children_codes expr_index entries 0 entry_list child Hentries Hin)
          as (offset & last & Hcode & _).
        rewrite Hcode. exists [2; 0 + offset; last]. reflexivity.
      + apply element_children_in in Hin as (offset & element & _ & ->).
        exists [3; offset]. reflexivity.
  Qed.

  Lemma expr_children_sorted :
    forall at_root expr_index expr here,
      expr_children at_root expr_index expr = inl here -> StronglySorted child_before here.
  Proof.
    intros at_root expr_index expr here Hexpr.
    destruct expr as [fingerprint root|operands|entries|entries cursor]; simpl in Hexpr.
    - destruct at_root; injection Hexpr as <-; repeat constructor.
    - injection Hexpr as <-. apply field_children_sorted.
      intros low high Hlt. simpl.
      exact (diverges_before_branch [1; expr_index; 0] low high [] [] Hlt).
    - exact (entry_children_sorted expr_index entries 0 here Hexpr).
    - destruct (entry_children expr_index 0 entries) as [entry_list|error] eqn:Hentries;
        [|discriminate Hexpr].
      destruct (decode_cursor cursor) as [elements|error]; [|discriminate Hexpr].
      injection Hexpr as <-. apply strongly_sorted_app.
      + exact (entry_children_sorted expr_index entries 0 entry_list Hentries).
      + apply element_children_sorted.
      + intros first second Hfirst Hsecond.
        destruct (entry_children_codes expr_index entries 0 entry_list first Hentries Hfirst)
          as (offset & last & Hcode & _).
        apply element_children_in in Hsecond as (element_offset & element & _ & ->).
        unfold child_before. rewrite Hcode. simpl.
        apply (diverges_before_branch [1; expr_index] 2 3 [0 + offset; last] [element_offset]).
        lia.
  Qed.

  Lemma expr_children_selected :
    forall at_root term expr_index expr here child,
      nth_error (shape_exprs (shape term)) expr_index = Some expr ->
      expr_children at_root expr_index expr = inl here -> In child here ->
      selected at_root term (child_selector child) = Some (child_step child, child_node child).
  Proof.
    intros at_root term expr_index expr here child Hexpr_at Hexpr Hin.
    destruct expr as [fingerprint root|operands|entries|entries cursor]; simpl in Hexpr.
    - destruct at_root; injection Hexpr as <-; [destruct Hin|].
      destruct Hin as [<-|[]]. simpl. rewrite Hexpr_at. reflexivity.
    - injection Hexpr as <-.
      apply field_children_in in Hin as (offset & role & node & Hnth & ->).
      simpl. rewrite Hexpr_at, Hnth. reflexivity.
    - destruct (entry_children_members expr_index entries 0 here child Hexpr Hin)
        as (offset & entry & Hnth & [(key & Hkey & ->)|(value & Hvalue & ->)]);
        simpl; rewrite Hexpr_at; simpl; rewrite Hnth.
      + rewrite Hkey. reflexivity.
      + rewrite Hvalue. reflexivity.
    - destruct (entry_children expr_index 0 entries) as [entry_list|error] eqn:Hentries;
        [|discriminate Hexpr].
      destruct (decode_cursor cursor) as [elements|error] eqn:Hcursor; [|discriminate Hexpr].
      injection Hexpr as <-. apply in_app_or in Hin as [Hin|Hin].
      + destruct (entry_children_members expr_index entries 0 entry_list child Hentries Hin)
          as (offset & entry & Hnth & [(key & Hkey & ->)|(value & Hvalue & ->)]);
          simpl; rewrite Hexpr_at; simpl; rewrite Hnth.
        * rewrite Hkey. reflexivity.
        * rewrite Hvalue. reflexivity.
      + apply element_children_in in Hin as (offset & element & Hnth & ->).
        simpl. rewrite Hexpr_at, Hcursor, Hnth. reflexivity.
  Qed.

  Lemma expr_children_root_held :
    forall expr_index expr here child,
      expr_children true expr_index expr = inl here -> In child here ->
      exists role, child_step child = Held role.
  Proof.
    intros expr_index expr here child Hexpr Hin.
    destruct expr as [fingerprint root|operands|entries|entries cursor]; simpl in Hexpr.
    - injection Hexpr as <-. destruct Hin.
    - injection Hexpr as <-.
      apply field_children_selectors in Hin as (offset & role & _ & Hstep).
      exists role. exact Hstep.
    - destruct (entry_children_codes expr_index entries 0 here child Hexpr Hin)
        as (offset & last & _ & Hstep).
      exists DataField. exact Hstep.
    - destruct (entry_children expr_index 0 entries) as [entry_list|error] eqn:Hentries;
        [|discriminate Hexpr].
      destruct (decode_cursor cursor) as [elements|error]; [|discriminate Hexpr].
      injection Hexpr as <-. apply in_app_or in Hin as [Hin|Hin].
      + destruct (entry_children_codes expr_index entries 0 entry_list child Hentries Hin)
          as (offset & last & _ & Hstep).
        exists DataField. exact Hstep.
      + apply element_children_in in Hin as (offset & element & _ & ->).
        exists DataField. reflexivity.
  Qed.

  Lemma exprs_children_error :
    forall at_root exprs start error,
      exprs_children at_root start exprs = inr error ->
      error = MalformedPathMapKey \/ error = MalformedZipper.
  Proof.
    intros at_root exprs.
    induction exprs as [|expr rest IH]; intros start error Hexprs; simpl in Hexprs.
    - discriminate Hexprs.
    - destruct (expr_children at_root start expr) as [here|inner] eqn:Hhere.
      + destruct (exprs_children at_root (S start) rest) as [more|inner] eqn:Hmore;
          [discriminate Hexprs|].
        injection Hexprs as <-. exact (IH (S start) inner Hmore).
      + injection Hexprs as <-. exact (expr_children_error at_root start expr inner Hhere).
  Qed.

  Lemma exprs_children_members :
    forall at_root exprs start children child,
      exprs_children at_root start exprs = inl children -> In child children ->
      exists offset expr here,
        nth_error exprs offset = Some expr /\
        expr_children at_root (start + offset) expr = inl here /\
        In child here.
  Proof.
    intros at_root exprs.
    induction exprs as [|expr rest IH]; intros start children child Hexprs Hin;
      simpl in Hexprs.
    - injection Hexprs as <-. destruct Hin.
    - destruct (expr_children at_root start expr) as [here|error] eqn:Hhere;
        [|discriminate Hexprs].
      destruct (exprs_children at_root (S start) rest) as [more|error] eqn:Hmore;
        [|discriminate Hexprs].
      injection Hexprs as <-. apply in_app_or in Hin as [Hin|Hin].
      + exists 0, expr, here. rewrite Nat.add_0_r.
        split; [reflexivity|split; [exact Hhere|exact Hin]].
      + destruct (IH (S start) more child Hmore Hin) as (offset & expr' & here' & Hnth & Hh & Hin').
        exists (S offset), expr', here'.
        replace (start + S offset) with (S start + offset) by lia.
        split; [exact Hnth|split; [exact Hh|exact Hin']].
  Qed.

  Lemma exprs_children_each :
    forall at_root exprs start children offset expr,
      exprs_children at_root start exprs = inl children ->
      nth_error exprs offset = Some expr ->
      exists here,
        expr_children at_root (start + offset) expr = inl here /\
        (forall child, In child here -> In child children).
  Proof.
    intros at_root exprs.
    induction exprs as [|first rest IH]; intros start children offset expr Hexprs Hnth.
    - destruct offset; discriminate Hnth.
    - simpl in Hexprs.
      destruct (expr_children at_root start first) as [here|error] eqn:Hhere;
        [|discriminate Hexprs].
      destruct (exprs_children at_root (S start) rest) as [more|error] eqn:Hmore;
        [|discriminate Hexprs].
      injection Hexprs as <-.
      destruct offset as [|offset]; simpl in Hnth.
      + injection Hnth as <-. exists here. rewrite Nat.add_0_r. split; [exact Hhere|].
        intros child Hin. apply in_or_app. left. exact Hin.
      + destruct (IH (S start) more offset expr Hmore Hnth) as (here' & Hh & Hsub).
        exists here'. replace (start + S offset) with (S start + offset) by lia.
        split; [exact Hh|].
        intros child Hin. apply in_or_app. right. apply Hsub. exact Hin.
  Qed.

  Lemma exprs_children_all_ok :
    forall at_root exprs start,
      (forall offset expr, nth_error exprs offset = Some expr ->
         exists here, expr_children at_root (start + offset) expr = inl here) ->
      exists children, exprs_children at_root start exprs = inl children.
  Proof.
    intros at_root exprs.
    induction exprs as [|expr rest IH]; intros start Hall; simpl.
    - eexists. reflexivity.
    - destruct (Hall 0 expr eq_refl) as (here & Hhere).
      rewrite Nat.add_0_r in Hhere. rewrite Hhere.
      destruct (IH (S start)) as (more & Hmore).
      { intros offset expr' Hnth.
        replace (S start + offset) with (start + S offset) by lia.
        apply (Hall (S offset)). exact Hnth. }
      rewrite Hmore. eexists. reflexivity.
  Qed.

  Lemma exprs_children_sorted :
    forall at_root exprs start children,
      exprs_children at_root start exprs = inl children -> StronglySorted child_before children.
  Proof.
    intros at_root exprs.
    induction exprs as [|expr rest IH]; intros start children Hexprs; simpl in Hexprs.
    - injection Hexprs as <-. constructor.
    - destruct (expr_children at_root start expr) as [here|error] eqn:Hhere;
        [|discriminate Hexprs].
      destruct (exprs_children at_root (S start) rest) as [more|error] eqn:Hmore;
        [|discriminate Hexprs].
      injection Hexprs as <-. apply strongly_sorted_app.
      + exact (expr_children_sorted at_root start expr here Hhere).
      + exact (IH (S start) more Hmore).
      + intros first second Hfirst Hsecond.
        destruct (expr_children_codes at_root start expr here first Hhere Hfirst)
          as (first_tail & Hfirst_code).
        destruct (exprs_children_members at_root rest (S start) more second Hmore Hsecond)
          as (offset & expr' & here' & _ & Hh & Hin).
        destruct (expr_children_codes at_root (S start + offset) expr' here' second Hh Hin)
          as (second_tail & Hsecond_code).
        unfold child_before. rewrite Hfirst_code, Hsecond_code.
        apply (diverges_before_branch [1] start (S start + offset) first_tail second_tail).
        lia.
  Qed.

  (** *** Laws of the expansion *)

  Lemma expand_error_is_codec :
    forall at_root term error, expand at_root term = inr error -> error <> FuelExhausted.
  Proof.
    intros at_root term error Hexpand. unfold expand in Hexpand.
    destruct (exprs_children at_root 0 (shape_exprs (shape term))) as [expr_list|inner] eqn:Hexprs;
      [discriminate Hexpand|].
    injection Hexpand as <-.
    destruct (exprs_children_error at_root (shape_exprs (shape term)) 0 inner Hexprs) as [-> | ->];
      discriminate.
  Qed.

  (** Every child of the expansion is the child that its selector names. *)
  Lemma expand_sound :
    forall at_root term children child,
      expand at_root term = inl children -> In child children ->
      selected at_root term (child_selector child) = Some (child_step child, child_node child).
  Proof.
    intros at_root term children child Hexpand Hin. unfold expand in Hexpand.
    destruct (exprs_children at_root 0 (shape_exprs (shape term))) as [expr_list|error] eqn:Hexprs;
      [|discriminate Hexpand].
    injection Hexpand as <-.
    apply in_app_or in Hin as [Hbefore|Hin]; [|apply in_app_or in Hin as [Hexpr|Hafter]].
    - apply field_children_in in Hbefore as (offset & role & node & Hnth & ->).
      simpl. rewrite Hnth. reflexivity.
    - destruct (exprs_children_members at_root (shape_exprs (shape term)) 0 expr_list child Hexprs Hexpr)
        as (offset & expr & here & Hnth & Hhere & Hin).
      exact (expr_children_selected at_root term offset expr here child Hnth Hhere Hin).
    - apply field_children_in in Hafter as (offset & role & node & Hnth & ->).
      simpl. rewrite Hnth. reflexivity.
  Qed.

  (** Every child that a selector names is in the expansion. *)
  Lemma expand_complete :
    forall at_root term children selector step node,
      expand at_root term = inl children ->
      selected at_root term selector = Some (step, node) ->
      In (mkChild selector step node) children.
  Proof.
    intros at_root term children selector step node Hexpand Hselected.
    unfold expand in Hexpand.
    destruct (exprs_children at_root 0 (shape_exprs (shape term))) as [expr_list|error] eqn:Hexprs;
      [|discriminate Hexpand].
    injection Hexpand as <-.
    destruct selector as [field|expr_index operand|expr_index|expr_index entry_index
                         |expr_index entry_index|expr_index element_index|field];
      simpl in Hselected.
    - destruct (nth_error (shape_before (shape term)) field) as [[role child]|] eqn:Hnth;
        [|discriminate Hselected].
      simpl in Hselected. injection Hselected as <- <-.
      apply in_or_app. left. apply field_children_in.
      exists field, role, child. split; [exact Hnth|reflexivity].
    - destruct (nth_error (shape_exprs (shape term)) expr_index) as [expr|] eqn:Hexpr_at;
        [|discriminate Hselected].
      destruct expr as [fingerprint root|operands|entries|entries cursor];
        try discriminate Hselected.
      destruct (nth_error operands operand) as [[role child]|] eqn:Hnth; [|discriminate Hselected].
      simpl in Hselected. injection Hselected as <- <-.
      destruct (exprs_children_each at_root (shape_exprs (shape term)) 0 expr_list expr_index
                  (OperandExpr operands) Hexprs Hexpr_at) as (here & Hhere & Hsub).
      simpl in Hhere. injection Hhere as <-.
      apply in_or_app. right. apply in_or_app. left. apply Hsub.
      apply field_children_in. exists operand, role, child. split; [exact Hnth|reflexivity].
    - destruct (nth_error (shape_exprs (shape term)) expr_index) as [expr|] eqn:Hexpr_at;
        [|discriminate Hselected].
      destruct expr as [fingerprint root|operands|entries|entries cursor];
        try discriminate Hselected.
      destruct at_root; [discriminate Hselected|].
      injection Hselected as <- <-.
      destruct (exprs_children_each false (shape_exprs (shape term)) 0 expr_list expr_index
                  (ReflectedExpr fingerprint root) Hexprs Hexpr_at) as (here & Hhere & Hsub).
      simpl in Hhere. injection Hhere as <-.
      apply in_or_app. right. apply in_or_app. left. apply Hsub. left. reflexivity.
    - destruct (nth_error (shape_exprs (shape term)) expr_index) as [expr|] eqn:Hexpr_at;
        [|discriminate Hselected].
      destruct (entries_of expr) as [entries|] eqn:Hentries_of; [|discriminate Hselected].
      destruct (nth_error entries entry_index) as [entry|] eqn:Hentry; [|discriminate Hselected].
      destruct (decode (entry_key entry)) as [key|] eqn:Hkey; [|discriminate Hselected].
      injection Hselected as <- <-.
      destruct (exprs_children_each at_root (shape_exprs (shape term)) 0 expr_list expr_index
                  expr Hexprs Hexpr_at) as (here & Hhere & Hsub).
      apply in_or_app. right. apply in_or_app. left. apply Hsub.
      destruct expr as [fingerprint root|operands|entries'|entries' cursor];
        simpl in Hentries_of; try discriminate Hentries_of;
        injection Hentries_of as ->; simpl in Hhere.
      + destruct (entry_children_complete expr_index entries 0 here entry_index entry Hhere Hentry)
          as [(key' & Hkey' & Hin) _].
        rewrite Hkey in Hkey'. injection Hkey' as <-. exact Hin.
      + destruct (entry_children expr_index 0 entries) as [entry_list|error] eqn:Hentries;
          [|discriminate Hhere].
        destruct (decode_cursor cursor) as [elements|error]; [|discriminate Hhere].
        injection Hhere as <-. apply in_or_app. left.
        destruct (entry_children_complete expr_index entries 0 entry_list entry_index entry
                    Hentries Hentry) as [(key' & Hkey' & Hin) _].
        rewrite Hkey in Hkey'. injection Hkey' as <-. exact Hin.
    - destruct (nth_error (shape_exprs (shape term)) expr_index) as [expr|] eqn:Hexpr_at;
        [|discriminate Hselected].
      destruct (entries_of expr) as [entries|] eqn:Hentries_of; [|discriminate Hselected].
      destruct (nth_error entries entry_index) as [entry|] eqn:Hentry; [|discriminate Hselected].
      destruct (entry_value entry) as [value|] eqn:Hvalue; [|discriminate Hselected].
      injection Hselected as <- <-.
      destruct (exprs_children_each at_root (shape_exprs (shape term)) 0 expr_list expr_index
                  expr Hexprs Hexpr_at) as (here & Hhere & Hsub).
      apply in_or_app. right. apply in_or_app. left. apply Hsub.
      destruct expr as [fingerprint root|operands|entries'|entries' cursor];
        simpl in Hentries_of; try discriminate Hentries_of;
        injection Hentries_of as ->; simpl in Hhere.
      + destruct (entry_children_complete expr_index entries 0 here entry_index entry Hhere Hentry)
          as [_ Hvalues].
        exact (Hvalues value Hvalue).
      + destruct (entry_children expr_index 0 entries) as [entry_list|error] eqn:Hentries;
          [|discriminate Hhere].
        destruct (decode_cursor cursor) as [elements|error]; [|discriminate Hhere].
        injection Hhere as <-. apply in_or_app. left.
        destruct (entry_children_complete expr_index entries 0 entry_list entry_index entry
                    Hentries Hentry) as [_ Hvalues].
        exact (Hvalues value Hvalue).
    - destruct (nth_error (shape_exprs (shape term)) expr_index) as [expr|] eqn:Hexpr_at;
        [|discriminate Hselected].
      destruct expr as [fingerprint root|operands|entries|entries cursor];
        try discriminate Hselected.
      destruct (decode_cursor cursor) as [elements|error] eqn:Hcursor; [|discriminate Hselected].
      destruct (nth_error elements element_index) as [element|] eqn:Helement;
        [|discriminate Hselected].
      injection Hselected as <- <-.
      destruct (exprs_children_each at_root (shape_exprs (shape term)) 0 expr_list expr_index
                  (ZipperExpr entries cursor) Hexprs Hexpr_at) as (here & Hhere & Hsub).
      simpl in Hhere.
      destruct (entry_children expr_index 0 entries) as [entry_list|error] eqn:Hentries;
        [|discriminate Hhere].
      rewrite Hcursor in Hhere. injection Hhere as <-.
      apply in_or_app. right. apply in_or_app. left. apply Hsub.
      apply in_or_app. right. apply element_children_in.
      exists element_index, element. split; [exact Helement|reflexivity].
    - destruct (nth_error (shape_after (shape term)) field) as [[role child]|] eqn:Hnth;
        [|discriminate Hselected].
      simpl in Hselected. injection Hselected as <- <-.
      apply in_or_app. right. apply in_or_app. right. apply field_children_in.
      exists field, role, child. split; [exact Hnth|reflexivity].
  Qed.

  Lemma expand_sorted :
    forall at_root term children,
      expand at_root term = inl children -> StronglySorted child_before children.
  Proof.
    intros at_root term children Hexpand. unfold expand in Hexpand.
    destruct (exprs_children at_root 0 (shape_exprs (shape term))) as [expr_list|error] eqn:Hexprs;
      [|discriminate Hexpand].
    injection Hexpand as <-.
    assert (Hbefore : StronglySorted child_before (field_children SelectBefore 0 (shape_before (shape term)))).
    { apply field_children_sorted. intros low high Hlt. simpl.
      exact (diverges_before_branch [0] low high [] [] Hlt). }
    assert (Hafter : StronglySorted child_before (field_children SelectAfter 0 (shape_after (shape term)))).
    { apply field_children_sorted. intros low high Hlt. simpl.
      exact (diverges_before_branch [2] low high [] [] Hlt). }
    assert (Hexpr_codes : forall child, In child expr_list ->
              exists tail, selector_code (child_selector child) = 1 :: tail).
    { intros child Hin.
      destruct (exprs_children_members at_root (shape_exprs (shape term)) 0 expr_list child Hexprs Hin)
        as (offset & expr & here & _ & Hhere & Hin').
      destruct (expr_children_codes at_root (0 + offset) expr here child Hhere Hin') as (tail & Hcode).
      exists ((0 + offset) :: tail). exact Hcode. }
    apply strongly_sorted_app; [exact Hbefore|apply strongly_sorted_app|].
    - exact (exprs_children_sorted at_root (shape_exprs (shape term)) 0 expr_list Hexprs).
    - exact Hafter.
    - intros first second Hfirst Hsecond.
      destruct (Hexpr_codes first Hfirst) as (tail & Hcode).
      apply field_children_selectors in Hsecond as (offset & role & Hselector & _).
      unfold child_before. rewrite Hcode, Hselector. simpl.
      apply diverges_before_head. lia.
    - intros first second Hfirst Hsecond.
      apply field_children_selectors in Hfirst as (offset & role & Hselector & _).
      unfold child_before. rewrite Hselector. simpl.
      apply in_app_or in Hsecond as [Hsecond|Hsecond].
      + destruct (Hexpr_codes second Hsecond) as (tail & Hcode). rewrite Hcode.
        apply diverges_before_head. lia.
      + apply field_children_selectors in Hsecond as (offset' & role' & Hselector' & _).
        rewrite Hselector'. simpl. apply diverges_before_head. lia.
  Qed.

  (** No two children of a term have the same selector. *)
  Lemma expand_selectors_nodup :
    forall at_root term children,
      expand at_root term = inl children -> NoDup (map child_selector children).
  Proof.
    intros at_root term children Hexpand.
    apply (strongly_sorted_nodup _
             (fun first second => diverges_before (selector_code first) (selector_code second))).
    - intros selector. apply diverges_before_irreflexive.
    - apply strongly_sorted_map. exact (expand_sorted at_root term children Hexpand).
  Qed.

  Lemma expand_index_unique :
    forall at_root term children first second child child',
      expand at_root term = inl children ->
      nth_error children first = Some child ->
      nth_error children second = Some child' ->
      child_selector child = child_selector child' -> first = second.
  Proof.
    intros at_root term children first second child child' Hexpand Hfirst Hsecond Hsame.
    pose proof (expand_selectors_nodup at_root term children Hexpand) as Hnodup.
    rewrite NoDup_nth_error in Hnodup. apply Hnodup.
    - rewrite length_map. apply nth_error_Some. rewrite Hfirst. discriminate.
    - rewrite !nth_error_map, Hfirst, Hsecond. simpl. rewrite Hsame. reflexivity.
  Qed.

  Lemma expand_root_children_held :
    forall term children child,
      expand true term = inl children -> In child children ->
      exists role, child_step child = Held role.
  Proof.
    intros term children child Hexpand Hin. unfold expand in Hexpand.
    destruct (exprs_children true 0 (shape_exprs (shape term))) as [expr_list|error] eqn:Hexprs;
      [|discriminate Hexpand].
    injection Hexpand as <-.
    apply in_app_or in Hin as [Hbefore|Hin]; [|apply in_app_or in Hin as [Hexpr|Hafter]].
    - apply field_children_selectors in Hbefore as (offset & role & _ & Hstep).
      exists role. exact Hstep.
    - destruct (exprs_children_members true (shape_exprs (shape term)) 0 expr_list child Hexprs Hexpr)
        as (offset & expr & here & _ & Hhere & Hin).
      exact (expr_children_root_held (0 + offset) expr here child Hhere Hin).
    - apply field_children_selectors in Hafter as (offset & role & _ & Hstep).
      exists role. exact Hstep.
  Qed.

  (** *** Recognized roots and the size of entered children *)

  (** A child is an installed root when it is synthesized from a reflected
      list, or when its view says so. *)
  Definition child_root (child : Child) : option Fingerprint :=
    match child_step child with
    | Synthesized fingerprint => Some fingerprint
    | Held _ => shape_installed (shape (child_node child))
    end.

  Lemma expand_entered_children_smaller :
    forall at_root term children child,
      expand at_root term = inl children -> In child children -> child_root child = None ->
      size (child_node child) < size term.
  Proof.
    intros at_root term children child Hexpand Hin Hroot. unfold expand in Hexpand.
    destruct (exprs_children at_root 0 (shape_exprs (shape term))) as [expr_list|error] eqn:Hexprs;
      [|discriminate Hexpand].
    injection Hexpand as <-.
    apply in_app_or in Hin as [Hbefore|Hin]; [|apply in_app_or in Hin as [Hexpr|Hafter]].
    - apply field_children_in in Hbefore as (offset & role & node & Hnth & ->). simpl.
      apply (field_smaller term role node). left. eapply nth_error_In. exact Hnth.
    - destruct (exprs_children_members at_root (shape_exprs (shape term)) 0 expr_list child Hexprs Hexpr)
        as (offset & expr & here & Hnth & Hhere & Hin).
      apply nth_error_In in Hnth.
      destruct expr as [fingerprint root|operands|entries|entries cursor]; simpl in Hhere.
      + destruct at_root; injection Hhere as <-; [destruct Hin|].
        destruct Hin as [<-|[]]. discriminate Hroot.
      + injection Hhere as <-.
        apply field_children_in in Hin as (operand & role & node & Hoperand & ->). simpl.
        apply (operand_smaller term operands role node Hnth). eapply nth_error_In. exact Hoperand.
      + destruct (entry_children_members (0 + offset) entries 0 here child Hhere Hin)
          as (entry_offset & entry & Hentry & [(key & Hkey & ->)|(value & Hvalue & ->)]); simpl.
        * apply (decoded_key_smaller term (PathMapExpr entries) entries entry key Hnth eq_refl);
            [eapply nth_error_In; exact Hentry|exact Hkey].
        * apply (entry_value_smaller term (PathMapExpr entries) entries entry value Hnth eq_refl);
            [eapply nth_error_In; exact Hentry|exact Hvalue].
      + destruct (entry_children offset 0 entries) as [entry_list|error] eqn:Hentries;
          [|discriminate Hhere].
        destruct (decode_cursor cursor) as [elements|error] eqn:Hcursor; [|discriminate Hhere].
        injection Hhere as <-. apply in_app_or in Hin as [Hin|Hin].
        * destruct (entry_children_members offset entries 0 entry_list child Hentries Hin)
            as (entry_offset & entry & Hentry & [(key & Hkey & ->)|(value & Hvalue & ->)]); simpl.
          -- apply (decoded_key_smaller term (ZipperExpr entries cursor) entries entry key Hnth eq_refl);
               [eapply nth_error_In; exact Hentry|exact Hkey].
          -- apply (entry_value_smaller term (ZipperExpr entries cursor) entries entry value Hnth eq_refl);
               [eapply nth_error_In; exact Hentry|exact Hvalue].
        * apply element_children_in in Hin as (element_offset & element & Helement & ->). simpl.
          apply decode_cursor_ok in Hcursor as (kind & _ & _ & _ & Hpath).
          apply (cursor_element_smaller term entries cursor elements element Hnth Hpath).
          eapply nth_error_In. exact Helement.
    - apply field_children_in in Hafter as (offset & role & node & Hnth & ->). simpl.
      apply (field_smaller term role node). right. eapply nth_error_In. exact Hnth.
  Qed.

  (** *** Positions and paths *)

  (** [Walk at_root term selectors path steps target]: the numeric [path]
      from [term] names the position [selectors], which holds [target].
      [steps] are the steps that reach it.  The first step uses the root
      mode [at_root]; every later step does not. *)
  Inductive Walk : bool -> Node -> list Selector -> list nat -> list Step -> Node -> Prop :=
  | walk_here : forall at_root term, Walk at_root term [] [] [] term
  | walk_step : forall at_root term children index child selectors path steps target,
      expand at_root term = inl children ->
      nth_error children index = Some child ->
      Walk false (child_node child) selectors path steps target ->
      Walk at_root term (child_selector child :: selectors) (index :: path)
        (child_step child :: steps) target.

  Lemma walk_nil_inv :
    forall at_root term selectors steps target,
      Walk at_root term selectors [] steps target ->
      selectors = [] /\ steps = [] /\ target = term.
  Proof.
    intros at_root term selectors steps target Hwalk.
    remember (@nil nat) as path eqn:Hpath.
    destruct Hwalk as [at_root' term'|at_root' term' children index child selectors' path' steps' target'
                      Hexpand Hnth Hrest].
    - split; [reflexivity|split; reflexivity].
    - discriminate Hpath.
  Qed.

  Lemma walk_cons_inv :
    forall at_root term selectors index path steps target,
      Walk at_root term selectors (index :: path) steps target ->
      exists children child selectors' steps',
        expand at_root term = inl children /\
        nth_error children index = Some child /\
        selectors = child_selector child :: selectors' /\
        steps = child_step child :: steps' /\
        Walk false (child_node child) selectors' path steps' target.
  Proof.
    intros at_root term selectors index path steps target Hwalk.
    remember (index :: path) as full_path eqn:Hfull.
    destruct Hwalk as [at_root' term'|at_root' term' children index' child selectors' path' steps' target'
                      Hexpand Hnth Hrest].
    - discriminate Hfull.
    - injection Hfull as -> ->.
      exists children, child, selectors', steps'.
      split; [exact Hexpand|split; [exact Hnth|split; [reflexivity|split; [reflexivity|exact Hrest]]]].
  Qed.

  (** Design 25 section 2.1, [child_path_functional]: one path names one
      position. *)
  Theorem child_path_functional :
    forall at_root term selectors path steps target selectors' steps' target',
      Walk at_root term selectors path steps target ->
      Walk at_root term selectors' path steps' target' ->
      selectors = selectors' /\ steps = steps' /\ target = target'.
  Proof.
    intros at_root term selectors path steps target selectors' steps' target' Hwalk.
    revert selectors' steps' target'.
    induction Hwalk as [at_root term|at_root term children index child selectors path steps target
                       Hexpand Hnth Hrest IH];
      intros selectors' steps' target' Hother.
    - destruct (walk_nil_inv at_root term selectors' steps' target' Hother) as (-> & -> & ->).
      split; [reflexivity|split; reflexivity].
    - destruct (walk_cons_inv at_root term selectors' index path steps' target' Hother)
        as (children' & child' & tail_selectors & tail_steps & Hexpand' & Hnth' & -> & -> & Hrest').
      rewrite Hexpand in Hexpand'. injection Hexpand' as <-.
      rewrite Hnth in Hnth'. injection Hnth' as <-.
      destruct (IH tail_selectors tail_steps target' Hrest') as (-> & -> & ->).
      split; [reflexivity|split; reflexivity].
  Qed.

  (** Design 25 section 2.1, [child_path_injective]: one position has one
      path, so two different paths name two different positions. *)
  Theorem child_path_injective :
    forall at_root term selectors path steps target path' steps' target',
      Walk at_root term selectors path steps target ->
      Walk at_root term selectors path' steps' target' ->
      path = path' /\ steps = steps' /\ target = target'.
  Proof.
    intros at_root term selectors path steps target path' steps' target' Hwalk.
    revert path' steps' target'.
    induction Hwalk as [at_root term|at_root term children index child selectors path steps target
                       Hexpand Hnth Hrest IH];
      intros path' steps' target' Hother.
    - destruct path' as [|index' path'].
      + destruct (walk_nil_inv at_root term [] steps' target' Hother) as (_ & -> & ->).
        split; [reflexivity|split; reflexivity].
      + destruct (walk_cons_inv at_root term [] index' path' steps' target' Hother)
          as (children' & child' & tail_selectors & tail_steps & _ & _ & Hselectors & _ & _).
        discriminate Hselectors.
    - destruct path' as [|index' path'].
      + destruct (walk_nil_inv at_root term (child_selector child :: selectors) steps' target' Hother)
          as (Hselectors & _ & _).
        discriminate Hselectors.
      + destruct (walk_cons_inv at_root term (child_selector child :: selectors) index' path' steps'
                    target' Hother)
          as (children' & child' & tail_selectors & tail_steps & Hexpand' & Hnth' & Hselectors & -> & Hrest').
        rewrite Hexpand in Hexpand'. injection Hexpand' as <-.
        injection Hselectors as Hhead ->.
        assert (index = index') as <-.
        { exact (expand_index_unique at_root term children index index' child child' Hexpand Hnth Hnth' Hhead). }
        rewrite Hnth in Hnth'. injection Hnth' as <-.
        destruct (IH path' tail_steps target' Hrest') as (-> & -> & ->).
        split; [reflexivity|split; reflexivity].
  Qed.

  (** [resolve] is the model of [term_at_path]: it follows a numeric path
      with the same numbering as the scan.  [inl None] means that an index
      is out of range. *)
  Fixpoint resolve (at_root : bool) (term : Node) (path : list nat)
      : option (list Step * Node) + ScanError :=
    match path with
    | [] => inl (Some ([], term))
    | index :: rest =>
        match expand at_root term with
        | inr error => inr error
        | inl children =>
            match nth_error children index with
            | None => inl None
            | Some child =>
                match resolve false (child_node child) rest with
                | inl (Some (steps, target)) => inl (Some (child_step child :: steps, target))
                | inl None => inl None
                | inr error => inr error
                end
            end
        end
    end.

  Lemma walk_resolves :
    forall at_root term selectors path steps target,
      Walk at_root term selectors path steps target ->
      resolve at_root term path = inl (Some (steps, target)).
  Proof.
    induction 1 as [at_root term|at_root term children index child selectors path steps target
                   Hexpand Hnth Hrest IH]; simpl.
    - reflexivity.
    - rewrite Hexpand, Hnth, IH. reflexivity.
  Qed.

  Lemma resolve_walks :
    forall path at_root term steps target,
      resolve at_root term path = inl (Some (steps, target)) ->
      exists selectors, Walk at_root term selectors path steps target.
  Proof.
    induction path as [|index rest IH]; intros at_root term steps target Hresolve;
      simpl in Hresolve.
    - injection Hresolve as <- <-. exists []. constructor.
    - destruct (expand at_root term) as [children|error] eqn:Hexpand; [|discriminate Hresolve].
      destruct (nth_error children index) as [child|] eqn:Hnth; [|discriminate Hresolve].
      destruct (resolve false (child_node child) rest) as [[[tail_steps reached]|]|error] eqn:Hrest;
        try discriminate Hresolve.
      injection Hresolve as <- <-.
      destruct (IH false (child_node child) tail_steps reached Hrest) as (selectors & Hwalk).
      exists (child_selector child :: selectors).
      econstructor; [exact Hexpand|exact Hnth|exact Hwalk].
  Qed.

  (** *** Classes *)

  Definition step_class (parent : OccurrenceClass) (step : Step) : OccurrenceClass :=
    match step with
    | Held role => role_class role
    | Synthesized _ => parent
    end.

  Fixpoint steps_class (start : OccurrenceClass) (steps : list Step) : OccurrenceClass :=
    match steps with
    | [] => start
    | step :: rest => steps_class (step_class start step) rest
    end.

  (** The role of the innermost held field on a list of steps. *)
  Fixpoint innermost_role (steps : list Step) : option FieldRole :=
    match steps with
    | [] => None
    | step :: rest =>
        match innermost_role rest with
        | Some role => Some role
        | None =>
            match step with
            | Held role => Some role
            | Synthesized _ => None
            end
        end
    end.

  Lemma steps_class_innermost :
    forall steps start,
      steps_class start steps =
        match innermost_role steps with
        | Some role => role_class role
        | None => start
        end.
  Proof.
    induction steps as [|step rest IH]; intros start; simpl; [reflexivity|].
    rewrite IH. destruct (innermost_role rest) as [role|]; [reflexivity|].
    destruct step; reflexivity.
  Qed.

  (** Record 12034: the innermost held field sets the class.  Synthesized
      steps after it do not change the class. *)
  Theorem innermost_field_sets_class :
    forall start front role synthesized,
      Forall (fun step => exists fingerprint, step = Synthesized fingerprint) synthesized ->
      steps_class start (front ++ Held role :: synthesized) = role_class role.
  Proof.
    intros start front role synthesized Hsynthesized.
    rewrite steps_class_innermost.
    assert (Hnone : innermost_role synthesized = None).
    { induction Hsynthesized as [|step rest (fingerprint & ->) Hrest IH]; simpl; [reflexivity|].
      rewrite IH. reflexivity. }
    assert (Hinner : forall prefix, innermost_role (prefix ++ Held role :: synthesized) = Some role).
    { induction prefix as [|step prefix IH]; simpl.
      - rewrite Hnone. reflexivity.
      - rewrite IH. reflexivity. }
    rewrite Hinner. reflexivity.
  Qed.

  Theorem synthesized_steps_keep_class :
    forall start steps,
      Forall (fun step => exists fingerprint, step = Synthesized fingerprint) steps ->
      steps_class start steps = start.
  Proof.
    intros start steps Hsynthesized. revert start.
    induction Hsynthesized as [|step rest (fingerprint & ->) Hrest IH]; intros start; simpl.
    - reflexivity.
    - apply IH.
  Qed.

  Lemma step_class_below_top :
    forall parent step, parent <> TopLevel -> step_class parent step <> TopLevel.
  Proof.
    intros parent step Hparent. destruct step as [role|fingerprint]; simpl.
    - apply role_class_not_top_level.
    - exact Hparent.
  Qed.

  (** *** Maximal roots *)

  (** [MaximalRoot at_root parent term path fingerprint found_class target]:
      [path] leads from [term] through children that are not installed roots
      to an installed root [target] with [fingerprint].  The root is maximal:
      no position between [term] and [target] is an installed root.
      [found_class] is the class of [target] when [term] has class
      [parent]. *)
  Inductive MaximalRoot
      : bool -> OccurrenceClass -> Node -> list nat -> Fingerprint -> OccurrenceClass -> Node -> Prop :=
  | maximal_here : forall at_root parent term children index child fingerprint,
      expand at_root term = inl children ->
      nth_error children index = Some child ->
      child_root child = Some fingerprint ->
      MaximalRoot at_root parent term [index] fingerprint
        (step_class parent (child_step child)) (child_node child)
  | maximal_below : forall at_root parent term children index child path fingerprint found_class target,
      expand at_root term = inl children ->
      nth_error children index = Some child ->
      child_root child = None ->
      MaximalRoot false (step_class parent (child_step child)) (child_node child)
        path fingerprint found_class target ->
      MaximalRoot at_root parent term (index :: path) fingerprint found_class target.

  Lemma maximal_root_walk :
    forall at_root parent term path fingerprint found_class target,
      MaximalRoot at_root parent term path fingerprint found_class target ->
      exists selectors steps,
        Walk at_root term selectors path steps target /\ found_class = steps_class parent steps.
  Proof.
    induction 1 as [at_root parent term children index child fingerprint Hexpand Hnth Hroot
                   |at_root parent term children index child path fingerprint found_class target
                    Hexpand Hnth Hroot Hmaximal IH].
    - exists [child_selector child], [child_step child]. split.
      + econstructor; [exact Hexpand|exact Hnth|constructor].
      + reflexivity.
    - destruct IH as (selectors & steps & Hwalk & Hclass).
      exists (child_selector child :: selectors), (child_step child :: steps). split.
      + econstructor; [exact Hexpand|exact Hnth|exact Hwalk].
      + exact Hclass.
  Qed.

  Lemma maximal_root_keeps_below_top :
    forall at_root parent term path fingerprint found_class target,
      MaximalRoot at_root parent term path fingerprint found_class target ->
      parent <> TopLevel -> found_class <> TopLevel.
  Proof.
    induction 1 as [at_root parent term children index child fingerprint Hexpand Hnth Hroot
                   |at_root parent term children index child path fingerprint found_class target
                    Hexpand Hnth Hroot Hmaximal IH]; intros Hparent.
    - apply step_class_below_top. exact Hparent.
    - apply IH. apply step_class_below_top. exact Hparent.
  Qed.

  Lemma maximal_root_from_root_class :
    forall parent term path fingerprint found_class target,
      MaximalRoot true parent term path fingerprint found_class target ->
      found_class <> TopLevel.
  Proof.
    intros parent term path fingerprint found_class target Hmaximal.
    inversion Hmaximal as [at_root' parent' term' children index child fingerprint' Hexpand Hnth Hroot
                          |at_root' parent' term' children index child path' fingerprint' found_class' target'
                           Hexpand Hnth Hroot Hbelow]; subst.
    - destruct (expand_root_children_held term children child Hexpand (nth_error_In _ _ Hnth))
        as (role & Hstep).
      rewrite Hstep. apply role_class_not_top_level.
    - destruct (expand_root_children_held term children child Hexpand (nth_error_In _ _ Hnth))
        as (role & Hstep).
      rewrite Hstep in Hbelow.
      exact (maximal_root_keeps_below_top _ _ _ _ _ _ _ Hbelow (role_class_not_top_level role)).
  Qed.

  (** [Descends at_root parent term path mode reached_class reached]: the
      scan from [term] enters [reached] along [path], through children that
      are not installed roots, and expands it in [mode]. *)
  Inductive Descends
      : bool -> OccurrenceClass -> Node -> list nat -> bool -> OccurrenceClass -> Node -> Prop :=
  | descends_here : forall at_root parent term, Descends at_root parent term [] at_root parent term
  | descends_down : forall at_root parent term children index child path mode reached_class reached,
      expand at_root term = inl children ->
      nth_error children index = Some child ->
      child_root child = None ->
      Descends false (step_class parent (child_step child)) (child_node child)
        path mode reached_class reached ->
      Descends at_root parent term (index :: path) mode reached_class reached.

  Lemma maximal_root_from_descent :
    forall at_root parent term path mode reached_class reached,
      Descends at_root parent term path mode reached_class reached ->
      forall children index child fingerprint,
        expand mode reached = inl children ->
        nth_error children index = Some child ->
        child_root child = Some fingerprint ->
        MaximalRoot at_root parent term (path ++ [index]) fingerprint
          (step_class reached_class (child_step child)) (child_node child).
  Proof.
    induction 1 as [at_root parent term
                   |at_root parent term children' index' child' path mode reached_class reached
                    Hexpand' Hnth' Hroot' Hdescends IH];
      intros children index child fingerprint Hexpand Hnth Hroot; simpl.
    - eapply maximal_here; eassumption.
    - eapply maximal_below; [exact Hexpand'|exact Hnth'|exact Hroot'|].
      eapply IH; eassumption.
  Qed.

  (** *** The scan *)

  Record Occurrence := mkOccurrence {
    occurrence_locator : Locator;
    occurrence_fingerprint : Fingerprint;
    occurrence_class : OccurrenceClass;
    occurrence_term : Node
  }.

  (** Visit one child at index [index] under [prefix]: report an installed
      root, or enter the child. *)
  Definition scan_child
      (recurse : OccurrenceClass -> list nat -> Node -> list Occurrence + ScanError)
      (parent : OccurrenceClass) (prefix : list nat) (index : nat) (child : Child)
      : list Occurrence + ScanError :=
    match child_root child with
    | Some fingerprint =>
        inl [mkOccurrence (AtPath (prefix ++ [index])) fingerprint
               (step_class parent (child_step child)) (child_node child)]
    | None => recurse (step_class parent (child_step child)) (prefix ++ [index]) (child_node child)
    end.

  (** Visit the children in order.  The first error refuses the whole
      list. *)
  Fixpoint scan_children
      (visit : nat -> Child -> list Occurrence + ScanError) (index : nat) (children : list Child)
      : list Occurrence + ScanError :=
    match children with
    | [] => inl []
    | child :: rest =>
        match visit index child with
        | inr error => inr error
        | inl here =>
            match scan_children visit (S index) rest with
            | inr error => inr error
            | inl more => inl (here ++ more)
            end
        end
    end.

  (** The scan below one term.  Each level uses one unit of fuel. *)
  Fixpoint scan_node (fuel : nat) (at_root : bool) (parent : OccurrenceClass)
      (prefix : list nat) (term : Node) : list Occurrence + ScanError :=
    match fuel with
    | 0 => inr FuelExhausted
    | S rest =>
        match expand at_root term with
        | inr error => inr error
        | inl children => scan_children (scan_child (scan_node rest false) parent prefix) 0 children
        end
    end.

  Fixpoint top_level_exprs (index : nat) (exprs : list Expr) : list Occurrence :=
    match exprs with
    | [] => []
    | ReflectedExpr fingerprint root :: rest =>
        mkOccurrence (AtExpr index) fingerprint TopLevel root :: top_level_exprs (S index) rest
    | _ :: rest => top_level_exprs (S index) rest
    end.

  (** The scan of a lookahead subject.  An installed subject is one
      occurrence at the empty path.  Otherwise the scan reports each
      reflected expression slot of the root, then every maximal root below
      the root. *)
  Definition scan_subject (fuel : nat) (subject : Node) : list Occurrence + ScanError :=
    match shape_installed (shape subject) with
    | Some fingerprint => inl [mkOccurrence (AtPath []) fingerprint TopLevel subject]
    | None =>
        match scan_node fuel true TopLevel [] subject with
        | inr error => inr error
        | inl nested => inl (top_level_exprs 0 (shape_exprs (shape subject)) ++ nested)
        end
    end.

  (** The occurrences of a subject, stated without the scan. *)
  Inductive SubjectOccurrence (subject : Node) : Occurrence -> Prop :=
  | subject_is_root : forall fingerprint,
      shape_installed (shape subject) = Some fingerprint ->
      SubjectOccurrence subject (mkOccurrence (AtPath []) fingerprint TopLevel subject)
  | subject_top_level_expr : forall index fingerprint root,
      shape_installed (shape subject) = None ->
      nth_error (shape_exprs (shape subject)) index = Some (ReflectedExpr fingerprint root) ->
      SubjectOccurrence subject (mkOccurrence (AtExpr index) fingerprint TopLevel root)
  | subject_nested : forall path fingerprint found_class target,
      shape_installed (shape subject) = None ->
      MaximalRoot true TopLevel subject path fingerprint found_class target ->
      SubjectOccurrence subject (mkOccurrence (AtPath path) fingerprint found_class target).

  (** The terms that the scan of [subject] expands. *)
  Definition ScanVisits (subject : Node) (path : list nat) (mode : bool) (term : Node) : Prop :=
    shape_installed (shape subject) = None /\
    exists reached_class, Descends true TopLevel subject path mode reached_class term.

  (** *** Lemmas on [scan_children] *)

  Lemma scan_children_ok :
    forall visit children start found,
      scan_children visit start children = inl found ->
      forall offset child, nth_error children offset = Some child ->
        exists here, visit (start + offset) child = inl here /\
                     (forall occurrence, In occurrence here -> In occurrence found).
  Proof.
    intros visit children.
    induction children as [|first rest IH]; intros start found Hscan offset child Hnth.
    - destruct offset; discriminate Hnth.
    - simpl in Hscan.
      destruct (visit start first) as [here|error] eqn:Hvisit; [|discriminate Hscan].
      destruct (scan_children visit (S start) rest) as [more|error] eqn:Hrest; [|discriminate Hscan].
      injection Hscan as <-.
      destruct offset as [|offset]; simpl in Hnth.
      + injection Hnth as <-. exists here. rewrite Nat.add_0_r. split; [exact Hvisit|].
        intros occurrence Hin. apply in_or_app. left. exact Hin.
      + destruct (IH (S start) more Hrest offset child Hnth) as (here' & Hvisit' & Hsub).
        exists here'. replace (start + S offset) with (S start + offset) by lia.
        split; [exact Hvisit'|].
        intros occurrence Hin. apply in_or_app. right. apply Hsub. exact Hin.
  Qed.

  Lemma scan_children_members :
    forall visit children start found occurrence,
      scan_children visit start children = inl found -> In occurrence found ->
      exists offset child here,
        nth_error children offset = Some child /\
        visit (start + offset) child = inl here /\
        In occurrence here.
  Proof.
    intros visit children.
    induction children as [|first rest IH]; intros start found occurrence Hscan Hin;
      simpl in Hscan.
    - injection Hscan as <-. destruct Hin.
    - destruct (visit start first) as [here|error] eqn:Hvisit; [|discriminate Hscan].
      destruct (scan_children visit (S start) rest) as [more|error] eqn:Hrest; [|discriminate Hscan].
      injection Hscan as <-. apply in_app_or in Hin as [Hin|Hin].
      + exists 0, first, here. rewrite Nat.add_0_r.
        split; [reflexivity|split; [exact Hvisit|exact Hin]].
      + destruct (IH (S start) more occurrence Hrest Hin) as (offset & child & here' & Hnth & Hv & Hin').
        exists (S offset), child, here'.
        replace (start + S offset) with (S start + offset) by lia.
        split; [exact Hnth|split; [exact Hv|exact Hin']].
  Qed.

  Lemma scan_children_error :
    forall visit children start error,
      scan_children visit start children = inr error ->
      exists offset child,
        nth_error children offset = Some child /\ visit (start + offset) child = inr error.
  Proof.
    intros visit children.
    induction children as [|first rest IH]; intros start error Hscan; simpl in Hscan.
    - discriminate Hscan.
    - destruct (visit start first) as [here|inner] eqn:Hvisit.
      + destruct (scan_children visit (S start) rest) as [more|inner] eqn:Hrest;
          [discriminate Hscan|].
        injection Hscan as <-.
        destruct (IH (S start) inner Hrest) as (offset & child & Hnth & Hv).
        exists (S offset), child. split; [exact Hnth|].
        replace (start + S offset) with (S start + offset) by lia. exact Hv.
      + injection Hscan as <-. exists 0, first. split; [reflexivity|].
        rewrite Nat.add_0_r. exact Hvisit.
  Qed.

  Lemma scan_children_all_ok :
    forall visit children start,
      (forall offset child, nth_error children offset = Some child ->
         exists here, visit (start + offset) child = inl here) ->
      exists found, scan_children visit start children = inl found.
  Proof.
    intros visit children.
    induction children as [|first rest IH]; intros start Hall; simpl.
    - eexists. reflexivity.
    - destruct (Hall 0 first eq_refl) as (here & Hhere).
      rewrite Nat.add_0_r in Hhere. rewrite Hhere.
      destruct (IH (S start)) as (more & Hmore).
      { intros offset child Hnth.
        replace (S start + offset) with (start + S offset) by lia.
        apply (Hall (S offset)). exact Hnth. }
      rewrite Hmore. eexists. reflexivity.
  Qed.

  Lemma scan_children_ext :
    forall visit other children start found,
      scan_children visit start children = inl found ->
      (forall offset child here, nth_error children offset = Some child ->
         visit (start + offset) child = inl here -> other (start + offset) child = inl here) ->
      scan_children other start children = inl found.
  Proof.
    intros visit other children.
    induction children as [|first rest IH]; intros start found Hscan Hsame; simpl in Hscan |- *.
    - exact Hscan.
    - destruct (visit start first) as [here|error] eqn:Hvisit; [|discriminate Hscan].
      destruct (scan_children visit (S start) rest) as [more|error] eqn:Hrest; [|discriminate Hscan].
      pose proof (Hsame 0 first here eq_refl) as Hother.
      rewrite Nat.add_0_r in Hother. rewrite (Hother Hvisit).
      rewrite (IH (S start) more Hrest).
      + exact Hscan.
      + intros offset child here' Hnth Hv.
        replace (S start + offset) with (start + S offset) in * by lia.
        apply (Hsame (S offset) child here' Hnth Hv).
  Qed.

  Lemma scan_children_sorted :
    forall (R : Occurrence -> Occurrence -> Prop) visit children start found,
      scan_children visit start children = inl found ->
      (forall offset child here, nth_error children offset = Some child ->
         visit (start + offset) child = inl here -> StronglySorted R here) ->
      (forall low high low_child high_child low_here high_here first second,
         low < high ->
         nth_error children low = Some low_child ->
         nth_error children high = Some high_child ->
         visit (start + low) low_child = inl low_here ->
         visit (start + high) high_child = inl high_here ->
         In first low_here -> In second high_here -> R first second) ->
      StronglySorted R found.
  Proof.
    intros R visit children.
    induction children as [|head rest IH]; intros start found Hscan Heach Hcross; simpl in Hscan.
    - injection Hscan as <-. constructor.
    - destruct (visit start head) as [here|error] eqn:Hvisit; [|discriminate Hscan].
      destruct (scan_children visit (S start) rest) as [more|error] eqn:Hrest; [|discriminate Hscan].
      injection Hscan as <-. apply strongly_sorted_app.
      + apply (Heach 0 head here eq_refl). rewrite Nat.add_0_r. exact Hvisit.
      + apply (IH (S start) more Hrest).
        * intros offset child here' Hnth Hv.
          apply (Heach (S offset) child here' Hnth).
          replace (start + S offset) with (S start + offset) by lia. exact Hv.
        * intros low high low_child high_child low_here high_here first second
                 Hlt Hlow Hhigh Hvlow Hvhigh Hfirst Hsecond.
          apply (Hcross (S low) (S high) low_child high_child low_here high_here first second);
            [lia|exact Hlow|exact Hhigh| | |exact Hfirst|exact Hsecond].
          -- replace (start + S low) with (S start + low) by lia. exact Hvlow.
          -- replace (start + S high) with (S start + high) by lia. exact Hvhigh.
      + intros first second Hfirst Hsecond.
        destruct (scan_children_members visit rest (S start) more second Hrest Hsecond)
          as (offset & child & here' & Hnth & Hv & Hin).
        apply (Hcross 0 (S offset) head child here here' first second);
          [lia|reflexivity|exact Hnth| | |exact Hfirst|exact Hin].
        -- rewrite Nat.add_0_r. exact Hvisit.
        -- replace (start + S offset) with (S start + offset) by lia. exact Hv.
  Qed.

  (** *** Laws of [scan_node] *)

  Lemma scan_node_sound :
    forall fuel at_root parent prefix term found occurrence,
      scan_node fuel at_root parent prefix term = inl found -> In occurrence found ->
      exists path fingerprint found_class target,
        occurrence = mkOccurrence (AtPath (prefix ++ path)) fingerprint found_class target /\
        MaximalRoot at_root parent term path fingerprint found_class target.
  Proof.
    induction fuel as [|fuel IH]; intros at_root parent prefix term found occurrence Hscan Hin;
      simpl in Hscan; [discriminate Hscan|].
    destruct (expand at_root term) as [children|error] eqn:Hexpand; [|discriminate Hscan].
    destruct (scan_children_members _ children 0 found occurrence Hscan Hin)
      as (offset & child & here & Hnth & Hvisit & Hhere).
    rewrite Nat.add_0_l in Hvisit. unfold scan_child in Hvisit.
    destruct (child_root child) as [fingerprint|] eqn:Hroot.
    - injection Hvisit as <-. destruct Hhere as [<-|[]].
      exists [offset], fingerprint, (step_class parent (child_step child)), (child_node child).
      split; [reflexivity|].
      eapply maximal_here; eassumption.
    - destruct (IH false (step_class parent (child_step child)) (prefix ++ [offset]) (child_node child)
                  here occurrence Hvisit Hhere)
        as (path & fingerprint & found_class & target & -> & Hmaximal).
      exists (offset :: path), fingerprint, found_class, target. split.
      + rewrite <- app_assoc. reflexivity.
      + eapply maximal_below; eassumption.
  Qed.

  Lemma scan_node_complete :
    forall at_root parent term path fingerprint found_class target,
      MaximalRoot at_root parent term path fingerprint found_class target ->
      forall fuel prefix found,
        scan_node fuel at_root parent prefix term = inl found ->
        In (mkOccurrence (AtPath (prefix ++ path)) fingerprint found_class target) found.
  Proof.
    induction 1 as [at_root parent term children index child fingerprint Hexpand Hnth Hroot
                   |at_root parent term children index child path fingerprint found_class target
                    Hexpand Hnth Hroot Hmaximal IH];
      intros fuel prefix found Hscan;
      (destruct fuel as [|fuel]; simpl in Hscan; [discriminate Hscan|]);
      rewrite Hexpand in Hscan;
      destruct (scan_children_ok _ children 0 found Hscan index child Hnth) as (here & Hvisit & Hsub);
      rewrite Nat.add_0_l in Hvisit; unfold scan_child in Hvisit; rewrite Hroot in Hvisit.
    - injection Hvisit as <-. apply Hsub. left. reflexivity.
    - apply Hsub.
      replace (prefix ++ index :: path) with ((prefix ++ [index]) ++ path)
        by (rewrite <- app_assoc; reflexivity).
      exact (IH fuel (prefix ++ [index]) here Hvisit).
  Qed.

  Lemma scan_child_paths :
    forall fuel parent prefix index child here occurrence,
      scan_child (scan_node fuel false) parent prefix index child = inl here ->
      In occurrence here ->
      exists rest, occurrence_locator occurrence = AtPath (prefix ++ index :: rest).
  Proof.
    intros fuel parent prefix index child here occurrence Hvisit Hin.
    unfold scan_child in Hvisit.
    destruct (child_root child) as [fingerprint|].
    - injection Hvisit as <-. destruct Hin as [<-|[]]. exists []. reflexivity.
    - destruct (scan_node_sound fuel false (step_class parent (child_step child)) (prefix ++ [index])
                  (child_node child) here occurrence Hvisit Hin)
        as (path & fingerprint & found_class & target & -> & _).
      exists path. simpl. rewrite <- app_assoc. reflexivity.
  Qed.

  Definition path_before (first second : Occurrence) : Prop :=
    locator_before (occurrence_locator first) (occurrence_locator second) /\
    exists low high, occurrence_locator first = AtPath low /\ occurrence_locator second = AtPath high.

  Lemma scan_node_sorted :
    forall fuel at_root parent prefix term found,
      scan_node fuel at_root parent prefix term = inl found -> StronglySorted path_before found.
  Proof.
    induction fuel as [|fuel IH]; intros at_root parent prefix term found Hscan;
      simpl in Hscan; [discriminate Hscan|].
    destruct (expand at_root term) as [children|error]; [|discriminate Hscan].
    apply (scan_children_sorted path_before _ children 0 found Hscan).
    - intros offset child here _ Hvisit. unfold scan_child in Hvisit.
      destruct (child_root child) as [fingerprint|].
      + injection Hvisit as <-. repeat constructor.
      + exact (IH false _ _ _ here Hvisit).
    - intros low high low_child high_child low_here high_here first second
             Hlt _ _ Hvlow Hvhigh Hfirst Hsecond.
      destruct (scan_child_paths fuel parent prefix (0 + low) low_child low_here first Hvlow Hfirst)
        as (low_rest & Hlow_path).
      destruct (scan_child_paths fuel parent prefix (0 + high) high_child high_here second Hvhigh Hsecond)
        as (high_rest & Hhigh_path).
      unfold path_before. rewrite Hlow_path, Hhigh_path. simpl. split.
      + apply diverges_before_branch. exact Hlt.
      + eexists. eexists. split; reflexivity.
  Qed.

  Lemma scan_node_expands_descents :
    forall at_root parent term path mode reached_class reached,
      Descends at_root parent term path mode reached_class reached ->
      forall fuel prefix found,
        scan_node fuel at_root parent prefix term = inl found ->
        exists children, expand mode reached = inl children.
  Proof.
    induction 1 as [at_root parent term
                   |at_root parent term children index child path mode reached_class reached
                    Hexpand Hnth Hroot Hdescends IH];
      intros fuel prefix found Hscan;
      (destruct fuel as [|fuel]; simpl in Hscan; [discriminate Hscan|]).
    - destruct (expand at_root term) as [children|error]; [|discriminate Hscan].
      eexists. reflexivity.
    - rewrite Hexpand in Hscan.
      destruct (scan_children_ok _ children 0 found Hscan index child Hnth) as (here & Hvisit & _).
      rewrite Nat.add_0_l in Hvisit. unfold scan_child in Hvisit. rewrite Hroot in Hvisit.
      exact (IH fuel (prefix ++ [index]) here Hvisit).
  Qed.

  Lemma scan_node_fuel_sufficient :
    forall fuel at_root parent prefix term,
      size term < fuel -> scan_node fuel at_root parent prefix term <> inr FuelExhausted.
  Proof.
    induction fuel as [|fuel IH]; intros at_root parent prefix term Hsize Hscan; [lia|].
    simpl in Hscan.
    destruct (expand at_root term) as [children|error] eqn:Hexpand.
    - destruct (scan_children_error _ children 0 FuelExhausted Hscan) as (offset & child & Hnth & Hvisit).
      rewrite Nat.add_0_l in Hvisit. unfold scan_child in Hvisit.
      destruct (child_root child) as [fingerprint|] eqn:Hroot; [discriminate Hvisit|].
      pose proof (expand_entered_children_smaller at_root term children child Hexpand
                    (nth_error_In _ _ Hnth) Hroot) as Hsmaller.
      apply (IH false (step_class parent (child_step child)) (prefix ++ [offset]) (child_node child));
        [lia|exact Hvisit].
    - injection Hscan as Herror.
      exact (expand_error_is_codec at_root term error Hexpand Herror).
  Qed.

  Lemma scan_node_total :
    forall fuel at_root parent prefix term,
      (forall path mode reached_class reached,
         Descends at_root parent term path mode reached_class reached ->
         exists children, expand mode reached = inl children) ->
      size term < fuel ->
      exists found, scan_node fuel at_root parent prefix term = inl found.
  Proof.
    induction fuel as [|fuel IH]; intros at_root parent prefix term Hexpands Hsize; [lia|].
    simpl.
    destruct (Hexpands [] at_root parent term (descends_here at_root parent term)) as (children & Hexpand).
    rewrite Hexpand.
    apply scan_children_all_ok. intros offset child Hnth.
    rewrite Nat.add_0_l. unfold scan_child.
    destruct (child_root child) as [fingerprint|] eqn:Hroot; [eexists; reflexivity|].
    apply IH.
    - intros path mode reached_class reached Hdescends.
      apply (Hexpands (offset :: path) mode reached_class reached).
      eapply descends_down; eassumption.
    - pose proof (expand_entered_children_smaller at_root term children child Hexpand
                    (nth_error_In _ _ Hnth) Hroot). lia.
  Qed.

  Lemma scan_node_only_fuel_error :
    forall fuel at_root parent prefix term error,
      (forall path mode reached_class reached,
         Descends at_root parent term path mode reached_class reached ->
         exists children, expand mode reached = inl children) ->
      scan_node fuel at_root parent prefix term = inr error -> error = FuelExhausted.
  Proof.
    induction fuel as [|fuel IH]; intros at_root parent prefix term error Hexpands Hscan;
      simpl in Hscan.
    - injection Hscan as <-. reflexivity.
    - destruct (Hexpands [] at_root parent term (descends_here at_root parent term)) as (children & Hexpand).
      rewrite Hexpand in Hscan.
      destruct (scan_children_error _ children 0 error Hscan) as (offset & child & Hnth & Hvisit).
      rewrite Nat.add_0_l in Hvisit. unfold scan_child in Hvisit.
      destruct (child_root child) as [fingerprint|] eqn:Hroot; [discriminate Hvisit|].
      apply (IH false (step_class parent (child_step child)) (prefix ++ [offset]) (child_node child));
        [|exact Hvisit].
      intros path mode reached_class reached Hdescends.
      apply (Hexpands (offset :: path) mode reached_class reached).
      eapply descends_down; eassumption.
  Qed.

  Lemma scan_node_fuel_stable :
    forall fuel more at_root parent prefix term found,
      scan_node fuel at_root parent prefix term = inl found -> fuel <= more ->
      scan_node more at_root parent prefix term = inl found.
  Proof.
    induction fuel as [|fuel IH]; intros more at_root parent prefix term found Hscan Hle;
      simpl in Hscan; [discriminate Hscan|].
    destruct more as [|more]; [lia|]. simpl.
    destruct (expand at_root term) as [children|error]; [|discriminate Hscan].
    apply (scan_children_ext _ _ children 0 found Hscan).
    intros offset child here _ Hvisit. unfold scan_child in Hvisit |- *.
    destruct (child_root child) as [fingerprint|]; [exact Hvisit|].
    apply (IH more). exact Hvisit. lia.
  Qed.

  (** *** Lemmas on [top_level_exprs] *)

  Lemma top_level_exprs_in :
    forall exprs index occurrence,
      In occurrence (top_level_exprs index exprs) <->
      exists offset fingerprint root,
        nth_error exprs offset = Some (ReflectedExpr fingerprint root) /\
        occurrence = mkOccurrence (AtExpr (index + offset)) fingerprint TopLevel root.
  Proof.
    induction exprs as [|expr rest IH]; intros index occurrence; simpl.
    - split; [intros []|].
      intros (offset & fingerprint & root & Hnth & _). destruct offset; discriminate Hnth.
    - destruct expr as [fingerprint root|operands|entries|entries cursor]; simpl.
      + split.
        * intros [<-|Hin].
          -- exists 0, fingerprint, root. rewrite Nat.add_0_r. split; reflexivity.
          -- apply IH in Hin as (offset & fingerprint' & root' & Hnth & ->).
             exists (S offset), fingerprint', root'. split; [exact Hnth|].
             replace (index + S offset) with (S index + offset) by lia. reflexivity.
        * intros (offset & fingerprint' & root' & Hnth & ->).
          destruct offset as [|offset]; simpl in Hnth.
          -- injection Hnth as <- <-. left. rewrite Nat.add_0_r. reflexivity.
          -- right. apply IH. exists offset, fingerprint', root'. split; [exact Hnth|].
             replace (index + S offset) with (S index + offset) by lia. reflexivity.
      + split.
        * intros Hin. apply IH in Hin as (offset & fingerprint & root & Hnth & ->).
          exists (S offset), fingerprint, root. split; [exact Hnth|].
          replace (index + S offset) with (S index + offset) by lia. reflexivity.
        * intros (offset & fingerprint & root & Hnth & ->).
          destruct offset as [|offset]; simpl in Hnth; [discriminate Hnth|].
          apply IH. exists offset, fingerprint, root. split; [exact Hnth|].
          replace (index + S offset) with (S index + offset) by lia. reflexivity.
      + split.
        * intros Hin. apply IH in Hin as (offset & fingerprint & root & Hnth & ->).
          exists (S offset), fingerprint, root. split; [exact Hnth|].
          replace (index + S offset) with (S index + offset) by lia. reflexivity.
        * intros (offset & fingerprint & root & Hnth & ->).
          destruct offset as [|offset]; simpl in Hnth; [discriminate Hnth|].
          apply IH. exists offset, fingerprint, root. split; [exact Hnth|].
          replace (index + S offset) with (S index + offset) by lia. reflexivity.
      + split.
        * intros Hin. apply IH in Hin as (offset & fingerprint & root & Hnth & ->).
          exists (S offset), fingerprint, root. split; [exact Hnth|].
          replace (index + S offset) with (S index + offset) by lia. reflexivity.
        * intros (offset & fingerprint & root & Hnth & ->).
          destruct offset as [|offset]; simpl in Hnth; [discriminate Hnth|].
          apply IH. exists offset, fingerprint, root. split; [exact Hnth|].
          replace (index + S offset) with (S index + offset) by lia. reflexivity.
  Qed.

  Lemma top_level_exprs_sorted :
    forall exprs index,
      StronglySorted (fun first second =>
                        locator_before (occurrence_locator first) (occurrence_locator second))
        (top_level_exprs index exprs).
  Proof.
    induction exprs as [|expr rest IH]; intros index; simpl; [constructor|].
    destruct expr as [fingerprint root|operands|entries|entries cursor]; [|apply IH..].
    constructor; [apply IH|].
    apply Forall_forall. intros second Hsecond.
    apply top_level_exprs_in in Hsecond as (offset & fingerprint' & root' & _ & ->).
    simpl. lia.
  Qed.

  (** ** Laws of the subject scan *)

  (** Design 25 section 2.1, [scan_sound]: every reported occurrence is an
      occurrence of the subject. *)
  Theorem scan_sound :
    forall fuel subject found occurrence,
      scan_subject fuel subject = inl found -> In occurrence found ->
      SubjectOccurrence subject occurrence.
  Proof.
    intros fuel subject found occurrence Hscan Hin. unfold scan_subject in Hscan.
    destruct (shape_installed (shape subject)) as [fingerprint|] eqn:Hinstalled.
    - injection Hscan as <-. destruct Hin as [<-|[]].
      apply subject_is_root. exact Hinstalled.
    - destruct (scan_node fuel true TopLevel [] subject) as [nested|error] eqn:Hnested;
        [|discriminate Hscan].
      injection Hscan as <-. apply in_app_or in Hin as [Htop|Hnest].
      + apply top_level_exprs_in in Htop as (offset & fingerprint & root & Hnth & ->).
        apply subject_top_level_expr; [exact Hinstalled|exact Hnth].
      + destruct (scan_node_sound fuel true TopLevel [] subject nested occurrence Hnested Hnest)
          as (path & fingerprint & found_class & target & -> & Hmaximal).
        apply subject_nested; [exact Hinstalled|exact Hmaximal].
  Qed.

  (** Design 25 section 2.1, [scan_complete]: a scan that succeeds reports
      every occurrence of the subject, including the installed roots in
      keys, values, cursor elements and synthesized children. *)
  Theorem scan_complete :
    forall fuel subject found occurrence,
      scan_subject fuel subject = inl found -> SubjectOccurrence subject occurrence ->
      In occurrence found.
  Proof.
    intros fuel subject found occurrence Hscan Hoccurrence. unfold scan_subject in Hscan.
    destruct Hoccurrence as [fingerprint Hinstalled
                            |index fingerprint root Hinstalled Hnth
                            |path fingerprint found_class target Hinstalled Hmaximal].
    - rewrite Hinstalled in Hscan. injection Hscan as <-. left. reflexivity.
    - rewrite Hinstalled in Hscan.
      destruct (scan_node fuel true TopLevel [] subject) as [nested|error]; [|discriminate Hscan].
      injection Hscan as <-. apply in_or_app. left. apply top_level_exprs_in.
      exists index, fingerprint, root. split; [exact Hnth|reflexivity].
    - rewrite Hinstalled in Hscan.
      destruct (scan_node fuel true TopLevel [] subject) as [nested|error] eqn:Hnested;
        [|discriminate Hscan].
      injection Hscan as <-. apply in_or_app. right.
      exact (scan_node_complete true TopLevel subject path fingerprint found_class target Hmaximal
               fuel [] nested Hnested).
  Qed.

  (** Design 25 section 2.1, [scan_strictly_sorted]: the reported locators
      increase strictly: expression slots of the root in slot order, then
      child paths that diverge in increasing order. *)
  Theorem scan_strictly_sorted :
    forall fuel subject found,
      scan_subject fuel subject = inl found ->
      StronglySorted (fun first second =>
                        locator_before (occurrence_locator first) (occurrence_locator second))
        found.
  Proof.
    intros fuel subject found Hscan. unfold scan_subject in Hscan.
    destruct (shape_installed (shape subject)) as [fingerprint|].
    - injection Hscan as <-. repeat constructor.
    - destruct (scan_node fuel true TopLevel [] subject) as [nested|error] eqn:Hnested;
        [|discriminate Hscan].
      injection Hscan as <-. apply strongly_sorted_app.
      + apply top_level_exprs_sorted.
      + apply (strongly_sorted_weaken _ path_before).
        * intros first second (Hbefore & _). exact Hbefore.
        * exact (scan_node_sorted fuel true TopLevel [] subject nested Hnested).
      + intros first second Hfirst Hsecond.
        apply top_level_exprs_in in Hfirst as (offset & fingerprint & root & _ & ->).
        destruct (scan_node_sound fuel true TopLevel [] subject nested second Hnested Hsecond)
          as (path & fingerprint' & found_class & target & -> & _).
        exact I.
  Qed.

  Definition occurrence_paths (found : list Occurrence) : list (list nat) :=
    flat_map (fun occurrence => locator_paths (occurrence_locator occurrence)) found.

  Lemma scan_paths_diverge :
    forall fuel subject found,
      scan_subject fuel subject = inl found ->
      StronglySorted diverges_before (occurrence_paths found).
  Proof.
    intros fuel subject found Hscan.
    apply (strongly_sorted_flat_map _ _
             (fun first second => locator_before (occurrence_locator first) (occurrence_locator second))).
    - exact (scan_strictly_sorted fuel subject found Hscan).
    - intros occurrence _. destruct (occurrence_locator occurrence); simpl; repeat constructor.
    - intros first second low high Hbefore Hlow Hhigh.
      destruct (occurrence_locator first) as [first_index|first_path];
        destruct (occurrence_locator second) as [second_index|second_path];
        simpl in Hlow, Hhigh, Hbefore; try contradiction.
      destruct Hlow as [<-|[]]. destruct Hhigh as [<-|[]]. exact Hbefore.
  Qed.

  (** The Rust debug assertion of the scanner: each reported path is
      smaller than the next one in the order of [Vec<u32>]. *)
  Theorem scan_paths_strictly_increasing :
    forall fuel subject found,
      scan_subject fuel subject = inl found ->
      Sorted lex_lt (occurrence_paths found) /\ StronglySorted lex_lt (occurrence_paths found).
  Proof.
    intros fuel subject found Hscan.
    assert (Hsorted : StronglySorted lex_lt (occurrence_paths found)).
    { apply (strongly_sorted_weaken _ diverges_before).
      - exact diverges_before_lex_lt.
      - exact (scan_paths_diverge fuel subject found Hscan). }
    split; [apply StronglySorted_Sorted|]; exact Hsorted.
  Qed.

  (** Design 25 section 2.1, [scan_prefix_free]: no reported path is a
      prefix of another reported path. *)
  Theorem scan_prefix_free :
    forall fuel subject found first second first_path second_path,
      scan_subject fuel subject = inl found ->
      first <> second ->
      nth_error (occurrence_paths found) first = Some first_path ->
      nth_error (occurrence_paths found) second = Some second_path ->
      ~ is_prefix first_path second_path.
  Proof.
    intros fuel subject found first second first_path second_path Hscan Hdifferent Hfirst Hsecond.
    pose proof (scan_paths_diverge fuel subject found Hscan) as Hsorted.
    assert (first < second \/ second < first) as [Hlt|Hlt] by lia.
    - apply (diverges_before_not_prefix first_path second_path).
      exact (strongly_sorted_nth _ _ _ first second first_path second_path Hsorted Hlt Hfirst Hsecond).
    - apply (diverges_before_not_prefix second_path first_path).
      exact (strongly_sorted_nth _ _ _ second first second_path first_path Hsorted Hlt Hsecond Hfirst).
  Qed.

  (** [term_at_path] agrees with the scan: each reported path resolves to
      the reported term, and the class is the class of the steps. *)
  Theorem scan_term_at_path :
    forall fuel subject found occurrence path,
      scan_subject fuel subject = inl found -> In occurrence found ->
      occurrence_locator occurrence = AtPath path ->
      exists steps,
        resolve true subject path = inl (Some (steps, occurrence_term occurrence)) /\
        occurrence_class occurrence = steps_class TopLevel steps.
  Proof.
    intros fuel subject found occurrence path Hscan Hin Hlocator.
    pose proof (scan_sound fuel subject found occurrence Hscan Hin) as Hoccurrence.
    destruct Hoccurrence as [fingerprint Hinstalled
                            |index fingerprint root Hinstalled Hnth
                            |path' fingerprint found_class target Hinstalled Hmaximal];
      simpl in Hlocator |- *.
    - injection Hlocator as <-. exists []. split; reflexivity.
    - discriminate Hlocator.
    - injection Hlocator as <-.
      destruct (maximal_root_walk true TopLevel subject path' fingerprint found_class target Hmaximal)
        as (selectors & steps & Hwalk & Hclass).
      exists steps. split; [exact (walk_resolves true subject selectors path' steps target Hwalk)|exact Hclass].
  Qed.

  (** ** Classes of reported occurrences (record 12034) *)

  (** The class of a reported occurrence at a child path is the role of the
      innermost held field on its walk.  A walk without a held field is the
      empty walk of the root, with class [TopLevel]. *)
  Theorem occurrence_class_is_innermost_field :
    forall fuel subject found occurrence path,
      scan_subject fuel subject = inl found -> In occurrence found ->
      occurrence_locator occurrence = AtPath path ->
      exists selectors steps,
        Walk true subject selectors path steps (occurrence_term occurrence) /\
        occurrence_class occurrence =
          match innermost_role steps with
          | Some role => role_class role
          | None => TopLevel
          end.
  Proof.
    intros fuel subject found occurrence path Hscan Hin Hlocator.
    destruct (scan_term_at_path fuel subject found occurrence path Hscan Hin Hlocator)
      as (steps & Hresolve & Hclass).
    destruct (resolve_walks path true subject steps (occurrence_term occurrence) Hresolve)
      as (selectors & Hwalk).
    exists selectors, steps. split; [exact Hwalk|].
    rewrite Hclass. apply steps_class_innermost.
  Qed.

  (** [TopLevel] is the class of the subject root and of the expression slots
      of the root, and of nothing else. *)
  Theorem occurrence_class_top_level_iff :
    forall fuel subject found occurrence,
      scan_subject fuel subject = inl found -> In occurrence found ->
      (occurrence_class occurrence = TopLevel <->
       occurrence_locator occurrence = AtPath [] \/
       exists index, occurrence_locator occurrence = AtExpr index).
  Proof.
    intros fuel subject found occurrence Hscan Hin.
    pose proof (scan_sound fuel subject found occurrence Hscan Hin) as Hoccurrence.
    destruct Hoccurrence as [fingerprint Hinstalled
                            |index fingerprint root Hinstalled Hnth
                            |path fingerprint found_class target Hinstalled Hmaximal]; simpl.
    - split; [intros _; left; reflexivity|intros _; reflexivity].
    - split; [intros _; right; exists index; reflexivity|intros _; reflexivity].
    - split.
      + intros Hclass. exfalso.
        exact (maximal_root_from_root_class TopLevel subject path fingerprint found_class target
                 Hmaximal Hclass).
      + intros [Hpath|(index & Hexpr)].
        * injection Hpath as ->. inversion Hmaximal.
        * discriminate Hexpr.
  Qed.

  (** Keys, values and cursor elements are data fields. *)
  Lemma data_selectors_hold_data :
    forall at_root term selector step node,
      selected at_root term selector = Some (step, node) ->
      (exists expr_index entry_index,
         selector = SelectKey expr_index entry_index \/
         selector = SelectValue expr_index entry_index \/
         selector = SelectCursorElement expr_index entry_index) ->
      step = Held DataField.
  Proof.
    intros at_root term selector step node Hselected (expr_index & entry_index & [ -> | [ -> | -> ] ]);
      simpl in Hselected.
    - destruct (nth_error (shape_exprs (shape term)) expr_index) as [expr|]; [|discriminate Hselected].
      destruct (entries_of expr) as [entries|]; [|discriminate Hselected].
      destruct (nth_error entries entry_index) as [entry|]; [|discriminate Hselected].
      destruct (decode (entry_key entry)) as [key|]; [|discriminate Hselected].
      injection Hselected as <- _. reflexivity.
    - destruct (nth_error (shape_exprs (shape term)) expr_index) as [expr|]; [|discriminate Hselected].
      destruct (entries_of expr) as [entries|]; [|discriminate Hselected].
      destruct (nth_error entries entry_index) as [entry|]; [|discriminate Hselected].
      destruct (entry_value entry) as [value|]; [|discriminate Hselected].
      injection Hselected as <- _. reflexivity.
    - destruct (nth_error (shape_exprs (shape term)) expr_index)
        as [[fingerprint root|operands|entries|entries cursor]|]; try discriminate Hselected.
      destruct (decode_cursor cursor) as [elements|error]; [|discriminate Hselected].
      destruct (nth_error elements entry_index) as [element|]; [|discriminate Hselected].
      injection Hselected as <- _. reflexivity.
  Qed.

  (** An installed root in a key, a value or a cursor element of a visited
      term is reported with class [Data]. *)
  Theorem data_field_root_reported :
    forall fuel subject found path mode reached_class reached children index child fingerprint,
      scan_subject fuel subject = inl found ->
      shape_installed (shape subject) = None ->
      Descends true TopLevel subject path mode reached_class reached ->
      expand mode reached = inl children ->
      nth_error children index = Some child ->
      child_root child = Some fingerprint ->
      (exists expr_index entry_index,
         child_selector child = SelectKey expr_index entry_index \/
         child_selector child = SelectValue expr_index entry_index \/
         child_selector child = SelectCursorElement expr_index entry_index) ->
      In (mkOccurrence (AtPath (path ++ [index])) fingerprint Data (child_node child)) found.
  Proof.
    intros fuel subject found path mode reached_class reached children index child fingerprint
           Hscan Hinstalled Hdescends Hexpand Hnth Hroot Hdata.
    assert (Hstep : child_step child = Held DataField).
    { apply (data_selectors_hold_data mode reached (child_selector child) (child_step child)
               (child_node child)); [|exact Hdata].
      apply (expand_sound mode reached children child Hexpand).
      eapply nth_error_In. exact Hnth. }
    pose proof (maximal_root_from_descent true TopLevel subject path mode reached_class reached
                  Hdescends children index child fingerprint Hexpand Hnth Hroot) as Hmaximal.
    rewrite Hstep in Hmaximal. simpl in Hmaximal.
    apply (scan_complete fuel subject found _ Hscan).
    apply subject_nested; [exact Hinstalled|exact Hmaximal].
  Qed.

  (** ** Malformed input refuses the whole scan *)

  (** Design 25 section 2.1, [malformed_refuses_whole_scan]: when a term
      that the scan visits does not expand, the scan returns an error and no
      roster, for every fuel. *)
  Theorem malformed_refuses_whole_scan :
    forall subject path mode term error fuel,
      ScanVisits subject path mode term ->
      expand mode term = inr error ->
      exists failure, scan_subject fuel subject = inr failure.
  Proof.
    intros subject path mode term error fuel (Hinstalled & reached_class & Hdescends) Hexpand.
    unfold scan_subject. rewrite Hinstalled.
    destruct (scan_node fuel true TopLevel [] subject) as [nested|failure] eqn:Hnested.
    - destruct (scan_node_expands_descents true TopLevel subject path mode reached_class term
                  Hdescends fuel [] nested Hnested) as (children & Hok).
      rewrite Hexpand in Hok. discriminate Hok.
    - exists failure. reflexivity.
  Qed.

  Lemma expand_ok_expr :
    forall at_root term children expr_index expr,
      expand at_root term = inl children ->
      nth_error (shape_exprs (shape term)) expr_index = Some expr ->
      exists here, expr_children at_root expr_index expr = inl here.
  Proof.
    intros at_root term children expr_index expr Hexpand Hexpr_at. unfold expand in Hexpand.
    destruct (exprs_children at_root 0 (shape_exprs (shape term))) as [expr_list|error] eqn:Hexprs;
      [|discriminate Hexpand].
    destruct (exprs_children_each at_root (shape_exprs (shape term)) 0 expr_list expr_index expr
                Hexprs Hexpr_at) as (here & Hhere & _).
    exists here. exact Hhere.
  Qed.

  Lemma expr_children_ok_entries :
    forall at_root expr_index expr here entries,
      expr_children at_root expr_index expr = inl here ->
      entries_of expr = Some entries ->
      exists entry_list, entry_children expr_index 0 entries = inl entry_list.
  Proof.
    intros at_root expr_index expr here entries Hexpr Hentries_of.
    destruct expr as [fingerprint root|operands|entries'|entries' cursor];
      simpl in Hentries_of; try discriminate Hentries_of;
      injection Hentries_of as ->; simpl in Hexpr.
    - exists here. exact Hexpr.
    - destruct (entry_children expr_index 0 entries) as [entry_list|error]; [|discriminate Hexpr].
      exists entry_list. reflexivity.
  Qed.

  Lemma expr_children_ok_cursor :
    forall at_root expr_index entries cursor here,
      expr_children at_root expr_index (ZipperExpr entries cursor) = inl here ->
      exists elements, decode_cursor cursor = inl elements.
  Proof.
    intros at_root expr_index entries cursor here Hexpr. simpl in Hexpr.
    destruct (entry_children expr_index 0 entries) as [entry_list|error]; [|discriminate Hexpr].
    destruct (decode_cursor cursor) as [elements|error]; [|discriminate Hexpr].
    exists elements. reflexivity.
  Qed.

  Corollary undecodable_key_refuses_scan :
    forall subject path mode term expr_index expr entries entry fuel,
      ScanVisits subject path mode term ->
      nth_error (shape_exprs (shape term)) expr_index = Some expr ->
      entries_of expr = Some entries -> In entry entries ->
      decode (entry_key entry) = None ->
      exists failure, scan_subject fuel subject = inr failure.
  Proof.
    intros subject path mode term expr_index expr entries entry fuel Hvisits Hexpr_at Hentries_of
           Hentry Hkey.
    destruct (expand mode term) as [children|error] eqn:Hexpand.
    - exfalso.
      destruct (expand_ok_expr mode term children expr_index expr Hexpand Hexpr_at) as (here & Hhere).
      destruct (expr_children_ok_entries mode expr_index expr here entries Hhere Hentries_of)
        as (entry_list & Hentries).
      destruct (entry_children_keys_decode expr_index entries 0 entry_list entry Hentries Hentry)
        as (key & Hdecoded).
      rewrite Hkey in Hdecoded. discriminate Hdecoded.
    - exact (malformed_refuses_whole_scan subject path mode term error fuel Hvisits Hexpand).
  Qed.

  Lemma zipper_cursor_decodes :
    forall mode term children expr_index entries cursor,
      expand mode term = inl children ->
      nth_error (shape_exprs (shape term)) expr_index = Some (ZipperExpr entries cursor) ->
      exists kind elements,
        cursor_kind_of (cursor_wire cursor) = Some kind /\
        (cursor_is_bare kind = true -> length (cursor_segments cursor) = 1) /\
        forallb segment_well_formed (cursor_segments cursor) = true /\
        decode_cursor_path (cursor_segments cursor) = Some elements.
  Proof.
    intros mode term children expr_index entries cursor Hexpand Hexpr_at.
    destruct (expand_ok_expr mode term children expr_index (ZipperExpr entries cursor) Hexpand Hexpr_at)
      as (here & Hhere).
    destruct (expr_children_ok_cursor mode expr_index entries cursor here Hhere) as (elements & Hcursor).
    apply decode_cursor_ok in Hcursor as (kind & Hkind & Hbare & Hsegments & Hpath).
    exists kind, elements. split; [exact Hkind|split; [exact Hbare|split; [exact Hsegments|exact Hpath]]].
  Qed.

  Corollary unknown_cursor_kind_refuses_scan :
    forall subject path mode term expr_index entries cursor fuel,
      ScanVisits subject path mode term ->
      nth_error (shape_exprs (shape term)) expr_index = Some (ZipperExpr entries cursor) ->
      cursor_kind_of (cursor_wire cursor) = None ->
      exists failure, scan_subject fuel subject = inr failure.
  Proof.
    intros subject path mode term expr_index entries cursor fuel Hvisits Hexpr_at Hkind.
    destruct (expand mode term) as [children|error] eqn:Hexpand.
    - exfalso.
      destruct (zipper_cursor_decodes mode term children expr_index entries cursor Hexpand Hexpr_at)
        as (kind & elements & Hkind' & _ & _ & _).
      rewrite Hkind in Hkind'. discriminate Hkind'.
    - exact (malformed_refuses_whole_scan subject path mode term error fuel Hvisits Hexpand).
  Qed.

  Corollary bare_cursor_arity_refuses_scan :
    forall subject path mode term expr_index entries cursor kind fuel,
      ScanVisits subject path mode term ->
      nth_error (shape_exprs (shape term)) expr_index = Some (ZipperExpr entries cursor) ->
      cursor_kind_of (cursor_wire cursor) = Some kind ->
      cursor_is_bare kind = true ->
      length (cursor_segments cursor) <> 1 ->
      exists failure, scan_subject fuel subject = inr failure.
  Proof.
    intros subject path mode term expr_index entries cursor kind fuel Hvisits Hexpr_at Hkind Hbare
           Hlength.
    destruct (expand mode term) as [children|error] eqn:Hexpand.
    - exfalso.
      destruct (zipper_cursor_decodes mode term children expr_index entries cursor Hexpand Hexpr_at)
        as (kind' & elements & Hkind' & Hbare' & _ & _).
      rewrite Hkind in Hkind'. injection Hkind' as <-.
      exact (Hlength (Hbare' Hbare)).
    - exact (malformed_refuses_whole_scan subject path mode term error fuel Hvisits Hexpand).
  Qed.

  Corollary malformed_segment_refuses_scan :
    forall subject path mode term expr_index entries cursor segment fuel,
      ScanVisits subject path mode term ->
      nth_error (shape_exprs (shape term)) expr_index = Some (ZipperExpr entries cursor) ->
      In segment (cursor_segments cursor) ->
      segment_well_formed segment = false ->
      exists failure, scan_subject fuel subject = inr failure.
  Proof.
    intros subject path mode term expr_index entries cursor segment fuel Hvisits Hexpr_at Hin Hbad.
    destruct (expand mode term) as [children|error] eqn:Hexpand.
    - exfalso.
      destruct (zipper_cursor_decodes mode term children expr_index entries cursor Hexpand Hexpr_at)
        as (kind & elements & _ & _ & Hsegments & _).
      rewrite forallb_forall in Hsegments.
      rewrite (Hsegments segment Hin) in Hbad. discriminate Hbad.
    - exact (malformed_refuses_whole_scan subject path mode term error fuel Hvisits Hexpand).
  Qed.

  Corollary undecodable_cursor_path_refuses_scan :
    forall subject path mode term expr_index entries cursor fuel,
      ScanVisits subject path mode term ->
      nth_error (shape_exprs (shape term)) expr_index = Some (ZipperExpr entries cursor) ->
      decode_cursor_path (cursor_segments cursor) = None ->
      exists failure, scan_subject fuel subject = inr failure.
  Proof.
    intros subject path mode term expr_index entries cursor fuel Hvisits Hexpr_at Hpath.
    destruct (expand mode term) as [children|error] eqn:Hexpand.
    - exfalso.
      destruct (zipper_cursor_decodes mode term children expr_index entries cursor Hexpand Hexpr_at)
        as (kind & elements & _ & _ & _ & Hpath').
      rewrite Hpath in Hpath'. discriminate Hpath'.
    - exact (malformed_refuses_whole_scan subject path mode term error fuel Hvisits Hexpand).
  Qed.

  (** ** Encoded subjects *)

  (** A cursor that the encoder wrote. *)
  Definition EncodedCursor (cursor : Cursor) : Prop :=
    exists kind elements,
      cursor_wire cursor = cursor_kind_wire kind /\
      cursor_segments cursor = encode_cursor_path elements /\
      (cursor_is_bare kind = true -> length elements = 1).

  (** A term whose keys and cursors the encoder wrote. *)
  Definition EncodedNode (term : Node) : Prop :=
    (forall expr entries entry,
       In expr (shape_exprs (shape term)) -> entries_of expr = Some entries -> In entry entries ->
       exists key, entry_key entry = encode key) /\
    (forall entries cursor,
       In (ZipperExpr entries cursor) (shape_exprs (shape term)) -> EncodedCursor cursor).

  Lemma encoded_cursor_decodes :
    forall cursor, EncodedCursor cursor -> exists elements, decode_cursor cursor = inl elements.
  Proof.
    intros cursor (kind & elements & Hwire & Hsegments & Hbare).
    exists elements. apply decode_cursor_ok. exists kind.
    split; [rewrite Hwire; apply cursor_kind_roundtrip|].
    split; [intros Hbare_kind; rewrite Hsegments, encoded_segment_count; exact (Hbare Hbare_kind)|].
    split; rewrite Hsegments; [apply encoded_segments_well_formed|apply cursor_path_roundtrip].
  Qed.

  Lemma encoded_node_expands :
    forall at_root term, EncodedNode term -> exists children, expand at_root term = inl children.
  Proof.
    intros at_root term (Hkeys & Hcursors). unfold expand.
    destruct (exprs_children_all_ok at_root (shape_exprs (shape term)) 0) as (expr_list & Hexprs).
    - intros offset expr Hnth. apply nth_error_In in Hnth.
      destruct expr as [fingerprint root|operands|entries|entries cursor]; simpl.
      + destruct at_root; eexists; reflexivity.
      + eexists. reflexivity.
      + apply entry_children_all_ok. intros entry Hentry.
        destruct (Hkeys (PathMapExpr entries) entries entry Hnth eq_refl Hentry) as (key & Hkey).
        exists key. rewrite Hkey. apply decode_encode.
      + destruct (entry_children_all_ok offset entries 0) as (entry_list & Hentries).
        { intros entry Hentry.
          destruct (Hkeys (ZipperExpr entries cursor) entries entry Hnth eq_refl Hentry) as (key & Hkey).
          exists key. rewrite Hkey. apply decode_encode. }
        rewrite Hentries.
        destruct (encoded_cursor_decodes cursor (Hcursors entries cursor Hnth)) as (elements & Hcursor).
        rewrite Hcursor. eexists. reflexivity.
    - rewrite Hexprs. eexists. reflexivity.
  Qed.

  (** Design 25 section 2.1, [encoded_subject_scan_total]: if the encoder
      wrote every key and cursor of every visited term, no codec error
      occurs for any fuel, and enough fuel gives a roster. *)
  Theorem encoded_subject_scan_total :
    forall subject fuel,
      (forall path mode term, ScanVisits subject path mode term -> EncodedNode term) ->
      size subject < fuel ->
      exists found, scan_subject fuel subject = inl found.
  Proof.
    intros subject fuel Hencoded Hfuel. unfold scan_subject.
    destruct (shape_installed (shape subject)) as [fingerprint|] eqn:Hinstalled;
      [eexists; reflexivity|].
    destruct (scan_node_total fuel true TopLevel [] subject) as (nested & Hnested).
    - intros path mode reached_class reached Hdescends.
      apply (encoded_node_expands mode reached). apply (Hencoded path mode reached).
      split; [exact Hinstalled|]. exists reached_class. exact Hdescends.
    - exact Hfuel.
    - rewrite Hnested. eexists. reflexivity.
  Qed.

  Theorem encoded_subject_no_codec_error :
    forall subject fuel error,
      (forall path mode term, ScanVisits subject path mode term -> EncodedNode term) ->
      scan_subject fuel subject = inr error -> error = FuelExhausted.
  Proof.
    intros subject fuel error Hencoded Hscan. unfold scan_subject in Hscan.
    destruct (shape_installed (shape subject)) as [fingerprint|] eqn:Hinstalled;
      [discriminate Hscan|].
    destruct (scan_node fuel true TopLevel [] subject) as [nested|inner] eqn:Hnested;
      [discriminate Hscan|].
    injection Hscan as <-.
    apply (scan_node_only_fuel_error fuel true TopLevel [] subject inner); [|exact Hnested].
    intros path mode reached_class reached Hdescends.
    apply (encoded_node_expands mode reached). apply (Hencoded path mode reached).
    split; [exact Hinstalled|]. exists reached_class. exact Hdescends.
  Qed.

  (** ** Fuel *)

  (** Design 25 section 2.1, [scan_fuel_sufficient]: fuel above the size of
      the subject never runs out. *)
  Theorem scan_fuel_sufficient :
    forall subject fuel, size subject < fuel -> scan_subject fuel subject <> inr FuelExhausted.
  Proof.
    intros subject fuel Hfuel Hscan. unfold scan_subject in Hscan.
    destruct (shape_installed (shape subject)); [discriminate Hscan|].
    destruct (scan_node fuel true TopLevel [] subject) as [nested|error] eqn:Hnested;
      [discriminate Hscan|].
    injection Hscan as ->.
    exact (scan_node_fuel_sufficient fuel true TopLevel [] subject Hfuel Hnested).
  Qed.

  Theorem scan_fuel_stable :
    forall subject fuel more found,
      scan_subject fuel subject = inl found -> fuel <= more ->
      scan_subject more subject = inl found.
  Proof.
    intros subject fuel more found Hscan Hle. unfold scan_subject in Hscan |- *.
    destruct (shape_installed (shape subject)); [exact Hscan|].
    destruct (scan_node fuel true TopLevel [] subject) as [nested|error] eqn:Hnested;
      [|discriminate Hscan].
    rewrite (scan_node_fuel_stable fuel more true TopLevel [] subject nested Hnested Hle).
    exact Hscan.
  Qed.

  (** Exhaustion is a refusal: a scan returns either the one complete
      roster or an error.  Two scans that both succeed return the same
      roster, whatever their fuel. *)
  Theorem exhausted_scan_never_partial :
    forall subject fuel other found found',
      scan_subject fuel subject = inl found ->
      scan_subject other subject = inl found' ->
      found = found'.
  Proof.
    intros subject fuel other found found' Hfirst Hsecond.
    assert (fuel <= other \/ other <= fuel) as [Hle|Hle] by lia.
    - rewrite (scan_fuel_stable subject fuel other found Hfirst Hle) in Hsecond.
      injection Hsecond as <-. reflexivity.
    - rewrite (scan_fuel_stable subject other fuel found' Hsecond Hle) in Hfirst.
      injection Hfirst as <-. reflexivity.
  Qed.

  (** ** Canonical keys *)

  (** Two key byte strings that decode to the same term are equal, so the
      distinct keys of one PathMap decode to distinct terms. *)
  Theorem decoded_key_injective :
    forall first second key,
      decode first = Some key -> decode second = Some key -> first = second.
  Proof.
    intros first second key Hfirst Hsecond.
    rewrite <- (encode_decode first key Hfirst), <- (encode_decode second key Hsecond).
    reflexivity.
  Qed.
End OccurrencePaths.

Print Assumptions selector_code_injective.
Print Assumptions diverges_before_lex_lt.
Print Assumptions diverges_before_not_prefix.
Print Assumptions expand_sound.
Print Assumptions expand_complete.
Print Assumptions expand_selectors_nodup.
Print Assumptions child_path_functional.
Print Assumptions child_path_injective.
Print Assumptions walk_resolves.
Print Assumptions resolve_walks.
Print Assumptions innermost_field_sets_class.
Print Assumptions synthesized_steps_keep_class.
Print Assumptions scan_sound.
Print Assumptions scan_complete.
Print Assumptions scan_strictly_sorted.
Print Assumptions scan_paths_strictly_increasing.
Print Assumptions scan_prefix_free.
Print Assumptions scan_term_at_path.
Print Assumptions occurrence_class_is_innermost_field.
Print Assumptions occurrence_class_top_level_iff.
Print Assumptions data_field_root_reported.
Print Assumptions malformed_refuses_whole_scan.
Print Assumptions undecodable_key_refuses_scan.
Print Assumptions unknown_cursor_kind_refuses_scan.
Print Assumptions bare_cursor_arity_refuses_scan.
Print Assumptions malformed_segment_refuses_scan.
Print Assumptions undecodable_cursor_path_refuses_scan.
Print Assumptions encoded_subject_scan_total.
Print Assumptions encoded_subject_no_codec_error.
Print Assumptions scan_fuel_sufficient.
Print Assumptions scan_fuel_stable.
Print Assumptions exhausted_scan_never_partial.
Print Assumptions decoded_key_injective.
