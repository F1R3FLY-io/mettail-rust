From Stdlib Require Import List String ZArith.
Import ListNotations.

Module CompleteStoredPayloadRecords.

Inductive Tag :=
| TGuest
| THole
| TPieceText
| TPieceHole
| TRange
| TBounds
| TSelectorFree
| TSelectorBound
| TRows
| TAbsent
| TPresent
| TRelationQuery
| TQuantified
| TAcMatch
| TAnd
| TOr
| TNot
| TImplies
| TTop
| TForAll
| TExists
| TDomainNamed
| TDomainBounded
| TDomainEnumerated
| TArgVar
| TArgInt
| TArgString.

Section LocalRecord.
Context {R : Type}.

Inductive Field :=
| Reference (value : R)
| Text (value : string)
| Unsigned (value : nat)
| Signed (value : Z)
| Boolean (value : bool).

Inductive PayloadRecord :=
| Guest (selector : R) (selector_name : string) (category : string) (open_src : string) (body_src : string) (holes : R) (pieces : R) (close_src : string) (bounds : R) (position : nat)
| Hole (id : nat) (name : string) (category : R) (range : R)
| PieceText (text : string) (range : R)
| PieceHole (id : nat) (range : R)
| Range (start : nat) (finish : nat)
| Bounds (source_bytes : nat) (body_bytes : nat) (piece_count : nat) (hole_declarations : nat) (hole_occurrences : nat)
| SelectorFree (identity : nat) (pretty : R)
| SelectorBound (depth : nat) (slot : nat) (pretty : R)
| Rows (rows : list R)
| Absent
| Present (value : R)
| RelationQuery (name : string) (args : R) (negated : bool)
| Quantified (quantifier : R) (var : string) (domain : R) (body : R)
| AcMatch (bag : R) (elements : R) (rest : R)
| And (left_value : R) (right_value : R)
| Or (left_value : R) (right_value : R)
| Not (body : R)
| Implies (left_value : R) (right_value : R)
| Top
| ForAll
| Exists
| DomainNamed (name : string)
| DomainBounded (bound : nat)
| DomainEnumerated (args : R)
| ArgVar (name : string)
| ArgInt (value : Z)
| ArgString (value : string).

Definition Wire := (Tag * list Field)%type.

Fixpoint references (fields : list Field) : option (list R) :=
  match fields with
  | [] => Some []
  | Reference value :: rest =>
      match references rest with Some tail => Some (value :: tail) | None => None end
  | _ => None
  end.

Definition encode (value : PayloadRecord) : Wire :=
  match value with
  | Guest selector selector_name category open_src body_src holes pieces close_src bounds position => (TGuest, [Reference selector; Text selector_name; Text category; Text open_src; Text body_src; Reference holes; Reference pieces; Text close_src; Reference bounds; Unsigned position])
  | Hole id name category range => (THole, [Unsigned id; Text name; Reference category; Reference range])
  | PieceText text range => (TPieceText, [Text text; Reference range])
  | PieceHole id range => (TPieceHole, [Unsigned id; Reference range])
  | Range start finish => (TRange, [Unsigned start; Unsigned finish])
  | Bounds source_bytes body_bytes piece_count hole_declarations hole_occurrences => (TBounds, [Unsigned source_bytes; Unsigned body_bytes; Unsigned piece_count; Unsigned hole_declarations; Unsigned hole_occurrences])
  | SelectorFree identity pretty => (TSelectorFree, [Unsigned identity; Reference pretty])
  | SelectorBound depth slot pretty => (TSelectorBound, [Unsigned depth; Unsigned slot; Reference pretty])
  | Rows rows => (TRows, map Reference rows)
  | Absent => (TAbsent, [])
  | Present value => (TPresent, [Reference value])
  | RelationQuery name args negated => (TRelationQuery, [Text name; Reference args; Boolean negated])
  | Quantified quantifier var domain body => (TQuantified, [Reference quantifier; Text var; Reference domain; Reference body])
  | AcMatch bag elements rest => (TAcMatch, [Reference bag; Reference elements; Reference rest])
  | And left_value right_value => (TAnd, [Reference left_value; Reference right_value])
  | Or left_value right_value => (TOr, [Reference left_value; Reference right_value])
  | Not body => (TNot, [Reference body])
  | Implies left_value right_value => (TImplies, [Reference left_value; Reference right_value])
  | Top => (TTop, [])
  | ForAll => (TForAll, [])
  | Exists => (TExists, [])
  | DomainNamed name => (TDomainNamed, [Text name])
  | DomainBounded bound => (TDomainBounded, [Unsigned bound])
  | DomainEnumerated args => (TDomainEnumerated, [Reference args])
  | ArgVar name => (TArgVar, [Text name])
  | ArgInt value => (TArgInt, [Signed value])
  | ArgString value => (TArgString, [Text value])
  end.

Definition decode (wire : Wire) : option PayloadRecord :=
  match wire with
  | (TGuest, [Reference selector; Text selector_name; Text category; Text open_src; Text body_src; Reference holes; Reference pieces; Text close_src; Reference bounds; Unsigned position]) => Some (Guest selector selector_name category open_src body_src holes pieces close_src bounds position)
  | (THole, [Unsigned id; Text name; Reference category; Reference range]) => Some (Hole id name category range)
  | (TPieceText, [Text text; Reference range]) => Some (PieceText text range)
  | (TPieceHole, [Unsigned id; Reference range]) => Some (PieceHole id range)
  | (TRange, [Unsigned start; Unsigned finish]) => Some (Range start finish)
  | (TBounds, [Unsigned source_bytes; Unsigned body_bytes; Unsigned piece_count; Unsigned hole_declarations; Unsigned hole_occurrences]) => Some (Bounds source_bytes body_bytes piece_count hole_declarations hole_occurrences)
  | (TSelectorFree, [Unsigned identity; Reference pretty]) => Some (SelectorFree identity pretty)
  | (TSelectorBound, [Unsigned depth; Unsigned slot; Reference pretty]) => Some (SelectorBound depth slot pretty)
  | (TRows, fields) => option_map Rows (references fields)
  | (TAbsent, []) => Some (Absent)
  | (TPresent, [Reference value]) => Some (Present value)
  | (TRelationQuery, [Text name; Reference args; Boolean negated]) => Some (RelationQuery name args negated)
  | (TQuantified, [Reference quantifier; Text var; Reference domain; Reference body]) => Some (Quantified quantifier var domain body)
  | (TAcMatch, [Reference bag; Reference elements; Reference rest]) => Some (AcMatch bag elements rest)
  | (TAnd, [Reference left_value; Reference right_value]) => Some (And left_value right_value)
  | (TOr, [Reference left_value; Reference right_value]) => Some (Or left_value right_value)
  | (TNot, [Reference body]) => Some (Not body)
  | (TImplies, [Reference left_value; Reference right_value]) => Some (Implies left_value right_value)
  | (TTop, []) => Some (Top)
  | (TForAll, []) => Some (ForAll)
  | (TExists, []) => Some (Exists)
  | (TDomainNamed, [Text name]) => Some (DomainNamed name)
  | (TDomainBounded, [Unsigned bound]) => Some (DomainBounded bound)
  | (TDomainEnumerated, [Reference args]) => Some (DomainEnumerated args)
  | (TArgVar, [Text name]) => Some (ArgVar name)
  | (TArgInt, [Signed value]) => Some (ArgInt value)
  | (TArgString, [Text value]) => Some (ArgString value)
  | _ => None
  end.

Lemma references_encoded : forall rows, references (map Reference rows) = Some rows.
Proof. induction rows; cbn; [reflexivity | now rewrite IHrows]. Qed.

Lemma references_decoded : forall fields rows,
  references fields = Some rows -> map Reference rows = fields.
Proof.
  induction fields as [|field rest IH]; intros rows H.
  - inversion H; reflexivity.
  - destruct field; cbn in H; try discriminate.
    destruct (references rest) as [tail|] eqn:E; try discriminate.
    inversion H; subst. cbn. now rewrite (IH tail eq_refl).
Qed.

Theorem local_record_round_trip : forall value, decode (encode value) = Some value.
Proof.
  destruct value; cbn; try reflexivity.
  now rewrite references_encoded.
Qed.

Theorem accepted_record_retains_exact_fields : forall wire value,
  decode wire = Some value -> encode value = wire.
Proof.
  intros [tag fields] value H. destruct tag; cbn [decode] in H.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - destruct (references fields) as [rows|] eqn:E; cbn in H; try discriminate.
    inversion H; subst. cbn [encode]. now rewrite (references_decoded fields rows E).
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
  - repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x; cbn in H; try discriminate
    end.
    inversion H; subst; reflexivity.
Qed.

End LocalRecord.

Record SourceRange := range { range_start : nat; range_end : nat }.
Record SourceHole := hole {
  hole_id : nat;
  hole_name : string;
  hole_category : option string;
  hole_first_occurrence : SourceRange
}.
Inductive SourcePiece :=
| SourceText (text : string) (range : SourceRange)
| SourceHoleRef (id : nat) (range : SourceRange).
Record SourceBounds := bounds {
  source_bytes : nat;
  body_bytes : nat;
  piece_count : nat;
  hole_declarations : nat;
  hole_occurrences : nat
}.
Inductive SelectorObservation :=
| FreeSelector (identity : nat) (pretty : option string)
| BoundSelector (depth slot : nat) (pretty : option string).
Record GuestCapture := capture {
  capture_selector_name : string;
  capture_category : string;
  capture_open_src : string;
  capture_body_src : string;
  capture_holes : list SourceHole;
  capture_pieces : list SourcePiece;
  capture_close_src : string;
  capture_position : nat
}.
Record GuestObservation := guest {
  guest_selector : SelectorObservation;
  guest_capture : GuestCapture;
  guest_bounds : SourceBounds
}.
Inductive GuestChild :=
| GSelector (value : SelectorObservation)
| GHoles (value : list SourceHole)
| GPieces (value : list SourcePiece)
| GBounds (value : SourceBounds).
Definition observe_guest (value : GuestObservation) : @PayloadRecord GuestChild :=
  let source := guest_capture value in
  Guest (GSelector (guest_selector value))
    (capture_selector_name source) (capture_category source)
    (capture_open_src source) (capture_body_src source)
    (GHoles (capture_holes source)) (GPieces (capture_pieces source))
    (capture_close_src source) (GBounds (guest_bounds value)) (capture_position source).
Definition restore_guest (value : @PayloadRecord GuestChild) : option GuestObservation :=
  match value with
  | Guest (GSelector selector) selector_name category open_src body_src
      (GHoles holes) (GPieces pieces) close_src (GBounds retained_bounds) position =>
      Some (guest selector
        (capture selector_name category open_src body_src holes pieces close_src position)
        retained_bounds)
  | _ => None
  end.
Theorem guest_source_observation_round_trip : forall value,
  (match decode (encode (observe_guest value)) with Some record => restore_guest record | None => None end) = Some value.
Proof.
  intros [selector [selector_name category open_src body_src holes pieces close_src position] retained_bounds].
  rewrite local_record_round_trip. reflexivity.
Qed.

Inductive SourceQuantifier := SourceForAll | SourceExists.
Inductive SourceArg :=
| SourceVar (name : string)
| SourceInt (value : Z)
| SourceString (value : string).
Inductive SourceDomain :=
| SourceNamed (name : string)
| SourceBounded (bound : nat)
| SourceEnumerated (args : list SourceArg).
Inductive SourcePredicate :=
| SourceRelationQuery (name : string) (args : list SourceArg) (negated : bool)
| SourceQuantified (quantifier : SourceQuantifier) (var : string)
    (domain : option SourceDomain) (body : SourcePredicate)
| SourceAcMatch (bag : SourceArg) (elements : list SourceArg) (rest : option string)
| SourceAnd (left_value right_value : SourcePredicate)
| SourceOr (left_value right_value : SourcePredicate)
| SourceNot (body : SourcePredicate)
| SourceImplies (left_value right_value : SourcePredicate)
| SourceTop.
Inductive PredicateChild :=
| PArgs (value : list SourceArg)
| PQuantifier (value : SourceQuantifier)
| PDomain (value : option SourceDomain)
| PBody (value : SourcePredicate)
| PArg (value : SourceArg)
| PRest (value : option string).
Definition observe_predicate (value : SourcePredicate) : @PayloadRecord PredicateChild :=
  match value with
  | SourceRelationQuery name args negated => RelationQuery name (PArgs args) negated
  | SourceQuantified quantifier var domain body =>
      Quantified (PQuantifier quantifier) var (PDomain domain) (PBody body)
  | SourceAcMatch bag elements rest => AcMatch (PArg bag) (PArgs elements) (PRest rest)
  | SourceAnd left_value right_value => And (PBody left_value) (PBody right_value)
  | SourceOr left_value right_value => Or (PBody left_value) (PBody right_value)
  | SourceNot body => Not (PBody body)
  | SourceImplies left_value right_value => Implies (PBody left_value) (PBody right_value)
  | SourceTop => Top
  end.
Definition restore_predicate (value : @PayloadRecord PredicateChild) : option SourcePredicate :=
  match value with
  | RelationQuery name (PArgs args) negated => Some (SourceRelationQuery name args negated)
  | Quantified (PQuantifier quantifier) var (PDomain domain) (PBody body) =>
      Some (SourceQuantified quantifier var domain body)
  | AcMatch (PArg bag) (PArgs elements) (PRest rest) => Some (SourceAcMatch bag elements rest)
  | And (PBody left_value) (PBody right_value) => Some (SourceAnd left_value right_value)
  | Or (PBody left_value) (PBody right_value) => Some (SourceOr left_value right_value)
  | Not (PBody body) => Some (SourceNot body)
  | Implies (PBody left_value) (PBody right_value) => Some (SourceImplies left_value right_value)
  | Top => Some SourceTop
  | _ => None
  end.
Theorem predicate_source_observation_round_trip : forall value,
  (match decode (encode (observe_predicate value)) with Some record => restore_predicate record | None => None end) = Some value.
Proof. intros value. rewrite local_record_round_trip. destruct value; reflexivity. Qed.

End CompleteStoredPayloadRecords.
