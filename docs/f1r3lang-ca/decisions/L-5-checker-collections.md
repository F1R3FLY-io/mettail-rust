# L-5-checker-collections decisions

Branch `f1r3lang-ca/L-5-checker-collections`, from trunk `8b49f09b` with
`f1r3lang-ca/L-4-collections` at `ea570b9f` merged. Session B, 21 December
2026. All of it is in `mettail-oslf-image`. Session D reviews.

## What was built

1. **A collection spelled out in a term sorts.** A collection is no
   constructor: in a term it is a node with a reserved label over its
   elements. `Sorter::term` (`sorting.rs`) and `sort_term`
   (`generate.rs`) now ask `collection::children` before they look for a
   constructor. The label must be the label of the position's sort, and
   each child is sorted at the element sort:

   | Sort of the position | Label | Children |
   | --- | --- | --- |
   | `vec(E)` | `^dynamic-list` | each at `E` |
   | `set(E)` | `^dynamic-set` | each at `E` |
   | `bag(E)` | `^dynamic-bag` | each at `E` |
   | `map(K, V)` | `^dynamic-map` | each an entry `(^kv k v)`, `k` at `K`, `v` at `V` |

   The labels are those of `rholang-codegen`'s conversion
   (`dynamic_reflection.rs`) and its `^kv`. They are written again here,
   since this crate does not depend on that one.
2. **The tuple needs nothing of its own.** By the ruling a tuple is a
   production with a first element and a list, so its constructor is an
   ordinary constructor with arguments `E` and `vec(E)`, and
   `(Tup X (^dynamic-list Y))` sorts by item 1. No name is reserved for
   it here; the name is Session D's.
3. **`Sort::Map { kind, key, value }`** for `map` and `pathmap`, written
   `map(K, V)`. `decode_sort` reads it from a list of a kind and two
   types, `written.rs` reads it the same way, and `value.rs` writes it
   so.
4. **Label schemata through a collection.** `sort_at` follows a position
   into a spelled-out collection, so an element of a collection on a
   rule's left side is a position with a schema, of the element sort. An
   entry `(^kv k v)` is not a term of any sort: no schema has its hole at
   an entry, and its key and its value are positions.
5. **An opaque leaf may be written in a pattern** (asked on 21 Dec,
   12:34). `(^scalar/<Kind> "..")` and `(^process "..")` over exactly one
   string. As a subject it needed no change. In a pattern or a rule side
   it was refused as "not a constructor"; `collection::leaf` now accepts
   it.

## Decisions

1. **A leaf is accepted at any sort of the theory and refused at a
   collection sort.** The image does not record which sorts are scalars,
   and a literal is already accepted at any sort for that reason. So
   `(^scalar/Int "07")` at a position of a theory's own sort sorts; it
   can never match there, since no subject has it there. The kind in the
   label is not checked against anything: any text after `^scalar/` is a
   kind.
2. **The entries of a path map are not read in a term.** A path map has
   two shapes today: the driver reads `{| a, b |}` as plain elements, and
   the grammar core's own values hold pairs. Until one is ruled, a
   pattern that spells out `(^dynamic-pathmap ...)` is refused by name. A
   variable at a path map position sorts and binds the whole value.
3. **A wrong label is refused in a pattern, not in a subject.** The
   checker still does not sort the subject, so a subject with a set at a
   list position is not refused; it fails to match a pattern that spells
   a list. Refusing it is the writer's.
4. **Matching is unchanged.** The reference matcher compares node by
   node in order. Two sets or bags match only when their elements stand
   in the same order, which is the writer's to make canonical.
5. **`sort_term` in `generate.rs` is reached only by a language value
   that writes the reserved labels.** The elaborator writes a collection
   in a rule as a `coll` form, which this crate carries without reading
   and which withholds the rule. That is unchanged. The test reaches the
   new code by putting the label into the value by hand.
6. **No language value writes a map sort yet.** The canonical value has
   `bag`, `set` and `vec`. The spelling read here is a list of `map` or
   `pathmap` and two type names. The elaborator must write that when it
   accepts `Map(K, V)`.

## Item 3 of the order: nothing to build, and a question

`<|(UseL [])|>` already sorts, at the sort of its hole, `vec(El)`. In the
earlier trial it was refused because it was used at sort `T`, which is
right. Pinned as a test.

It can also be checked today: the constructor condition
`UseL(<|(UseL [])|> true)` sorts and gives a verdict (run once, not
pinned). That is a behavioural test at a collection sort. The order says
such tests stay refused (TD-37), and the text of TD-37 is in no branch
this session can read. Nothing in this crate refuses one today, and none
was added or removed here. If TD-37 means the checker must refuse a
modality at a collection sort, the place is `Sorter::diamond`, the
`Label::Context` arm, beside the refusal the `Label::Tau` arm already
has.

## Answered on 21 Dec, 14:43

- **TD-37** (Meredith, 21 Dec): behavioural tests on a sort that holds a
  collection are refused by name in this tranche, and structural tests
  are allowed. The node enforces it, in `lower_where`. The checker stays
  as it is. Its verdict is now pinned in
  `a_behavioural_test_at_a_collection_sort_gets_a_verdict_here`, so that
  what it answers is known if the node's refusal is lifted.
- **TD-50**: a spelled-out path-map pattern stays refused by name; a
  variable there works. Decision 2 stands.
- **A leaf at any sort, kind not checked**: accepted. Decision 1 stands.
- **The checker builds no scalar.** The node fills a pattern's slots and
  hands over the finished leaf. Read: this crate makes a `Term::Literal`
  in two places only, both in `term.rs`: `Term::decode`, from a language
  value, and `Term::parse`, from text. Neither computes a hex string or
  makes a `^scalar/` or `^process` label; `collection::leaf` only looks
  at one.

## ScalarFormula in the checker

Ordered on 21 Dec, 14:49, after Meredith's ruling of 14:37 and her
confirmation of 14:39 (TD-47, TD-48, TD-49).

- **The atom.** `Condition::Compare(comparator, left, right)` and
  `Sorted::Compare`, with `Comparator` of six values. It says nothing of
  the term under test, so it sorts at any sort.
- **Sorting** (`Sorter::scalar`). Each side is a `^scalar/<Kind>` leaf
  over one string, a Bool, Int or String literal, or a variable the
  receive binds. Anything else is refused: a constructor application, a
  collection, a `^process` leaf, a hole, a variable bound only in a
  pattern. Kinds are not looked at (TD-47 and TD-49 are the node's).
- **Checking.** A variable is replaced by the receive's value for it.
  Then the schedule's new `comparison(comparator, left, right)` is
  charged, and only then is the engine's new `compare` asked. With too
  small a budget nothing is charged and the engine is not asked.
- **The engine's answer** is `Comparison`: `Holds`, `DoesNotHold`,
  `Error`, `Unserved`. `compare` has a default body that answers
  `Unserved`. The reference engine does not override it: it decides no
  comparison, not even an equality of two leaves that are the same.
- **Connectives** are unchanged: a negation costs nothing, a conjunction
  `boolean_and`, and a disjunction written by de Morgan is one
  conjunction. The conjunction still stops at a side that does not hold,
  so a comparison on its right is then neither charged nor asked. Rholang
  evaluates both sides of its own `and`; whether that difference matters
  is part of the open question below.
- **Lowering.** A condition with a comparison is tier M: it is no
  pattern and goes to the checker as a descriptor.

### The order of evaluation, a consensus fact

The order decides what is charged and which comparisons the engine is
asked, so play and replay must share it. It is the checker's order for
every condition, unchanged by this work, and now pinned for formulas by
`a_formula_is_evaluated_left_to_right_and_stops_at_a_false_conjunct`,
which records the engine's calls.

1. **Left to right.** The left side of a connective is evaluated before
   the right.
2. **A conjunction is charged before its sides** (`boolean_and`), and
   **stops at a left side that does not hold**: the right side is then
   neither charged nor asked. `f1 & t2` asks one comparison.
3. **A negation is free** and changes nothing of what is asked.
4. **A disjunction stops at a left side that holds.** Written by de
   Morgan, `~(~a & ~b)`, that follows from 2 and 3 and costs one
   conjunction. Written as `or` it is the same order at the price of
   `boolean_or`.
5. **An undecided left side does not stop a conjunction.** The right
   side is evaluated: if it does not hold the conjunction does not hold,
   otherwise it is undecided.
6. **Each comparison is charged before the engine is asked.** If the
   budget does not pay for it, it is not charged, the engine is not
   asked, and the check is `Undecided(Budget)` with what was charged
   before: for `t1 & t2` with prices 2 and 3, a budget of 2 charges 2 and
   asks nothing, and a budget of 5 to 7 charges 5 and asks the first
   only.

Rholang's own `and` and `or` evaluate both sides and charge afterwards
(read in the node's `reduce.rs`, not run). Rule 2 is therefore cheaper
than rholang on a false left side, and differs from it when the skipped
side would have been an error. That difference is with Meredith. A
variant that evaluates both sides is prepared on its own branch,
`f1r3lang-ca/L-5-both-sides`, and is not merged.

### An error of the comparison: ruled, not wired

TD-51 (Meredith, 21 Dec, 14:48): a guard whose comparison errors at run
time does not hold; the COMM does not fire, the datum stays, the deploy
does not fail. How the checker says so waits on a run by Session S: a
comparison standing alone in a guard is already a rholang expression
guard, evaluated by the reducer, and the two routes must agree.

Until it is wired, an engine `Error` gives `Undecided` with the cause
`ComparisonError`, in one arm of `Run::check`. It must not become a
plain `DoesNotHold` there (Session D's review, item 1): `Verdict::not`
turns that into `Holds`, and `not (x < y)` with an erroring comparison
would fire. The interim answer is not flipped by a negation; the test
`an_error_of_the_engine_is_a_distinct_answer_interim` pins the
comparison, its negation and its double negation.

### After Session D's review (`L-5-review-D` 83bdfad5)

- **Item 1**: as above. No verdict was added; the arm is as it was.
- **Item 2**: `Sorter::scalar` now refuses a capture bound at a
  collection or a map sort, by its sort. A capture at a sort of the
  theory still sorts: the image cannot tell such a sort from a scalar
  one, so that refusal is the node's. For that case `Engine::compare`
  now says that a side may be any closed term and that an engine which
  compares answers `Error` for a side that is no scalar; pinned with a
  capture bound to `(ENil)`.
- Items 3 to 7 are not this session's to settle. Item 3 is the question
  of the order below and the variant branch.

### Consensus texts

Proposed by this session. Session S checks them against the node's
wording; Session D records them in `L-1.md`.

Written form of a condition (`written.rs`), one new tag:

    ["compare", <name>, <left term>, <right term>]

Compiled form in a descriptor (`compile.rs`), one new tag:

    ["cmp", <name>, <left term>, <right term>]

The six names, and the operator each is shown as:

| Name | Shown as |
| --- | --- |
| `eq` | `==` |
| `neq` | `!=` |
| `lt` | `<` |
| `lte` | `<=` |
| `gt` | `>` |
| `gte` | `>=` |

A condition is shown as `(left == right)`.

Refusals at sorting, all under `R-SYN-2`:

- ``a side of a comparison is a scalar literal, a scalar leaf or a
  variable the receive binds; `<term>` is none of these``
- `` `<name>` in a comparison is not bound by the receive ``
- `` `<name>` in a comparison is bound at sort <sort>, which holds no
  scalar `` (a sort is shown as `vec(El)`, `set(El)`, `bag(El)`,
  `map(K, V)` or `pathmap(K, V)`)

Refusal on reading a written condition:

- `` `<name>` is not a comparator this reader knows ``

Names a trace can show: the engine's answers `Holds`, `DoesNotHold`,
`Error`, `Unserved`; the cause `ComparisonError` (interim, see above).

No text here for mixed kinds, two scales of a FixedPoint, or an ordering
of a kind rholang does not order: those are Session S's and the node's.

### What the node must add

- `CostSchedule::comparison` has no default, since this crate holds no
  price: the node's schedule must give it.
- `Engine::compare`, or every comparison is `Undecided(Unserved)`.
- `Cause` and `Condition` each have one more variant, and `Sorted` one
  more: a `match` over any of them with no default arm no longer
  compiles.

## The ground sorts in the image

Ordered on 21 Dec, 15:30. `f1r3lang-ca/L-4-collections` at `b6017bdf`,
which holds Session D's `G-6-predeclare-2` (4b00fea1), is merged here
first.

### Is the image stored? No; its digest is.

Read in the node at `f1r3lang-ca/integration`
(`rholang/src/rust/interpreter/f1r3lang_oslf.rs`), not run:

- The image is **derived**. `stored_theory_logic` reads the stored
  theory's canonical value, checks its hash, and calls `generate`. The
  result is kept in memory by theory hash (`LogicImages`) and nowhere
  else. Nothing writes an image to the store.
- The image's **digest is stored**: a where-guard holds
  `image: theory.logic.digest`, and `resolve` answers
  `Unresolved::Image` when the digest of the image it derives is not the
  one in the guard.

So the stored theory still holds only what its author wrote, and the
work went ahead. What follows from the digest: the image of a theory
that mentions a ground sort it does not declare now has more in it, so
its digest is new. The image of a theory that mentions none is byte for
byte what it was: the three snapshots of `logic_image` did not move. A
guard stored against the old digest of a theory of the first kind would
no longer resolve; before this work such a theory's guards could not
name those sorts at all.

### What was built

`oslf-image/src/ground.rs`, called once from `generate` after the
theory's own sorts and constructors are read. It mirrors
`predeclare_ground_sorts` in `mettail-elab/src/schema.rs`:

- A ground sort is found by name (`GroundSort::of_name`) in a term's
  result sort or anywhere in its context.
- Each one found and not declared by the theory is added to `sorts`,
  after the theory's own: the scalars in the order of `ScalarKind::ALL`,
  the process sort, the element sort.
- If the element sort is one of them, every scalar with a written form
  is added too, and the element sort's constructors are added to the
  signature after the theory's own: one cast for each such scalar
  (`F1r3langInt(Int)` and so on), then `F1r3langList(vec(E))`,
  `F1r3langTuple(E, vec(E))`, `F1r3langSet(set(E))`,
  `F1r3langMap(map(E, E))`, `F1r3langPathMap(vec(E))`, with `E` the
  element sort.

The crate now depends on `mettail-grammar-core` for the names.

### Decisions

1. **The two resolutions are tied by a test, not by shared code.**
   Session D's function is private to the front end and builds its own
   types. `the_image_resolves_what_the_grammar_core_resolves` asserts,
   for three theories, that the image's sorts are the grammar core's
   categories and its constructors the core's productions, by name and
   result sort, in order. A change on one side alone fails it.
2. **A ground sort has no `tau`.** `tau` stays the theory's own sorts: a
   ground sort has no rule. `<||>` at a ground sort is therefore refused
   at sorting, as at a collection sort.
3. **The reserved constructors are constructors like any other**: with
   `observes = All` they are observed, so a constructor condition such
   as `F1r3langList(true)` sorts at the element sort. These are
   structural tests, which TD-37 allows.
4. **The walk that finds a mention is copied as it is**, a parameter's
   name included: a parameter named `Int` counts as a mention on both
   sides. Named here for Session D; not changed.

### What a pattern can and cannot say (pinned in `ground_sorts`)

- Sorts and matches: a list of two, a tuple, a set, a map entry, a path
  map, each under its reserved constructor; a scalar leaf under its
  cast; a nested list; a `^process` leaf as an element; a variable for
  the whole element.
- Refused: a collection with no constructor over it at the element sort
  (``is a list and is used at sort F1r3langTerm``), as Session D's
  review expected; the wrong collection under a constructor; a cast of
  a cast; `F1r3langByteArray`, which does not exist; a term of the
  theory as an element.
- `(Use (F1r3langInt 7))`, the cast over a bare literal, sorts and does
  **not** match a stored `(F1r3langInt (^scalar/Int ".."))`: the literal
  and the leaf are two spellings of one scalar (the review's item 4).
  Pinned as it is. The node fills a pattern's slots with leaves, so a
  bare literal should not reach a pattern from the node.
- In a theory that mentions none of them the same names are refused:
  ``is not a constructor of theory N``, and ``F1r3langTerm is not a sort
  of theory N``. A theory that mentions `Int` alone has `Int` and no
  `F1r3lang` constructor.

## The fifteenth cast (21 Dec, 16:44)

Session D's ruling as relayed: the grammar stays at fourteen casts, the
image and the node's reader carry fifteen. `ground.rs` now adds, for a
theory that mentions the element sort, the sort `ByteArray` and the cast
`F1r3langByteArray(ByteArray)`, in the place `ScalarKind::ALL` gives
them (after `Uri`). A byte array has no written form, so the grammar
core has no production for it; it is an element when it comes through a
hole, and a pattern can now name it. There is still no cast for the
process or a zipper.

Trunk at `70c9282` is merged here first: it holds Session D's change by
which `ground.rs` finds the mentions through
`mettail_elab::canonical::ground_sorts_mentioned`, the walk the grammar
core uses, so decision 4 above (the copied walk) no longer applies.

The test that ties the image to the grammar core now states the one
difference: for a theory with the element sort the image has exactly one
sort and one constructor more, `ByteArray` and its cast, and is the
core's otherwise.

## ScalarFormula is the rholang expression guard (Meredith, 21 Dec, 16:42)

A ScalarFormula is the existing rholang expression guard, evaluated by
the reducer. The comparison atom built here stays, unused by the node.
The error arm keeps its interim answer and the order is as stated above;
neither needs further work. `f1r3lang-ca/L-5-both-sides` at `bd1a49c7`
is left as it is, recorded as an option if mixed conditions (a
comparison beside a term test in one where-condition) are wanted later.

## A grouping production and the not-equal sign (21 Dec, 17:15)

Trunk at `4e9e8055` is merged here; it holds Session D's mark for a
grouping production, which the stored theory carries as
`"grouping": true` on the term.

- **A marked production is left out of the image's signature**, and so
  out of the observed constructors. It leaves no node in a term, so no
  pattern and no constructor condition can name it: both are refused
  with the existing text, ``is not a constructor of theory P``. The
  grammar core keeps the production. Unmarked, the same production is a
  constructor as before. The image of a theory with no marked production
  is unchanged. Pinned in
  `a_grouping_production_is_no_constructor_of_the_image`.
- **Not-equal is shown as `!=`**, as rholang writes it. `=\=` was
  Meredith's notation in the ruling, not syntax, and had been copied
  into `Comparator::symbol` and the table above. The name in the written
  and the compiled form, `neq`, is unchanged, so no stored bytes move.

## For Session R

- `Sort` has a third variant. A `match` over it with no default arm no
  longer compiles.
- A subject may hold a leaf as ruled; nothing changes for it. Twelve
  kinds or more: the kind is any text after `^scalar/`.
- Tests pin, on the reference matcher: a leaf is closed, a variable
  binds it, and two leaves differ when the string differs or the kind
  differs.

## What was run

`mettail-oslf-image`, every test, all passing: `check` 9, `collections`
8, `comparisons` 8, `conditions` 9, `ground_sorts` 4, `logic_image` 13,
`written` 5. The three image snapshots of `logic_image` are unchanged.

Not run: any other crate on this branch; anything on the node; the STE
Check and the reference checker.
