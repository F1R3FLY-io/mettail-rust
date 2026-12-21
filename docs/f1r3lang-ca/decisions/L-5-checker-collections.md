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

### The variant: both sides evaluated (this branch only)

Branch `f1r3lang-ca/L-5-both-sides`, cut from
`f1r3lang-ca/L-5-checker-collections` at `034e6814`. Prepared, not to be
merged until the order is ruled.

- **One switch**: `pub const ORDER: Order` in `check.rs`. It is
  `Order::StopWhenDecided` here, so `Checker::check` on this branch
  answers exactly as on the parent branch. The other value is
  `Order::BothSides`.
- **`Order::BothSides`**: a conjunction, a disjunction or an implication
  that holds a comparison anywhere inside it evaluates its left side,
  then its right side, then makes its own charge, as rholang's `and` and
  `or` do, and its value is the strong Kleene value of the two. A
  connective that holds no comparison is evaluated as before, so no
  condition without a comparison changes in cost or verdict.
- **Run both ways**: `Checker::check_in(order, ..)`, hidden from the
  documentation, is for the tests. 26 shapes (the 22 of the parent
  branch and four with a term pattern) are pinned in each order, in
  `a_formula_is_evaluated_left_to_right_and_stops_at_a_false_conjunct`
  and `the_same_formulas_with_both_sides_evaluated`. The first also
  asserts the switch.

What differs between the two orders, with a comparison priced 3 and a
conjunction 2:

| Formula | Stop when decided | Both sides |
| --- | --- | --- |
| `f1 & t2` | cost 5, asks 1 | cost 8, asks 2 |
| `f1 & (t2 & t3)` | cost 5, asks 1 | cost 13, asks 3 |
| `~t1 & t2` | cost 5, asks 1 | cost 8, asks 2 |
| `~(~t1 & ~t2)` | cost 5, asks 1 | cost 8, asks 2 |
| `t1 or t2` | cost 5, asks 1 | cost 8, asks 2 |
| a term test that fails `& t1` | cost 4, asks 0 | cost 7, asks 1 |
| `t1 & t2`, budget 2 | charges 2, asks 0 | charges 0, asks 0 |
| `t1 & t2`, budget 5 | charges 5, asks 1 | charges 3, asks 1 |
| `t1 & t2`, budget 7 | charges 5, asks 1 | charges 6, asks 2 |

No verdict differs in the 26 shapes. A verdict can differ only where the
skipped side would not have been decided: with an error on the right of
a side that does not hold, which is the case TD-51 turns on once the
error arm is wired.

Not decided here: in `Order::BothSides` a term test beside a comparison
is evaluated even when the comparison already decides the connective,
and the reverse. That follows "a connective holding a comparison".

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
| `neq` | `=\=` |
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
8, `comparisons` 9 (new), `conditions` 9, `logic_image` 13, `written` 5.
The three image snapshots of `logic_image` are unchanged. The existing
tests' price tables gained the new method, answering 0; nothing they
assert changed.

Not run: any other crate; anything on the node; the STE Check and the
reference checker.
