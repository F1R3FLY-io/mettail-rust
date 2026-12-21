# Session D's review of L-4-collections

Of `f1r3lang-ca/L-4-collections` at `8e87259`, 21 December 2026. The
change to `lalr/src/build.rs` and the decision record were read in full.
**Nothing was run by Session D**: the machine was busy with the node's
suites and a check of the whole workspace. The driver, the codegen tests
and the tests of `lalr/tests/collections.rs` were not read line by line.

## Verdict

The table form is sound as read, and it can go to trunk after the scalar
field, with the import line of `build.rs` merged by hand (the only
conflict in a trial merge of `64079df`, `fe517f3c` and `8e87259`). Four
things below should be settled first or recorded as debt; none needs the
shape changed.

## The six points "For Session D"

1. **The trailing separator.** Agreed that it belongs in the grammar
   core. Session D adds a mark on the collection item (the manager's
   item 3), and `build` then needs no `Options`. Until then
   `build_with` is the only way to ask, and **the node calls `build`**:
   install would read no separator at the end, against TD-45. So the
   node must not move to this table before the mark exists.
2. **The tuple.** Agreed; the core gets a tuple kind (item 3). The
   constructor with a first element and a list of the rest can then go.
3. **`Map(K, V)` and `PathMap` in a production.** Agreed; the elaborator
   is to accept them (item 3), and the tests that change the core by
   hand can then be written as theory text.
4. **Fourteen readings of an untyped hole at an element.** Ruled: it has
   one reading, the element sort `F1r3langTerm`. The fourteen come from
   the element sort having a production to each scalar sort, so that a
   hole can be a hole of the scalar and then an element. The fix is in
   the fixed productions, which are Session D's to predeclare: **the
   element sort takes a scalar literal by a literal rule of its own, one
   for each kind with a written form, and has no production to a scalar
   sort.** A hole at an element is then only the element sort's hole. A
   scalar sort keeps its own hole rule for a constructor argument of
   that sort. The driver reads the literal's kind from the rule.
5. **The changed expectation in `theories.rs`.** Accepted. Note that the
   text is consensus: "has a collection, which has no table form yet"
   becomes "has a collection with no separator, which has no table form
   yet". That is a change of a refusal text against integration, to be
   in before a shard's genesis.
6. **A production's rule can be shorter than its syntax.** Accepted, and
   recorded here for the node: `grammar_admission` only builds, so it is
   not affected; any later reader that pairs a rule with its production
   must align by the helper sort.

## What the review found beside them

a. **The refusal texts are consensus and five are new**: "a collection
   with no separator", "a collection whose separator is not a token", "a
   map whose key separator is not a token", "a collection with a key and
   no key separator", "more than four collections". They are printed as
   "production P has ITEM, which has no table form yet", which reads
   wrongly for the last ("has more than four collections, which has no
   table form yet"). Either is acceptable; they should be fixed in
   `L-1.md` beside the others before genesis.

b. **Two collections side by side in one production give two rules with
   the same right side.** A production `xs ys` over one helper has the
   rule with only `xs` and the rule with only `ys`, both `H`. The table
   reports a reduce-reduce conflict "between P and P". The grammar is
   ambiguous and the refusal is right; the text names one production
   twice. Worth one test, so that the text is pinned.

c. **The Bison oracle does not cover a collection.** The decision record
   says so. Until the emitter writes the helper rules, the helper rules
   are checked only against our own table. Session D will extend the
   emitter; it is not a reason to hold the branch.

d. **A helper sort's number is past the grammar's sorts.** The table's
   `goto` and `Symbol::Sort` then hold a `CategoryId` that is not in
   `core.categories`. Nothing in `mettail-lalr` indexes the core by it.
   A reader that does would panic; the driver must not, and the node's
   future readers must not.

e. **Counting and the caps.** The helper rules go through the same
   closure and the same union count; nothing is exempt. A production
   with n collections has 2^n rules and n is at most four, so at most
   16. The sizes table in the record is B's; Session D did not rerun it.

f. **Determinism.** Helper sorts are made in the order of the
   productions, the maps are ordered, and helper rules follow the
   productions' rules. A theory with no collection has no helper and its
   table is unchanged; B's record says the six admitted theories pass,
   and the test that pins their counts is among those B ran.

g. **`whole` is keyed by the sequence alone** and takes the separator as
   an argument it does not key on. That is right, since a sequence is
   already one element sort and one separator; the argument could be
   read from the sequence. Not a defect.

## Not reviewed

The values of the helper rules in the driver; the conversion to a ground
term; `rholang-codegen`'s tests. Session D has not run B's tests.

## Second pass: `8475a11` (21 December 2026)

Read: `at_element` and `element_reading` in `lalr-driver/src/lib.rs`, and
the change to `lalr/tests/bison.rs`. Again nothing was run by Session D.

### `element_reading` and `at_element`

Both are right for what they are asked today, and both are found from
the shape of the table and not from the grammar's names.

- **`element_reading`** picks, among the sorts a hole could take, the one
  that stands in a helper rule, and accepts it when every other candidate
  is reached from it by productions that are one sort and nothing else.
- **`at_element`** asks whether the state after the element sort reduces
  a helper rule that ends with it, or, for a map's key, takes one token
  and then does.

What to change, in order of weight:

1. **By name, once `F1r3langTerm` is predeclared** (the manager's word).
   The one reading is the sort of that name. The rule then needs neither
   function's inference: *if the reserved element sort is among the
   sorts a hole could take, the hole is read at it.* It is the union, so
   it is also right at a constructor argument of that sort, and
   `at_element` is not needed to tell a collection from another place.
   Session D recommends that both functions are replaced by that test
   when the sort is predeclared, and kept until then.
2. **There are now two places that choose a hole's reading.** The node
   chooses through one function, with the most general sort, and the
   ruling is that the choice is never a node setting. `element_reading`
   chooses inside the driver before the node is asked. For a theory's
   own collection whose element sort has such one-sort productions the
   two agree, since the element sort is the most general. They agree by
   construction and not by sharing code. The by-name rule of point 1
   narrows the driver's choice to the reserved sort, which the node's
   rule never has to consider; that removes the overlap.
3. **A map with different key and value sorts.** `at_element` finds a key
   only where the value's sort is the same element sort. Under
   `CT[F1r3langTerm]` it always is. For a theory's own `Map(K, V)` a hole
   at the key stays a choice. Conservative, and correct.
4. **Two element sorts among the candidates** return no reading and the
   choice stands. Conservative, and correct.
5. **Cost.** Each call walks the table's rules, once for each sort
   reached. It is bounded by the table, which the caps bound. It is work
   in a parse that no count covers; it goes with the parse's charge when
   that is designed.
6. **The shape Session D proposed in the first pass** (the element sort
   taking scalar literals by rules of its own, with no production to a
   scalar sort) would give one reading with no rule in the driver at
   all. It is not needed if point 1 is done, and B's shape keeps a
   scalar at an element and at a constructor argument the same rule. No
   change asked.

### The oracle on collections

- The emitter writes the helper rules itself, without the builder, and
  numbers the helper sorts as the builder does so that a reduction prints
  the same text. That is the right independence: Bison checks the
  construction on those rules.
- It does not check the choice of rules: both sides lower a collection
  the same way by design. A test that Bison's parser reads what rholang
  reads (`[1,]`, `(1,)`, `[,]` refused) pins that, and B's record says
  `lalr_collections` does it on our side.
- **A map is not in the oracle**: the emitter panics on a collection with
  a key, and the `COLLECTIONS` theory has a list, a tuple and a set. The
  pair rule `P -> key separator value` is checked only against our own
  table. To add when the elaborator accepts `Map(K, V)` in a production.
- A path map is a sequence like a list and is covered by the list's rule.

### The merge of the scalar field

B merged `64079df` with the one import conflict Session D's trial merge
found. Two helper functions of `bison.rs` take the options; accepted.
