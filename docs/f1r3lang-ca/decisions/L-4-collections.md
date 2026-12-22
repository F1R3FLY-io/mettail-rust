# L-4-collections decisions

Session B, 21 December 2026. Branch `f1r3lang-ca/L-4-collections`, cut from
`f1r3lang-ca/L-driver` at `fe517f3c`. Session D reviews. The table builder
is Session D's crate; this tranche was given to Session B by the manager.

This file cites no Glossary anchors. The STE Check and the reference
checker were not run.

## What was built

**In `mettail-lalr` (`lalr/src/build.rs`).** A collection in a production
has a table form. It is read from `SyntaxItem::Collection` with a
separator, and from `SyntaxItem::Separated` around a collection, which is
what the theory text gives for `xs.*sep(",")`.

1. **A sequence is two left-recursive rules**, `H -> e` and
   `H -> H separator e`, on a helper sort `H`. One helper serves every
   collection of the grammar with that element sort and that separator,
   whatever its kind: list, tuple, set and path map share it.
2. **A map** has one more helper, `P -> key separator value`, and its
   sequence is of `P`.
3. **An empty collection is a rule of the production**, not of the helper:
   a production with one collection has two rules, one with the helper
   sort in the collection's place and one without it. No helper is
   nullable. A production with n collections has 2^n rules; more than
   four collections in one production are refused by name.
4. **A separator at the end** is `W -> H` and `W -> H separator` on a
   second helper sort, used in place of `H`. It is asked for by
   production: `build_with(core, &Options { trailing_separator })`.
   `build(core)` asks for none, so a theory's own collections are read as
   before this change would have had them: no separator at the end.
5. **A helper sort has a number no sort of the grammar has**: the first
   is one more than the largest `CategoryId`. It has no hole rule and no
   start state. A hole stands for an element, never for a sequence.
6. **`RuleKind::Helper(n)`**: n is the role of the rule, `HELPER_FIRST` 0,
   `HELPER_NEXT` 1, `HELPER_PAIR` 2, `HELPER_WHOLE` 3, `HELPER_TRAILING`
   4. The bytes of a table need no new tag.
7. **Refused by name**: a collection with no separator; a separator, or a
   map's key separator, that is not a token of the grammar; a collection
   with a key and no key separator.
8. **A zipper** needs nothing: a sort with no production has its hole rule.
9. **The three caps are not touched.**

**In `mettail-lalr-driver`.** The helper rules have values.

- `HELPER_FIRST` and `HELPER_NEXT` build a sequence; `HELPER_PAIR` a
  sequence of two; `HELPER_WHOLE` and `HELPER_TRAILING` pass the sequence
  on.
- At the production, the collection's field is
  `DynamicValue::Collection { kind, entries }` with the kind of the syntax
  item; an entry of a map is a sequence of key and value, which is the
  form the grammar core already has for one. A collection left out of the
  rule is the empty collection.
- An element is whatever its sort gives: a slot for a written scalar, a
  hole, or a term. The conversion to a ground term already writes a
  collection value (`^dynamic-list`, `^dynamic-set`, `^dynamic-map` with
  `^kv` entries, `^dynamic-pathmap`); the node writes the bare rho
  collection from that. Nothing on the node is built here.

## Against rholang's own grammar

`rholang-tree-sitter/grammar.js` at the node's pin `360a286`, lines 767 to
783 and 810 to 816.

| Written | Rholang | The model of `lalr_collections_size.rs` | The real rules |
|---|---|---|---|
| `[1,]` | a list of one: `commaSep1` ends with an optional `,` | refused | read as `[1]` with the trailing separator asked for; refused without |
| `(1, 2,)`, `Set(1,)`, `{1: 2,}`, `{| 1, |}` | read, the same way | refused | as above |
| `[,]`, `[1,,]` | refused | refused | refused |
| `(1,)`, `(1 , )` | a tuple of one | read | read |
| `((1))`, `(1)` | the process `1` in parentheses (`_parenthesized`), not a tuple | refused | refused: an element has no parentheses of its own |
| `{1}` | a block holding the process `1`, not a map | refused | refused: an element has no block |
| `()` | the unit value | refused | refused: unit is not one of the ground types |
| `{| [1, 2], [3] |}` | a path map of any processes | a path map of lists only | a path map of any elements |
| `[a ...rest]` | a remainder, in a pattern | not modelled | not read |

**Where rholang differs from what a term reads**, with the trailing
separator asked for: rholang reads `(1)`, `((1))` and `{1}` as the
process `1` grouped, and `()` as unit; a term refuses all four, because
an element is a ground value or a hole and has no grouping. Rholang reads
a remainder in a collection pattern; a term does not.

**Where the model was wrong.** It refused a separator at the end, and it
made a path map's elements lists. Both are corrected in the real rules.

**Not decided by a table**: that `Set(1, 1)` is a set of one, or the order
of a map's entries. The driver keeps the entries as written and the node's
normalization decides.

## The sizes

States, kernel items and set unions. "Model" is
`lalr_collections_size.rs`, where the helpers were sorts of the theory and
so had a hole rule and a start state each. The real rules are run twice:
as a theory's own collections are read, and with a separator allowed at
the end as rholang reads its own.

| Configuration | Model | Real, no separator at the end | Real, separator at the end |
|---|---|---|---|
| base | 10, 10, 28 | 10, 10, 28 | 10, 10, 28 |
| List | 20, 23, 152 | 17, 19, 94 | 18, 22, 104 |
| Tuple | 22, 27, 208 | 19, 23, 118 | 20, 26, 128 |
| Set | 21, 25, 186 | 18, 21, 98 | 19, 24, 108 |
| Map | 26, 29, 219 | 20, 22, 128 | 21, 25, 147 |
| PathMap | 33, 39, 312 | 17, 19, 94 | 18, 22, 104 |
| Zipper | 16, 16, 44 | 16, 16, 44 | 16, 16, 44 |
| all six | 70, 88, 1,090 | 48, 61, 694 | 50, 64, 755 |
| 13 scalars | 75, 75, 392 | 75, 75, 392 | 75, 75, 392 |
| all six and 13 scalars | 135, 153, 3,001 | 113, 126, 2,228 | 115, 129, 2,523 |

The caps are 4,096 states, 32,768 kernel items and 1,048,576 set unions.
The six configurations of one kind beside the thirteen scalars are in the
tests too; the largest is Map with a separator at the end: 86, 90, 966.
Every configuration builds with no conflict.

## For Session D

1. **The trailing separator has no place in the grammar core.** The
   builder is told by production id. For the fixed element productions
   either the node passes the set, or the core marks the collection item.
2. **A tuple has no `CollectionKind`.** Here it is a constructor with two
   fields, the first element and a list of the rest (`"(" x "," xs ")"`),
   which gives `(1,)` from the empty list. The node must know that
   constructor to write a rho tuple; or the core gets a tuple kind.
3. **The theory text cannot write a map or a path map in a production**:
   the elaborator refuses `m.*sep(",")` on a `Map(K, V)` argument ("not of
   a collection sort"). The tests write both as lists and change the
   grammar core by hand.
4. **A hole with no written sort at an element had fourteen readings** in
   a theory whose element sort holds thirteen scalars. It now has one: see
   "After the order of 21 Dec, 07:42" below.
5. **One expectation of `lalr/tests/theories.rs` changed**: the item that
   was refused as "a collection" is now a collection with an empty
   separator, refused as "a collection with no separator". The doc of
   `RuleKind` in `lalr/src/table.rs` says what a production's rule is now.
6. **A `Production` rule can be shorter than its production's syntax.**
   The driver aligns them by the helper sort. Any other reader of a table
   that zips a rule with its production must do the same.

## After the order of 21 Dec, 07:42

### The scalar kind comes from the grammar core

`f1r3lang-ca/G-5-scalar-kind` (64079df) is merged here. The driver's own
`GroundKind`, and its reading of the kind from a reserved sort name, are
gone: the kind of a sort is `Category::scalar`, a
`mettail_grammar_core::ScalarKind`, and the driver re-exports that type.
`GroundLiteral::kind` is a `ScalarKind`. The merge conflicted in one place,
the import line of `lalr/src/build.rs`, which now names both
`ProductionId` and `ScalarKind`.

One pinned refusal changed because of D's rule that a sort has a literal
rule only if its kind has a written form: `bytes("ab")` was refused as
"written as String, taken ByteArray" and is now refused by the table as a
syntax error, since a `ByteArray` position takes no literal at all. The
ten sizes of each of the two tables did not move.

### A hole with no written sort at an element has one reading

The order names the reading `F1r3langTerm`. No sort of that name is
declared yet, so the rule is written against the table: the reading is
the element sort of the collection. It holds when

- exactly one of the sorts the hole could take is the element sort of a
  collection (a sort on the right of a sequence or pair helper rule), and
  every other candidate is that sort by a production that is one sort and
  nothing else; and
- the hole stands at an element: the state after a term of the element
  sort reduces a sequence or a pair, or takes one token and then an
  element that ends a pair (the key of a map).

Anywhere else the hole is offered as a choice as before, so the ruling of
20 Dec on a hole with several readings is unchanged outside a collection:
`use(${0})` still stops with fourteen sorts. Pinned in `lalr_collections`:
an element of a list, a set and a path map, a key and a value of a map,
and an element of a tuple after the first each read as the element sort.

**Not covered: the first element of a tuple.** `(${0}, 1)` still stops
with fourteen sorts, because the tuple is written today as one plain
argument and a list, and the first is not a collection element in the
table. It goes away when the tuple kind is in the grammar core. Pinned as
it is.

### TD-45

Ruled: in a collection element, `(1)`, `{1}` and `()` stay refused; a
trailing separator is read; a remainder is not read.

- `[(1)]`, `[{1}]`, `[()]`: refused as a syntax error, with and without a
  trailing separator. So are `(1)`, `((1))`, `{1}` and `()` where a
  collection is expected.
- A trailing separator is read in the table built with it (`[1,]`,
  `(1, 2,)`, `Set(1,)`, `{1: 2,}`, `{| 1, |}`); `[,]` and `[1,,]` are not.
  Until the grammar core carries it, the table without it is still what
  `build` gives, and there each of these is refused.
- A remainder (`[1 ...x]`, `[1, ...x]`, `Set(1 ...x)`, `{1: 2 ...x}`,
  `{| 1 ...x |}`) is refused. The refusal is "no token": `...` is not a
  token of the theory, so the lexer stops before the table is asked. A
  theory that declares `...` as its own token gets its own meaning for
  it, not rholang's remainder.

Each is a case of `what_is_read_with_no_trailing_separator` and
`what_is_read_with_a_trailing_separator`.

### The Bison oracle compares a grammar with collections

`lalr/tests/bison.rs` (D's file) gained one test,
`bison_agrees_on_a_grammar_with_collections`, and its lowering to Yacc now
writes a collection: the helper sort with its two rules, the production
with and without it, and the wrapper where a separator may end it. The
lowering is written in the test, not taken from the builder, and numbers
the helper sorts as the builder does so that the reductions compare as
text. The grammar has a list, a tuple and a set of one element sort.

Result, table without and with a trailing separator: Bison reports no
conflict, as we do; on fourteen inputs each, Bison's parser and our table
make the same reductions on every input read (8 without, 11 with) and
both refuse every other (6 without, 3 with). A map and a path map are not
in it: theory text cannot write them yet, and the oracle reads a grammar
core made from theory text.

The existing three tests were not changed in what they assert; two
helper functions gained a parameter.

### Still open

- `build_with` and its set of productions stay until the grammar core
  carries the trailing separator and the tuple kind.
- `Uri` through a theory waits on the predeclared ground sorts.

## After the order of 21 Dec, 10:19

### The trailing separator is a mark on the collection item

`SyntaxItem::Collection` in `mettail-grammar-core` has a new field,
`trailing_separator: bool`, with `#[serde(default)]`. `build` reads it,
from the item or from the collection inside a `Separated` item, and gives
that collection the wrapper rules. `build_with` and `Options` are gone:
there is one entry point, so a table built by the node reads a separator
at the end exactly where the core says so (TD-45).

- Nothing sets the mark yet. The elaborator and prattail's bridge write
  `false` at each of the eleven places that write a collection item in
  full, so no theory text and no table of today changes. The predeclared
  collection productions are to set it; theory text has no way to write
  it.
- The mark is per collection, so a production with two collections can
  mark one. The wrapper is still shared by the sequence it wraps.
- The tests that asked by production now set the mark on the core:
  `lalr/tests/collections.rs`, `lalr/tests/bison.rs`,
  `rholang-codegen/tests/lalr_collections.rs`. Every pinned size and
  reading is unchanged.

### The tuple kind is not built: escalated

`CollectionKind` is not only the kind of a syntax item. It is the kind of
a collection sort of a theory and of a collection value, and each of
these is matched without a default arm. A sixth kind was tried in the
grammar core and taken out again: the core alone has ten places that
must decide what a tuple is, and the type is named in 116 source files.
Among them are four byte encodings with a tag for each kind
(`semantic_term.rs`, `theory_image.rs` and `theory_image_codec.rs` in
`mettail-grammar-core`; `reflected_codec.rs` in `rholang-codegen`), the
order of children of a canonical term, the validation of a theory's
collection sorts, and the label of the ground term, where a tuple has
none today. Eight of the files are in crates that cannot be compiled
on this machine (see below), so a missed match there would not be seen
here. That is consensus and other tranches' interfaces, so it is with
the manager as a memo and not decided here.

So the first element of a tuple is still a plain argument, and
`(${0}, 1)` still stops with fourteen sorts. By Session D's review that
gap also closes with no tuple kind, once the reserved element sort is
read by name wherever it is among a hole's sorts.

### Two collections side by side

`two_collections_side_by_side_are_refused_as_a_conflict` in
`lalr/tests/collections.rs` pins the refusal of a production
`"<" xs.*sep(",") ys.*sep(",") ">"`: ten reduce-reduce conflicts in one
state, each "between EBars and EBars". The refusal is right and the text
names the one production twice; the text is left as it is.

### The oracle on a map

Not done: it waits on the elaborator accepting `Map(K, V)` in a
production.

### The whole workspace with `Category::scalar`

`cargo check --workspace --all-targets --keep-going`, then the crates
that were killed or not reached once more with one compiler at a time.
**No error names the field**: no missing `scalar` in a `Category`
anywhere that compiled. By crate, of 26:

- **Compile, every target**: the 18 not listed next.
- **`rholang-codegen`**: compiles but for its unit-test target, which has
  the two errors Session D named, both in `src/guard_closure.rs` (lines
  773 and 834): matches over the node's `ExprInstance` and
  `ConnectiveInstance` that do not cover the node pin's newer variants
  (`ELambdaBody`, `EAppBody`, `EPiBody`; `ConnInt32`, `ConnUint64` and
  others). Left as they are.
- **`rholang-adapter`**: 13 errors in the library, 25 with its tests. It
  imports `accounting::{authority, oslf, resource_logic, Sig}`,
  `delta_sigma::{DemandEntry, SigKey, demand, is_funded,
  desugar_for_funding}` and `models::par_from_default`, which the node at
  the pinned revision does not have. Not the field; the files are as on
  trunk.
- **`parser-macros`**: 2 errors, `blake3` is not a dependency of it
  (`macros/src/gen/runtime/dovetail_report/semantic_adapter.rs` lines
  1091 and 1409, compiled into it by path; `macros` itself has the
  dependency). Not the field; the files are as on trunk.
  `mettail-rholang-syntax` depends on it and was not reached.
- **`languages`**: the compiler is killed for lack of memory on this
  machine, with one job as with two. `rholang-runtime`, `repl` and
  `mettail` depend on it and were not reached. `rholang-runtime` has one
  of the 51 scripted places (`src/installed_flt/stored_field_tests.rs`,
  line 77); it was read and is right.

To confirm on a larger machine:

    cargo check --offline --all-targets -p languages -p rholang-runtime -p repl -p mettail

Whether `rholang-adapter` and `parser-macros` fail on trunk `caba9e1` as
they do here was not run; it is inferred from their files not having
changed.

**Settled on Meredith's iMac at `fa5b5e37`** (reported by the manager;
not run by this session): `rholang-adapter` 13 errors and
`rholang-runtime` 41, all for items the pinned node does not have. They
are inherited and on the sheet as MT-16. No error names
`Category::scalar`. `languages` was not reported failing there, so its
failure here is this machine's memory. `parser-macros` did not fail
there; the two `blake3` errors above were seen only on this machine and
were not looked into further. Nothing more is to be done on this item.

**Looked into afterwards, nothing fixed.** The two `blake3` errors do not
come from this machine, a lock file or a feature:

- `parser-macros` compiles `macros/src/lib.rs` by path under a second
  manifest. `macros/Cargo.toml` has `blake3 = "1"`;
  `parser-macros/Cargo.toml` has no `blake3`. `cargo metadata` shows the
  same: `blake3` is a direct dependency of `macros` and not of
  `parser-macros`, which has it only through `ast`.
- The two uses (`blake3::Hasher::new()` in
  `macros/src/gen/runtime/dovetail_report/semantic_adapter.rs`, lines
  1091 and 1409) are under no `cfg`; `mod semantic_adapter` is declared
  without one.
- A crate can name only its direct dependencies, so the lock file and
  the features of other crates cannot supply it.
- The manifest and the two uses are the same on this branch, on trunk
  `caba9e1`, on `G-5-scalar-kind` and on the upstream branch
  `feature/rholang-mettail-modules`; both came in with the snapshot
  commit `e3c492d`.
- Run here: `cargo check --offline -p parser-macros --lib` alone gives
  the same two errors.

So by reading it fails wherever it is compiled. Why the iMac did not
report it is not known from here. The likeliest reasons are that the
crate was not attempted there (without `--keep-going`, cargo starts no
new crate after the first failure) or that the checkout differs. To
settle it on that machine: `cargo check -p parser-macros --lib`. The fix,
if it is wanted, is one line, `blake3 = "1"` in
`parser-macros/Cargo.toml`; it is not made here. `mettail-rholang-syntax`
is the only crate that depends on `parser-macros`.

## The tuple is ruled: no tuple kind

Ruled by the manager and reported to Meredith, 21 Dec: there is no
`CollectionKind::Tuple` and there are no new consensus bytes. A tuple
stays a first element and a marked list in the predeclared production,
and the node's writer makes the rho tuple from that production.

The first element is therefore not a collection element in the table,
and `(${0}, 1)` stops with fourteen sorts until the reserved element sort
`F1r3langTerm` is read by name wherever it is among a hole's sorts.
`at_element` and `element_reading` go when Session D reports that the
sort exists.

## For Session R

How a tuple reaches the writer. The names of the production and of its
sorts are Session D's to fix when the production is predeclared; the
shape below is what the table and the driver give, and it is pinned in
`rholang-codegen/tests/lalr_collections.rs` with the production written
as `ETuple . x:El, xs:List(El) |- "(" x "," xs.*sep(",") ")" : El`.

**The production.** Syntax, in order: the token `(`, the first element,
the token `,`, a collection, the token `)`. It has two arguments, in
this order:

0. the first element: one term of the element sort;
1. the rest: a collection of kind `List` over the same element sort,
   separated by `,`. **This is the one collection of the production and
   it is the one that carries the mark** `trailing_separator`. The comma
   between the first element and the rest is a token of the production
   and not a separator of the collection.

**The term.** One node with the production's constructor and exactly two
children in the order above. The second child is always a list value,
`DynamicValue::Collection` of kind `List`, also when it is empty; it is
never absent. As a ground term it is the constructor over the first
element and a node labelled `^dynamic-list`:

| Written | Term | rho tuple |
| --- | --- | --- |
| `(1,)` | `ETuple(1, ^dynamic-list)` | one element |
| `(1, 2)` | `ETuple(1, ^dynamic-list(2))` | two elements |
| `(1, 2, 3)` | `ETuple(1, ^dynamic-list(2, 3))` | three elements |
| `(1, 2,)` with the mark | `ETuple(1, ^dynamic-list(2))` | two elements |
| `(${0},)` | `ETuple(h0, ^dynamic-list)` | one element, a hole |

So the tuple has one more element than the list has, the first child is
its first element, and the list's elements follow in order. A trailing
comma leaves no trace in the term: `(1, 2,)` and `(1, 2)` are the same
term.

**The one-element case** is `(1,)`: the first element, the production's
own comma, and an empty list. With the mark, `(1,)` is still read by the
production's own comma and not as a trailing separator; `(1,,)` is
refused.

**There is no empty case.** `()` is refused (TD-45), and so are `(1)` and
`((1))`: without the comma the production does not match, and no other
production of the fixed set reads a parenthesis. The writer never sees a
tuple production with no first element.

**What the writer cannot tell from the value alone.** The list inside is
an ordinary list value, the same as a list written with brackets. Only
its place, as the second child of the tuple production, says it is the
rest of a tuple. The writer must therefore recognise the production by
its constructor and write one rho tuple for the node, and must not write
the second child as a rho list inside it.

**Holes.** A hole can stand as the first element or as an element of the
rest. A hole cannot stand for the rest as a whole: the collection has no
hole rule, so `(1, ${0})` is the first element and one element of the
rest, never a hole for the list.

## With the predeclared sorts (`G-6-predeclare-2` at 4b00fea1)

Session D's branch is merged here; it was cut from this branch, so the
merge added nothing but its commits. The three things this branch waited
on are done.

### One reading at the element sort, by name

`element_reading` and `at_element` are gone. The rule is now one test in
the driver: a hole with no written sort, which could be read at the
reserved element sort `mettail_grammar_core::ELEMENT_SORT`
(`F1r3langTerm`), is read at it. The element sort holds every other sort
the hole could take beside it, so nothing is lost, and the rule needs no
knowledge of where the hole stands: it holds in a collection and at a
plain argument alike.

- **The tuple-first gap is closed**: `use((${0}, 1))` reads as the tuple
  with the hole as its first element.
- **A theory's own element sort no longer gets the rule.** In the test
  theory that declares its own `El` over thirteen scalars, a hole with no
  written sort stops with fourteen sorts again, at an element as
  anywhere. Those rows are pinned back. Only the reserved sort has one
  reading.
- Pinned in `the_predeclared_element_sort_is_read_by_name`, on a theory
  that only mentions `F1r3langTerm` and `Uri`: 30 templates. Every
  predeclared collection reads with and without a separator at the end,
  nested, and empty; `(1)`, `{1}`, `()` in an element, `()` alone, a
  remainder and a doubled separator are refused (TD-45); a term of the
  theory itself is refused in an element, as ruled.

### Uri through a theory

`link(`` `rho:io:stdout` ``)` at a `Uri` argument reads and is handed
over as a slot with its written text; a hole there reads; `link(1)` is
refused by its kind; and a written Uri is an element
(`F1r3langUri`). Same test.

### The oracle on a map

`bison_agrees_on_a_grammar_with_a_map` in `lalr/tests/bison.rs`: a map
from one sort to another whose values may be lists. The lowering in the
test now writes an entry as a helper sort `P: key between value`,
numbered as the builder numbers it. Without and with a separator at the
end, Bison reports no conflict, as we do, and on 13 inputs each its
parser and our table make the same reductions on every input read (4
without, 6 with) and both refuse the rest. The collection test is
unchanged in what it asserts; both now share one helper.

### For Session R, changed since the note above

The tuple is now `F1r3langTuple` and the shape is as written under "For
Session R". Two things are new with the predeclared productions and are
Session D's choices, seen here in the terms:

- A path map is `F1r3langPathMap` over a node labelled `^dynamic-list`,
  not `^dynamic-pathmap`: like the tuple it is a list in the table and
  is known by its constructor.
- A written scalar in an element stands under a cast,
  `F1r3langInt(<slot>)`, `F1r3langString(<slot>)` and so on; a hole in
  an element stands bare.

## What the driver expected (21 Dec, 16:44)

Found by Session S: for `tag a a` the driver listed the end of the term
among what it expected after `tag a`, though `tag a` is no term. The set
was wrong, not only its wording.

**Cause.** The driver reported `Table::expected` of the state it was in.
A state that reduces lists every lookahead its reduction has anywhere in
the grammar (the LALR set, merged over all places). Some of them are
refused once the reduction is made. The table is right; the report was
taken too early.

**Built**, in the driver only (`survives`, `expected`):

1. At the three places a syntax refusal is made, the expected set is the
   lookaheads that survive: each is followed through its reductions on a
   copy of the state stack and kept if it reaches a shift or the
   acceptance.
2. Before a reduction is made on a lookahead, the driver checks once that
   the lookahead survives. If it does not, the refusal is made there,
   with the full surviving set. Without this a literal or a token the
   place does not take still drove one reduction, and the set reported
   was that of one branch only (`s a 1` below listed `m` and not `n`).
   The same input is refused at the same place as before; fewer
   reductions are counted on the way to a refusal.
3. The sorts offered for a hole with no written sort are filtered the
   same way.

**Refusal content that changes.** Only `DriverError::Syntax::expected`,
and only where the refusal is in a state that reduces. Of the pinned
tests one moved: Monoid, `(1 1)`, was `*`, `)`, the end, and is `*`.
Every other pinned refusal is pinned by its kind and place, which did
not move. No refusal became an acceptance or the reverse.

Pinned in `rholang-codegen/tests/lalr_driver_expected.rs`, on a theory
where an `a` is an `E` that stands before an `F` in `tag` and at the end
in `last`:

| Input | Refused at | Expected, before | Expected, now |
| --- | --- | --- | --- |
| `tag a a` | the second `a` | `b`, a hole of `F`, the end | `b`, a hole of `F` |
| `last b a a` | the last `a` | `b`, a hole of `F`, the end | the end |
| `tag a` | the end | `b`, a hole of `F` | the same |

Session S's own case is pinned too, in
`the_end_is_not_expected_after_tag_a`: theory `MINUS` of
`rholang/tests/f1r3lang_hole_forks.rs` on the node
(`S-1-parser-switch` 224a9e29), body `tag a a`. It stops at byte 6 and
expects a hole of `Int` and a literal of `Int`; the end of the term is
no longer listed. The node's text for it, which lists the end, is
Session S's to change.

### Can the merging make a hole take a wrong sort?

**Not by itself.** A sort picked in a state that reduces only selects
the reduction; the hole is read again in the state after it. When the
state offers one sort, no other reading of the hole exists that needed
another reduction, for its sort would be a second one offered. So with
one sort offered the worst was a refusal with a wrong expected set.

**Through the by-name rule, yes**, and one case needs no merging at all.
The rule as built at `b6017bdf` read a hole at the element sort whenever
the state listed it. Two cases, on the theory `TWO_SORTS` of the same
test file (what the old code did is by reading it; what the code does
now was run):

- `s a $`, where an `a` is an `E` or a `G`, and after `s` an `E` is
  followed by an `M` and a `G` by an `N`. The state lists the element
  sort only because `r` follows an `E` by an element elsewhere. The old
  rule picked it, which made the `a` an `E` and read the hole at `M`,
  and the reading with `N` was dropped without a word. Now: a choice of
  `M`, `N`.
- `u $`, where `u` takes an element or a `K`, a sort of the theory. Both
  readings are real. The old rule read the element and dropped `K`. Now:
  a choice of `K`, `F1r3langTerm`.

**Decision made here, confirmed by the manager on 21 Dec, 17:15.** The by-name rule is narrowed to
what its reason covers: a hole that could be read at the element sort is
not also offered a sort the element sort holds (a scalar with a cast).
A sort it does not hold, such as a sort of the theory, stays a reading
of its own, so the hole is offered both and the ruling of 20 Dec on a
hole with several readings applies. Where the element sort and what it
holds are all the place takes, the hole is read at the element sort as
before: every row pinned at `b6017bdf` is unchanged. The ruling "the
one reading at an element is that sort by name" was given for an
element position; this differs from it only where a sort outside the
element sort is also possible.

## A grouping production (Meredith, 21 Dec, 16:42)

Ruled: a grouping production is marked as grouping in the theory and
leaves no node: `(t)` stores as `t`. The mark in the DDL is Session
D's. This session's part is the driver's conversion dropping the node,
with the table treating the production as an ordinary one.

**Can the mark add a conflict? No.** The table does not read the mark:
a marked production is lowered to the same rule as an unmarked one, so
the states, the conflicts and the counts are those of the theory with
that production unmarked. What can add a conflict is the production
itself, as any production can.

**Counts**, SystemF with `App` declared `left prefix(20)`, measured by a
scratch test that was not kept:

| | productions | rules | states | kernel items | set unions |
| --- | --- | --- | --- | --- | --- |
| as recorded | 5 | 8 | 17 | 20 | 238 |
| with `Paren . t:Term \|- "(" t ")" : Term` | 6 | 9 | 19 | 24 | 370 |

No conflict with it. With `App` undeclared the theory is refused with
five conflicts, with the production and without.

**Built** (21 Dec, 17:15), with trunk at `4e9e8055` merged, which holds
Session D's mark: `classification.grouping` on the production. At the
reduction of a marked production the driver gives the argument's node as
the result and builds none of its own. The front end already makes sure
a marked production has one argument of its own result sort. Pinned in
`rholang-codegen/tests/lalr_driver_grouping.rs`:

- `(n)`, `((n))` and `n` are the same term; `(n + n) + n` is the term of
  `n + n + n`; `($)` is the hole.
- The group still decides the reading: `n + (n + n)` is
  `Add(N, Add(N, N))`, not `Add(Add(N, N), N)`.
- The same production with no mark is an ordinary one and leaves its
  node, `Group(N)`, on a table whose bytes are the same.

The span of what is stored is the argument's, without the parentheses.

## The RegexNullable fixture changed under three tests

Trunk also brought `G-3-regex-sort`: in `lalr/tests/theories/`, the
RegexNullable theory's sort `Bool` is renamed `Flag` and has no carrier.
Three tests of `lalr_driver_theories` read that file and failed after
the merge, with no change of this session's in play. They are moved to
the fixture as it is: the sort is asked for as `Flag`;
`doneBool(true)` and `doneBool(false)` are now refused by today's parser
and by the driver alike, where they were a Boolean literal; and the
lexer comparison counts 83 "same, today also reads" where it had 81 and
two "today lacks a literal". The two inherited Boolean faults are still
pinned, on their own one-line theory.

## What was run

On this branch, all passing:

- `mettail-lalr`: `bison` 5, `collections` 4, `ground_sorts` 14 and
  `grouping` 9 (Session D's), `monoid` 4, `theories` 13.
- `mettail-lalr-driver`: `ground_forms` 2, `identifier_classes` 1.
- `rholang-codegen`: `lalr_driver_grouping` 2 (new),
  `lalr_driver_expected` 3, `lalr_collections` 5,
  `lalr_collections_size` 3, `lalr_driver_ground` 10,
  `lalr_driver_monoid` 4, `lalr_driver_theories` 15 with `charge-trace`
  off and 16 with it on, `bound_variables` 9,
  `theory_text_to_stored_value` 5.

Not run: the whole-workspace check since the merges; any other test of
the workspace; anything on the node; the STE Check and the reference
checker.
