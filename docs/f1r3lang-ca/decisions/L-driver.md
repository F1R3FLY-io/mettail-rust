# L-driver: the shift-reduce driver for the LALR(1) tables (2026-12-20)

Session B. Branch `f1r3lang-ca/L-driver`, cut from `f1r3lang-ca/trunk` at
`7ba6cc2`. Built against Session D's table type (`L-1.md`) and its
hand-written Monoid table.

1. **A new crate, `lalr-driver` (package `mettail-lalr-driver`).** It depends
   on `mettail-lalr` and `mettail-grammar-core`. No file of `lalr` is changed.
   The workspace manifest lists the new member.
2. **The driver builds `DynamicValue::Term`, not `DynamicValue::Source`.** The
   conversion to a ground term reads a term through `RuntimeSourceView`, and
   the view gives the same events for both forms. A production becomes a
   `Term` with the rule's result sort, the production's constructor, the span,
   and one field for each `Sort` symbol of the rule, in order. A hole becomes
   `DynamicValue::TemplateHole`, which the view gives as a scalar.
3. **Places are those of the grammar core's template parser.** A text piece
   takes its length in bytes and a hole takes one.
4. **A term's span ends after the white space that follows its last token**,
   within that token's text piece. Today's parser does this, so `( 1 * 1 ) `
   has the span of all nine bytes from the bracket. The driver copies it so
   that the events are the same. A syntax error still names the token alone.
   Not known: what today's parser does with white space after a hole that
   ends a term. No Monoid term ends with a hole.
5. **The lexer reads literal tokens only**, by longest match, and skips the
   default white space (space, tab, line feed, carriage return). If a rule of
   the table uses a token with a regex or builtin pattern, the driver refuses
   the grammar and names the token. Lexer modes, channels and keyword
   reservation are not read. This is enough for Monoid and for Lambda's
   terminals other than its variables.
6. **A hole with no written sort** takes the one sort the state allows
   (`Table::holes`). If the state allows several, the driver refuses with
   the sorts; if a hole is read at two sorts, it refuses with both. Today's
   parser keeps such a hole when every reading agrees; the driver does not
   search, so it cannot try the second sort.
7. **`RuleKind::Helper` is refused**, with the helper's number. Their shape
   is not fixed.
8. **One parse or an error.** The table is deterministic, so the driver
   returns one term. There is no weight.

## Tests

`rholang-codegen/tests/lalr_driver_monoid.rs` (that crate already has the
elaborator and today's parser as test dependencies). For 15 templates, with
and without holes and white space, the driver's term and the term of
`parse_template` give the same view events (sort, constructor, span, number
of fields, hole number and sort) and the same `GroundTerm`. Errors: a wrong
symbol, a template that ends too soon, symbols after the term, a character
that begins no token, an undeclared hole, a hole where none may stand.

Run: 4 passed. `lalr`'s own 4 tests also pass on this branch; no file of that
crate changed.

## 2026-12-20: the built table, the identifier and the literals

Trunk `2dff4d0` was merged into this branch (a merge commit, not a rebase: a
rebase of a pushed branch needs a forced push, which the project forbids).
The driver now runs the tables of `mettail_lalr::build`.

9. **The lexer** takes, at each place, the longest of: a literal token; a
   built-in literal of a carrier that some sort of the grammar has; an
   identifier, if the grammar has the identifier token. At one length the
   order is literal token, built-in literal, identifier. So a keyword comes
   before an identifier of the same spelling, and `c100` is one keyword, not
   `c10` and `0`. Supersedes decision 5.
10. **A literal token that no rule of the table uses is not read.** The
    grammar core of the regex excerpt has `true` and `false` as tokens; the
    table reads them as literals of `Bool` (`Lookahead::Literal`). Without
    this rule the token would shadow the literal.
11. **The written forms**: an identifier is `[XID_Start or _][XID_Continue or
    _]*`, by the tables of the `unicode-ident` crate (new dependency; the
    grammar core states the same classes as a regex, read by `regex-syntax`.
    The two crates can differ in Unicode version. To agree with Session D).
    A string is `"` to the next unescaped `"`, decoded by
    `decode_double_quoted_string_literal`. An integer is ASCII digits, with
    no sign, held as `i128`. A Boolean is `true` or `false`. The driver
    refuses a table that reads literals of a sort with any other carrier
    (rational, fixed point, float, bytes): `UnsupportedLiteral`.
12. **The sort of a literal** is the one sort of its carrier that the state
    has an action for. Two such sorts: `LiteralSort`. The choice is made
    once a literal.
13. **Values.** `RuleKind::Literal` gives `DynamicValue::Text`, `Integer` or
    `Boolean`. `RuleKind::Variable` gives `DynamicValue::NativeVariable` of
    the rule's sort. A binder of one name gives a `NativeVariable` field of
    the binder's sort, in the place of its syntax item. One name is one
    variable in a parse; the driver does not decide which binder a use
    belongs to. Today's parser does the same: its two `x` in
    `(lam x.(lam x.x))` are one variable, and the conversion to a ground
    term finds the nearest binder.
14. **Refused by name** (`UnsupportedItem`): `CaptureIdent`, and any syntax
    item that is not a token, a sort or a binder of one name. The table
    admits `CaptureIdent` as the identifier token; no theory we have uses
    one, so its field was not compared with today's parser.
15. **Spans**: the span of a symbol reaches the start of the next symbol, or
    the end of the template. This is the white space rule of decision 4 and
    it now holds after a hole too (seen in `${0} *` at `Scalar`).

## Tests, 2026-12-20

`rholang-codegen/tests/lalr_driver_theories.rs`: 9 tests, 109 templates, on
the tables `build()` gives for Monoid, Lambda, the regex excerpt (at
`Pattern` and at `Computation`), System F with `App` declared, Overloaded,
Withheld, and two theories of the ten keywords (`c1` to `c399`), one with a
binder. Each template has one fixed outcome line: the number of parses of
today's parser, how many convert to a ground term, what the driver did, and
whether the driver's events and ground term equal today's.

Run: 9 passed; `lalr_driver_monoid` 4 passed; `mettail-lalr` 2, 4 and 10
passed. Not run: any other test of the workspace.

Counts over the 109 templates:

| Outcome | Templates |
|---|---|
| One parse today; the driver's events and ground term equal it | 41 |
| More than one parse today; the driver's events equal at least one, and its ground term equals each of today's that converts | 25 |
| Both refuse | 6 |
| A term with a bound variable: events equal one of today's parses, today's converts, the driver's `Term` does not (see below) | 14 |
| A free variable, or a hole under a binder: events equal, neither converts | 5 |
| The parsers differ (listed below) | 18 |

### Closed: a `Term` with a variable did not convert

It does now; see "The binder charges of the conversion". The 14 templates
with a bound variable give today's ground term, and the 5 with a free
variable or a hole under a binder are refused with today's error
(`FreeVariable`, `HoleUnderBinder`). The counts above are of the first run.

### Where the parsers differ

- **A keyword as a name.** Today `(lam lam.lam)` in Lambda, `(lam c1.c1)`
  in the keyword theory and `(lam y.x y)` in System F parse, with the
  keyword as the binder's name. The driver refuses: a keyword comes before
  an identifier.
- **Keywords with no space.** Today `(c1c3)` is `Pair(K1, K3)`. For the
  driver `c1c3` is one identifier, by longest match, and the term is
  refused. The same for `(c10c399)`.
- **A variable where no binder binds.** Today `c10`, `box(l)` and others
  have a second parse with the word as a variable, which does not convert;
  `box(x)`, `wrap(gone)`, `c2`, `unit` at `Term` parse and do not convert.
  The table has a variable only in a sort some binder binds, so the driver
  gives the one parse, or refuses.
- **String literals.** Today the regex excerpt refuses `"a"` (a lexer
  error at byte 0); the excerpt leaves out the token declarations. The
  driver reads it as `PLiteral` of the text.
- **Boolean literals.** Today `doneBool(true)` and `doneBool(false)` both
  give `DoneBool` of the unit value: the two are one ground term. The
  driver gives `Boolean(true)` and `Boolean(false)`.
- **Two postfix operators.** Today `.*?` is refused (`NoParse`); `PStar`
  and `POptional` are `nonassoc` at one power. The table reads it as
  `POptional(PStar(PAny))`: the state after `. *` has one item, so there
  is no conflict for the declaration to settle. For Session D.
- **A hole with no written sort and two readings.** Today `${0} *` in the
  regex excerpt has three parses (the hole as `Pattern`, and twice as
  `Scalar`) and `box(${0})` has two. The driver refuses with the sorts
  (decision 6).

## Session D's answer on the lexer (2026-12-20), and what was found

Session D: the identifier is `TokenId(0)`, `Builtin(Identifier)`, priority 0,
in every theory; keywords and punctuation are `Literal(text)` at priority 1;
built-in literals have no token and are known by the sort's carrier; when two
sorts share a carrier, take the one the state admits. The driver does this.
Two details differ in wording, not in result: the driver puts a keyword
first by kind, not by reading `priority` (all literals have 1, the
identifier 0); and it asks `Table::action` for each sort of the carrier,
not `Table::expected`.

Asked to report, by reading only:

- **The installed parser exposes its lexer.**
  `grammar-core/src/runtime.rs` has `lexical_session(source)` and
  `lexical_template_session(pieces, holes)` on the runtime parser, "without
  invoking the recognizer". The driver does not use them and was not
  compared with them token by token; it was compared with the parser's
  terms.
- **Literal syntax in the grammar core** (`normalize.rs`,
  `builtin_token_pattern`): identifier `[\p{XID_Start}_][\p{XID_Continue}_]*`;
  integer `[0-9]+`; float `[0-9]+\.[0-9]+([eE][+-]?[0-9]+)?|[0-9]+[eE][+-]?[0-9]+`;
  string `"([^"\\]|\\.)*"`; Boolean `true|false`. No pattern there for
  rational, fixed point or bytes. `string_literal.rs` decodes a string:
  `\"` and `\\` become one character, every other escape pair is kept as
  written. The driver follows these for identifier, integer, string and
  Boolean, and refuses the other carriers.
- **Seen by running**: today's parser of the regex excerpt refuses a string
  literal and gives the unit value for `true` and `false` (see "Where the
  parsers differ"). So for literals the driver has no working parser of
  today to agree with; it follows the patterns above.

## The binder charges of the conversion (ruled 2026-12-20: option A)

Ruling: the `Term` path of `dynamic_syntax_to_ground_term_with_binders`
learns the binder table, and its charges are those of the `Source` path,
event for event. The list below was written before the code.

The `Source` path (`reflect_raw_source`) makes six charges that exist only
because of binders. Each is `budget.charge(work, bytes)`:

| Name | When | Work | Bytes |
|---|---|---|---|
| Scope | a term whose constructor has binder fields in the table is met | 1 | 24 |
| Enter | a field of such a term begins, once for each binder of the term that binds in that field and whose name was already read | 1 | 8 |
| Binder | the field is a binder field and holds a variable; the leaf `^dynamic-binder` is stored | 15 + 1 | 15 + 12 |
| Lookup | a variable that is not a binder field is looked for among the binders in scope, nearest first | the number of binders passed, counting the one found; all of them if none is found | 0 |
| Bound | it was found; the leaf `^dynamic-bound:<index>` is stored | the length of that label + 1 | the length of that label + 4 |
| FreeName | it was not found; the error carries the name | the length of the name | the length of the name |

Order at one value: Enter (zero or more), then one of Scope, Binder, or
Lookup followed by Bound or FreeName. The values come in the order of the
term, each term before its fields, fields left to right.

Three refusals come with no charge of their own: a hole under a binder
(`HoleUnderBinder`), a binder field that holds a sequence
(`MultipleBinder`), a binder field that holds anything else that is not a
variable (`SourceValuePublication`). A constructor whose binders the table
could not place is refused with `UnsupportedBinderShape`.

Every other charge of the two paths is not about binders and is left as it
is: on the `Source` path one `(1, 14)` for each value, the charges of the
view for reading the source record, and the charges of leaves and assembly;
on the `Term` path one `(1, 0)` for each task, `(n + 1, 10(n + 1))` for a
term of n fields, and the same charges of leaves and assembly. These two
sets already differ for a term with no binder (Monoid), before this change.

### Built (2026-12-20)

`rholang-codegen/src/dynamic_reflection.rs`:

- `BinderCharge` names the six charges and `BinderCharge::amounts` is the
  one place their work and bytes are written. Both paths charge through
  `charge_binder`. The `Source` path's six `budget.charge` calls were
  replaced by it with the same amounts; nothing else on that path changed.
- The `Term` path keeps its own stack of scopes. A term whose constructor
  has binder fields visits its fields by index (`VisitField`), so it knows
  the binder field and which binders enter; `LeaveField` takes them out of
  scope and is not charged, because it is not a task the path had before.
- Feature `charge-trace` (off by default) records every charge and every
  binder charge of the thread, for the test. With it off the crate has no
  new code but the above.

Consequences for inputs that existed before, by reading the code (the old
`Term` path was not run again for comparison):

- A `Term` with no variable, with or without a binder table, makes the
  charges it made before.
- A `Term` that holds a `NativeVariable` was refused with
  `NativeVariablePublication`. With a binder table it now converts, or is
  refused with `FreeVariable` after a Lookup and a FreeName charge. Today's
  parser gives a lone variable (`x` at `Term`) as a bare `NativeVariable`,
  not a `Source`, so that input changes its error from
  `NativeVariablePublication` to `FreeVariable`. Without a binder table
  nothing changes.

Test `charges::both_paths_make_the_same_binder_charges`
(`cargo test -p rholang-codegen --features charge-trace --test
lalr_driver_theories`): 21 templates, each parsed by today's parser
(`Source`) and by the driver (`Term`), each converted with the trace on.
Asserted for each: the same result, and the same binder charges in the same
order. Pinned for each: the number of charges and the totals of work and
bytes on both paths.

**The binder charges are equal. The totals are not, and were not before.**
The other charges of the two paths differ, as the list above says:

| Template | Binder charges (both paths) | `Source` path: charges, work, bytes | `Term` path: charges, work, bytes |
|---|---|---|---|
| `(1*1)` (Monoid, no binder) | none | 77, 94, 443 | 24, 38, 107 |
| `(lam x.x)` | Scope, Binder, Enter, Lookup 1, Bound: work 36, bytes 79 | 78, 122, 540 | 19, 60, 150 |
| `(lam x.(lam y.(x y)))` | 10 events: work 73, bytes 158 | 187, 279, 1283 | 38, 121, 319 |
| `(lam f.(lam x.(f (f x))))` | 12 events: work 92, bytes 178 | 243, 360, 1652 | 47, 152, 384 |

Most of the `Source` path's charges are the view's, for reading the record
today's parser builds (its arguments and their paths). A `Term` has no such
record. To make the totals equal, the `Term` path would have to charge for
a record that does not exist. Not done; for a ruling.

## What the driver must expose for the fork on an untyped hole

Today `parse` runs to the end or to an error, and at a hole with no written
sort and two possible sorts it returns `HoleSort { id, at, sorts }`. For a
fork above it (one branch a reading, at most 64, `choose_reading` on top)
the driver needs:

1. **A parse that stops and goes on.** `Parse::new(table, grammar, sort,
   lexemes, end)` and `Parse::step_to_choice() -> Stopped`, where `Stopped`
   is `Done(DynamicValue)`, `Refused(DriverError)` or
   `Choice { hole, at, sorts }`. The sorts are those `Table::holes(state)`
   gives, in the order of `CategoryId`, so every validator forks in one
   order.
2. **`Parse::choose(sort)`**, which reads the hole at that sort and goes on.
3. **`Parse: Clone`**, cheap enough to do at a choice. Its state is the
   stack (state, span, value, text), the place in the lexemes, the sort
   each hole was read at, and the one-name-one-variable map. The values on
   the stack are owned `DynamicValue`s; a clone copies them. If that is too
   much work under the cap, the stack must share its lower part.
4. **The count of what a branch did** (shifts and reductions), so the fork
   can charge and can stop at its cap before a branch runs away.
5. **The rule "one hole, one sort" stays inside a branch**: a hole read at
   `Pattern` in a branch must be `Pattern` at its second use in that
   branch, or the branch is refused (`HoleSorts`).

Literals with two possible sorts (`LiteralSort`) are the same case and can
use the same `Choice`. None of this is built.

## The lexer against the lexer of today (2026-12-20)

Test `the_lexer_against_the_lexer_of_today`: for the 109 templates, the
driver's lexemes against the accepted edges of `lexical_template_session`.
Today's lexer keeps every token that can begin at a place (the longest of
each kind); the driver keeps one.

| Result | Templates |
|---|---|
| The same tokens, and today reads no other at those places | 22 |
| The driver's token is one of today's; today also reads others there | 81 |
| Both refuse | 2 |
| Only today refuses (a string literal, `"a"`) | 2 |
| Today has no literal where the driver reads `true` or `false` as a literal of `Bool` | 2 |
| Only the driver refuses | 0 |

What today reads besides, in the 81: every keyword that is a word also as
an identifier (`lam`, `k`, `box`, `c10`); a shorter keyword at the start of
a longer one (`c1` and `c10` in `c100`; `go` in `gone`; `true` in `truey`);
`(` at the start of `()` and `(?!)`. These are the readings that give
today's parser its second parses.

## The identifier classes: `unicode-ident` or the grammar core's regex

Checked by a scratch program over all 1,112,064 scalar values, with the
versions in `Cargo.lock`: `unicode-ident` 1.0.27 has 17,470 identifier-start
characters and 17,559 identifier-continue characters that `regex-syntax`
0.8.12 does not have (first: U+0558), and none the other way. Today's lexer
is built from the `regex-syntax` classes. So decision 11's worry was real.

Changed: the driver now parses `builtin_token_pattern(Identifier)` with
`regex-syntax` once a process and keeps the two classes as sorted ranges
(685 and 800 ranges); a character is found by binary search, at most 10
steps. `unicode-ident` is no longer a dependency of the driver;
`regex-syntax` is, at the version the grammar core already uses. If the
pattern is ever not "one class, then a class repeated", the driver refuses
a grammar that has the identifier token. Test: U+0558 as a binder name is
refused by both parsers; U+03B1 is read by both.

## Inherited: `true` and `false` are one value in today's parser

Smallest input, run (test `today_true_and_false_are_one_value`):

    Theory B() { Types { noadmit Bool = bool; } Terms { T . |- "t" : Bool; } }

At sort `Bool`, the templates `true` and `false` each give one parse whose
`syntax` and `value` are both `DynamicValue::Unit`, and the two convert to
one ground term. The driver gives `Boolean(true)` and `Boolean(false)`.
The same is seen inside a term: with `D . b:Bool |- "d(" b ")" : C`,
`d(true)` and `d(false)` are both `D` of the unit value.

Where the value is dropped, by reading: `mettail-elab/src/schema.rs`, near
line 5307, gives every terminal, `true` and `false` of a `bool` sort among
them, the token `terminal/<text>` with `decoder: TokenDecoder::Unit`. The
core does mark the two tokens `WpdaTokenObservation::BooleanText`, and
`TokenDecoder::Boolean { true_text, false_text }` exists, but it is not
used here. So the token's payload is the unit value, and the literal of the
sort passes it on. `prattail/src/grammar_core_bridge.rs` line 231 does the
same for the macro frontend.

**A second fault, found by running the first reproduction I wrote**
(test `today_refuses_true_at_an_admitted_bool_sort`): when the `bool` sort
is admitted and exported,

    Theory B() { Types { Bool = bool; } Exports { Bool; } Terms { T . |- "t" : Bool; } }

today's parser refuses `true` and `false` at `Bool` with
`Reduction("original WPDA realization: semantic-key construction did not
produce one balanced root")`; `t` parses. The same error comes for
`d true` when a production of an exported sort has a `Bool` field. Where
in mettail it arises was not looked for.

## Rulings of 2026-12-20, 19:38

- **Takes effect at switch-over**: a lone variable, with a binder table, is
  refused with `FreeVariable` (after a Lookup and a FreeName charge) and no
  longer with `NativeVariablePublication`. Accepted.
- **No charge is added to the `Term` path** while the question of the
  totals is with Meredith.
- **Consensus constants of this crate**, beside the caps of the table
  (`MAX_STATES` 4,096 and `MAX_KERNEL_ITEMS` 32,768 in `mettail-lalr`):
  `regex-syntax` is pinned at exactly `=0.8.12` in `lalr-driver/Cargo.toml`.
  It gives the identifier classes: 685 ranges for the first character and
  800 for the rest. `lalr-driver/tests/identifier_classes.rs` fails if
  either table changes in size or content (a fingerprint of the ranges).
  A change of either needs a protocol version. Not pinned by me:
  `grammar-core/Cargo.toml` asks for `regex-syntax = "0.8"`; today's lexer
  takes whatever the lock file gives. That file is not mine.

## The resumable parse (built 2026-12-20, for Session S)

In `mettail_lalr_driver`:

- `Parse::new(table, grammar, sort, lexemes, end)`; lexemes from `lex`, the
  end from `end_of`.
- `Parse::step_to_choice() -> Stopped`: `Done(DynamicValue)`,
  `Refused(DriverError)`, or `Choice { hole, at, sorts }`. `hole` is the
  number of a hole with no written sort, or `None` for a built-in literal
  that two sorts of one carrier may read. `sorts` are in the order of
  `CategoryId`.
- `Parse::choose(sort)`: takes one of the sorts given; then
  `step_to_choice` goes on. Refused: `NoChoice` (nothing waits),
  `NotOffered` (a sort not given; the choice still waits). A second
  `step_to_choice` without `choose` is `ChoiceWaits`; after the end it is
  `Ended`.
- `Parse: Clone`. A clone copies the stack with the values on it, the place,
  the sort of each hole read, and the names seen. Nothing is shared between
  a parse and its clone but the table, the grammar and the lexemes.
- `Parse::shifts()` and `Parse::reductions()`: what this parse has done
  since `new`, clones included from the count at the clone.
- There is no charge and no cap in it.
- One hole, one sort, inside a branch: a hole chosen as `Pattern` is
  `Pattern` at its next use, and where that place does not admit `Pattern`
  the branch is refused (`Syntax`).
- `parse` and `parse_template` are as before: they refuse at a choice with
  `HoleSort` or `LiteralSort`.

Tests: `a_parse_stops_at_a_choice_and_each_branch_goes_on` (six templates;
every finished branch gives a ground term today's parser also gives;
`${0} ${1}` gives four branches; `nEval(${0}, ${0})` gives two, both
refused) and `a_choice_is_taken_once_and_only_from_the_sorts_given`.

## Run at the head, 2026-12-20

`lalr_driver_theories` 15 passed with `charge-trace` off and 16 with it on;
`lalr_driver_monoid` 4; `bound_variables` 9; `theory_text_to_stored_value`
5; `mettail-lalr` 2, 4 and 10; `mettail-lalr-driver` 1.

## What the driver hands over for a written ground scalar (proposed 2026-12-21, for Session R)

Written before the lexer for the fifteen scalars is committed. Session R's
rule: the stored bytes of a literal are decided by one function, rholang's
own normalization, from the literal as rholang reads it; the position only
checks the kind. Session B has no channel to Session R, so this is a
proposal until R agrees through the manager.

**The driver decodes nothing.** It hands over the kind and the text.

- `parse` and `parse_template` return `Parsed { term, literals }`.
  `Parse::step_to_choice` gives `Stopped::Done(Parsed)`.
- `literals` has one `GroundLiteral { slot, sort, kind, written, span }`
  for each ground scalar written in the template, in the order written.
  - `written` is the token as it stands in the template, whole: `7i32`,
    `-1.5e3f64`, `"a\"b"` with its quotes, `` `rho:io:stdout` `` with its
    backquotes, `true`. Nothing is trimmed, unescaped or normalized.
  - `kind` is one of the fifteen `GroundKind`s. It is what the form of the
    token says: `7` is `Int`, `7i64` is `Int`, `7i32` is `Int32`, `7u8` is
    `UInt8`, `7n` is `BigInt`, `7r` is `BigRat`, `1p2` is `FixedPoint`,
    `1f64` is `Float64`, `1f32` is `Float32`.
  - `sort` is the sort of the position, which the table took the literal
    at. The driver has checked that the ground kind of that sort is
    `kind`: `7` where an `Int32` is taken is refused (`LiteralKind`).
  - `slot` is a hole number that no hole of the template has: the first is
    one more than the largest declared hole number.
- **In the term the literal stands as a hole**:
  `DynamicValue::TemplateHole { id: slot, category: sort }`. The conversion
  to a ground term writes it as it writes any hole, `^free(<name>)`, under
  the name the caller gives for the slot.
- **The node fills the slot** with `normalize_ground` of `written`, read by
  rholang's own parser, when the term is compiled. So a written scalar is
  a hole bound at compile time to the value rholang makes of the same
  text, and "the same value written and through a hole give the same
  stored bytes" holds by construction. Range errors (`256u8`), the cut of
  a fixed-point number at its scale and the bits of a float are the
  node's, from the one function.
- **What the driver does refuse**, because it must name a kind to choose
  the sort: a sized integer or float of a width the node does not have
  (`7i8`, `1f128`), with the node's own text for that refusal.
- **Not looked at by the driver**: whether the value fits (`256u8`,
  `9223372036854775808`), a fixed-point scale, a float out of range.

**Why a hole and not a leaf value.**

- `DynamicValue` has no value for a URI or a float, and its `Integer`
  carries no width; the label of a leaf (`^dynamic-integer:7`) cannot say
  `Int32` from `Int`. A leaf value would need a new variant in the grammar
  core and a new label in the codec, or the sort of the position at every
  reader.
- A decoder in mettail would be a second function deciding the bytes.

**What it costs, and is not built.**

- The conversion refuses a hole under a binder (`HoleUnderBinder`). So a
  scalar written under a binder is refused with that error until the
  conversion is told which holes are literal slots. None of the six
  theories has a binder and a ground sort together.
- The node must do the fill. With `G-1-ground-leaves` a hole of a builtin
  sort is already ground by its sort at compile time.

**The other shape**, if R prefers it: the same `GroundLiteral` table, and
in the term a leaf `DynamicValue::Text(written)` in place of the hole. The
kind is then readable from the text alone, since the text is a rholang
token. Against it: the conversion writes `^dynamic-text:<hex>`, which is
also the label of a decoded string, so a reader cannot tell a written
`7` from the string `7` by the label.

## Objections to Session D's design note (2026-12-21)

The note is on f1r3node-rust `f1r3lang-ca/N-1-collections-note` at
`6eda60175`. Read whole; rholang-rs read at the node's pin `360a286`.

### `ground-types.md`, section 10 (signed integers)

1. **Yes, the driver can ask the table, and now does.** The lexer no
   longer runs before the parse. The parse asks for one symbol at a time
   and says, for a scalar that begins with `-`, whether the state on top of
   the stack has an action for a literal of a sort that form can be. This
   is sound for an LALR(1) table: a symbol that can come next has an action
   in the state before any reduction is made. Built and tested.
2. **Only the sign asks the table.** Everything else stays longest match
   at every place, as ruled on 20 December (a keyword cannot be a name;
   keywords need a separator). "As tree-sitter does" taken for every token
   would undo that ruling: `(c1c3)` would be two keywords again.
3. **A consequence the note does not state.** In a theory that has a
   juxtaposition as well as an infix `-`, the table takes a literal after
   an operand. There `7-1` and `7 -1` are `7` applied to `-1`, and only
   `7 - 1` is a subtraction. Rholang has no juxtaposition, so rholang
   never shows this. Pinned in a test. A theory's author must know it, or
   the rule needs a second condition.
4. **Unsigned forms have no sign**: `uint8(-7u8)` is a syntax error, since
   no literal with a sign is taken there.

### `ground-types.md`, section 6 (carriers and decoders)

5. **No decoder in mettail at all** (Session R's rule, and mine). The note
   asks for an unquoting string decoder and for floats decoded as text.
   Both make mettail a second place that decides bytes. The driver hands
   over the kind and the text as written and the node normalizes; see "What
   the driver hands over". With that, sections 3, 4 and 6 need no decoder
   of any token, and `DynamicValue` needs no float and no URI.
6. **If a string decoder is written anyway, it must not unescape.**
   Rholang's parser (`ast_builder.rs`, `alloc_string_literal`) stores the
   text between the quotes, one quote off each end, and `normalize_ground`
   stores that text unchanged. The stored string of `"a\nb"` is five
   characters with a backslash. mettail's
   `decode_double_quoted_string_literal` turns `\"` and `\\` into one
   character, so it would store other bytes than rholang does.
7. **The string token is narrower than mettail's.** Rholang's is
   `"([^"\\]|(\\[0nrt\\"])|(\\[0-9]+))*"`: `"a\qb"` is not a string. The
   grammar core's built-in string pattern takes any escaped character.
   The driver follows rholang's.
8. **The grammar core cannot tell the driver a sort's width.** `Category`
   has the carrier's kind only (`Integer` for `Int`, `Int32`, the four
   unsigned and `BigInt` alike), and the table has less. The driver
   therefore reads the ground kind from the reserved sort name
   (`GroundKind::of`). That is right only while no theory can give a
   reserved name another carrier, which section 7 of the note rules. The
   core should carry the ground kind, or the native type, on the category.
9. **Sorts of another name with a builtin carrier** (`Scalar = String`,
   `Small = i8`). The note says they keep today's stored form and are not
   ground sorts. The driver cannot see a width for them and has one way of
   reading a literal, so it reads them by carrier: a `String` carrier as a
   rholang string, an integer carrier as `Int` (so `7` and `7i64` only),
   and hands over kind and text like the others. Sections 4 and 6 disagree
   here: section 4 says a term refuses `7i8`, section 6 keeps `i8` sorts.
   For Session D to say what a literal of `Small = i8` is written as.
10. **`Uri` cannot be tested through a theory** until it has a carrier and
    the table a literal rule for it. The token and the kind are built and
    tested alone.
11. **A fixed-point scale is unbounded in the node** (read, not run):
    `decimal_str_to_unscaled` pads the fraction to `scale` characters, and
    the scale is any `u32`. `1p4000000000` asks for a four-gigabyte string
    from a twelve-byte literal. This is rholang's own normalizer, with or
    without theories. For the inherited-bugs sheet.

### `collections-in-terms.md`, section 4 (the tokens a collection brings)

12. **`Set` as a word.** With longest match and "a keyword before an
    identifier", `Set` is a keyword at every place of such a theory, not
    only where an element is expected: a binder cannot be named `Set`, and
    `Setx` is an identifier. That is the ruled behaviour of 20 December for
    every keyword; the note's "where an element is expected" is narrower
    than what the driver does.
13. **`{` against `{|`, `(` against `()`**: longest match in the lexer
    settles them, as the note says. But the lexer reads only tokens some
    rule of the table uses, so `{|` is read only in a theory whose table
    has a path map.
14. **The scalar tokens are not tokens of the theory.** The driver reads a
    scalar form when some sort of the table's literal rules can hold it,
    not from a token list. If the element sort brings all fifteen scalars
    into every collection-using theory, then in such a theory every scalar
    form is read at every place: `7n` is a big integer and not `7` and a
    name `n`; `1p2` is a fixed-point number. A theory with its own tokens
    of those shapes changes meaning when it gains a collection.
15. **A backquote inside a term.** The note has it (`ground-types.md`,
    section 3). For the driver it means: a URI is read in a template
    only when the term was opened with the fence or the brace, and the
    driver does not know which opener was used. The refusal that names the
    cause must come from the node.
16. **The 256-byte cap** counts the written scalars. A slot costs nothing
    more in the template.

## Built 2026-12-21: the fifteen scalars

Trunk `caba9e1` merged in. Supersedes decisions 9 to 13 where they speak
of literals.

- `lalr-driver/src/ground.rs`: the ten literal tokens of
  `rholang-tree-sitter/grammar.js` (lines 722 to 731 at `360a286`), token
  for token, written by hand as matchers; `GroundKind` (the fifteen);
  `GroundForm` (the ten tokens); `kind(form, written)`. No value is
  decoded.
- `Lexer`: one symbol at a time (`Lexer::next`), with the sign question
  asked of the caller. `lex` remains for tests and reads every sign as a
  literal.
- A scalar form is read at all only if some sort of the table's literal
  rules has a kind that form can be. A theory with no such sort reads no
  scalar: Monoid's `1` is still its keyword.
- The hand-over is as proposed above: `Parsed { term, literals }`, a slot
  in the term.
- New refusals: `LiteralKind` (`7` where `Int32` is taken), `Literal` (a
  width the node does not have, with the node's text).
- The old refusal of a whole table for a `Bytes` sort is gone: a
  `ByteArray` enters by a hole and has no written form.

**For Session S: the resumable parse changed its signature.** It is now
`Lexer::new(table, grammar, pieces, holes)` and
`Parse::new(table, grammar, &lexer, sort)`; `step_to_choice` gives
`Stopped::Done(Parsed)`. `choose`, `Clone`, the counts and the refusals
are as before. The parse lexes as it goes, so a branch after a choice may
read a later `-` differently from its sibling.

**Not built.**

- Nothing on the node. The fill of a slot is the node's.
- The conversion does not know a slot from a hole, so a scalar written
  under a binder is refused (`HoleUnderBinder`).
- `Uri` through a theory (objection 10). Collections and the process.
- The elaborator's predeclaration: the test theory declares its ground
  sorts by hand, with the reserved names and the carriers of the note.

**Tests, all run and passing.**

- `lalr-driver/tests/ground_forms.rs`, 2: 48 texts against the token each
  begins with, and 20 tokens against their kind or the node's refusal.
- `rholang-codegen/tests/lalr_driver_ground.rs`, 8: each of 14 sorts
  through a hole (sort written, sort not written, wrong sort); each of
  the 13 with a written form, written (19 templates); the form of the
  token against the sort (17); values the driver does not judge (4); the
  sign in a theory without juxtaposition (10) and with it (5); a theory
  with no ground sort.
- Still passing after the change: `lalr_driver_theories` 16 with
  `charge-trace` on, `lalr_driver_monoid` 4, `bound_variables` 9,
  `theory_text_to_stored_value` 5, `mettail-lalr` 3, 4 and 12,
  `identifier_classes` 1.
- Not run: anything else in the workspace; `lalr_driver_theories` with
  the feature off after the change.

In `lalr_driver_theories` the two Boolean tests now assert the hand-over
(`Bool`, `true`) in place of a decoded value, and the lexer comparison
names the literal `Bool` where it said `Boolean`.

## Rulings of 2026-12-21, 06:31 and 06:33

- **The hand-over is agreed with Session R**: kind and exact token text,
  the slot in the term, the node fills the slot. It is no longer a
  proposal.
- **Kept, as ruled.** `Set` is a keyword at every place of a theory that
  uses a collection. In such a theory all fifteen scalar forms are read at
  every place (objections 12 and 14 stand as recorded behaviour, not as
  open points).
- **The sign (TD-41).** Where the current state takes both the theory's
  own token that begins with `-` and a signed literal, the `-` is the
  operator. White space does not change the meaning.
  - Built: `Lexer::next` takes a second question, whether the state takes a
    token of the theory. A scalar that begins with `-` is read only where
    the state takes such a literal and does not take the theory's token
    that begins at the same place.
  - `7-1`, `7 -1` and `7 - 1` all subtract, in a theory with a
    juxtaposition and in one without. `7 - -1` and `7--1` subtract `-1`:
    after the operator the state takes a literal and no operator. `-7-1`
    is `-7` less `1`: at the start no infix `-` can come.
  - **How a negative argument is written** where an operator could come
    (after an operand, in a theory with a juxtaposition): inside the
    theory's own grouping, `7 (-1)` or `7 int(-1)`, where the state after
    the opener takes a literal and no operator; or through a hole, `7 ${x}`
    with `x` bound to `-1`.
  - The rule is stated for every token of the theory that begins with
    `-`, not only an infix one. A theory with a prefix `-` reads `-7` at
    the start as its prefix operator on `7`, never as the literal `-7`.
    No theory we have has one; not tested.
  - The test of the earlier behaviour (`7-1` as an application) is
    replaced by `where_an_operator_and_a_sign_can_both_come_it_is_the_operator`.
    Objection 3 is closed by this ruling.

## Slots under a binder (built 2026-12-21)

A slot is closed: it stands for a scalar, not for a term with variables.
`dynamic_syntax_to_ground_term_with_slots` takes the set of slot numbers
beside the binder table. A hole whose number is in the set is not refused
under a binder; it is written as any hole, `^free(<name>)`. A hole not in
the set is refused there as before (`HoleUnderBinder`). The other entry
points are unchanged and know no slot.

- No charge is added: the test for the set is made where the refusal was,
  and a term with no binder is charged the same with the set as without
  (asserted for one term).
- Only the `Term` path knows slots. A `Source` value comes from today's
  parser, which reads no scalar.
- Test `a_written_scalar_may_stand_under_a_binder`: `(lam x.(x 7))`
  converts with the set and is refused without it; a hole under the
  binder is refused with the set given.

## For Session D: the scalar kind in the grammar core

Ruled: the grammar core carries the scalar kind; the driver does not read
it from the sort's name. What the driver needs, and nothing more:

- on `Category`, one field that is `None` for a sort of the theory and
  otherwise one of the fifteen kinds (`Bool`, `Int`, `String`, `Uri`,
  `ByteArray`, `Int32`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `BigInt`,
  `BigRat`, `FixedPoint`, `Float64`, `Float32`);
- the table's literal rule for every such sort that has a written form
  (`Uri` included, whatever its carrier), and none needed for
  `ByteArray`;
- for a sort of another name with a builtin carrier (`Scalar = String`,
  `Small = i8`): either a kind, or `None` and no literal rule. Today the
  driver reads those by carrier; with the field it will read only what the
  field says.

Until the field exists the driver uses `GroundKind::of`, by name and then
by carrier. When it exists, `GroundKind` should be the core's type, and
the driver's becomes a re-export of it.

## For Session S: what is final in the resumable parse

Final: `Lexer::new(table, grammar, pieces, holes)`,
`Parse::new(table, grammar, &lexer, sort)`, `step_to_choice`, `choose`,
`Clone`, `shifts`, `reductions`, `Stopped` with `Done(Parsed)`, `Parsed`
and `GroundLiteral` with their fields, and the refusals.

What may still move:

- `GroundKind` becomes the grammar core's type when Session D adds it.
  The name and the fifteen cases stay; the path of the import may change.
- `Lexer::next` and `lex` are not part of what a fork needs and changed
  today (a second question). Do not build on them.
- When collections come, `Parsed` may gain a field. Nothing in it will be
  taken away.

## Run at the head, 2026-12-21

`lalr_driver_theories` 15 with `charge-trace` off and 16 with it on;
`lalr_driver_ground` 9; `lalr_driver_monoid` 4; `bound_variables` 9;
`theory_text_to_stored_value` 5; `mettail-lalr` 3, 4 and 12;
`mettail-lalr-driver` 2 and 1.

## The size of a table form for collections (measured 2026-12-21, for Session D)

A model, not the table form: `mettail_lalr::build` refuses a collection
syntax item today. `rholang-codegen/tests/lalr_collections_size.rs`
writes each kind as the ordinary productions its table form would need
and measures `build` on it. Session D was not consulted on the model; the
shape of the helper rules is D's to choose, and the counts move with it.

**The model.** One element sort `El`, with a constant so that it is not
empty. A comma-separated sequence is two rules, left-recursive
(`Els -> El` and `Els -> Els "," El`), shared by list, tuple, set and the
paths of a path map. Empty collections are a rule each. A tuple is
`( El , )` or `( El , Els )`. A map has a pair `El : El` and a sequence of
pairs. A path map is `{| paths |}`, a path being `[ Els ]`. A zipper is a
sort with no production, used at one constructor argument. One
constructor of the theory uses `El`.

| Theory | Productions | Rules | States | Kernel items | Set unions |
|---|---|---|---|---|---|
| base (one constructor, `El` with one constant) | 2 | 4 | 10 | 10 | 28 |
| base and List | 6 | 9 | 20 | 23 | 152 |
| base and Tuple | 6 | 9 | 22 | 27 | 208 |
| base and Set | 6 | 9 | 21 | 25 | 186 |
| base and Map | 7 | 11 | 26 | 29 | 219 |
| base and PathMap | 10 | 15 | 33 | 39 | 312 |
| base and Zipper | 3 | 6 | 16 | 16 | 44 |
| base and all six | 22 | 30 | 70 | 88 | 1,090 |
| base and 13 scalars as elements | 15 | 43 | 75 | 75 | 392 |
| base, all six and 13 scalars | 35 | 69 | 135 | 153 | 3,001 |

- What one kind adds over the base: List 10 states, 13 kernel items, 124
  set unions; Tuple 12, 17, 180; Set 11, 15, 158; Map 16, 19, 191; PathMap
  23, 29, 284; Zipper 6, 6, 16. List, Tuple, Set and PathMap each include
  the two sequence rules; together they share them, so all six add 60
  states, not the sum.
- With all six kinds and thirteen scalars as elements the table has 135
  states, 153 kernel items and 3,001 set unions, against caps of 4,096,
  32,768 and 1,048,576. The set unions grow fastest: every element form
  can follow every opener.
- Thirteen scalars, not fifteen: `Uri` cannot be declared yet and
  `ByteArray` has no written form.
- The model is conflict-free in all sixteen combinations built, with no
  declaration of associativity. A theory's own parenthesised production
  cannot meet the tuple, since a term of a theory is an element only
  through a hole.
- The driver reads a nested collection of the model today
  (`use([1, (2,), (3, "a"), Set(4n, true), {5: [6]}, {}, {| [7u8], [] |}, [], Nil])`),
  each scalar handed over as written, because in the model the helper
  rules are ordinary productions. `[1,]`, `((1))` and `{1}` are refused.

**What step 3 still needs from the driver**, once the real table form
exists: values for the helper rules (`RuleKind::Helper` is refused today),
which is the collection value the conversion and the node agree on. That
agreement (a bare rho collection or a marked node, Session R's open
question in `G-1-ground-leaves.md`) is the part with no date; the driver's
own part is about a day after it and after the table form.

## Ruling of 2026-12-21, 07:02: the prefix minus

Ruled: TD-41 covers every token of the theory that begins with `-`, as
built. Kept; no code changed.

Test `a_prefix_minus_of_the_theory_is_the_operator`, on a theory with
`Neg . x:E |- "-" x : E`:

- `-7` and `- 7` at the start are `Neg` of `7`. `--7` is `Neg(Neg(7))`.
- **The theory's parentheses do not give the literal**: `(-7)` is
  `Paren(Neg(7))`, because after the `(` the operator can come too. This
  corrects what was written above for the infix case, where `7 (-1)` does
  give the literal: there the state after `(` takes no infix operator.
- **The literal `-7` is written** where the table takes an `Int` and no
  operator, in this theory the argument of a constructor of the ground
  sort, `int(-7)`; or it comes through a hole, `${x}` with `x` bound to
  `-7`.
- So in a theory with a prefix minus over a sort that an `Int` can begin,
  a negative literal has no bare written form at a place of that sort.

## Ruling of 2026-12-21: the collection value

Ruled: a collection in a stored term is the bare rho collection, with no
marker node. So nothing of step 3 waits on Session R. The driver waits
only on Session D: the scalar kind on the category, and the table's helper
rules for a sequence.

The six configurations of the sizing model that were built but not kept
(each kind alone beside the thirteen scalars) are now a test,
`each_kind_beside_the_scalars_is_conflict_free`: states 85, 87, 86, 91, 98
and 81 for List, Tuple, Set, Map, PathMap and Zipper.
