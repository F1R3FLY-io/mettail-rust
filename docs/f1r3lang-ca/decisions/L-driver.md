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

### Open: a `Term` with a variable does not convert

`dynamic_syntax_to_ground_term_with_binders` reads binders and variables
from a `DynamicValue::Source` only. For a `DynamicValue::Term` it meets
`NativeVariable` and returns `NativeVariablePublication`. So for Lambda's
`(lam x.x)` the events are equal and the ground terms cannot be compared.
`DynamicValue` has no other form for a variable. Escalated, not changed:
the conversion charges a budget.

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
