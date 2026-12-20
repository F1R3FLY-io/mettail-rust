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
