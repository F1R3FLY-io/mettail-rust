# G-8-grouping: a production that only groups

Branch `f1r3lang-ca/G-8-grouping`, cut from `f1r3lang-ca/trunk` at
`70c92829`.

Ruled by Meredith, 21 December, 16:42: a grouping production is marked as
grouping and leaves no node; `(t)` stores as `t`. BNFC's coercion is the
model. This branch is the mark in the DDL and the front end. The driver's
conversion, which drops the node, is Session B's.

## The written form (proposed)

A word after the result sort, where `left`, `nonassoc` and `prefix(n)`
already go:

    Group . t:Term |- "(" t ")" : Term grouping;

The production keeps its label. The label is in no stored term; it is what
a refusal names (a conflict, a shape error). BNFC writes a coercion with
the label `_`; I did not take that, because two such productions in one
theory would then have one name between them and a conflict could not say
which it means.

In the DDL's wire form it is the word attribute `grouping`
(`term-attr-word`), beside the associativity words.

## What a stored theory holds

The production's entry in `terms` gains one key, `"grouping": true`. A
production that is not marked has no such key, so a theory with no mark is
stored byte for byte as before. The mark is part of the theory: the same
production with and without it gives different stored bytes and so a
different theory hash.

In the grammar core the production's classification has `grouping: true`
(`ProductionClass::grouping`, a new field that reads as false when
absent). That is what the driver reads.

## Decisions made here

1. **The table does not look at the mark.** A marked production gives the
   same table, byte for byte, as the same production unmarked. Admission
   and its refusals are unchanged.
2. **The shape is checked in the front end.** A grouping production has
   one argument, of plain sort equal to its result sort, written once,
   with a token first and a token last. Anything else is refused:

   ``term `G` is marked grouping; a grouping production takes one argument
   of its own sort `S` and writes it once, between tokens``

   A token on one side only (`"!" e`) is refused by this too. It would be
   an operator that leaves no node, and it conflicts with the theory's
   other operators like any undeclared prefix.
3. **A second grouping production for the same sort is allowed** when it
   is written with other tokens (`"[" e "]"` beside `"(" e ")"`). Two
   written alike are refused by the table with the existing reduce-reduce
   text, naming both. No new text.
4. **A grouping production cannot be named in an equation or a rewrite**:

   `` `Equations` mentions `Group`, a grouping production, which builds no
   term``

   (and the same with `Rewrites`). It builds no term, so a rule over it
   could never apply.
5. **The mark is written once**: a second `grouping` on one production is
   the parser's "duplicate grouping".

Texts 2 and 4 are new and reach install with the `elaboration-failed`
prefix. They are consensus once accepted.

## For the other sessions

- **B (driver):** at the reduction of a production whose classification
  has `grouping`, the result is the argument's node. **B (image):**
  `generate` should leave a marked production out of the signature, or a
  pattern could name a constructor no stored term has. Not done here.
- **S:** until the node reads terms with the driver, the old parser
  ignores the mark and keeps the node. Whether the dropped reduction is
  charged is S's.
- **R:** nothing; a stored term never has the label.

## What was run

`lalr/tests/grouping.rs`, 9 tests. `mettail-lalr`, `mettail-lalr-driver`,
`mettail-grammar-core`, `mettail-elab`, `mettail-oslf-image`: all pass.
Not run: the DDL wire form of the mark (compiled, no test of its own);
the rest of the workspace.
