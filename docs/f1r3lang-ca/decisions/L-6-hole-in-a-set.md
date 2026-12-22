# L-6-hole-in-a-set decisions

Branch `f1r3lang-ca/L-6-hole-in-a-set`, from trunk `1b456382`. Session B,
22 December 2026. All of it is in `rholang-codegen`.

## What Session R found

On the node (`f1r3lang-ca/G-1-ground-leaves` 0a2f7777c,
`rholang/tests/f1r3lang_hole_in_a_set_spec.rs`): a hole inside a set does
not compile. Three tests fail with "the term has no stored form with its
holes: ArityMismatch { hole: "x" }"; a hole inside a list works.

## The cause

Neither the set's canonical order nor a count of arguments. It is a
refusal written on purpose, under a name that says something else.

A ground term's node is either positional or a collection
(`GroundTerm::coll_type`). A positional node reflects to a tagged list.
A collection reflects to its native carrier: a set to an `ESet`, a map
to an `EMap`, a bag to a soup of sends. The conversion from what the
parser reads makes a set, a bag and a map collections, and a list and a
path map positional nodes. A tuple is a positional node over a list.

Both walks that reflect a term with holes
(`rho_net_flt.rs`: the pattern walk in `PatternWalk::reflect_node`, the
construction walk in `reflect_construction_node`) had one arm for a
collection: if a hole stands anywhere under it, fail with
`FltReflectError::ArityMismatch`, naming the hole. So:

| Hole in | Before |
| --- | --- |
| a list, a path map | works |
| a tuple, first element or the rest | works |
| a set | refused |
| a map, as a key or as a value | refused |
| a bag | refused |

## The fix

Local to reflection. No stored encoding changes: no tag, no marker rule,
no byte of a term without a hole.

- The assembly of the set and the map carrier from already-reflected
  children is taken out of the ground reflector into
  `assemble_set_carrier` and `assemble_map_carrier`
  (`rho_net_lower.rs`), which the ground reflector now calls.
- **Construction walk**: a set or a map with a hole inside has each
  element (each key and value) built with the fills and is then
  assembled by the same function. A term built with a hole is therefore,
  byte for byte, the reflection of the term with the value in the hole's
  place: the `ESet` and the `EMap` sort and drop duplicates after the
  fill, as they do for a ground term. As in the ground reflector, the
  carrier does not count as ground for its parent's marker; the node
  already raises that marker when it makes collections final, and does
  the same for a set with no hole.
- **Pattern walk**: a set or a map with a hole inside is the `ESet` or
  the `EMap` with the hole's free variable among its elements, the
  connective flag set, and no remainder.
- **A bag stays refused**, with the same error. Its pattern side is a
  soup connective built elsewhere, and a bag is not one of rholang's
  collections.
- A map with a child that is no `^kv(key, value)` entry stays refused.

## Decisions

1. **A set pattern has no remainder**: `{${x}, v}` matches a set of
   exactly two elements, one of them `v`. That is what the template
   says; a remainder is not read (TD-45).
2. **Which element a hole binds is the matcher's**, when more than one
   assignment exists (`{${x}, ${y}}` against a set of two). The pattern
   says only that the elements are those.
3. **The same hole twice in a set** is two elements held equal by the
   linearity guard, so as a pattern it matches no set; built, it is a
   set of one element. Pinned as it is.
4. The error's name, `ArityMismatch`, is left as it is for the cases
   still refused: the node's text is built from it.

## What was run, and what was not

Run, passing: `rholang-codegen` `flt_hole_in_a_collection` 5 (new):

- built: a set (hole first, last, alone, two holes, the same hole twice,
  the hole's value already there), a map (hole as key, as value, both),
  a tuple (hole first, hole in the rest), a list, a set in a list in a
  set, and a set as the hole's value, each equal to the reflection of
  the filled term;
- patterns: the shape of the `ESet` and the `EMap`, the hole's level,
  the guard;
- unchanged: a list and a tuple as patterns, and a set, a map and a bag
  with no hole in both walks;
- still refused: a bag, a malformed map.

**Not run: the node's three tests, and any match.** This workspace has
no matcher: that a rholang `ESet` or `EMap` pattern with a free variable
element, and in particular a free variable as a map's key, matches as
expected is the node's matcher's, and is shown only by Session R's tests
with this commit pinned.

Also run, with the fix in: every integration test of `rholang-codegen`,
27 test binaries. 22 pass. The five that fail are the five that fail on
trunk `1b456382` without it (MT-18): `doc28_golden_listing` and the four
small-stack binaries. Nothing else fails.

Not run: the crate's unit-test target, which does not compile on trunk;
the STE Check and the reference checker.
