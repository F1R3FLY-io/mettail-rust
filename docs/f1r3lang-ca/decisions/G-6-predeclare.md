# G-6-predeclare: the ground sorts a theory has without declaring them

Branch `f1r3lang-ca/G-6-predeclare-2`, cut from `f1r3lang-ca/trunk` at
`8b49f09b`, with B's `f1r3lang-ca/L-4-collections` at `ea570b9f` merged
first (tuple tests and notes).

Ruled before this branch (21 December): option B. The stored theory holds
only what its author wrote. The ground names are resolved at each stage and
added when the grammar core is built. There is no tuple kind.

## Decisions made here

1. **Names.** `grammar-core/src/core.rs` holds the reserved names:
   `ELEMENT_SORT` (`F1r3langTerm`), `PROCESS_SORT` (`F1r3langProc`), the 15
   scalar names through `ScalarKind::sort_name`, and `GroundSort::of_name`
   to ask whether a name is one of them. The collections are not sorts of
   their own in the core: a collection is a term of the element sort.

2. **Carriers.** A scalar rholang's carrier spelling covers keeps that
   spelling. `Uri`, the process and the element sort are `Carrier::Extern`
   with fixed names: `f1r3lang:ground:uri`, `f1r3lang:ground:process`,
   `f1r3lang:ground:term`. All are declared `noadmit`.

3. **When a sort is added.** Only when the theory's terms mention it and
   the theory does not declare it. A theory that mentions none has the same
   core as before, so no existing table or fingerprint moves. Order is
   fixed: the scalars in `ScalarKind::ALL` order, then the process, then the
   element sort, all after the theory's own sorts.

4. **The element sort's productions.** Mentioning `F1r3langTerm` adds every
   scalar that has a written form, and these productions into the element
   sort, in this order: one cast per such scalar (`F1r3lang<Scalar>`, syntax
   the scalar alone), then

   | constructor | written |
   | --- | --- |
   | `F1r3langList` | `[` elements `,` `]` |
   | `F1r3langTuple` | `(` first `,` rest `,` `)` |
   | `F1r3langSet` | `Set` `(` elements `,` `)` |
   | `F1r3langMap` | `{` key `:` value `,` `}` |
   | `F1r3langPathMap` | `{|` elements `,` `|}` |

   Every collection item in them carries `trailing_separator`. The tuple's
   rest is a list, as ruled. A path map is a list in the table and is known
   by its constructor, as the tuple is. ByteArray, Zipper and the process
   have no written form and so no cast: they enter an element through a
   hole.

5. **Reserved constructor names.** A theory's own constructor whose name
   begins `F1r3lang` is refused in the front end: ``constructor `X` has a
   reserved name``. The stored-value decoder refuses it as well, at
   `$.terms`, with the same words. This is a new refusal text at install.

6. **A theory cannot construct a ground sort.** The result sort of a term
   must still be one the theory declares, so a production into `Int`,
   `F1r3langProc` or `F1r3langTerm` gets the existing text (``produces
   category `S`, which no `Types` or `Exports` block declares``).

7. **Counts.** A theory of one sort, one constant and one production taking
   an element: 21 productions, 114 states, 128 kernel items, 2,600 set
   unions. Recorded in `lalr/tests/ground_sorts.rs`.

## Not done here

- `Map(K, V)` and `PathMap` as argument sorts of a theory's own production
  (next item).
- The node's reserved-name check still has to read declared names; it is on
  the node side.
- The path map's written form is taken from rholang's `{| ... |}`; I read
  that, I did not run rholang's parser on it here.

## Found, not changed

`schema::authored_declarations_tests::authored_declarations_width_changes_identity_but_omitted_defaults_do_not`
fails on trunk `8b49f09b` and here. It asserts that `Number = i8` and
`Number = i64` give equal categories; since G-5 the second has the scalar
kind `Int` and the first has none (`Small = i8` is not an alias, as ruled).
The assertion contradicts the ruling. I have not edited the test.
