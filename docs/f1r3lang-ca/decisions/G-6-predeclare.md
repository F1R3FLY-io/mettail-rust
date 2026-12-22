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

8. **`Map(K, V)` as an argument sort.** The parser already read it and the
   stored value already carried it; the front end's check on separator
   projections refused it. That check now accepts a map or path map from one
   bare sort name to another. The core's item has the key sort, the value
   sort and the key separator `:`. Recorded: one map argument over two
   one-constant sorts gives 22 states and 88 set unions.

9. **A key or value that is itself a collection is refused**, with the
   existing text (``applies a separator projection to `m`, which is not of a
   collection sort``). Without this the lowering took the innermost sort
   name and dropped the collection around it: `Map(K, List(V))` became
   `Map(K, V)` with nothing said. `List(List(V))` was already refused by the
   same text.

10. **A path map argument written out is refused by name** (manager, 21
    December, option (a) for this tranche). Front end, proposed text,
    consensus once accepted: ``term `M` applies a separator projection to
    `m`, a path map, which has no table form yet``. Before this it
    elaborated and the table refused it with the map's key-separator text.
    The refusal is at the projection only. A path map as a complete value
    type of an argument that is not written out with a separator still
    elaborates, as `wire::typed_value_tests` relies on; refusing the type
    wherever it stands broke that test, so I did not.

11. **Ruled behaviour change in an existing test.**
    `authored_declarations_width_changes_identity_but_omitted_defaults_do_not`
    asserted that `Number = i8` and `Number = i64` give equal categories.
    Since G-5 they do not: `i64` is rholang's Int, so the sort has the
    scalar kind `Int`; `i8` is not a rholang type and has none (ruled 21
    December). The assertion now states that: equal carriers, kinds `None`
    and `Int`. Changed on the manager's word, not to make an exit test
    pass.

## Not done here

- The node's reserved-name check still has to read declared names; it is on
  the node side.
- The path map's written form is taken from rholang's `{| ... |}`; I read
  that, I did not run rholang's parser on it here.

## After B's review of the walk (branch `f1r3lang-ca/G-7-mention`)

12. **A parameter's name is not a mention.** The walk that finds the
    ground sorts a theory mentions looked at every string under a term's
    context, so a parameter or a binder named `Int` added the sort `Int`.
    That was wrong: nothing in the theory is of that sort. The walk now
    reads the result sort and the type of each parameter and binder,
    nothing else. It is one public function,
    `mettail_elab::canonical::ground_sorts_mentioned`, so the grammar core
    and the logic image ask the same question. `oslf-image/src/ground.rs`
    had its own copy of the old walk (Session B named it and left it for
    me); it now calls the function. Pinned in `lalr/tests/ground_sorts.rs`.
