# T-3f decisions (mettail-rust side): bound variables in a stored term

Branch `f1r3lang-ca/T-3f`, cut from `f1r3lang-ca/T-3c` at `90de6e3`.

Ruling from Meredith, 2026-12-15: a bound variable is stored as a de Bruijn
index; a free variable is an error that names the variable and its span; a
hole under a binder is refused for now with its own error.

## 1. What the parser gives

For `lam x . x` the backend parse is a `Lam` term with two fields, and both are
free variables with one id: the binder and its use. There is no scope node and
no bound-variable node. An id goes by name within one parse. The conversion to
a ground term therefore closes the variables itself.

## 2. Where the binder's body is recorded

`GrammarCoreV1` marks the field of a production that is a binder
(`SyntaxItem::Binder`). It does not record the field that the binder binds in.
That pair is in the presentation (`Binding::Binder { binder, body }`).
`mettail_elab::binder_scopes` reads the pairs from a presentation as
`(rule label, binder slot, body slot)`.

`rholang-codegen` takes the pairs as `BinderScope` values and builds a
`BinderTable` for a grammar, once. The table is not built from the grammar
alone: a binder with no declared body is refused, not guessed.

## 3. The stored form

- A binder field is the leaf `^dynamic-binder`. The written name is erased.
- A use of a bound name is the leaf `^dynamic-bound:<k>`. `k` is the number of
  binders in scope between the use and its own binder; the innermost is 0.
- A binder is in scope only in the body the Theory names. In
  `Let . v:Proc, ^x.p:[..]`, `x` is not in scope in `v`.
- An inner binder of the same name shadows the outer one.

Both leaves are ordinary nullary ground terms, like `^dynamic-unit`. The
`GroundTerm` type and `reflect_ground_term_par` are unchanged. The tag string
is unchanged.

## 4. What does not change

`dynamic_syntax_to_ground_term` and `dynamic_syntax_to_ground_term_with_budget`
behave as before and still refuse every variable. The new entry is
`dynamic_syntax_to_ground_term_with_binders`. For a term with no variable it
gives the same `GroundTerm` at the same charge; a test compares both.

## 5. Refusals

| Error | When |
| --- | --- |
| `FreeVariable { name, span }` | no binder in scope binds the name |
| `HoleUnderBinder(id)` | a template hole in the body of a binder |
| `MultipleBinder(constructor)` | a binder field that binds several names |
| `UnsupportedBinderShape(label)` | see below |
| `UnknownBinderScope { .. }` | a pair names a slot the grammar does not have |

A variable event carries no span. `span` is the span of the smallest term that
holds the variable.

`UnsupportedBinderShape` covers a production with a binder when its syntax has
a repeat, a zip, an optional or a separated part, when its reduction does not
take its fields in order, when a binder comes after its body, or when a binder
has no declared body.

## 6. Not covered

- `dynamic_admission.rs`, which reads a stored `Par` back into a parse value,
  does not know the two new leaves.
- The hole-category scan (`dynamic_template_hole_categories`) still refuses a
  variable.
- A pattern with a hole under a binder (ruling: refused for now).

## 7. What was run

Stable 1.97.0, `--locked`:

- `cargo test -p rholang-codegen --test bound_variables`: 9 passed.
- `cargo test -p rholang-codegen --test theory_text_to_stored_value`: 5 passed.
- `cargo test -p mettail-elab --lib`: 313 passed.
- `cargo test -p mettail-elab --test canonical_bytes_round_trip --test
  installed_template_parse`: 7 and 7 passed.

The unit tests inside `rholang-codegen` do not compile on this branch line:
the test module of `guard_closure.rs` has matches that do not cover the node
types at `8d4252d`. That was so before this change. They were not run.
