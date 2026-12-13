# Decision log: T-3b (theory text to the stored value, outside the node)

Base: `f1r3lang-ca/snapshot-stable` @ `d4d8b36`. Stable Rust 1.97.0, no override.
"Run" means executed in this session.

## Decisions

1. **All five node crates are pinned to `8d4252d`**, not only the four named in the task
   (`models`, `crypto`, `shared`, `rspace_plus_plus`). The workspace declares `models`,
   `rholang`, `rho-pure-eval`, `rspace_plus_plus` and `crypto` at one revision; `shared` is
   reached through them. Leaving `rholang` and `rho-pure-eval` at `302e75a` would put two
   copies of `models` in the graph. This branch only. `.github/f1r3node-revision` follows.
2. **The test lives in `rholang-codegen/tests/theory_text_to_stored_value.rs`**, with
   `mettail-elab` and `prattail` added as dev-dependencies of `rholang-codegen`. No new crate.
3. **The capability ABI string and the fingerprint label function are repeated in the test.**
   Both are defined in `rholang-runtime`, which depends on the node's `rholang` crate.

## Choices in `guard_closure.rs` that Dylon must confirm

The node's schema at `8d4252d` has cases this file was not written against. Each new arm
returns `false`: the case is never treated as closed or ground, so a guard that contains one
is never discharged at lowering time. No `_` arm was added; every case is named.

| Id | Function | Cases | Arm | Question for Dylon |
|---|---|---|---|---|
| G1 | `connective_is_binder_closed` | `ConnInt32`, `ConnUint64`, `ConnUint32`, `ConnUint16`, `ConnUint8`, `ConnFloat64`, `ConnFloat32`, `ConnBigInt`, `ConnBigRat` | `false` | The existing type connectives (`ConnBool`, `ConnInt`, `ConnString`, `ConnUri`, `ConnByteArray`) return `true` because they mention no variable. These nine are type connectives of the same kind. Should they also be `true`? |
| G1 | same | `ConnFixedPointBody` | `false` | It carries a body. Does the body ever mention a variable? |
| G1 | same | `ConnType` | `false` | The universe `Type`. The schema says it is opaque until a typechecker exists. Keep refusing? |
| G2 | `expr_is_binder_closed` | `ELambdaBody`, `EAppBody`, `EPiBody` | `false` | A lambda and a Pi bind variables; an application carries arbitrary operands. Should any be analysed by descending into its parts, with binder depth tracked? |
| G3 | `expr_operands_ground` | `ELambdaBody`, `EAppBody`, `EPiBody` | `false` | Same cases, for operand groundness. Is a closed lambda a settled operand? |

Effect of the conservative choice: none on correctness of what is discharged; a guard that
could have been discharged early is instead left to run time.

## Result of the build

`cargo build --locked -p rholang-codegen` against node `8d4252d` succeeds with the arms above
(run). No later-phase errors appeared. Nothing outside `guard_closure.rs` was changed in
`rholang-codegen/src`.

## The end-to-end path

Test: `rholang-codegen/tests/theory_text_to_stored_value.rs`, 5 tests, all pass (run).

| # | Call | Crate |
|---|---|---|
| 1 | `mettail_elab::elaborate_theory_language(text)` | mettail-elab |
| 2 | `compile_parser_image(&language.grammar_core)` | prattail |
| 3 | `InstalledLanguageTable::with_runtime_factory(Arc::new(SharedWpdaRuntimeFactory))` | grammar-core, prattail |
| 4 | `table.install_runtime(core, image, rights, compiler_abi, unicode_abi, capability_abi, policy_fingerprint)` | grammar-core |
| 5 | `table.parse_template(&handle, &pieces, &holes, Some(category), &DefaultRuntimeHost, RuntimePolicy::default(), LanguageRight::Construct)` | grammar-core |
| 6 | `dynamic_syntax_to_ground_term_with_budget(&parse.syntax, &core, &hole_names, &mut budget)` | rholang-codegen |
| 7a | `reflect_ground_term_par(&term, &fingerprint_label)` | rholang-codegen |
| 7b | `reflect_flt_pattern(&term, &[FltHole::new(name)], &fingerprint_label)` | rholang-codegen |

**Step 6 is not the function named in the task.** `dynamic_syntax_to_ground_term` (no budget)
returns `Err(SourceValuePublication)` for every parse the backend produces, because a parse
is a lazy `DynamicValue::Source` and reading a source requires a work and byte allowance. The
test asserts that refusal and then uses the budgeted entry with
`ReflectedCodecBudget::new(&mut work, 1_000_000, 1_000_000, &mut || false)`. The allowance
figures are the ones the crate's own unit tests use; the node will need to choose them.

The fingerprint label passed in step 7 is
`"mettail-grammar-core-v1:" + lowercase hex of handle.fingerprint()`.

### What is asserted about the `Par`

Stored value, `(1 * (1 * 1))`:

- the root is one `EList` with four elements: tag, marker, two children; no remainder;
- element 0 is a `GPrivate` whose id is the protobuf encoding of the string
  `mettail.term.<label>.Mult`;
- element 1 is the `GPrivate` for `mettail.term.<label>.^gnd`;
- `One` is `[tag One, ^gnd]`; the nested `Mult` has the same four-element shape;
- `connective_used` is false and no free variable is recorded.

Pattern, `(${0} * 1)`:

- `[tag Mult, Wildcard, FreeVar(0), <One>]`: the wildcard is in the marker slot of the node
  that holds the hole; the hole-free child keeps `[tag One, ^gnd]`;
- `free_count == 1`; `hole_bindings == [("h", 0)]`; no linearity guard;
  `connective_used` is true.

Pattern, repeated hole `(${0} * ${0})`:

- `[tag Mult, Wildcard, FreeVar(0), FreeVar(1)]`;
- `free_count == 2`; `hole_bindings == [("h", 0), ("h", 1)]`;
  `linearity_guards == [(0, 1)]`.

Also: in `((1 * 1) * ${0})` the hole-free left child is equal, as a `Par`, to the stored
value of `(1 * 1)`.

### Tag bytes for one constructor (run)

Monoid, as written in the test:

- fingerprint label: `mettail-grammar-core-v1:813e7a2a3a6ce2e4dede81db8e85b2b80ff173eb1fc6a3b2c33d072cffca9a48`
- tag string for `Mult`: `mettail.term.mettail-grammar-core-v1:813e7a2a3a6ce2e4dede81db8e85b2b80ff173eb1fc6a3b2c33d072cffca9a48.Mult`
- `GPrivate.id` for `Mult` (108 bytes): `0a 6a` followed by the 106 bytes of that string, in hex
  `0a6a6d65747461696c2e7465726d2e6d65747461696c2d6772616d6d61722d636f72652d76313a383133653761326133613663653265346465646538316462386538356232623830666631373365623166633661336232633333643037326366666361396134382e4d756c74`

The id is not a hash and not random: it is `0x0a`, a length byte, and the UTF-8 of the tag
string. Any deploy that can write the same bytes into a `GPrivate` could name the same tag;
whether user code can do that is a node question.

## Which install inputs reach the tag fingerprint

`handle.fingerprint()` is `LanguageCoreV1::fingerprint()`:
`blake3("mettail-language-core/6\0" ‖ language ABI ‖ grammar fingerprint ‖ theory fingerprint)`.
For `install_runtime` the language core is `LanguageCoreV1::structural(grammar)`.

| Input to `install_runtime` | Reaches the tag fingerprint? | Basis |
|---|---|---|
| `GrammarCoreV1` (name, categories, tokens, modes, productions, authored rules; not provenance, documentation or backend context) | **Yes** | read, and run: renaming a constructor changes it |
| Equations of the Theory | **Yes**, through the grammar's authored rules | run: dropping one equation changes both the grammar fingerprint and the handle fingerprint |
| capability ABI string | **No** | run: a different string gives the same fingerprint |
| policy fingerprint | **No** | run: a different value gives the same fingerprint |
| granted rights | **No** | run |
| compiler ABI, Unicode ABI, the parser image | No | read only |

The capability string and the policy fingerprint are recorded in the `InstallCommitment`
(run: read back from the installed language). The tag does not carry the commitment.

For Monoid the handle fingerprint also equals the fingerprint of the elaborated language's
full `language_core` (run). That was checked for this one theory only; a theory with rewrites
or a semantic image was not tried.

## Dependency graph of the test

`cargo tree -p rholang-codegen -e normal,dev,build` (run) contains none of `languages`,
`macros`, the node's `rholang`, `rho-pure-eval`, `rholang-runtime`, `repl`. It contains, from
the node, `models`, `crypto`, `shared`, `rspace_plus_plus`, and through the last
`rholang-parser` and `rholang-tree-sitter`.
