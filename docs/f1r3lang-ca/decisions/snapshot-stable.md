# Decision log and findings: f1r3lang-ca/snapshot-stable

Base: `snapshot/f1r3lang-dev-20261212` @ `e3c492d`. Stable Rust 1.97.0, no override.
Everything marked "run" was executed in this session; the rest was read.

## 1. What was carried over from P0-6, and what the snapshot already had

Scope: `mettail-elab`, `mettail-grammar-core`, `prattail`, `runtime`, `rigail`,
`mettail-semantic-key`, `dovetail-runtime` check on stable from a fresh clone. The rest of
the workspace was not built.

Already in the snapshot (nothing carried):

- node crates declared by git revision (`302e75a`), not by path;
- no `[patch]` for `rholang-parser`;
- no workspace member with a path dependency outside the repository.

Carried from P0-6:

| Change | Why it is needed for the seven crates |
|---|---|
| `rust-toolchain.toml` names `1.97.0` | the snapshot names floating `nightly` with the Cranelift component |
| `cargo-features = ["codegen-backend"]`, the four `codegen-backend` profile keys and the two `gxhash` profile sections removed from `Cargo.toml`; `[unstable] codegen-backend` removed from `.cargo/config.toml` | stable Cargo refuses to read the manifest otherwise |
| `prattail`: `#![feature(portable_simd)]` behind the opt-in `portable-simd` feature; nine lexer call sites go through a `skip_whitespace` dispatcher that uses the existing scalar path when the feature is off; the fifteen SIMD tests are compiled only with the feature | `portable_simd` is nightly-only. The tests are not deleted; they do not run in the default build |
| root `Cargo.lock` committed (and un-ignored) | reproducible resolution from a fresh clone |
| PathMap fork pinned to `fd90110` in `prattail`, `macros`, `parser-macros` | see decision 2 |

Not carried, because the seven crates do not need them: `blake3` in `parser-macros`; the
`mettail-grammar-core` dependency fix in `rholang-syntax` (the snapshot already has it); any
change to the node pin.

Result (run): the seven crates check clean with `--locked`; a fresh clone of the pushed
branch resolves with `cargo metadata --locked`.

Decisions:

1. The Cranelift comments left in `Cargo.toml` describe a setup this branch does not use. They
   were left in place to keep the diff against the snapshot small.
2. The PathMap pin `fd90110` is the commit recorded for node `1b55b49`. The snapshot is 205
   commits newer and floats on a branch whose head is now `0a33d2f`; which commit it was
   developed against is not recorded anywhere in the repository. `prattail` compiles and its
   use in the test below passes at `fd90110`. If the snapshot needs the newer commit, only
   the three `rev` lines and the lockfile change.

## 2. Theory text to a parsed term template, without the node, `languages` or `macros`

Test: `mettail-elab/tests/installed_template_parse.rs`, 7 tests, all pass (run).
`cargo tree -p mettail-elab -e normal,dev,build` contains none of `models`, `rholang`,
`rho-pure-eval`, `rspace_plus_plus`, `crypto`, `languages`, `macros`, `rholang-codegen`,
`rholang-runtime`, `rholang-parser` (run).

### Call sequence

| # | Call | Crate | Result |
|---|---|---|---|
| 1 | `mettail_elab::elaborate_theory_language(text)` | mettail-elab | `ElaboratedLanguage` |
| 2 | take `language.grammar_core` | mettail-elab | `GrammarCoreV1` |
| 3 | `compile_parser_image(&core)` | prattail (`runtime_backend`) | `ParserImageV1` |
| 4 | `InstalledLanguageTable::with_runtime_factory(Arc::new(SharedWpdaRuntimeFactory))` | grammar-core, prattail (`wpda_owned::backend`) | the table |
| 5 | `table.install_runtime(core, image, rights, RUNTIME_COMPILER_ABI, RUNTIME_UNICODE_ABI, capability_abi, policy_fingerprint)` | grammar-core | `InstalledLanguageGrant` (its `handle`) |
| 6 | `table.parse_template(&handle, &pieces, &holes, Some(category), &DefaultRuntimeHost, RuntimePolicy::default(), LanguageRight::Construct)` | grammar-core | `Vec<WeightedParse>` |

Step 6 is the public entry. Inside it: `InstalledLanguage::parse_template`, a `RuntimeParser`,
`lexical_template_session`, the prepared backend's `parse`, then `consistent_template_parses`.
One test drives the middle of that by hand: `table.authorize(..)`,
`language.runtime_parser_context()`, `RuntimeParser::new(..)`,
`parser.lexical_template_session(..)`, `backend.parse(..)`.

### Types constructed by the caller

- `LanguageRights::from_rights([LanguageRight::Parse, LanguageRight::Construct])`
- `RuntimeTemplatePiece::Text(String)` and `RuntimeTemplatePiece::Hole(u32)`
- `RuntimeTemplateHole { id, category: Option<CategoryId> }`
- `CategoryId`, found by name in `core.categories`
- `DefaultRuntimeHost`, `RuntimePolicy::default()`
- `Arc<SharedWpdaRuntimeFactory>`
- two strings and one 32-byte value: see "not reachable" below

### What the test asserts

- no hole, `(1 * (1 * 1))`: one parse; constructors in pre-order `Mult One Mult One One`;
  root production `Mult`;
- one typed hole, `(${0} * 1)`: one parse; constructors `Mult One`; one hole, id 0, at `Elem`;
- one untyped hole: inferred at `Elem`;
- ill-formed text yields no parse; a declared hole that does not occur is refused; an
  operation right that was not granted (`Match`) is refused with an access error.

### What could not be reached, or had to be supplied by hand

1. **The capability ABI string** (`"mettail-language-capability/1"`) is a constant of
   `rholang-runtime`, which depends on the node. The test repeats the literal.
2. **The policy fingerprint** is computed by `fingerprint_policy`, a private function of
   `rholang-runtime`. The test passes 32 zero bytes. The table accepts any value; a value
   that differs from the node's would give a different install commitment.
3. **`InstalledLanguage::parse_template` is private**, and `consistent_template_parses` is
   `pub(crate)`. The only public entry is the table's. The hand-driven test therefore omits
   the final consistency filter.
4. **`PreparedBackend` is a private type.** It is obtained only through the factory, as
   `&dyn RuntimeParserBackend`.
5. **A parse is not an eager term.** `WeightedParse::syntax` is `DynamicValue::Source`, a
   handle on the recognised tree (`RuntimeSource`). The test reads it through the public
   nodes (`RuntimeSourceKind::Action` / `Leaf`). The helpers the install service uses to
   resolve category and hole names are in `rholang-runtime` and were not used.
6. **Parser-only install.** The test installs `grammar_core`, which `mettail-elab` calls a
   compatibility projection, through `install_runtime`. It has no semantic image. The
   executable path (`language_core` with a theory semantic image) was not exercised.
7. **From a parse to a `Par`** needs `rholang-codegen`, which depends on the node's `models`.
   That step is outside this test by construction.

## 3. `rholang-codegen` against node integration `8d4252d`

Done in a scratch clone with the five node revisions changed to `8d4252d`; the branch itself
keeps the snapshot's pin. Nothing was fixed.

`cargo tree -p rholang-codegen -e normal` (run): from mettail-rust, `ast`, `runtime`,
`mettail-grammar-core`, `mettail-semantic-key`, `rigail`, `prattail`, `dovetail`,
`ascent_syntax_export`; from the node, `models`, `crypto`, `shared`, `rspace_plus_plus`;
through `rspace_plus_plus`, `rholang-parser` and `rholang-tree-sitter` at `f1752be`; the
PathMap fork. **Neither `languages` nor `macros` is in the graph.** The node's `rholang`
crate is not in it either.

`cargo build -p rholang-codegen` (run): **fails with three errors, all in
`rholang-codegen/src/guard_closure.rs`, all non-exhaustive matches** over the node's
generated protobuf enums:

| Line | Match on | Variants not covered |
|---|---|---|
| 221 | `Option<&ConnectiveInstance>` | `ConnInt32`, `ConnUint64`, `ConnUint32` and 8 more |
| 255 | `&ExprInstance` | `ELambdaBody`, `EAppBody`, `EPiBody` |
| 402 | `&ExprInstance` | `ELambdaBody`, `EAppBody`, `EPiBody` |

Exhaustiveness is checked after name resolution and type checking, so the crate has no
missing-item or type errors against `8d4252d`. Errors from later compiler phases cannot be
excluded until these three are resolved.

This also means `RhoTypes.proto` at `8d4252d` is not the file the snapshot line uses: it has
expression and connective cases the snapshot's does not.

### The reflection functions named in T-2a

| Function | Visibility | Usable without `languages` and `macros`? |
|---|---|---|
| `reflect_ground_term_par(&GroundTerm, &str) -> Par` | `pub`, re-exported from the crate root | Yes as to dependencies. `GroundTerm` has public fields and is built by `dynamic_syntax_to_ground_term(&parse.syntax, &GrammarCoreV1, &hole_names)`, also `pub` |
| `reflect_flt_pattern(&GroundTerm, &[FltHole], &str) -> Result<FltPatternReflection, _>` | `pub`, re-exported | Yes as to dependencies. `FltHole` here is `rholang-codegen`'s own type (name and optional category), not `runtime`'s |
| `assemble_positional_node` | `pub(crate)` | Not callable from outside the crate. It is reached through the two functions above |

"As to dependencies" is the limit of what was established: none of the three was called,
because the crate does not compile against `8d4252d`. The three errors are in the guard
analysis, not in the reflection modules.
