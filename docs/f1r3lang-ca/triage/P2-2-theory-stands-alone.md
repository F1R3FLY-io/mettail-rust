# P2-2 triage: a Theory stands alone without a Module

Ruling applied: **a `Theory` declaration is a legal unit by itself; it does not need an
enclosing `Module`.** This note lists every grammar site and every document site the ruling
touches, says for each whether the change belongs in the parser or in the document, and
separates what the ruling settles from what it leaves open. No code was changed.

Revisions read: `mettail-rust` `f1r3lang-ca/P2-1` at `bbb67e8` (base `dd3bc6c`). The files
cited below are byte-identical on `f1r3lang-ca/integration` at `b064fa3`.
`publications` `main` at `f3c7bf4`. `rholang-rs` at `02cef80`.

## 1. The short answer

For **one closed theory with no parameters**, the frontend already implements the ruling.
`mettail-elab` has a standalone entry (`parse_theory`, `elaborate_theory_language`), the
generated Rholang grammar has `Theory` as a process in its own right, and the runtime lowers
it from the root. The developer document's RhoCalc listing (`part2-01`) elaborates through
that entry today, unaltered. For that case **the only site that must change is one sentence
of the document**, which says the opposite.

Everything else the corpus exercises goes beyond that case, and the ruling as stated does not
say which way it goes: several theories in one file, a standalone theory with parameters, a
standalone theory that needs an import, and a Module-less file as the target of an import.
Section 4 lists those as questions. Sections 2 and 3 mark each site as **settled** by the
ruling or **depends on** one of the questions.

## 2. A correction to the P2-1 results

P2-1 reported that `part2-01` "does not elaborate". That was true only of the module path:
the P2-1 test calls `elaborate`, which resolves a module file, and never calls the standalone
entry. A scratch test (run on stable 1.97.0, then deleted, not committed) called
`elaborate_theory_language` on the four complete-`Theory` listings:

| Listing | `elaborate_theory_language` (run) |
|---|---|
| `part2-01` RhoCalc | **pass** |
| `part2-04` EmptySet, Monoid, CommutativeMonoid | fail: `6:1: [parse] expected end of input, found Theory` |
| `part2-04`, first declaration alone (EmptySet) | pass |
| `part2-04`, second and third alone | fail: `standalone theory ... has 1 parameter(s); install a Module that applies it` |
| `part2-05` ParMonoid | fail: same parameter diagnostic |
| `part2-07` PricedPFLam | fail: same parameter diagnostic |

The P2-1 test should gain an `elaborate_theory_language` column; that is a change to a test,
left for whoever takes P2-2 into code. The corpus README carries a correction note on this
branch.

## 3. Grammar sites

"Read" means read in the source; "run" means observed by running. The generated Rholang
parser could not be built in this session, so every statement about it is read, not run.

### 3.1 The hand-written module parser (`mettail-elab`)

| # | Site | What it does now | Under the ruling | Where |
|---|---|---|---|---|
| G1 | `src/parse.rs:37-43` `parse_theory` | Parses exactly one `Theory` declaration, then requires end of input (run). | **Settled, no change** for one theory. **Depends on Q1** if a file may hold several. | parser |
| G2 | `src/lib.rs:272-330` `elaborate_theory_language`, `elaborate_theory_ast`, `elaborate_theory_ast_with_host` | Wraps the declaration in a synthetic `ModuleFile` named after the theory, with no imports and the entry `theory Name()`, under the reference `rho:mettail:inline-theory`, and elaborates that (run for `part2-01`). | **Settled, no change** for a closed theory. | parser |
| G3 | `src/lib.rs:297-307` | Rejects a standalone theory that has parameters: "install a Module that applies it" (run). | **Depends on Q2.** A deliberate rule, with a doc comment giving the reason: a parameterised theory is not guessed into a language. | parser |
| G4 | `src/parse.rs:113-152` `module_file` | The grammar of a module *file*: zero or more `import`, then `Module Name {`, items, `}`, end of input. A file that starts with `Theory` fails with "expected `Module`" (run). | **Depends on Q4.** This is the entry the resolver uses, so it decides whether a Module-less file can be passed to `elaborate` or imported. | parser |
| G5 | `src/resolve.rs:503` and `:1240` | The only non-test callers of `parse_module`: every file reached by reference or by import goes through G4. | **Depends on Q4.** | parser |
| G6 | `src/parse.rs:154-169` `import` | Imports are parsed only at the head of a module file, before `Module`. `parse_theory` has no import position. | **Depends on Q3.** | parser |
| G7 | `src/interp.rs:34-39` and `:68-75` | A module with no lowercase `theory ...` line is an error: "has no `theory ...` instantiation to elaborate". | **Depends on Q1 and Q5**: what a Module-less file of several theories exports. | parser |
| G8 | `src/ast.rs:22-30` `ModuleFile.name`; `src/lib.rs:234`, `:259` | Every elaborated unit has a module name, which goes into the canonical module value. G2 supplies the theory's own name. | **Depends on Q5** for a file with more than one theory. | parser |
| G9 | `src/lex.rs:33-36`, `:341-342` | `Module`, `Theory`, `theory`, `import` are keywords. | No change. | — |

Tests that pin the behaviour above and would have to move with it: `src/lib.rs`
`structural_entry_*` (standalone entry), `src/parse.rs:1991-2007` (trailing source after a
module must fail; the same fail-closed rule is what rejects `part2-04` in G1), and the P2-1
baseline `tests/conformance/f1r3lang4dev/results-module.tsv`, which is meant to change.
The negative corpus `examples/modules/bad/` has no case about a missing `Module`.

### 3.2 The generated Rholang grammar (`languages/src/rholang.rs`, read)

| # | Site | What it says | Under the ruling | Where |
|---|---|---|---|---|
| G10 | `:2773-2774` `DdlTheory ... : Proc` | `Theory Name(params) { body }` is a process. It needs no `Module` around it. The P0-4 audit records `Theory T() { Empty }` as accepted (its row C78, also read). | **Settled, no change.** | parser |
| G11 | `:2769-2772` `DdlModule`, `DdlModuleImported` | `Module` is also a process; imports are admitted only immediately before `Module`. | **Depends on Q3.** | parser |
| G12 | `:2765-2767` `DdlModuleItem` | Inside a module an item is `theory expr` or any process, a `Theory` among them. | No change. | — |
| G13 | the top level | A source file is one process. Three `Theory` declarations one after another, as in `part2-04`, are not one process unless juxtaposition is admitted; this was not traced and could not be run. | **Depends on Q1.** | parser |

### 3.3 The runtime lowering (`rholang-runtime`, read)

| # | Site | What it does | Under the ruling | Where |
|---|---|---|---|---|
| G14 | `src/rholang_ast.rs:3029-3042` | Lowers `Proc::DdlModule`, `Proc::DdlModuleImported` and `Proc::DdlTheory` each as a DDL root. | **Settled, no change.** | parser |
| G15 | `src/ddl_ast.rs:150-161`, `:199-200` | `DdlRoot` has a `Theory` case beside `Module`. | **Settled, no change.** | parser |

### 3.4 The tree-sitter grammar (`rholang-rs`)

| # | Site | What it says | Under the ruling | Where |
|---|---|---|---|---|
| G16 | `rholang-tree-sitter/grammar.js` | No production mentions `Module` or `Theory` at `02cef80` (read: no match in the file). P0-4 ran `00708d1` and found both rejected as one construct (rows C77, C78). | The ruling changes nothing here, since neither form exists. If the DDL is ever added to this grammar, `Theory` must be admitted at the top level and not only inside `Module`. Whether it is to be added is not a P2-2 question. | parser |

### 3.5 The node

`f1r3node-rust` has no grammar of its own for the DDL. At `1b55b49` it reaches it through the
`rholang-runtime` crate (`node/Cargo.toml`, feature `mettail-frontend`); at
`f1r3lang-ca/integration` `8c96f71` it does not reference it at all. No site to change.

## 4. What the ruling leaves open

Each of these decides one or more of the "depends on" rows. None is decided here.

- **Q1. Several theories in one Module-less file.** `part2-04` is three declarations in
  sequence. Is that a legal unit? If so, G1, G7 and G13 change, and the fail-closed rule in
  G1 (nothing may follow a declaration) has to be relaxed for further declarations only.
- **Q2. A standalone theory with parameters.** `part2-05` and `part2-07`, and two of the
  three theories of `part2-04`, have parameters. G3 rejects them by design. Does "stands
  alone" mean such a declaration is accepted as a library unit that yields no language, or
  does the ruling cover closed theories only?
- **Q3. Imports without a Module.** `part2-05` refers to `u.CommutativeMonoid`, which needs
  `import "UnivAlg.module" as u`. May import lines precede a bare `Theory`? Today both
  grammars attach imports to `Module` only (G6, G11).
- **Q4. A Module-less file as an import target or as the argument of `elaborate`.** The
  document's import lines name `UnivAlg.module`, and the natural content of that file is
  `part2-04`. Today a referenced file must be a module (G4, G5). The repository's own
  `examples/modules/UnivAlg.module` wraps the same theories in `Module`.
- **Q5. Name and entry of a Module-less unit.** With one closed theory the unit takes the
  theory's name and the entry is that theory (G2). With several, which name does the unit
  carry (G8), and which theory, if any, is the entry (G7)?

## 5. Document sites

### 5.1 The developer document (`publications/MeTTaIL4WorkingDev/f1r3lang4dev`)

| # | Site | What it says | Under the ruling | Where |
|---|---|---|---|---|
| D1 | `part2.tex:285-287` | "Theories do not float free. They are declared inside a `Module`, which is the unit of distribution". | **Must change.** It contradicts the ruling outright. The second half, that a Module is the unit of distribution, can stay. | document |
| D2 | `part2.tex:26-50`, the RhoCalc listing, introduced at `:18-25` as "whole" and "complete" | A bare `Theory`. | **No change.** The ruling makes the listing right, and the frontend already accepts it (section 2). | — |
| D3 | `part2.tex:338-344`, "Capital `Theory` declares; lowercase `theory` instantiates" | Says a set of declarations "has produced no language yet" and that the final `theory ...` line is what the elaborator runs. | **Must change**, to say what a standalone `Theory` produces. For a closed theory the answer is in G2: it is its own entry. The rest **depends on Q2 and Q5**. | document |
| D4 | `part2.tex:329-336`, "Imports name an address, not a path" | Describes imports with no statement of where they may appear. | **Depends on Q3.** A sentence is needed either way. | document |
| D5 | `part2.tex:200-229`, EmptySet/Monoid/CommutativeMonoid | Three bare theories in sequence. | **Depends on Q1 and Q2**: either the listing is a legal file, or the prose should say it is an excerpt of a module. | document, or parser if Q1 is yes |
| D6 | `part2.tex:252-266`, ParMonoid | A bare theory with a qualified parameter. | **Depends on Q2 and Q3.** | document, or parser |
| D7 | `part2.tex:482-499`, PricedPFLam | A bare theory with a parameter. | **Depends on Q2.** | document, or parser |
| D8 | `part2.tex:289-318`, the Rholang module skeleton | `import` lines, then `Module Rholang { ... }` with elided bodies. | No change. It parses up to the elisions today. | — |
| D9 | `part2.tex:650-658`, the status table | Says the live tree-sitter parser does not yet have the surface and that a grammar delta sits beside the elaborator as a patch. | **Should change** for accuracy, apart from the ruling: no patch file is in `mettail-rust`, and the standalone entry is not mentioned. | document |
| D10 | `f1r3lang-for-developers.tex:468-474`, the `modulesyntax` reference | Locates `mettail-elab` in `f1r3node-rust`, branch `feature/module-syntax`. | Not about the ruling. The elaborator read here lives in `mettail-rust`. Reported for the document's owner. | document |
| D11 | `part0.tex:62` | "the `Module` and `Theory` declarations". | No change. | — |

### 5.2 Other documents

| # | Site | What it says | Under the ruling | Where |
|---|---|---|---|---|
| D12 | `publications/oslf/oslf-checker-spec.tex:118` | Gives the form of a theory declaration as `Module M { Theory T() { ... } }`. | **Should change** to admit the bare form, so that the checker's input is stated the same way as the language's. | document |
| D13 | `publications/oslf/oslf-checker-spec.tex:746`, the worked example | `Module Demo { Theory WeakMonoid() { ... } ... }`. | No change; a module is still legal. | — |
| D14 | `publications/oslf/extraction-to-zk-examples.tex:97` | "Theories are written in the `Module`/`Theory` syntax". | No change. | — |
| D15 | `mettail-rust` `tests/conformance/f1r3lang4dev/manifest.json` and `README.md` (P2-1) | The `needs` notes of the fragments say "inside a `Module`", and the notes on `part2-01` and `part2-04` say the missing `Module` is the open point. | **Must change** once the ruling is in: those notes describe the rule the ruling removes. | document (corpus metadata) |

No written grammar (EBNF or similar) of the module surface was found in `mettail-rust/docs`.
The grammar exists only as the two implementations in 3.1 and 3.2.

## 6. Summary

| | Count | Sites |
|---|---|---|
| Parser sites that already satisfy the ruling | 5 | G1 (one theory), G2, G10, G14, G15 |
| Parser sites that change only if a question in section 4 is answered yes | 7 | G1 (several), G3, G4, G5, G6, G7, G8, with G11 and G13 in the generated grammar |
| Document sites that must change now | 3 | D1, D3 (closed-theory part), D15 |
| Document sites that should change for accuracy | 3 | D9, D10, D12 |
| Document sites that wait on a question | 4 | D4, D5, D6, D7 |

The smallest change that makes the document and the frontend agree is D1 and D3 in the
document, with no parser change at all, and it covers exactly one of the four complete-Theory
listings. Covering the other three is a parser change in every case, and which change depends
on Q1 to Q4.
