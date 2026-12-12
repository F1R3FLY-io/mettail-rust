# f1r3lang4dev syntax conformance corpus (tranche P2-1)

Every code listing of parts 1 and 2 of `publications/MeTTaIL4WorkingDev/f1r3lang4dev`, taken byte for byte from `F1R3FLY-io/publications` at `f3c7bf4`. Nothing has been altered to make a listing parse. `manifest.json` records the source file and line range of each listing; `extract.py` regenerates the corpus.

## Listings

| Listing | Source lines | Kind | What it is | Needs, to stand alone |
|---|---|---|---|---|
| `part1-01.sql` | part1.tex 11-13 | pseudocode | SQL, shown as an analogy; not f1r3lang. | - |
| `part1-02.rho` | part1.tex 75-77 | fragment | A receive with a where clause. | Bindings for the free names `prey` and `Break`, and a definition of the predicate `Chi`. |
| `part1-03.rho` | part1.tex 117-117 | fragment | A send. | Bindings for the free names `prey` and `spec`. |
| `part1-04.rho` | part1.tex 197-199 | pseudocode | Schema of a joined, grouped receive with metavariables and ellipses. | - |
| `part1-05.module` | part1.tex 234-235 | fragment | The body of a rewrite rule (the COMM rule), without a label. | A rule label, an enclosing `Rewrites` block and a `Theory` declaring PPar, PInput, POutput and NQuote, inside a `Module` (it is the rule RComm of part2-01). |
| `part1-06.rho` | part1.tex 265-275 | whole-program | The shipped where-guard example; a closed process. | - |
| `part1-07.rho` | part1.tex 307-317 | fragment | The forager; closed under `new` for bel, prey and wall. | Bindings for the free names `Break` and `Graze`, and definitions of `Chi`, `revise` and the condition `g`. |
| `part2-01.module` | part2.tex 27-49 | whole-program | A complete `Theory` declaration (RhoCalc). Self-contained. The document says theories are declared inside a Module (part2.tex ll. 285-287) and this listing has none; whether the frontend accepts it without one is what the test records. | - |
| `part2-02.module` | part2.tex 133-135 | fragment | An `Equations` block. | An enclosing `Theory` declaring NQuote and PDrop, inside a `Module`. |
| `part2-03.module` | part2.tex 164-167 | fragment | A `Rewrites` block for the lambda calculus. | An enclosing `Theory` declaring App and Lam, inside a `Module`. |
| `part2-04.module` | part2.tex 201-228 | whole-program | Three complete `Theory` declarations (EmptySet, Monoid, CommutativeMonoid). Self-contained. The document says theories are declared inside a Module (part2.tex ll. 285-287) and this listing has none; whether the frontend accepts it without one is what the test records. | - |
| `part2-05.module` | part2.tex 253-265 | fragment | A complete `Theory` declaration (ParMonoid) with a qualified parameter. | An enclosing `Module`, the import `"UnivAlg.module" as u`, and that module. |
| `part2-06.module` | part2.tex 290-317 | fragment | A module skeleton; four theory bodies are elided as `{ ... }`. | The four elided bodies and the imported UnivAlg.module. Otherwise a whole entry module. |
| `part2-07.module` | part2.tex 483-498 | fragment | A complete `Theory` declaration (PricedPFLam) extending a parameter. | An enclosing `Module` and a theory `PFLam` declaring the categories Term and HoleId. |

## Results

Frontend: `feature/rholang-mettail-modules` at `dd3bc6c`. The three whole-program rows are the exit test; fragment rows are reported for information. Pseudocode was not run.

### Module and Theory listings (run; `mettail-elab`)

| Listing | Kind | `parse_module` | `parse_theory` | `elaborate` |
|---|---|---|---|---|
| `part1-05.module` | fragment | fail: 1:1: [parse] expected `Module`, found `(` | fail: 1:1: [parse] expected `Theory`, found `(` | fail: 1:1: [parse] expected `Module`, found `(` |
| `part2-01.module` | whole-program | fail: 1:1: [parse] expected `Module`, found `Theory` | pass | fail: 1:1: [parse] expected `Module`, found `Theory` |
| `part2-02.module` | fragment | fail: 1:1: [parse] expected `Module`, found `Equations` | fail: 1:1: [parse] expected `Theory`, found `Equations` | fail: 1:1: [parse] expected `Module`, found `Equations` |
| `part2-03.module` | fragment | fail: 1:1: [parse] expected `Module`, found `Rewrites` | fail: 1:1: [parse] expected `Theory`, found `Rewrites` | fail: 1:1: [parse] expected `Module`, found `Rewrites` |
| `part2-04.module` | whole-program | fail: 1:1: [parse] expected `Module`, found `Theory` | fail: 6:1: [parse] expected end of input, found `Theory` | fail: 1:1: [parse] expected `Module`, found `Theory` |
| `part2-05.module` | fragment | fail: 1:1: [parse] expected `Module`, found `Theory` | pass | fail: 1:1: [parse] expected `Module`, found `Theory` |
| `part2-06.module` | fragment | fail: 6:49: [parse] expected a theory expression, found `...` | fail: 1:1: [parse] expected `Theory`, found `import` | fail: 6:49: [parse] expected a theory expression, found `...` |
| `part2-07.module` | fragment | fail: 1:1: [parse] expected `Module`, found `Theory` | pass | fail: 1:1: [parse] expected `Module`, found `Theory` |

Full diagnostics are in `results-module.tsv`, which the test compares against.

Correction (2026-12-12, P2-2 triage): the `elaborate` column is the module path only. The frontend also has a standalone entry, `elaborate_theory_language`, which this test does not call. Run by hand on stable 1.97.0, it **passes** on `part2-01` and fails on `part2-04`, `part2-05` and `part2-07` (several declarations in one file; parameters). So "no listing elaborates as written" below is true of the module path and false of the frontend as a whole. See `docs/f1r3lang-ca/triage/P2-2-theory-stands-alone.md`, section 2.

Summary: neither whole-program Theory listing is accepted as a module file, because it has no enclosing `Module`. `part2-01` parses as a standalone `Theory`; `part2-04` does not, because the standalone entry point accepts exactly one declaration. No listing elaborates as written. The only failure that is not about the missing `Module` wrapper is the elision `{ ... }` in `part2-06`; its two import forms were accepted before the parser reached it.

### Control-flow listings (not run)

| Listing | Kind | `Proc::parse` |
|---|---|---|
| `part1-02.rho` | fragment | not run |
| `part1-03.rho` | fragment | not run |
| `part1-06.rho` | whole-program | not run |
| `part1-07.rho` | fragment | not run |

The generated Rholang parser could not be built in the session that produced this corpus, so
`languages/tests/conformance_f1r3lang4dev.rs` has been written but never compiled or run, and
there is no `results-rho.tsv`. Two separate obstacles were observed:

1. `mettail-rholang-syntax`, the node-independent parser crate, does not build at `dd3bc6c`:
   its macro crate `parser-macros` fails with `cannot find module or crate blake3`
   (`macros/src/gen/runtime/dovetail_report/semantic_adapter.rs`, lines 1059 and 1367). The
   shared source uses `blake3`; `macros/Cargo.toml` declares it and `parser-macros/Cargo.toml`
   does not. This was observed on a substitute toolchain (below) and is a manifest matter,
   but it has not been confirmed on the branch's own toolchain.
2. Building `languages` with `--no-default-features --features rholang` got past the macro
   crate, and `rustc` was then killed (SIGKILL) while compiling the `languages` library on a
   machine with 7 GB of memory. The workspace manifest already notes that this crate's build
   exceeds a 4 GiB envelope.

To finish: on a machine with enough memory, run

    F1R3LANG4DEV_BLESS=1 cargo test -p languages --no-default-features --features rholang \
        --test conformance_f1r3lang4dev -- --nocapture

and commit the `results-rho.tsv` it writes.

## Toolchain used for the runs above

Stable `rustc 1.97.0` with `RUSTC_BOOTSTRAP=1`, LLVM for all profiles and `lld` as linker, set
through environment variables only; the branch specifies floating `nightly` with Cranelift
and `mold`, which this session could not download. Siblings: `f1r3node-rust` at `1b55b49`,
`rholang-rs` at `02cef80`. See `docs/f1r3lang-ca/decisions/P2-1.md`.
