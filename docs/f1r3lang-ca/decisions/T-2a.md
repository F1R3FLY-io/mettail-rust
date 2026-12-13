# T-2a decision log

Tranche: T-2a, reading only. Branch `f1r3lang-ca/T-2a`, cut from
`snapshot/f1r3lang-dev-20261212` at `e3c492d`. One file added:
`docs/f1r3lang-ca/design/T-2a-flt-node-side.md`.

1. **Which repository.** The brief names the file but not the repository. It is in
   `mettail-rust`, because almost every site it cites is there and this session has push
   access to it and only read access to `f1r3node-rust`.
2. **Markdown.** A table of file-and-line sites, kept beside the audits and triage notes of
   the other tranches.
3. **"Dylon's line" for the protobuf.** The brief asks for the encoding in `RhoTypes.proto`
   on Dylon's line. The file was compared at the node snapshot `35e559e`, at
   `feature/f1r3lang-mettail-only` `1b55b49`, and at `302e75a` (the revision `mettail-rust`
   pins). It is byte-identical at all three, so the question of which line does not arise.
4. **Nothing was run.** The generated parser cannot be built in this session, and the note
   was asked for as reading. Each place where reading stopped is named in the note's last
   section and at the point it matters.
5. **Consensus points are reported, not judged.** Five observations are collected at the end
   of the note for a decision elsewhere.

## Section f, 2026-12-12

6. **Added to the same note** as section f, before "Points that bear on consensus", as the
   manager asked. Two earlier passages were corrected to agree with it: the last paragraph
   of (c), which implied the lowering uses `flt_receive_par`, and the bullet in (d) on bags,
   which now points to f.3.
7. **"Generated" means emitted by the `macros` crate's `language!` expansion.** A trait
   declared in a library crate whose implementations are generated is listed as library,
   with a note.
8. **f.2 lists the functions on the existing path, not a proposed new function.** Nothing was
   built, so the list is the call chain read from source, with what a caller must still do.
9. **f.3 answers from the generator, not the generated code.** `Par`'s equality is written
   at build time by `models/codegen/schema.rs`; the node was not built here.
10. **Three things are reported as not found or not traced, not as defects:** enforcement of
    a repeated hole on the compile-time path; sorting of a system process's reply; whether
    two different sends can share a sort score.
