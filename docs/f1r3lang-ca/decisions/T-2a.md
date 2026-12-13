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
