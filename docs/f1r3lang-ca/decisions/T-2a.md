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

## Section g, 2026-12-12

11. **Sizes were measured, not read.** The brief asks for sizes and says reading only. Sizes
    are not in the source, so two scratch tests were written, run once and deleted
    (`mettail-elab/tests/zz_probe_g.rs`, `dovetail-runtime/tests/zz_probe_g2.rs`). Nothing
    from them is committed. Every figure they produced is marked "measured" in the note.
    They ran on stable Rust 1.97.0 in the unoptimised test profile, so the times are upper
    bounds only.
12. **The same tests checked four claims** that reading alone left open: that the `exports`
    key does not reach the fingerprint; that an unexported type stays in the lowered
    grammar; that a comment change leaves the fingerprint alone; and that the two example
    theories have an empty theory core.
13. **"Elaborated presentation" is read as the canonical language value.** The
    `Presentation` type has no encoding of its own; the value `presentation_to_value`
    produces is what the installer consumes, so that is the candidate sized and described.
14. **The brief's `theory_image_codec` is the semantic image's codec.** The parser image is
    encoded elsewhere. Both are sized.
15. **Section f.2 corrected.** The two helper names it gave do not exist; the functions are
    `resolve_root_category` and `resolve_category`.
16. **Seven more consensus observations** are added to the list, numbered 6 to 12. They are
    reported, not judged. None is escalated as a memo, because the brief asks for flags and
    this tranche changes no behaviour.

## Section h and the change request, 2026-12-14

17. **The tag prefix is `f1r3lang-theory:`.** The ruling fixes what the hash is; the prefix
    was free. It is dot-free, as the tag parser requires, and carries no version.
18. **No version in the tag is the recommendation**, with the versioned form given in case
    one is required. Which node number is "the shard-wide protocol version" was not
    determined; two candidates are cited.
19. **`L` is the existing `RhoValue::fingerprint`**, with no domain string added, so that
    the tag and a record keyed by `L` carry the same 32 bytes.
20. **Escalated as options, not settled:** the ruling equates the language value's
    commitment with the hash that keys the record; in the code these differ. Section h.3
    gives three options and recommends a record keyed per language by `L`.
21. **The change request is a separate Markdown file** beside the note, addressed to Dylon,
    without first person. It asks for the set on `LanguageCoreV1`, hashed into the language
    fingerprint and not the grammar fingerprint, so that parser images stay valid.
22. **Where exports are enforced is left out of the change request** and listed as sites,
    because it belongs with the theory check.
23. **Nothing was run for this round.** The measured facts quoted in the change request are
    those of section g.

