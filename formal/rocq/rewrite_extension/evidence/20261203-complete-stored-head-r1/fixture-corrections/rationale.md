# Task 14783: fixture corrections after R3

Five new properties stopped in installation before their generated cases ran.
The fixture declared the same foreign delimiter for both ends.
`grammar-core/src/image.rs:601` rejects an empty delimiter or an equal delimiter pair.
The correction uses `{|` and `|}` in both the canonical declaration and the exact host capability key.
Every generated guest record, original constructor oracle, and property assertion stays unchanged.

The existing mapping property stopped during canonical admission.
Its helper replaces the Pair authored rule and source occurrences after the original stored-layout table was produced.
`grammar-core/src/stored_layout.rs:220` requires the stored rule handle to equal the current production's original rule.

The correction updates only the Pair row to match those intentional source edits.
It retains the source occurrence, production, engine row, local tag, category, and field shapes.
It repeats the two original field templates in source occurrence order, with contiguous slots and exact current argument sorts.
The independent rotated and repeated reduction fields remain unchanged.

This is the same authored row recipe in `mettail-elab/src/schema/stored_layouts.rs:139–171`.
The checked `CompleteStoredHeadAdmission` guard laws remain applicable after exact source authority is restored.
The original argument-association laws still apply to the unchanged generated mapping assertions.
The correction removes no stored metadata and bypasses no installation or adapter check.

R3 retained nine generator passes and seven runtime control passes.
Together with R1/R2, the shared evidence contains 57 distinct passes and nine failed tests.
The five complete-stored properties and one mapping property require R4.
The three task 14788 properties have a separate metadata-fixture correction.
No build, test, proof, or source-check command ran to prepare this patch.
