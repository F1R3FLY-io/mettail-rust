# R6 selected-layout correction

R6 passed nine grammar-core tests. The second filter stopped during PraTTaIL compilation.
The selected-fields extraction discarded the layout before retained guest-token validation used that layout.
It also converted the selected vector before that validation expected the original selected-field type.

The private helper now returns the original layout and selected vector by move.
Flat preparation discards the layout and converts the vector once.
Retained preparation uses both original outputs and converts the vector once at final construction.
The original layout, selection, and shape workers each run once.
The guest-token validation block and its borrowed path comparison remain byte-identical.
No new allocation, traversal, tariff, selector policy, or theorem is required.

The existing selector/source-retention premises apply to the unchanged successful worker outputs.
The prior proof receipt and R6 failure log remain retained. Rust validation is pending in R7.
No Cargo command or MTL write occurred for this draft.
