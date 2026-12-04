# Task 14789 terminal roster correction

The published GrammarCore omits terminals that the original lexer supplies for synthesized binder syntax. The smallest failing input is `^[].{A}`. The generated lexer contains `^` and `.`, but the Core lexer stops at byte zero.

Use the terminal keys already retained by `TokenObservationProducer`. The producer uses the original lexer input and writer roster. Borrow its sorted keys at the existing Core append loop. Remove the separate authored-plus-structural census. Preserve binder detection, variable-category selection, native Boolean selection, reservations, and token observations.

The negative property also calls `Name/N` and `Expr/A` without their original token argument. Both original keyword actions take one `ANY_CAT` argument. Supply that argument. Keep the two properties and every scope, body, role, key, and refusal assertion.

Extend the existing bridge roster control. Compare the exported roster with the original lexer input for binder-disabled and binder-enabled specifications. Include variable and closed categories, duplicate authored terminals, and native Boolean collisions. Keep the actual MLam parser property as the end-to-end control.

The prior proof correspondence is in `reuse-before-edit.json`. This draft adds no theorem. No build or proof command is authorized here.
