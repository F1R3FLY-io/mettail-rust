# Primary DDL terminal observations

Task: 14799, `mettail-m1-ddl-terminal-observations`.
Owner: `codex-m1-ddl-terminals`.
Status: the prior proof gate passed. The applied implementation passed its eight selected Rust tests.

The required output is a complete original token-observation table for the source forms used by installed publication.
The existing runtime lexer and owned parser consume that table.
This component changes source metadata preparation, not lexer execution, source actions, or publication.

## Observed failure

The function fixture contains valid Arrow fields and an explicit Binder rule.
`supported_source_domain` rejects both before `declares_binder` runs.
The fallback then appends authored literal text and seven structural delimiters.
It omits the original conditional `^`, `.`, `$expr`, and `$$expr(` terminals.
The exact closed-core installation does not repeat source lowering.
`InstalledLanguage::parse` therefore fails during lexical preparation, before the correctly prepared Lam or MLam action can run.

The same guard rejects Optional, Guest, and native collection declarations in the other publication fixtures.
The fallback also omits native collection declaration spellings, including `[m` and `:`.
Adding only binder spellings would leave `OwnedTokenBindings::MissingTable` on the same path.

## Exact implementation boundary

1. Refine `mettail-elab/src/schema/token_observations.rs::prepare` and its source projection.
2. Reuse the existing `schema.rs::collect_term_literals` worklist for source visitation.
3. Update the existing fixed-token append input in `schema.rs::LanguageSchema::lower`.
4. Extend the focused source tests in `schema/authored_declarations_tests.rs` and its one structural-roster control in `schema.rs`.

No production change is planned in the original lexer, token writer, macro generator, parser, provider, or collection policy.
The existing source worklist supplies observations to `collect_terminal_observations`.
The shallow `term_terminals` projection must not survive as a competing traversal.
No `SyntaxItemSpec`, generated AST, or reconstructed language tree is needed for metadata preparation.

`AuthoredRuleReader` reads the captured rule at the same term ordinal.
`TermParamLeaves` supplies the original declaration order and Optional lookup.
The existing `declares_binder` result becomes the actual `has_binders` input.
Category names still use the original `admits_variables` predicate.
Arrow, Guard, Optional, Guest, or carrier shape alone must not disable lexical metadata.

The projection must retain the original operation clauses:

| Source form | Original lexical observation and worker |
|---|---|
| Literal | `Terminal(text)`, including an empty literal |
| Parameter, Binder, Arrow body, Guard | No fixed terminal |
| Token capture or Guest | No fixed terminal. Use existing declared-token and mode receipts |
| Optional body | Visit children in original order through the existing worklist |
| Direct Sep | Resolve the exact leaf through `TermParamLeaves`. Emit `BinderCollection` for a multiple binder, otherwise the original `Collection` kind and key separator |
| Standalone Map | Visit the original body. Its source is a reference or Zip and contributes no terminal |
| Zip | No fixed terminal |
| Admitted Sep(Map(Zip)) | Emit the original Sep separator and the mapped body terminals |
| Native collection declaration | Reuse defaults, exact declared overrides, original opener split, separator, key separator, and close |

The existing macro branch rejects nested operations inside a chained Map body.
The source projection must preserve that branch boundary rather than invent a parser representation.
The old accepted BNF literal, nonterminal, and binding cases retain their source behavior.
This component does not claim a new BNF Map normalization contract.
The old BNF bridge and Core lowering differ on Map interpretation, so their equivalence is not a premise here.

Native declaration projection uses all five existing collection kinds.
It calls the existing default functions only for absent open, close, or separator fields.
It uses `kv_sep_for` for Map and PathMap, including declared empty separators.
It preserves the exact `trim_end_matches('(')` result and emits one extra `(` only when the opener changes.
The terminal projection does not infer element identity from the result category.
Unequal Map key and value categories therefore remain valid inputs.

The original `extract_terminals_from_source` then receives the collected terminals, unchanged TypeInfo rows, binder result, and eligible categories.
`prepare_literal_patterns` and `TokenObservationProducer::for_metadata` keep their existing inputs and execution order.
`Prepared.terminals` must contain the complete resulting lexer-input terminal texts, not only authored literals.
The existing append loop records each exact selected observation at its actual TokenId.
Explicit, literal, and mode token source ordinals remain unchanged.
New fixed spellings can shift later fixed-token IDs. The exact append receipts preserve their association.

Preparation remains local until the complete metadata result succeeds.
Unsupported source operation projections must not publish a partial table.
No guessed token family, delimiter, fallback name, or hardcoded generated spelling is permitted.

## Prior verification and real gap

`reuse-before-rust.json` records source hashes and the available checked evidence.
Seven supporting model sources match the archived source/object inventory exactly.
The current SyntheticRuleProjection adds TokenKind support after that inventory.
The collection definitions and laws are unchanged. The manifest pins the historical source for that limited reuse.
The archive does not supply a separate historical checker log for every supporting model.
The local model passed coqc with one closed theorem. The archived attempt receipts retain every local input and log.

The unchanged reader, binder, declaration, writer, and append bodies reuse their existing laws.
The direct-List source theorem does not establish the generalized source-operation projection.
The canonical gate checked this obligation before the Rust draft:

> For the admitted source branches above, terminal erasure of the existing DDL worklist equals terminal erasure of the original bridge output.

The statement must cover Optional scheduling, Map body scheduling, direct and chained Sep observations, and exact native declaration recipe composition.
It can reuse the original collector's emission and normalization laws.
It must retain the source lookup and original-branch premises explicitly.
It must not assume the terminal-roster equality that it proves.
It does not reprove binder presence, normalization, regex matching, the lexer, or parser equivalence.

Durable destinations:

- `formal/rocq/prattail_wpda_runtime/theories/DdlTerminalObservation.v`
- `formal/rocq/prattail_wpda_runtime/property-maps/DdlTerminalObservation.json`
- `formal/rocq/prattail_wpda_runtime/evidence/20261204-ddl-terminal-observation-r1/`
- `docs/work-logs/2026-12-04-ddl-terminal-observations.md`

## Finite behavior checks

Add three 64-case properties to the existing source test module:

| Planned selector | Independent expectation and negative control |
|---|---|
| `generated_ddl_token_metadata_preserves_binding_roster` | Actual primary-DDL lowering with Arrow, Binder, multiple Binder, Optional, and data categories. Assert the full original conditional terminal roster and exact append observations. Exact-core roundtrip retains the table |
| `generated_ddl_token_metadata_preserves_operation_and_collection_terminals` | Direct Sep, Optional, Map/Zip body, all native collection kinds, unequal Map categories, default/custom openers, repeated delimiters, empty separator, and empty key separator. Assert independently listed terminal texts and exact selected TokenKinds. Refuse partial metadata for an unsupported original chain |
| `generated_ddl_token_metadata_preserves_guest_mode_receipts` | Actual Guest declaration, raw mode, opener push, close pop, Guard sibling, and capture aliases. Assert exact source ordinals, mode-local token observations, decoder/category independence, and complete terminal coverage |

Retain the existing append-order, Boolean collision, and direct-List tests.
Update the old collection-metadata absence assertion to require the now-complete original collection roster.
Update the structural-roster control to include declared collection terminals when that source is present.
Retain a separate negative source case for incomplete projection.
Do not weaken any of the four installed publication properties.

The first compile/test command can target the three new properties:

`cargo test --locked -p mettail-elab --lib generated_ddl_token_metadata -- --test-threads=1`

Then run the four existing `ddl_token_observations_` controls and the one structural-roster control in the same prepared binary.
Root will batch the unchanged installed publication properties after the separate whitespace repair is ready.
The final component results appear below. The original test plan remains the source of these selectors.

## Ownership and next action

Task 14799 owns this finite prerequisite. Task 14792 depends on its completion.
Task 8693, `mettail-ddl-modal-recursive-lexing`, remains the broader modal-DDL owner.
Task 7907 is the separate M2 literal-projection boundary.
Task 8514 established the Regex-profile owned-engine connection. It does not establish this generalized source projection.

The image-lexer whitespace defect is separate.
Its original `!raw` whitespace worker must remain independent of token metadata.
No whitespace token or source option is added here.

Root reviewed the checked erasure statement and source premises before the Rust draft.
The two production files, one visibility change, and focused tests form one finite component.

## Applied gate and implementation results

The canonical gate passed on December 4, 2026, at 23:13:02 UTC.
Coqc, one closed assumption report, and the local kernel check passed under 512 MiB with no swap.
The exact checked SeparatedTerminalObservation source and object supplied the imported emission laws.
The receipt is `formal/rocq/prattail_wpda_runtime/evidence/20261204-ddl-terminal-observation-r1/proof-before-rust.json`.

The first preflight stopped because the independent whitespace repair changed its context source hash.
The retained preflight record explains that pin update. The model and its imported collector did not change.
All earlier local elaboration inputs and logs remain in the same evidence directory.

The implementation keeps the existing source worklist and its literal insertion.
Its observer supplies the original direct-Sep and chained-Sep observations.
The original multi-binder scan precedes first-name lookup through Optional parameters.
Native declarations use the original five defaults, key separator resolver, and opener split.
The complete original lexer terminal roster feeds the unchanged append receipts.

The only additional reader change makes `authored.rs::collection_kind` public.
The five-arm mapping body is unchanged. This avoids a new crate dependency and a copied separator policy.
`_CoqProject` registers the checked model beside SeparatedTerminalObservation.

`implementation-source.json` records the exact draft source hashes and source correspondence.
Rustfmt passed. The terminal R4 log records three passing 64-case properties and five passing controls.
The result record pins the exact tested sources and immutable shared receipts.
This component result does not change any other shared test result.

The component result is `formal/rocq/prattail_wpda_runtime/evidence/20261204-ddl-terminal-observation-r1/result.json`.
The shared receipt is `formal/rocq/rewrite_extension/evidence/20261204-complete-source-publication-r1/rust-r4-check-1.json`.
The shared log is `formal/rocq/rewrite_extension/evidence/20261204-complete-source-publication-r1/rust-r4-check-1.log`.
All prior proof inputs and failed attempts remain unchanged.
