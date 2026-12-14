# Change request: the installed language carries its export set

For: Dylon Edwards. From: the f1r3lang-on-the-cost-accounted-line project, tranche T-2a.
Date: 2026-12-14. Status: request, not a patch. No code was changed.

Revision read: `mettail-rust` `snapshot/f1r3lang-dev-20261212` at `e3c492d`. Background and
evidence are in `docs/f1r3lang-ca/design/T-2a-flt-node-side.md`, sections g.4 and h.

## The ruling

Exports survive installation. The on-chain record stores the canonical language value with
its export set, and the theory check answers "is this type exported" from it. This request
is for the second half: that the lowered, installed language also knows its exports, so that
the runtime can answer without going back to the value.

## What happens now

1. The elaborator keeps exports in `Presentation::exports` (`mettail-elab/src/pres.rs:86`).
   `visible_cats` (`:143-159`) states the rule: no `Exports` block means every declared type
   is exported.
2. `presentation_to_value` writes them under `exports` as `[from, to]` pairs
   (`mettail-elab/src/canonical.rs:593-605`). After elaboration both names are the exported
   name, because a rename is applied at once (`mettail-elab/src/interp.rs:497-504`).
3. `decode_exports` (`mettail-elab/src/schema.rs:4467`) reads the pairs into
   `LanguageSchema::exports` (`:74`). Their only use is `apply_exports` (`:4931`), which
   renames and skips a pair whose names are equal (`:4933`).
4. Nothing in `GrammarCoreV1` or `LanguageCoreV1` records visibility. `Category` is `id`,
   `name`, `carrier`, `primary`, `admits_variables`.

Measured at `e3c492d` (scratch test, not committed):

- `Theory Hidden() { Types { A; B; } Exports { A; } Terms { MkA . |- "a" : A; MkB . |- "b" : B; } }`
  lowers to a grammar with categories `A` and `B` and both productions, and has the same
  language fingerprint as the same theory with no `Exports` block.
- Removing the `exports` key from the canonical values of `FreeRing` and `FreeRholang`
  leaves their language fingerprints unchanged.

So a term of an unexported type can be parsed, constructed, sent, matched and received like
any other, and no code holding only an `InstalledLanguage` can tell.

## Requested change

**R1. A field on `LanguageCoreV1`.** Beside `grammar` and `theory`
(`grammar-core/src/language_core.rs:37-41`):

```rust
pub exports: BTreeSet<CategoryId>,
```

The set of exported categories, by id. A set, because order carries no meaning and the
serialised form must not depend on declaration order of the `Exports` block.

**R2. The lowering fills it.** In `lower_language_base` (`mettail-elab/src/schema.rs:5444`),
after `apply_exports` has run:

- if `LanguageSchema::exports` is empty, every category of the lowered grammar;
- otherwise the categories named by the second element of each pair, looked up by name in
  the lowered grammar.

A pair naming no declared category is an error. This closes a gap: `apply_exports` checks
that the name exists only when the two names differ (`schema.rs:4933-4944`), so a hand-built
value with `["Nope", "Nope"]` is accepted today. Read, not run.

**R3. It enters the language fingerprint, not the grammar fingerprint.** In
`LanguageCoreV1::fingerprint` (`language_core.rs:60-69`), hash the set after the theory
fingerprint: its length, then each id in ascending order, fixed width, big-endian. Bump
`LANGUAGE_CORE_ABI_CURRENT` (`language_core.rs:26`) from 6 to 7 and the domain string from
`mettail-language-core/6` to `/7`. Leave `GrammarCoreV1` and its fingerprint alone, so that
every existing parser image, which is bound to the grammar fingerprint, stays valid.

**R4. Validation.** In `LanguageCoreV1::validate` (`language_core.rs:71`): every id names a
category of `grammar`; the set is not empty unless the grammar has no categories.

**R5. Accessors on the installed language** (`grammar-core/src/installed.rs`, beside `core`
at `:1200`):

```rust
pub fn exported_categories(&self) -> &BTreeSet<CategoryId>;
pub fn is_exported(&self, category: CategoryId) -> bool;
```

**R6. The structural core value round-trips it.** `language_core_to_value` and its decoder
(`mettail-elab/src/core_value.rs:36`) gain the field, and the schema tag moves from
`mettail-language-core-value/9` (`:23`) to `/10`.

**R7. An imported completed core respects it.** `visible_cats` returns every category of a
completed core (`pres.rs:146-153`). With R1 it should return the exported ones, so that a
registry import shows a consumer what the surface module would.

## What this request does not decide

Where the runtime refuses an unexported type. The sites that would enforce it, for a
decision to be made with the theory check:

| Site | File and line | Question |
|---|---|---|
| Root type of a foreign term, `selector:Type` | `resolve_root_category`, `rholang-runtime/src/language_install.rs:2767`, called at `:2106` | Refuse construction and patterns at an unexported root? |
| Type of a hole | `resolve_category`, `:2749`, called at `:2121` | May a hole stand at an unexported type inside an exported term? |
| A datum arriving at a pattern | `DynamicSyntaxAdmission::admits_category`, `rholang-codegen/src/dynamic_admission.rs:249` | Refuse a datum whose root type is unexported? |
| Parse-only service | `parse_source`, `language_install.rs:2022` | Report an unexported root as rejected? |

The request is to carry and expose the set (R1 to R7). Subterms of an unexported type inside
a term of an exported type are expected to stay legal; that is what a hidden type is for.

## Alternatives considered

| Alternative | Effect | Why not preferred |
|---|---|---|
| A flag `exported: bool` on `Category` in `GrammarCoreV1` | Changes the grammar fingerprint and `GRAMMAR_CORE_ABI_CURRENT` (8 to 9) | Invalidates every parser image, for a property the parser does not use. |
| Keep the set outside the core, passed at install like rights (`ExecutableLanguageInstall`, `installed.rs:245`) | No fingerprint changes | Two languages that differ only in exports would share one table entry, since the table is keyed by the language fingerprint (`installed.rs:2640-2700`). |

## Effect on fingerprints and stored terms

Every language fingerprint changes once, at the ABI bump. Under the ruling of 2026-12-14 the
tag in a stored term is to carry the hash of the canonical value and not the language
fingerprint (note, section h.1), so stored terms are unaffected **provided the tag change
lands first or together with this one**. If this change lands alone, every stored term's tag
changes.

The canonical value's hash distinguishes a theory with no `Exports` block from the same
theory listing every type, because the bytes differ. With R2 their export sets, and so their
language fingerprints, are equal. That is intended: the value hash names the text as
published, the language fingerprint names what was lowered.

## Tests requested

1. The `Hidden` theory above: `exports` is `{A}`; without the block it is `{A, B}`; the two
   language fingerprints differ; the two grammar fingerprints are equal.
2. For `FreeRing` and `FreeRholang`: removing the `exports` key from the canonical value
   leaves the language fingerprint unchanged if and only if the block listed every type.
3. A value with an `exports` pair naming no declared type is refused.
4. `Exports { A as B; }` yields the id of the category now named `B`.
5. The structural core value decodes to an equal `LanguageCoreV1`, exports included.
6. A parser image compiled before the change is still admitted after it.

## Questions

1. `presentation_to_value` omits exports that came from a `Data(v)` fragment
   (`data_derived_exports`, `canonical.rs:599`; set at `interp.rs:438`). Are those exports
   present in the composed value by another route? If not, R2 would see a smaller set than
   the elaborator did. Not traced.
2. For a `language/4` guest, does the projected core (`lower_projected_language`,
   `schema.rs:5417`) carry the same set, or one restricted by the host binding?
3. Is an empty export set meaningful for a theory with types, for instance a theory used
   only as an argument to another? R4 refuses it as written.
