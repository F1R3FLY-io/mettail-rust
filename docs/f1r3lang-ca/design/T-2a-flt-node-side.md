# T-2a: the node side of a foreign-language term (FLT)

Reading only, with one exception. Sections a to f are from the source at the two snapshots,
with file and line; nothing was built or run for them. Section g also reports sizes and a
few checks that were measured by two scratch tests, run and deleted; each is marked
"measured". Where the reading stopped short, the note says so.

Revisions: `mettail-rust` `snapshot/f1r3lang-dev-20261212` at `e3c492d`;
`f1r3node-rust` `snapshot/f1r3lang-dev-20261212` at `35e559e`. Paths without a repository
prefix are in `mettail-rust`; node paths are prefixed `node:`.

Surface, for orientation (ported by session A to `rholang-rs`, `f1r3lang-ca/T-2b` at
`ec384d0`, not read here): `selector:Type` followed by a backtick, fence or brace body, with
`${x}` holes.

## Summary

1. The node has **no parser, no term type and no matcher of its own** for foreign terms. Its
   file `node:node/src/rust/runtime/f1r3lang.rs` opens "node core remains independent of
   MeTTaIL" and composes three things from the `rholang-runtime` crate of `mettail-rust`: a
   program frontend, four system processes, and an RSpace matcher (ll. 304-317).
2. A parsed term is **not a new protobuf message**. It is an ordinary `Par`: nested `EList`s
   whose first element is a `GPrivate` name carrying the constructor. `RhoTypes.proto` has no
   field for foreign terms, and is byte-identical at `35e559e`, at
   `feature/f1r3lang-mettail-only` `1b55b49`, and at `302e75a`, the revision `mettail-rust`
   pins.
3. Holes are handled in the template lexer (`lex_template`), not by re-rendering text.
   `RuntimeParser::parse_template` does this too, but it is **not** the function on the
   installed-language path; see (a).
4. `==` in a `where` clause is **syntactic**: equality of the two reflected `Par`s. No theory
   equation is consulted. A different construct, a foreign term used as the whole guard, is
   decided by the installed language's semantic service.
5. The path depends on the `languages` crate (and through it `macros`) in one place only: the
   frontend that reads Rholang source. Parsing guest text, representation, matching and `==`
   do not. It does not call the node's accounting modules, but it is compiled against the
   node's cost-carrying model types.
6. An installed theory's only authority is its `LanguageCoreV1`; the parser and semantic
   images are derived caches. The fingerprint in a term's tag is a hash of that lowered
   core, so it depends on the lowering code as well as on the source. The export set does
   not survive lowering, and a parameterised theory cannot be published or imported through
   a registry record. See (g).

Three things in (b) and (c) bear on consensus and are collected in the last section.

## a. Which function parses guest text

### The call path, construction of a term

| Step | Where | What happens |
|---|---|---|
| 1 | `node:node/src/rust/runtime/f1r3lang.rs:315-317` | The node installs `RholangProgramFrontend` with `EmptyFltResolver`. With an empty resolver, the static path (`flt_resolve_and_reflect`, `rholang-runtime/src/rholang_ast.rs:7624`) cannot resolve any selector, so on the node every FLT goes by the run-time path below. |
| 2 | `rholang-runtime/src/rholang_ast.rs` (`PFlt`, `PFltFence`, `PFltBrace` arms at `:3076` and `:5226`) | The frontend lowers the FLT node. `node.validate()` checks the template (`grammar-core/src/flt_validation.rs:230` `validate_flt_structural`); `node.stage(..)` yields the ordered text pieces and hole telescope. The guest text is not parsed here. |
| 3 | `rholang-runtime/src/language_install.rs:3433` `encode_flt_construct_call`; `rholang_ast.rs:4601` `installed_flt_trampoline` | The lowered program sends a request datum (handle, pieces, holes, category, fills, reply channel) to the system process and receives the constructed term on the reply channel. |
| 4 | `language_install.rs:3264` `language_flt_construct_definition`, URN `rho:mettail:flt:construct` (`:80`) | The system process decodes the request (`decode_flt_construct_call`, `:3649`) and calls `RholangLanguageRuntime::construct_template`. |
| 5 | `language_install.rs:2059` `construct_template`, `:2079` `construct_template_with_budget` | Resolves the handle with the `Construct` right, resolves categories, checks the fill set against the telescope, then parses (step 6) and reflects (section b). Several parses that differ in syntax or value are refused as ambiguous. |
| 6 | `language_install.rs:796` `LanguageInstallService::parse_template` | Forwards to the installed-language table. |
| 7 | `grammar-core/src/installed.rs:2921` `InstalledLanguageTable::parse_template` | Authorises `Parse` plus the operation right, before and again after the parse. |
| 8 | `grammar-core/src/installed.rs:1435` `InstalledLanguage::parse_template`, `:1379` `parse_template_uncached` | A cache keyed on semantic commitments, then the real work: builds a `RuntimeParser`, calls `lexical_template_session(pieces, holes)`, hands the session to `backend.parse(..)`, and filters with `consistent_template_parses`. |
| 9 | `grammar-core/src/runtime.rs:496` `lexical_template_session`, `:577` `lex_template` | **This is where holes are handled.** Each text piece is lexed as its own fragment, lexer mode carried across; each hole piece becomes one category-labelled edge of width one in the token lattice. Hole ids must be dense and every declared hole must occur. |
| 10 | `prattail/src/wpda_owned/backend.rs:299` `PreparedBackend::parse` (the `RuntimeParserBackend` trait is at `grammar-core/src/installed.rs:467`) | The recogniser. It is the only production implementation of the backend trait found; the others are test doubles. |
| 11 | `grammar-core/src/runtime.rs:857` `consistent_template_parses` | Drops readings in which a hole is used at a category that conflicts with its declaration; an untyped repeated hole must be inferred at one category. |

### The three functions named in the brief

- `RuntimeParser::parse` (`runtime.rs:513`) and `parse_category` (`:517`): parse plain source
  with the parser's own built-in recogniser (`ForestBuilder`). **Neither is on the
  installed-language path.** That path (`installed.rs:1350`) calls `lexical_session(source)`
  and then the backend, the same shape as steps 8 to 10.
- `RuntimeParser::parse_template` (`runtime.rs:546`): lexes with the same `lex_template` and
  filters with the same `consistent_template_parses`, but recognises with the built-in
  `ForestBuilder` instead of the backend. So: **`parse_template` does handle holes, and the
  hole handling is shared, but it is not the function the node reaches.** The only callers
  of it found outside `grammar-core` are in `prattail/src/runtime_backend.rs`; whether those
  are tests was not checked.
- `guest_body.rs` holds `GuestBodyData`: the selector name, category, opener and closer
  text, the verbatim body, the hole telescope and the ordered text-and-hole `pieces`. Its
  comment is explicit that `pieces`, not `body_src`, is the parser input.
- `flt_validation.rs` validates that structure (`validate_flt_structural`, `:230`) and
  hashes it; it does not parse guest text.

### Plain guest text, without holes

`rho:mettail:...` parse service → `RholangLanguageRuntime::parse_source`
(`language_install.rs:2022`). It returns only accepted, rejected or ambiguous. Its comment:
it "never grants access to the recognized syntax tree". There is no route from plain guest
text to a term other than a template with zero holes.

## b. The representation of a parsed term

### The Rust type

`models::rhoapi::Par`. Intermediate types on the way: `WeightedParse` with `syntax` and
`value` of type `DynamicValue` (`grammar-core/src/dynamic.rs:20`; a hole is
`DynamicValue::TemplateHole { id, category }`), then `GroundTerm`
(`rholang-codegen/src/rho_net_lower.rs:1846`: constructor label, children, optional
collection kind), then `Par`.

Two conversions exist, chosen in `construct_template_with_budget`:

- a language with a semantic image and a selected source: `InstalledFltAdapter::publish_source`
  (`rholang-runtime/src/installed_flt/source_publication.rs`);
- a structural-only language, or a parse with no source: `dynamic_syntax_to_ground_term`
  then `reflect_flt_construction` (`rholang-codegen/src/rho_net_flt.rs:458`).

The comment on `PublishedSourcePattern` says a hole-free subterm published by the first is
the value the second form gives. That the two produce identical bytes for the same term was
not verified.

### The shape

For a constructor `f` applied to `t1 … tn` (`rho_net_lower.rs:3137`
`assemble_positional_node`, doc at `:3027-3041`):

```
⟦f(t1,…,tn)⟧ = EList[ tag(f), marker, ⟦t1⟧, …, ⟦tn⟧ ]
```

- `tag(f)` is a `Par` holding one `GUnforgeable` that is a `GPrivate` whose `id` is derived
  from the string `mettail.term.{fingerprint}.{label}` (`reflect_tag`, `:1790`; prefix
  constant `rholang-codegen/src/lib.rs:68`). It is a private name and not a `GString`, so a
  user string cannot collide with it.
- `{fingerprint}` on the installed path is `mettail-grammar-core-v1:` followed by the 64
  lower-case hex digits of the language's 32-byte fingerprint
  (`language_install.rs:2863`). On the compile-time path it has a different form,
  `mettail-langdef-v1:{:016x}` (comment at `rho_net_lower.rs:1784-1785`). The fingerprint
  must contain no `.`, because the tag is split at the first `.` after the prefix; a label
  may contain dots.
- `marker` is present at index 1 for object nodes only (`is_marked_object_label`, `:2965`:
  every user constructor, and the leaves `^lambda`, `^multilambda`, `^bound`, `^free`). It
  is the private name for the label `^gnd` or `^nog` under the same fingerprint
  (`ground_marker_tag_par`, `:2990`): `^gnd` if and only if the subtree has no `^bound`
  leaf. Machinery labels (other `^`-prefixed labels) have no marker.
- Variable and literal leaves are nodes of the same shape under reserved labels
  (`:4166-4249`): `^lambda`, `^multilambda`, `^bound`, `^free`, `^Z`, `^S`, `^ident`,
  `^dynamic-bytes:`, the three `^pathmap-*` labels. Native literal leaves are encoded into
  the label string (`rholang-codegen/src/reflected_codec.rs:656`); the label formats were
  not read.
- Collections are not positional. A bag is a process soup: one send per element on the
  `GString` channel given by `ac_soup_channel` (`:3711`), with no enclosing `EList`
  (`assemble_ac_bag_par`, `:3187`). A set is an `ESet`, a map an `EMap`.
- In a construction, a hole filled from an enclosing binding is a host `BoundVar` inside the
  `EList`, substituted when the enclosing receive commits; every ancestor's marker is
  recomputed from the filled subtree (`rholang_ast.rs:7665-7693`, `rho_net_flt.rs:458`).

### The protobuf encoding

`node:models/src/main/protobuf/RhoTypes.proto`, identical at all three revisions named in the
summary (SHA-256 prefix `d4f97c865687`):

- `Expr.expr_instance` (ll. 271-326) has no variant for a foreign term. The highest field
  number in use is 43.
- The term uses `EList` (ll. 337-345): `repeated Par ps = 1`, `bytes locallyFree = 3`,
  `bool connective_used = 4`, `Var remainder = 5`; carried in `Expr` as
  `e_list_body = 20`.
- The tag uses `Par.unforgeables = 7` → `GUnforgeable.g_private_body = 1` →
  `GPrivate { bytes id = 1 }` (ll. 663-676).
- **The `id` bytes are not the tag's UTF-8.** `GPrivateBuilder::new_par_from_string`
  (`node:models/src/rust/rholang/implicits.rs:40-46`) sets
  `id: s.encode_to_vec()` on a `String`, which is prost's message encoding of a string
  wrapper: on the usual reading, byte `0x0A`, a varint length, then the UTF-8. This was
  read, not run, and prost's source was not available to check.
- `Par` also carries `cost_signed_terms = 13` and `cost_stacks = 14` (ll. 34-50). Whether
  the reflection ever sets them was not traced; the functions read build with
  `Par::default()` and the list constructors.

## c. Matching a term pattern with holes, and binding the holes

### The pattern

`reflect_flt_pattern` (`rholang-codegen/src/rho_net_flt.rs:178`, doc `:161-177`) reflects
the template as in (b) with three differences:

- each hole occurrence becomes a match `FreeVar`, numbered left to right in first-appearance
  order; a repeated hole gets a distinct `FreeVar` per occurrence;
- the marker slot of every node above a hole becomes a `Wildcard`, since groundness is
  unknown until the hole is filled; a hole-free subtree keeps its real marker and is
  byte-for-byte the ground reflection;
- each repeated hole yields a pair of levels that must be equal (`linearity_guards`).

On the node the pattern is prepared at run time, before the receive is published:

| Step | Where | What happens |
|---|---|---|
| 1 | `rholang_ast.rs` (`wrap_pattern_preparation`; `language_install.rs:3485` `encode_flt_pattern_call`) | The lowered program sends the template to `rho:mettail:flt:pattern` and receives a token. |
| 2 | `language_install.rs:3336`, `:2303` `prepare_pattern` | Parses the template by the path of (a) with the `Match` right, reflects it, compiles a capture plan, and stores a `PreparedPatternEntry` in a table held in memory under `RholangLanguageRuntime` (`:1719-1737`). Returns a private name whose id is a domain prefix plus a BLAKE3 hash of the language token and the template (`:2873-2889`). |
| 3 | `language_install.rs:3549` `dynamic_flt_pattern_token_pattern` | The pattern actually placed in the receive is the envelope `EList[ GPrivate("mettail.dynamic-flt-pattern.v1"), token ]`. The reflected pattern itself is not in the receive. |

### The match

`SubstrateGuardMatcher` implements RSpace's `Match` trait
(`rholang-runtime/src/guard_par_substrate.rs:1164`). Its `get` (`:1194-1215`):

1. If the bind pattern is the envelope, resolve the token to the prepared pattern
   (`resolve_prepared_pattern`, `language_install.rs:2528`), which re-authorises the
   originating handle for `Match`. An unknown or revoked token is no match.
2. Check that the capture count agrees and that the datum is admitted at the pattern's root
   category (`admits_subject`, `:1699`).
3. Match the reflected pattern against the datum: first the retained set automaton
   (`flt_automaton_matcher.rs`), which handles positional patterns and declines the rest;
   a declined pattern goes, unchanged, to the node's own spatial matcher. Matching is
   positional on the `EList`s, with the tag names compared by their exact bytes.
4. Project the captures (`project_admitted_captures`, `:1707`; `PreparedCapturePlan::project`,
   `:1634`): for a repeated hole every occurrence must be equal as a `Par` (`!=` on `Par`,
   so syntactic), then one capture per hole is kept; each capture must be admitted at its
   hole's category. Any failure is no match.

### Binding

A hole is bound exactly as an ordinary receive variable. The match returns one `Par` per
hole in `FreeVar` order; in the continuation a `FreeVar` at level `l` is
`BoundVar(free_count - 1 - l)` (`rho_net_flt.rs:323-331`). A captured value is a reflected
term, so it can fill a hole in a later construction without conversion.

On the compile-time path (not the node's) the library offers a different enforcement: the
equality woven into the receive's `condition` as an `EEq` conjunct (`flt_receive_par`,
`rho_net_flt.rs:332`). The frontend's lowering does not call it; see f.1. Both are syntactic
equality of `Par`s.

## d. `==` between two terms in a `where` clause

**Syntactic.** Equality of the two reflected `Par`s after substitution; the theory's
equations are not consulted.

The path: the guard is a `Par` on the continuation. `SubstrateGuardMatcher::check_commit`
(`guard_par_substrate.rs:1229`) substitutes the bound values, encodes the guard,
and decides it. An `EEq` whose operand is a list, set, map or tuple is encoded as an opaque
`StructuralEquality` atom (`comparison`, `:461-523`; the coverage table at `:40`), and an
opaque atom is delegated to the node's own evaluator, `guard_disposition`
(`node:rholang/src/rust/interpreter/matcher/match.rs:295-357`), which runs
`rho_pure_eval`. There `EEq` is `combine_eq`
(`node:rho-pure-eval/src/eval.rs:868-877`): `lhs == rhs` on `Par`, except that any NaN
double makes it false.

What "syntactic" amounts to for a reflected term:

- two terms are equal when they have the same constructors, in the same language (the
  fingerprint is in every tag), with equal children in order;
- the `^gnd`/`^nog` markers are part of the value, so they take part in the comparison;
- a bag is a soup of sends, and `Par` equality compares sends in order. Two bags that differ
  only in element order are equal only if both have been sorted; f.3 traces where that
  happens;
- no normalisation by the theory's equations was found on the construction path either:
  `source_publication.rs` contains no reference to equations or normal forms. Two terms
  equal only modulo an equation are therefore different values and compare unequal.

A guard that cannot be decided does not fire: the verdict is three-valued and "don't know"
blocks the COMM (`substrate_guard_passes`, `dont_know_policy`), and the refusal is recorded
in a ledger.

**A different construct.** When the whole guard is itself a foreign term,
`where selector:Cat` followed by a body, the frontend emits a descriptor
(`rholang_ast.rs:3945-3964`; `guard_predicate.rs`, tag `mettail-qualified-flt-where/1`).
At commit, `prepare_installed_guard` (`guard_par_substrate.rs:1254`) constructs the
term and asks the installed language's semantic service whether it holds
(`semantic_service/predicate.rs`: the constructor must have a declared predicate role).
That is decided by the language's semantics, not by `Par` equality. It is not `==`, and it
was read only as far as its entry.

## e. What depends on `languages`, `macros`, or the accounting modules

### `languages` and `macros`

| Part | Depends on `languages` / `macros`? | Evidence |
|---|---|---|
| a. Parsing guest text (`grammar-core`, `prattail`) | No. | `grammar-core` depends on `moniker`, `rigail`, `semantic-key` only. The backend is in `prattail`. |
| b. Representation (`rholang-codegen`, `installed_flt`) | No. | `rholang-codegen` depends on `ast`, `runtime`, `grammar-core`, `dovetail`, `syn` and the node's `models`. |
| c. Matching (`guard_par_substrate`, `flt_automaton_matcher`, `language_install`) | No. | No use of `mettail_languages` in those files, apart from one mention in a comment. |
| d. `==` | No. | Decided in `prattail::guard_formula` and the node's `rho-pure-eval`. |
| The frontend that lowers Rholang source (`rholang_ast.rs`) | **Yes.** | It is written against `mettail_languages::rholang`'s AST (`Proc::PFlt` and the receive and formula modules; imports at `:18`, `:21`). The feature the node enables, `rholang-runtime`, turns on `dep:mettail-languages` with `mettail-languages/rholang` and `mettail-languages/rho-codegen` (`rholang-runtime/Cargo.toml:65-78`). |

So the dependency is confined to step 2 of the table in (a) and step 1 of the table in (c):
reading the host program and turning an FLT node into the two requests. This is the part
T-2b's port to `rholang-rs` would replace, and it is the part that makes the node build the
generated Rholang parser. The static path (`flt_resolve_and_reflect`) also depends on
`macros` (`parse_and_reflect_flt_template` is generated,
`macros/src/gen/runtime/rho_invocation.rs:1620`), and the node does not use it.

One qualification: `rholang-runtime` is a single crate, so the node links all of it. Whether
the files of (a) to (d) compile with the `languages` dependency removed was not tried.

### The accounting modules

- None of the files on the path (`language_install.rs`, `rholang_ast.rs`,
  `guard_par_substrate.rs`, `guard_predicate.rs`, `flt_automaton_matcher.rs`,
  `installed_flt.rs`, `rho_net_flt.rs`, `rho_net_lower.rs`, and `grammar-core`) refers to
  `rholang::rust::interpreter::accounting`. In `rholang-runtime` the references are in
  `run.rs`, `step.rs`, `speculation*` and bench support.
- The path is nevertheless compiled against the cost-carrying model types.
  `PreparedCapturePlan::project` copies `cost_authority` and `cost_stack` on
  `ListParWithRandom` (`language_install.rs:1651-1652`); the generated receive sets
  `cost_signature: None` on `ReceiveBind` (`rholang_ast.rs:7788`, in
  `wrap_pattern_preparation`). There is one `RhoTypes.proto`, with the cost messages, on
  every revision compared.
- `mettail-rust` pins the node crates `models`, `rholang`, `rho-pure-eval`,
  `rspace_plus_plus` and `crypto` at `302e75a` (`Cargo.toml:82-86`); the node snapshot
  patches them to its own workspace (`node:Cargo.toml:91-100`). Whether `302e75a` and
  `35e559e` agree in those crates beyond `RhoTypes.proto` was not checked.
- The node's own comment (`node:node/src/rust/runtime/f1r3lang.rs:16-17`) says F1R3Lang
  meters only COMMs and stored bytes and sets no host-work limits. Construction and
  pattern preparation each cost a send and a receive on a system channel. Who is charged
  for those, and whether the work done inside the system process is charged at all, was
  not traced.

## f. The compile-time path, the minimal function set, and bag equality

Added 2026-12-12. Reading only, at the same two snapshots.

### f.1 The compile-time path

This is the path the node does not take, because it installs `EmptyFltResolver`. It is used
when a resolver holding compiled guest languages is installed.

**Input.** Two things, and nothing from an installed-language table:

- a `FltNode` (`runtime/src/flt_node.rs:65`): the selector variable and its spelling, the
  category, the opener, verbatim body and closer text, the hole telescope `holes`
  (`FltHole`: id, name, optional category, first occurrence), the ordered `pieces` (text or
  hole, each with a source range), the template bounds and a position;
- a `BoundEnv`, of which the path reads `resolver` (a `FltResolve`,
  `rholang-codegen/src/rho_net_flt.rs:796`: selector spelling to a `&dyn FltReflect`) and,
  for a construction, the lexical bindings of the hole names.

The "resolved language" is therefore a **compiled guest**, a value implementing `FltReflect`
(`rho_net_flt.rs:761`), which is a subtrait of `mettail_runtime::Language`. It is selected
by the selector's spelling. A selector that is a lexically bound installed-language handle
is refused at the top of the function (`rholang_ast.rs:7628-7633`).

**`flt_resolve_and_reflect`** (`rholang_ast.rs:7624`) does three things: resolves the guest;
reads its definition fingerprint from `guest.metadata().definition_fingerprint()` (the
`mettail-langdef-v1:` form); and calls `guest.parse_and_reflect_flt_template(node)`. It
returns `(GroundTerm, String)`: the template as a ground term in which each hole is a
`^free(name)` leaf, and the fingerprint.

**For a construction**, `lower_flt_construction` (`rholang_ast.rs:7658`) then calls
`flt_construction_captures` (`:7665`) for the fills, a map from hole name to a host
`BoundVar` `Par`, and `reflect_flt_construction(&ground, &fills, &fingerprint)`
(`rho_net_flt.rs:458`). **It returns one `Par`**: the tagged-`EList` term of (b), with each
`^free(name)` leaf replaced by its fill and every ancestor's marker recomputed.

**For a receive pattern**, `lower_flt_pattern` (`rholang_ast.rs:7696`) calls `flt_holes_of`
(`:7586`) and `reflect_flt_pattern(&ground, &holes, &fingerprint)` (`rho_net_flt.rs:178`),
which returns a `FltPatternReflection` (`:138`):

| Field | Content |
|---|---|
| `pattern: Par` | the tagged `EList` with a match `FreeVar` at each hole occurrence and a `Wildcard` in the marker slot of each node above a hole |
| `free_count: i32` | the number of `FreeVar`s, one per hole occurrence |
| `hole_bindings: Vec<(String, i32)>` | per occurrence, the hole name and its `FreeVar` level, in first-appearance order |
| `linearity_guards: Vec<(i32, i32)>` | for a repeated hole, pairs of levels that must be equal |

`lower_flt_pattern` returns `(pattern, free_count, hole_names)` and **discards
`linearity_guards`** (the destructuring at `:7702-7704` ends in `..`). Its one caller
(`rholang_ast.rs:4913`) builds the `ReceiveBind` itself from those three.

**`flt_receive_par`** (`rho_net_flt.rs:332`) takes a `FltPatternReflection`, a source
channel, an optional guard and a continuation, and returns the complete receive as a `Par`,
with the linearity guards and the caller's guard conjoined into the receive's `condition`
(`flt_receive_condition`, `:397`: one `EEq` of two `BoundVar`s per pair). **No call to it
was found outside its own file's tests** (`:1303`); the crate re-exports it
(`rholang-codegen/src/lib.rs:258`). So on this path, as lowered by `rholang_ast.rs`, no code
was found that enforces equality of a repeated hole. That is reported as not found, not as
established absent: the slot handling after `:4913` was not read to the end.

**Generated by `macros`, and plain library code:**

| Function | Where | Kind |
|---|---|---|
| `impl FltReflect for <Guest>Language`: `reflect_flt_term`, `parse_and_reflect_flt`, `parse_and_reflect_flt_template` | `macros/src/gen/runtime/rho_invocation.rs`, `generate_flt_reflect` (method at `:1620`), under feature `rho-codegen` | **generated** |
| the typed `Term` to `GroundTerm` reflection those methods call (`reflect_subject_binding` and the per-category reflect functions) | same file | **generated** |
| `Language::parse_term_template` for the guest, which calls the guest's `parse_template_preserving_vars` | `macros/src/gen/runtime/language.rs:2423` | **generated**; the trait's default (`runtime/src/language.rs:2288`) refuses |
| the guest's parser itself | the `language!` expansion | **generated**; whether it uses `grammar-core`'s `RuntimeParser` or its own recogniser was not traced |
| `metadata().definition_fingerprint()` | `macros/src/gen/runtime/metadata.rs:148` | **generated** |
| `flt_resolve_and_reflect`, `lower_flt_construction`, `lower_flt_pattern`, `flt_construction_captures`, `flt_holes_of` | `rholang-runtime/src/rholang_ast.rs` | library |
| `FltReflect`, `FltResolve`, `EmptyFltResolver`, `FltRegistry` | `rholang-codegen/src/rho_net_flt.rs:761-830` | library (the traits; their guest impls are generated) |
| `reflect_flt_pattern`, `reflect_flt_construction`, `flt_receive_par`, `flt_normalize_hole_names` (`:853`) | `rholang-codegen/src/rho_net_flt.rs` | library |
| `reflect_tag`, `ground_marker_tag_par`, `assemble_positional_ground_node`, `reflect_ground_term_par`, `GroundTerm` | `rholang-codegen/src/rho_net_lower.rs` | library |
| `FltNode`, `FltHole`, `FltTemplatePiece` | `runtime/src/flt_node.rs` | library |
| `validate_flt_structural`, `FltHoleId`, `FltSourceRange`, `FltTemplateBounds` | `grammar-core/src/flt_validation.rs` | library |

So on this path `grammar-core` supplies only the template's types and validation. Parsing
the guest text and turning the typed term into a `GroundTerm` are both generated per
language; everything from `GroundTerm` to `Par` is library code in `rholang-codegen`.

### f.2 The smallest set from (installed language, pieces, holes) to a reflected `Par`

Positional constructors only: no binders, no collections, no native literals. All of it is
library code; nothing here is generated by `macros`.

| # | Function | Where | Role |
|---|---|---|---|
| 1 | `InstalledLanguage::parse_template` | `grammar-core/src/installed.rs:1435` | Entry: `(category, pieces, holes)` to `Vec<WeightedParse>`. Calls `parse_template_uncached` (`:1379`). Through the table, `InstalledLanguageTable::parse_template` (`:2921`) adds the authority check. |
| 2 | `RuntimeParser::lexical_template_session` | `grammar-core/src/runtime.rs:496` | Builds the token lattice; calls `lex_template` (`:577`). |
| 3 | `PreparedBackend::parse` | `prattail/src/wpda_owned/backend.rs:299` | The recogniser. |
| 4 | `consistent_template_parses` | `grammar-core/src/runtime.rs:857` | Drops readings with inconsistent hole categories. |
| 5 | `dynamic_syntax_to_ground_term` | `rholang-codegen/src/dynamic_reflection.rs:259` | `(&parse.syntax, &GrammarCoreV1, hole id to name)` to `GroundTerm`. The constructor label is the production's `label`; a hole becomes a `^free(name)` leaf. |
| 6 | `grammar_fingerprint_label` | `rholang-runtime/src/language_install.rs:2863` | The fingerprint string, from the handle's 32 bytes (`InstalledLanguageHandle::fingerprint`, `installed.rs:172`). |
| 7 | `reflect_flt_construction` | `rholang-codegen/src/rho_net_flt.rs:458` | `(GroundTerm, fills, fingerprint)` to `Par`. With no holes, `reflect_ground_term_par` (`rho_net_lower.rs:3042`) gives the same bytes by the doc at `rho_net_flt.rs:455-457`. For a pattern, `reflect_flt_pattern` (`:178`) in its place. |
| 8 | `reflect_tag` | `rholang-codegen/src/rho_net_lower.rs:1790` | The constructor's private name. |
| 9 | `ground_marker_tag_par`, `is_marked_object_label` | `rho_net_lower.rs:2990`, `:2965` | The `^gnd`/`^nog` marker. |
| 10 | `assemble_positional_node` | `rho_net_lower.rs:3137` | `EList[tag, marker, children…]`. |
| 11 | `GPrivateBuilder::new_par_from_string`, `new_elist_par` | `node:models/src/rust/rholang/implicits.rs:40`, `node:models/src/rust/utils.rs:938` | The two node constructors used. |

What the caller must still do, taken from `construct_template_with_budget`
(`language_install.rs:2079`): resolve the category name and the hole categories to ids
(`resolve_root_category`, `language_install.rs:2767`, and `resolve_category`, `:2749`,
called at `:2106` and `:2121`); check that the fill set equals the telescope; and refuse
when more than one distinct parse comes back.

What positional-only use leaves out: the budgeted variants; `publish_source`; the collection
and binder arms of 5 and 10; and the cache in 1. The admission check on a fill's category
(`DynamicSyntaxAdmission`) is on the real path and is not in this list; with holes it would
be needed to keep the category discipline, and it was not read.

Not verified: that items 5, 7 and 10, for a term with only positional constructors, need
nothing else at link time. `rholang-codegen` is one crate and was not built here.

### f.3 Is `Par` equality true for two bags that differ only in element order?

**Only if both have been sorted, and on the ordinary path they have.**

1. *Equality is order-sensitive.* `Par`'s `PartialEq` is not derived: `node:models/build.rs`
   strips prost's derive (ll. 127-136) and the comparison is generated by
   `node:models/codegen/schema.rs` (`emit_eq_driver`, the "PartialEq PDA"). A repeated
   field is compared by `EqOp::Seq`: equal lengths, then element by element at the same
   index. `sends` is a repeated field, so two soups with the same sends in different order
   are unequal as they stand. The comparison ignores `locally_free`. The generated source
   is written at build time and was not seen; this is from the generator.
2. *A bag is not sorted when it is built.* `assemble_ac_bag_par`
   (`rholang-codegen/src/rho_net_lower.rs:3187`) appends one send per element in child
   order. There is no call to the sorter in `rho_net_lower.rs`, `rho_net_flt.rs`,
   `language_install.rs` or `guard_par_substrate.rs`.
3. *The node sorts a `Par`'s sends in `ParSortMatcher::sort_match`.*
   `node:models/src/rust/rholang/sorter/sort_combine.rs:462` sorts the sends by score; the
   driver (`sort_drive.rs`) is a post-order fold over the whole term, so nested `Par`s are
   sorted too. Its module comment says it "decides the canonical form".
4. *Where that is called on the way into the tuple space.* Substitution:
   `SubstituteTrait<Par>::substitute` is `substitute_no_sort` followed by one `sort_match`
   (`node:rholang/src/rust/interpreter/substitute.rs:391-395`). The reducer substitutes
   every datum of a send through it before producing (`substitute_and_measure`,
   `substitute.rs:103-112`, called in the send evaluation at
   `node:rholang/src/rust/interpreter/reduce.rs`, about l. 2449). So a term that reaches the
   tuple space by a send has its sends in canonical order, at every depth.
5. *Where it is not called.* The guard is decided on the stored values as they are:
   `check_commit` passes the matched data to `substrate_guard_disposition`
   (`guard_par_substrate.rs:1518`), which splices them in with the crate's own
   `substitute_bound_pars` (`:1962`), not the node's sorting substitution, and then compares.
   Nothing sorts at comparison time.

So: two bags that differ only in the order their elements were written, each sent on a
channel and then compared in a `where` clause, compare **equal**, because each was sorted
when it was sent. The result rests on every route into the tuple space sorting. Two routes
were not traced: the reply a system process produces (the construction service's reply is
built unsorted, by item 2, and whether the `produce` it goes through sorts was not read),
and anything the frontend lowers without the node's normaliser (`rholang_ast.rs` calls the
sorter at `:1190`, `:4097` and `:4104`; whether that covers every emitted term was not
checked). A constructed term is normally bound by the trampoline's receive and then used in
a send, which sorts it; a comparison made on the trampoline's binding directly would see the
unsorted value.

One caution from the sorter's own comment: "the sorter is a normalizer and is not
injective". Whether two different sends can receive the same score and so keep their
relative input order was not examined. If they can, two bags could sort to different
sequences.

## g. What an installed theory must contain

Read at the same two snapshots. Unlike sections a to f, this section also reports a few
measurements: sizes cannot be read from source. They came from two scratch tests that were
run and then deleted, not committed; each measured figure is marked "measured". The build
was unoptimised (`test` profile), so times are upper bounds, not estimates of a release
build. Everything not marked is from reading.

### g.1 From `Presentation` to `InstalledLanguage`

There is no single conversion. There are five stages, and the `Presentation` is left behind
at the first.

| # | Stage | Function | What it computes |
|---|---|---|---|
| 1 | Presentation to canonical value | `canonical::presentation_to_value` (`mettail-elab/src/canonical.rs:557`), called by `finish_language` (`mettail-elab/src/lib.rs:331`) | A `RhoValue` map tagged `language/2`, `/3` or `/4`: `name`, `types`, `exports`, `terms`, `equations`, `rewrites`, and so on. Entries are ordered by `ElemId`, that is by the order elaboration introduced them (`:673`). Spans and comments are gone. |
| 2 | Canonical value to `LanguageCoreV1` | `canonical::value_to_installable_any_language_core` (`canonical.rs:938`, body `:956`), then `schema::decode_composed` (`mettail-elab/src/schema.rs:459`) and `LanguageSchema::lower_language` (`:5407`, body `lower_language_base` `:5444`, grammar `lower` `:5040`) | The grammar IR `GrammarCoreV1` (categories, tokens, lexer modes, productions, reductions, parser configuration, limits, the "authored" record of the source declarations) and `TheoryCoreV1` (sorts, constructors, equations, rewrites, judgments, cost). `finish_language` deliberately decodes the value again even though it holds the presentation, so that surface text and a hand-built value lower the same way (comment at `lib.rs:340-343`). |
| 3 | Parser image | `compile_parser_image` (`prattail/src/runtime_backend.rs:28`): `compile_lexer` (`:87`) and `normalize_runtime_engine` (`grammar-core/src/normalize.rs:56`) | `ParserImageV1` (`grammar-core/src/image.rs:26`): the lexer tables (one DFA per lexer mode, built by subset construction and minimisation) and `EngineTables` (`:503`: runtime rules and symbols, collection rules, coercions, operator floors). It carries the grammar fingerprint and two ABI strings, `mettail-rtn/5` and `unicode-regex-syntax-0.8` (`runtime_backend.rs:9-10`). |
| 4 | Semantic image | `compile_theory_semantic_image` (`dovetail-runtime/src/theory_image_compiler.rs:117`) | `TheorySemanticImageV1`: compiled sorts, constructors, rule programs, pattern automata, judgments. Not needed by `parse_template`. |
| 5 | Table commit | `LanguageInstallService::install_candidate_set` (`rholang-runtime/src/language_install.rs:544`), which calls `RegistryLanguageRecord::prepare_executable_install…` (`mettail-elab/src/registry.rs:516`), `PreparedRegistryExecutableLanguage::install` (`:906`), then `InstalledLanguageTable::install_runtime_language_batch_with_host` (`grammar-core/src/installed.rs:2365`) | Validates the language, verifies the parser image against the grammar (`RuntimeParserAdmission::verify`, `installed.rs:422`), asks the injected factory for a prepared backend (`SharedWpdaRuntimeFactory::prepare`, `prattail/src/wpda_owned/backend.rs:198`), computes the fingerprints and the `InstallCommitment` (`installed.rs:334`, filled at `:2497`), and builds the `InstalledLanguage` (`:1083`). |

So the `InstalledLanguage` that `parse_template` (`installed.rs:1435`) needs holds: the
`LanguageCoreV1`, the parser image with its prepared backend, the optional semantic and cost
images, the commitment, effect rights and capability bindings. Of these only the
`LanguageCoreV1` is authority. The comment on `ExecutableLanguageInstall` says so:
"The language is authoritative; images are derived, replaceable caches bound back to its
exact fingerprints" (`installed.rs:242-244`).

Two things about stage 2 that matter later:

- The lowering can consult a resolver. A value with `extends`, `includes` or `mixins` names
  other languages, which `compose_value` (`schema.rs:507`) fetches by name through
  `LanguageValueResolver` (`canonical.rs:991`). A value produced from surface text has none
  of these keys: theory composition was done by the elaborator.
- For the two example modules the result is `language/2`. In that notation `lower` puts the
  equations and rewrites into `grammar.semantic_program` as uninterpreted values
  (`schema.rs:5058-5069`), and the `TheoryCoreV1` stays the empty structural one. Measured:
  both `FreeRing` and `FreeRholang` have theory profile `StructuralOnly`, zero theory
  equations and rewrites, and the same theory fingerprint. An OSLF theory core arises only
  from an `oslf` key (`decode_oslf`, `schema.rs:1849`), which surface text supplies through
  a `Data(v)` builder.

### g.2 What the fingerprint is computed over

Three fingerprints, all BLAKE3 over a domain string and a `postcard` serialisation:

| Fingerprint | Site | Input |
|---|---|---|
| grammar | `GrammarCoreV1::fingerprint`, `grammar-core/src/core.rs:166` | `"mettail-grammar-core/8\0"` then `postcard` of the whole struct with `backend_context`, `documentation`, `provenance` and each production's provenance cleared. |
| theory | `TheoryCoreV1::fingerprint`, `grammar-core/src/language_core.rs:149` | `"mettail-theory-core/7\0"` then `postcard` of the struct. |
| language | `LanguageCoreV1::fingerprint`, `language_core.rs:60` | `"mettail-language-core/6\0"`, the ABI number, the grammar fingerprint, the theory fingerprint. |

The fingerprint in a term's tag is the **language** fingerprint. The handle carries it
(`installed.rs:2394`, replaced by the projected fingerprint at `:2408` for a `language/4`
guest), and `grammar_fingerprint_label` (`language_install.rs:2863`) prints it under the
prefix `mettail-grammar-core-v1:`, which is a misleading name for it.

It is **not a function of the theory's source text alone**. It is a function of:

1. *The source text of the theory and of everything it imports.* `FreeRholang` is built from
   `UnivAlg.module` as well as `Rholang.module`.
2. *The theory's name.* `name` is a serialised field of `GrammarCoreV1` (`core.rs:67`). The
   same body under two names gives two fingerprints.
3. *Declaration order*, through the `ElemId` ordering of stage 1.
4. *The lowering code.* The serialised struct is the output of `schema.rs` and
   `theory_compile.rs`; a change there changes the bytes for the same source. So do the
   constants the lowering fills in: the ABI numbers (`GRAMMAR_CORE_ABI_CURRENT` 8,
   `core.rs:53`; `LANGUAGE_CORE_ABI_CURRENT` 6 and `THEORY_CORE_ABI_CURRENT` 7,
   `language_core.rs:26, 34`), the default `GrammarLimits` (`core.rs:1227`), the default
   parser configuration with its recovery costs, which are `f64` fields
   (`core.rs:934-957`), and the three domain strings.
5. *The serialisation.* Field order and enum variant order of the Rust types, as `serde`
   derives them, and the `postcard` wire format.
6. *For `language/4` only*, the host signature bound at install (`lower_projected_language`,
   `schema.rs:5417`), which is not in the theory's text.
7. *For a value with `extends`/`includes`/`mixins` only*, whatever the registry returns for
   those names at install time. There is no commitment on these edges.

It does not depend on comments or layout (measured: a source with an added comment and
blank lines gives the same canonical value and the same fingerprint), on the `Exports` block
(g.4), on requested rights, which are kept outside the core on purpose
(`canonical.rs:911-915`), or on either image.

Inputs that could differ between two validators:

| Input | Could it differ? | Evidence |
|---|---|---|
| `mettail-rust` revision | Yes, if nodes run different builds. It decides items 4 and 5 above. | The node pins it by git revision in `node:Cargo.lock` (`mettail-elab`, `mettail-grammar-core` at `e3c492d`). |
| `postcard`, `serde`, `blake3` versions | Only across builds. | `grammar-core/Cargo.toml:17-19` asks for `"1"`; `mettail-rust` has no `Cargo.lock` at the snapshot, so the exact versions come from the node's lock file (`postcard` 1.1.3, `blake3` 1.8.7). |
| Rust compiler version | Not found to matter. | The hashed bytes are produced by `postcard`, not by memory layout. |
| Hash seeds, iteration order | Not found on the fingerprint's path. | `schema.rs` and its submodules, `theory_compile.rs` and its submodules, `normalize.rs`, `theory_image_compiler.rs` and `theory_image_codec.rs` use no `HashMap` or `HashSet`. The lexer compiler does (`prattail/src/automata/subset.rs:71`, `partition.rs:79`), which bears on the parser image and not on the fingerprint. The serialised types use `BTreeMap`/`BTreeSet` (`core.rs:7`, `language_core.rs:18`). `interp.rs` keeps its environment in a `HashMap` (`:31`) and `resolve.rs` its module graph (`:275-279`); the uses read were lookups, and ids come from a counter (`interp.rs:44`). This was a search, not an audit of every loop. |
| Platform (word size, endianness) | Not found to matter. | Limits are fixed-width integers (`core.rs:1216`, `language_core.rs:830`). The policy and limit commitments widen `usize` before hashing and say why (`image.rs:371-374`). |
| Floating point | Not found to matter. | The `f64` fields are defaults written as literals, or decoded from a value's bit pattern (`RhoValue::FloatBits`, `canonical.rs:36`); no arithmetic was seen on them. |
| Unicode tables | Not for the fingerprint. They matter for the parser image; see g.3. | |

Measured: lowering each export's canonical value a second time, from the value alone, gave
the same language fingerprint; compiling the parser image twice gave byte-identical bytes.
Both in one process on one machine, so this is no evidence about two validators.

### g.3 Candidates for the on-chain record

The code already has a record type, and it is the natural starting point:
`RegistryModuleRecord` (`mettail-elab/src/registry.rs:34`), schema
`mettail-registry-module/1`. Its fields are `source`, `source_commitment`, `module` (a
canonical `module/1` value: name, dependencies each with a 32-byte commitment, and exports
each with its canonical language value; `mettail-elab/src/module.rs:29`), redundant
`exports` and `dependencies` projections, `images` and `semantic_images` keyed by
fingerprint, and `signatures`. Its comments fix the roles: the canonical projections are
authority; "source bytes do not participate in production semantic admission" (`:181-182`);
images are "untrusted caches" and are outside the signed payload (`:216-217`). The record's
identity is `content_commitment` (`:234`): BLAKE3 over a domain string and the canonical
bytes of schema, source commitment, module, exports and dependencies.

Sizes, measured for the one export of each example module:

| Candidate | `UnivAlg` (`FreeRing`) | `Rholang` (`FreeRholang`) | Canonical encoding? | Cost to get a parser from it |
|---|---|---|---|---|
| Source text | 4,329 bytes | 4,573 bytes, plus the 4,329 it imports | No. Comments and layout vary freely. | Parse, resolve imports, elaborate (5 to 7 ms measured), then every row below. On the node the source is not parsed by `mettail-elab` at all: the host Rholang parser hands over an AST value (`mettail-ddl-ast/2`, `mettail-elab/src/wire.rs:23`). |
| Canonical language value (`language/2`) | 4,085 bytes | 4,984 bytes | Yes, for a given value: `RhoValue::canonical_bytes` (`canonical.rs:276`) writes a type byte, big-endian lengths, and map keys in sorted order. It is not a normal form of the theory: reordering declarations changes it. | Lower to `LanguageCoreV1`: about 2 ms measured. Then compile the parser image. |
| `module/1` value (the export plus name and dependency list) | 4,257 bytes | 5,266 bytes, one dependency | Same encoding. | As above. |
| Structural `LanguageCoreV1` value (`language/3` with a `core` key, `mettail-elab/src/core_value.rs:36`) | 27,880 bytes | 41,463 bytes | Same encoding, produced through a `serde_json` bridge (`core_value.rs:11`). Tied to `mettail-language-core-value/9`, so to the Rust types. | No lowering; compile the parser image. |
| Parser image | 8,824 bytes | 9,822 bytes | Deterministic `postcard` of a Rust struct (`image.rs:75`). Not unique in principle: an image is accepted if it verifies against the grammar, not if it equals a recompilation. | None to compile, but it must be verified, and verification rebuilds a DFA for every token to compare languages (`verify_lexer_languages`, `image.rs:278`). Measured: compile 0.47 s and 0.70 s; decode and verify 0.37 s and 0.60 s. The cache saves about a fifth. |
| Semantic image | 159 bytes | 159 bytes (both theories are structural) | Yes. `theory_image_codec` is a hand-written flat, count-prefixed format (`grammar-core/src/theory_image_codec.rs:1-7`); decoding checks it against the language. | Compile about 1 ms measured for these empty theories. |

A correction to the brief: `theory_image_codec` is the codec of the **semantic** image, not
of the parser image. The parser image is encoded by `postcard` in `image.rs`.

Not measured: the `postcard` size of `LanguageCoreV1` itself (no public encoder was found),
the cost of `SharedWpdaRuntimeFactory::prepare`, and any release-build time.

What the reading suggests about the choice, for the decision elsewhere:

- The parser image is a poor record. It is the largest derived artefact, it is not
  canonical, its acceptance depends on the `regex-automata` and `regex-syntax` versions and
  their Unicode tables, and holding it saves little.
- The canonical language value is small, has a defined byte encoding, and is the thing the
  code already treats as authority. Its hash (`RhoValue::fingerprint`, `canonical.rs:282`)
  does not depend on the lowering code. The language fingerprint does.
- The source text is not canonical and is not what the installer consumes.
- A closed language value cannot stand in for a parameterised theory; see g.5.

### g.4 Exported types

A theory declares exports in an `Exports` block. In the `Presentation` they are
`exports: Vec<(Cat, Cat)>` (`mettail-elab/src/pres.rs:86`), and `visible_cats` (`:145`)
gives the rule: with no `Exports` block, every declared type is exported. The elaborator
applies a rename at once (`rename_cat`, `interp.rs:1219`, called at `:498`) and then stores
the pair as `(ext, ext)` (`interp.rs:500-504`). The canonical value carries the list under
`exports` (`canonical.rs:593-605`).

The export set **does not survive lowering**. `decode_exports` (`schema.rs:4467`) reads the
pairs, and their only use is `apply_exports` (`:4931`), which performs renames and skips a
pair whose two names are equal (`:4933`). `GrammarCoreV1` has no field for visibility:
`Category` is `id`, `name`, `carrier`, `primary`, `admits_variables`. Measured:

- removing the `exports` key from each example's canonical value leaves the language
  fingerprint unchanged;
- `Theory Hidden() { Types { A; B; } Exports { A; } Terms { MkA … : A; MkB … : B; } }`
  lowers to a grammar with both categories and both productions, and has the same
  fingerprint as the same theory with no `Exports` block.

So an installed language cannot say which types are exported, and a term of an unexported
type can be constructed and matched like any other. If the checker is to enforce exports,
the set has to be read from the canonical value (or the record), not from the
`InstalledLanguage`, or else carried into the core, which would change every fingerprint.

How the checker can ask its two questions with what exists:

- *"Is this term of type X in language L?"* `DynamicSyntaxAdmission::admits_category(value,
  fingerprint, category)` (`rholang-codegen/src/dynamic_admission.rs:249`). The automaton is
  compiled from the `GrammarCoreV1` alone (`compile`, `:164`), is library code, and checks
  the whole reflected `Par`, not just the root: its header says a tag "proves only language
  identity" and that a reassembled `Par` must be checked for membership (`:3-8`). The
  runtime caches one per fingerprint (`admission_for`, `language_install.rs:1869`).
- *"Which id is type X?"* By name over `core.categories`: `resolve_category`
  (`language_install.rs:2749`) and `resolve_root_category` (`:2767`). These are the helpers
  section f.2 called `resolve_template_category` and `resolve_template_holes`; those names
  were wrong and f.2 is corrected.
- *"What is the root's type?"* There is no direct accessor. The root tag gives the
  constructor label; the label's productions give the result category
  (`Production.result`, used at `dynamic_admission.rs:188`). A label may belong to more
  than one production, so the reliable form is to ask `admits_category` for the wanted
  type.
- *"Is X exported?"* Nothing answers this after installation.

### g.5 A Theory with parameters or imports, installed by name

What exists.

- **A parameterised theory is not installable.** `elaborate_theory_ast_with_optional_host`
  refuses a standalone theory with parameters and says to "install a Module that applies
  it" (`lib.rs:297-308`). Arguments are presentations, supplied by a `theory X(args)` entry
  in a Module. What is installed is always a closed application.
- **Imports are pinned by content.** A module's dependencies are recorded as
  `(reference, commitment)` (`dependency_lockfile_from`, `mettail-elab/src/resolve.rs:656`;
  `CanonicalModuleDependency`, `module.rs:17`). When a registry record is loaded, each edge
  must match the commitment of the record fetched (`resolve.rs:421-432`), and
  `check_registry_closure` (`:324`) checks the whole graph: fetched and trust-checked once,
  every edge a registry edge with an exact commitment, limits, no cycle.
- **The entry module's own imports are not pinned until it is elaborated.** An import in
  source carries no commitment (`resolve.rs:408-413`, `None`); the lock file is written from
  whatever the resolver returned.
- **A registry record exposes only closed exports.** `canonical_registry_module`
  (`resolve.rs:798-882`) turns a fetched record into a module whose only declarations are
  its exports, each with `params: Vec::new()` and a body that is an opaque completed
  `LanguageCoreV1` (`Builder::Data`). The record holds no parameterised declaration, so
  `lookup` (`:687`) cannot find one. And a completed core cannot be extended: it "cannot
  accept another builder" (`interp.rs:450-456`) and "may join only with itself or Empty"
  (`pres.rs:165-176`).
- **`file:` imports are refused** outside tests (`RegistryResolver::fetch`,
  `resolve.rs:209-211`; `node:node/src/rust/runtime/registry_pin.rs:494-513`).

Taken together: `Rholang.module` as written cannot be installed on the node. Its import is a
file reference, and what it takes from the import is `u.CommutativeMonoid`, a parameterised
theory, which a registry record of `UnivAlg` does not contain. This is from reading; it was
not run against a registry resolver.

What the node does for names today. `PinnedVersionedRegistry`
(`node:node/src/rust/runtime/registry_pin.rs:86`) is the `RegistrySnapshot`. Its list of
names is the environment variable `F1R3LANG_REGISTRY_PINS` (`:27`, read at
`node:node/src/rust/runtime/f1r3lang.rs:225`). Each must be a versioned registry URN in the
`lib` namespace with a publisher key and one exact version (`check_pin_uri`, `:378`). At
start-up the node evaluates a Rholang program that calls `lookupVersion` on
`rho:registry:1.0.0` for each (`:234`), under a soft checkpoint, against the stand-alone
evaluation runtime (`node:node/src/rust/runtime/setup.rs:290-298`). The payload is a
registry module record or a DDL Module value (`classify`, `:423`); a DDL Module is
elaborated on the spot and turned into a record with empty source and no signatures
(`:363`). After that, "trust" means equality with the start-up pin (`check_pin`, `:550`).
`lookup_language` always answers none (`:157`), so `extends`, `includes` and `mixins` never
resolve on the node.

What installing by name has to resolve, given the ruling that a name is bound once to an
immutable, fingerprint-keyed record:

1. **Name to record.** Today this is per-node configuration read at start-up. Under the
   ruling it has to be chain state, written once.
2. **Which fingerprint keys the record.** There are four hashes: the record's
   `content_commitment` (`registry.rs:234`), the `module/1` value's hash (`module.rs:160`),
   each export's canonical value hash (`canonical.rs:282`), and each export's language
   fingerprint, which is the one in term tags. The first three are hashes of bytes and are
   the same for every build. The fourth depends on the lowering code (g.2). A record keyed
   by the fourth would change key on a node upgrade.
3. **The import closure.** Each dependency by reference and commitment, checked as
   `check_registry_closure` does. The entry's own imports need a commitment at the moment
   the name is bound, or the binding is not to one thing.
4. **Parameters.** A record must either be closed, as now, in which case a parameterised
   theory cannot be published or imported at all, or keep its declarations in open form
   (the DDL AST), in which case installing an application elaborates the declaration and
   its arguments together. The second is also what sharing needs: two theories that
   descend from a common ancestor join without duplication only because they carry the
   same `ElemId`s (`pres.rs:1-20`), and `ElemId`s come from a counter that starts at 1 for
   each elaboration (`interp.rs:36-48`). Records elaborated separately do not share them.
5. **The application itself.** `theory X(args)` names a declaration and arguments. If
   application is allowed at install time, the installed thing is identified by the
   declaration's record, the argument records, and the expression, not by one name.
6. **Rights.** The value requests rights; the grant is the node policy's ceiling
   intersected with the request (`language_install.rs:606`). The policy is node
   configuration and is hashed into the handle (below).
7. **The host signature**, for `language/4` only.
8. **Whether "immutable" allows revocation.** The table has it (`installed.rs:2944`;
   `language_install.rs:816, 2557`), and a revoked fingerprint may be installed again
   (`installed.rs:2694-2701`).

### g.6 What bears on consensus in this section

Added to the list at the end of the note as points 6 to 12.

## h. The tag after the ruling of 2026-12-14

Ruling, as relayed: the tag in a stored term must not depend on the build; it carries the
content commitment of the canonical language value; if a version must enter, it is the
shard-wide protocol version only; exports survive installation; equations and rewrites stay
stored and uninterpreted until an e-graph layer is added. This section specifies the string,
reports what the code says about the commitment, and records one point that needs a
decision. Reading only; nothing was run.

### h.1 The string

Today (`reflect_tag`, `rholang-codegen/src/rho_net_lower.rs:1790`;
`grammar_fingerprint_label`, `rholang-runtime/src/language_install.rs:2863`):

```
tag  = "mettail.term." F "." label
F    = "mettail-grammar-core-v1:" hex64(language fingerprint of the lowered core)
```

Specified replacement for `F`, with everything else in the tag unchanged:

```
F    = "f1r3lang-theory:" hex64(L)
L    = BLAKE3-256( canonical_bytes(V) )
```

- `V` is the canonical language value exactly as the record stores it: the whole map,
  including its `mettail` schema key, `name`, `exports`, and `rights` if present.
- `canonical_bytes` is `RhoValue::canonical_bytes` (`mettail-elab/src/canonical.rs:276`).
- `L` is what `RhoValue::fingerprint` already returns (`canonical.rs:282`). No domain string
  is mixed in, and none is added here, so that the tag carries the same 32 bytes as the
  record key.
- `hex64` is 64 lowercase hexadecimal digits, most significant byte first, as now.
- `F` contains no `.`; `parse_reflected_tag` splits at the first one
  (`rho_net_lower.rs:1824`; the writer asserts it at `:1791-1795`).

A full tag is therefore, for constructor `PPar`:

```
mettail.term.f1r3lang-theory:<64 hex>.PPar
```

and the two markers become `mettail.term.f1r3lang-theory:<64 hex>.^gnd` and `….^nog`. The
private name's id is the `prost` encoding of that string, unchanged
(`node:models/src/rust/rholang/implicits.rs:40-46`).

On a version. The recommendation is that none enters. The value's own schema tag
(`language/2`, `/3`, `/4`) is inside the hashed bytes, so a change of value schema already
changes `L`. Any version in the tag orphans every stored term when it is bumped, which is
the effect the ruling removes. If one must enter, the form is

```
F    = "f1r3lang-theory-p" decimal(P) ":" hex64(L)
```

with `P` the shard's protocol version in decimal without leading zeros. The node has two
candidates for `P`, the block header version (`node:casper/src/rust/validate.rs:286`) and
the `protocol_version` of the cost-accounting genesis policy
(`node:casper/src/rust/util/rholang/costacc/genesis_resource_policy.rs:35`); which one is
"the shard-wide protocol version" was not determined.

### h.2 Is the commitment a function of the canonical bytes alone?

For `L`: **yes.** `RhoValue::fingerprint` is one line, `blake3::hash(&self.canonical_bytes())`
(`canonical.rs:282-284`). `canonical_bytes` calls `encode_value` (`:287-350`), which reads
only the value: a type byte per node, lengths and integers as fixed-width big-endian
(`put_len`, `:525`), map entries in `BTreeMap` key order, floats as their 64 bits. No
configuration, limit, ABI constant or lowering result enters. The encoding is prefix-free by
construction (type byte, then length or fixed width), so distinct values give distinct bytes.

Four qualifications, all from reading:

1. **It is a hash of the bytes, not of the theory.** Reordered declarations, a different
   `name`, or different requested `rights` give a different `L` for what a reader would call
   the same theory. So do a theory with no `Exports` block and the same theory listing
   every type.
2. **Producing the bytes from source is build-dependent.** `presentation_to_value` is
   elaborator code. `L` is stable only if the value is elaborated once, stored, and never
   recomputed from source. That is what "the record stores the canonical value" gives. It
   also means that at publication either the deployer submits the value, or all validators
   must agree on one elaboration at that block.
3. **Number encodings are not normalised by the hash.** `BigInt` and `BigRat` are hashed as
   the bytes given. Their comments say minimal and reduced (`canonical.rs:24-28`);
   `admit_canonical_value` (`:355`) was read as a resource check and was not seen to enforce
   that. Where a `Par` becomes a `RhoValue` was not read.
4. **A value with `extends`, `includes` or `mixins` is not closed.** Its bytes name other
   languages; its meaning depends on what those names resolve to (g.1). A value elaborated
   from surface text has none of these keys. The record format should either forbid them or
   bind them by commitment.

For the hash that keys a registry record today: **no.** `content_commitment`
(`mettail-elab/src/registry.rs:234`) hashes a domain string, a length, and a payload that
contains the schema, the `source_commitment` (a hash of the source text, `:208-214`), the whole
`module/1` value, and the exports and dependency projections (`signed_payload`, `:218`). It
is per module, not per language, and it moves with the source text.

### h.3 Decision needed: which hash keys the record

The ruling says the tag carries "the content commitment of the canonical language value, the
same hash that keys the record". In the code these are two different hashes (h.2). This
touches the stored form of every term and the record interface other tranches build on, so
it is set out as options and not settled here.

| | Record key | Tag carries | Consequence |
|---|---|---|---|
| A | `L`, one record per language | `L` | One theory has one tag wherever it is published. The existing module record remains as packaging and as the unit of import; its `content_commitment` covers each export's value bytes, so it still commits to every `L`. |
| B | module `content_commitment` | that commitment plus the export name | Tag changes with the source text and with sibling exports. One theory published in two modules has two tags. |
| C | module commitment redefined without `source_commitment` | as B | Removes the dependence on source text; still per module. A change to the existing signed payload. |

Recommendation: **A.** It is the only one under which the tag is a function of the language
value's bytes alone, which is what the ruling asks to be confirmed.

Two further points follow from A and need the same owner:

- **The install table is keyed by the language fingerprint** (`installed.rs:2640-2700`), and
  every service names a language by the label built from it (about twenty call sites of
  `grammar_fingerprint_label`; a parser of the label at
  `rholang-runtime/src/speculation/occurrences.rs:66`; a length at
  `rholang-runtime/src/installed_flt.rs:771`). Two values with one lowered core would share
  a table entry and need two tags. Either the table is keyed by `L`, or `L` joins
  `InstallCommitment` (`installed.rs:334`) and the second install is refused. `L` is not
  available at those sites today: `ExecutableLanguageInstall` (`installed.rs:245`) carries
  the core and images, not the value.
- **The other fingerprint form**, `mettail-langdef-v1:` for compiled-in guests, is a hash of
  macro-time data and is build-dependent by nature. It does not arise on the node while the
  static resolver is empty (point 5 below). Under the ruling it must stay that way.

### h.4 Exports

The ruling is that exports survive installation and the theory check answers "exported" from
the record's canonical value. Reading the value is enough for the check: the `exports` key is
a list of `[from, to]` pairs (`canonical.rs:593-605`), and by the rule at
`mettail-elab/src/pres.rs:143-159` an absent or empty list means every declared type.

What the lowering would need so that the installed language carries them as well is written
as a change request: `docs/f1r3lang-ca/design/CR-exports-in-installed-language.md`.

### h.5 Equations and rewrites

Noted, no design. For a `language/2` value the equations and rewrites are kept as data in
`grammar.semantic_program` and the theory core is the empty structural one (g.1, measured).
Under the ruling this is the intended state until an e-graph layer exists: they are stored,
hashed into `L` as part of the value, and not interpreted. Section d's answer stands: `==`
is syntactic. Two things to keep in view when the layer is designed: the stored form is the
canonical value's, not `TheoryCoreV1`'s; and anything that later interprets them changes
what `==` and matching mean for terms already stored.

## Points that bear on consensus

These are observations from reading, reported for a decision elsewhere.

1. **The stored receive holds a token, and the pattern is in process memory.** After
   preparation the tuple space holds the envelope with a private-name token; the reflected
   pattern is in a table under `RholangLanguageRuntime`, whose own comment calls it a
   "process-local authority directory". A match resolves the token through that table. How
   the table is rebuilt on restart, on replay, or on a second validator was not found in the
   files read.
2. **A match re-checks authority.** `resolve_prepared_pattern` re-authorises the handle, and
   revocation removes the tokens. Whether a COMM fires therefore depends on the state of the
   language registry at the time of the match, as well as on the datum and the pattern.
3. **The constructor tag is a private name with a derivable id.** It is the encoding of a
   public string. It cannot be written in source, but anything that can mint a `GPrivate`
   from bytes can produce it. The design relies on no user program being able to do so.
4. **Markers are part of the value**, so a change to the marker rule changes the bytes of
   every stored term and the outcome of `==`.
5. **Two fingerprint forms** exist (`mettail-grammar-core-v1:` and `mettail-langdef-v1:`).
   A term of one language built by the two paths would carry different tags and would not
   match or compare equal. On the node only the first form arises, since the static
   resolver is empty.
6. **The fingerprint in every stored term depends on the build.** The tag carries the
   language fingerprint, which is a hash of the lowered `LanguageCoreV1` (g.2). Two
   validators on different `mettail-rust` revisions can give one theory two fingerprints,
   and so two different `Par`s for one term. After an upgrade that touches the lowering or
   an ABI constant, terms already in the tuple space carry the old tag and no longer match
   a pattern built under the new one.
7. **Name resolution is node configuration.** The names a node can resolve, and the records
   they resolve to, come from `F1R3LANG_REGISTRY_PINS` and from the registry state at the
   moment the node started (g.5). Two validators can differ in either.
8. **The handle a program receives from installation is not a function of the theory.**
   `capability_token_id` (`language_install.rs:2943`) hashes the fingerprint with a
   generation counter kept in process memory, the granted rights, and the fingerprint of
   the node's install policy (`fingerprint_policy`, `:287`: host grants, runtime limits,
   image limits, the installed-language ceiling). A node with a different policy, or one
   that has seen a revocation, returns a different private name for the same install.
9. **Installation can fail on one node and succeed on another.** It fails at the node's
   ceiling on installed languages (`language_install.rs:720-738`), on image admission limits, and with
   `ConflictingInstallation` when the fingerprint is already present with a different
   commitment (`installed.rs:2677, 2690`); the commitment includes the parser-image
   fingerprint and the ABI strings.
10. **Lexing depends on a third-party regular-expression library.** Token languages are
    compiled by `prattail`'s own regex compiler and verified against `regex-automata`
    (`image.rs:278-332`). Which strings a `\w`-style class accepts follows that library's
    Unicode tables. The ABI string `unicode-regex-syntax-0.8` names a major version only;
    the node locks `regex-syntax` 0.8.11.
11. **Exports are not enforced after installation** (g.4). Whether a term of an unexported
    type can be sent and received is at present yes on every node, so this is a
    specification gap and not a divergence.
12. **The example theories carry no theory core.** Their equations and rewrites are data in
    the grammar (g.1). Any check that reads `TheoryCoreV1` sees an empty theory for them.
13. **Points 6 and 11 are answered by the ruling of 2026-12-14** (section h): the tag is to
    carry the hash of the canonical value, and exports are to survive. Point 6 stays true
    of the code until that change lands. The choice of record key in h.3 is open.

## What was not read

The body of the backend recogniser; the native-literal label formats; `publish_source`
beyond its signature and result type; the semantic service behind a predicate guard; the
automaton matcher beyond its module comment; charging; and `rholang-rs` at `ec384d0`.

For section g: `theory_compile.rs` and the body of `lower` beyond the parts cited; the
semantic-image compiler beyond its entry; the engine normaliser; `wire.rs` beyond its header;
the `language/4` projection path; how the on-chain registry stores a version and whether a
published version can change; and the callers of revocation on the node. The claim that
`Rholang.module` cannot be installed on the node is from reading and was not run.
