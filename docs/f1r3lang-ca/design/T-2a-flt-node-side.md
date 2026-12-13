# T-2a: the node side of a foreign-language term (FLT)

Reading only. Nothing was built or run for this note; every statement is from the source at
the two snapshots, with file and line. Where the reading stopped short, the note says so.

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

Three things in (b) and (c) bear on consensus and are collected in the last section.

## a. Which function parses guest text

### The call path, construction of a term

| Step | Where | What happens |
|---|---|---|
| 1 | `node:node/src/rust/runtime/f1r3lang.rs:315-317` | The node installs `RholangProgramFrontend` with `EmptyFltResolver`. With an empty resolver, the static path (`flt_resolve_and_reflect`, `rholang-runtime/src/rholang_ast.rs:7624`) cannot resolve any selector, so on the node every FLT goes by the run-time path below. |
| 2 | `rholang-runtime/src/rholang_ast.rs` (`PFlt`, `PFltFence`, `PFltBrace` arms; e.g. `:3947`) | The frontend lowers the FLT node. `node.validate()` checks the template (`grammar-core/src/flt_validation.rs:230` `validate_flt_structural`); `node.stage(..)` yields the ordered text pieces and hole telescope. The guest text is not parsed here. |
| 3 | `rholang-runtime/src/language_install.rs:3433` `encode_flt_construct_call`; `rholang_ast.rs:4601` `installed_flt_trampoline` | The lowered program sends a request datum (handle, pieces, holes, category, fills, reply channel) to the system process and receives the constructed term on the reply channel. |
| 4 | `language_install.rs:3264` `language_flt_construct_definition`, URN `rho:mettail:flt:construct` (`:80`) | The system process decodes the request (`decode_flt_construct_call`, `:3649`) and calls `RholangLanguageRuntime::construct_template`. |
| 5 | `language_install.rs:2059` `construct_template`, `:2079` `construct_template_with_budget` | Resolves the handle with the `Construct` right, resolves categories, checks the fill set against the telescope, then parses (step 6) and reflects (section b). Several parses that differ in syntax or value are refused as ambiguous. |
| 6 | `language_install.rs:795` `LanguageInstallService::parse_template` | Forwards to the installed-language table. |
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
(`language_install.rs:2020`). It returns only accepted, rejected or ambiguous. Its comment:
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
  (`assemble_ac_bag_par`, `:3176`). A set is an `ESet`, a map an `EMap`.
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
   (`resolve_prepared_pattern`, `language_install.rs:2530`), which re-authorises the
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

On the compile-time path (not the node's) a repeated hole is enforced differently: the
equality is woven into the receive's `condition` as an `EEq` conjunct
(`flt_receive_par`, `rho_net_flt.rs:323`). Both are syntactic equality of `Par`s.

## d. `==` between two terms in a `where` clause

**Syntactic.** Equality of the two reflected `Par`s after substitution; the theory's
equations are not consulted.

The path: the guard is a `Par` on the continuation. `SubstrateGuardMatcher::check_commit`
(`guard_par_substrate.rs`, after `:1215`) substitutes the bound values, encodes the guard,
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
- a bag is a soup of sends, so its comparison is whatever `Par` equality gives for two
  soups. Whether the node holds a `Par`'s sends in a canonical order at the point of
  comparison was not traced, so whether two bags that differ only in element order compare
  equal is **not established here**;
- no normalisation by the theory's equations was found on the construction path either:
  `source_publication.rs` contains no reference to equations or normal forms. Two terms
  equal only modulo an equation are therefore different values and compare unequal.

A guard that cannot be decided does not fire: the verdict is three-valued and "don't know"
blocks the COMM (`substrate_guard_passes`, `dont_know_policy`), and the refusal is recorded
in a ledger.

**A different construct.** When the whole guard is itself a foreign term,
`where selector:Cat` followed by a body, the frontend emits a descriptor
(`rholang_ast.rs:3945-3964`; `guard_predicate.rs`, tag `mettail-qualified-flt-where/1`).
At commit, `prepare_installed_guard` (`guard_par_substrate.rs`, from `:1253`) constructs the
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
  `ListParWithRandom` (`language_install.rs:1648-1653`); the generated receive sets
  `cost_signature: None` on `ReceiveBind` (`rholang_ast.rs`, in
  `wrap_pattern_preparation`). There is one `RhoTypes.proto`, with the cost messages, on
  every revision compared.
- `mettail-rust` pins the node crates `models`, `rholang`, `rho-pure-eval`,
  `rspace_plus_plus` and `crypto` at `302e75a` (`Cargo.toml:82-86`); the node snapshot
  patches them to its own workspace (`node:Cargo.toml:91-100`). Whether `302e75a` and
  `35e559e` agree in those crates beyond `RhoTypes.proto` was not checked.
- The node's own comment (`node:node/src/rust/runtime/f1r3lang.rs:16-18`) says F1R3Lang
  meters only COMMs and stored bytes and sets no host-work limits. Construction and
  pattern preparation each cost a send and a receive on a system channel. Who is charged
  for those, and whether the work done inside the system process is charged at all, was
  not traced.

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

## What was not read

The body of the backend recogniser; the native-literal label formats; `publish_source`
beyond its signature and result type; the semantic service behind a predicate guard; the
automaton matcher beyond its module comment; charging; and `rholang-rs` at `ec384d0`.
