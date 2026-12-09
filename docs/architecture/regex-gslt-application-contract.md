# Regex GSLT application contract

This is the implementation and acceptance contract for an ordinary Rholang
application that defines a regular-expression language as a Generalised
Structured Language Theory (GSLT), then uses foreign-language terms
(FLTs) to match, search, replace, and guard receives. The isolated MeTTaIL-only
F1r3node public-route acceptance test now runs this application; the remaining
cases below define the broader completion contract.

The earlier [Regex fixture](../../rholang-runtime/tests/fixtures/regex_extension.rho)
installs a Module/Theory and executes three syntax-expansion rewrites. The
[practical application fixture](../../rholang-runtime/tests/fixtures/regex_gslt_application.rho)
authors the larger rule families, observes their results, and uses a projected
installed-FLT `where` guard. The focused test now passes through the isolated
MeTTaIL-only F1r3node public entrypoint. A separate registry-backed case must
retrieve a published Regex module by explicit versioned URI, validate and
install it, select the named `Regex` export, and bind that handle to `regex`;
the current inline case does not prove that registry route.

## One source, one semantic implementation

The entire application, including Greg/Mike `Module`, `Theory`, `Types`,
`Terms`, `Equations`, `Rewrites`, and `Options` declarations, enters
through the generated parser for
[Rholang](../../languages/src/rholang.rs). Inline DDL is parsed structurally
once. Installing the resulting immutable language value produces an opaque
handle. Each explicitly qualified FLT selects that handle and a declared
category; its structural text-and-hole payload reaches the selected guest
parser for its first parse. Neither declaration nor guest payload is printed
and reparsed. The authored Regex fixture needs no mandatory `Data` block or
duplicate action/observation table. The public node and MeTTaIL must use a
compiler admitted by the checked native-comparison profile; disabling that
admission check is not a demo setup step.

The fixture places token regular expressions first in `Terms`, before its
constructors. Ordinary guest rules precede the projection groups in
`Rewrites`; the projections occupy the end of that block and are grouped by
destination and direction. `GuestBoolean` declares both Boolean directions.
`CompletedBoolean` and `TerminalVerdict` declare only guest-to-host directions.
This source layout preserves distinct rule occurrences and checked execution order.

Regex semantics belong to declared GSLT rules, compiled by the existing theory
compiler and executed by the shared semantic transition kernel. The existing
closed intrinsics supply only equality, UTF-8 traversal/slicing, checked natural
addition, and ordered text concatenation. No regex-specific host function,
second evaluator, parser fallback, or application-side simulation of `where`
is part of this design.

## Pattern language

The regular core is capture-free and case-sensitive. Its familiar operators
are a PCRE-shaped subset, not a claim of PCRE engine compatibility. The existing
reference semantics explicitly choose leftmost-longest search and make dot
match any Unicode scalar, including newline. Grouping is not a capture.

| Guest surface | Declared constructor | Meaning |
|---|---|---|
| Literal scalar | `PLiteral(Scalar)` | Exactly that Unicode scalar |
| `.` | `PAny` | Any one scalar, including newline |
| `(?!)` | `PFail` | Empty language |
| `()` | `PEpsilon` | Empty text |
| `(p)` | No constructor (the shared WPDA's grouping route) | Transparent grouping |
| `p\|q` | `PAlt(Pattern, Pattern)` | Alternative |
| `pq` | `PConcat(Pattern, Pattern)` | Concatenation |
| `p*`, `p+`, `p?` | `PStar`, `PPlus`, `POptional` | Repetition and optionality |
| `p{m,n}` | `PRepeat(Pattern, Nat, Nat)` | Inclusive bounded repetition |

Postfix binds tighter than concatenation, which binds tighter than alternation.
An atom admits at most one unparenthesized postfix. Reject `a*?`, `a++`, and
`a?+`; explicit grouping, such as `(a*)?`, expresses nested regular operations.
The empty group `()` denotes epsilon without reserving an alphabetic word that
could also parse as a concatenation of literals. Preserve all remaining
readings until justified disambiguation; never elect the first epsilon reading.
Retain the fixture's explicit binding powers 30, 20, and 10 and left association
for the binary operators. Other DDL productions retain the agreed BNFC-derived
defaults unless explicitly overridden. Bounds are nonnegative integers; reversed
bounds denote `PFail`, as proved by `invalid_repeat_bounds_are_rejected`, rather
than an implementation-selected alternate interpretation.

The four quantifier declarations explicitly select `"assoc": "nonassoc"` with
`"prefix_bp": 30` in their canonical term data. The shared runtime precedence
check rejects an equal-power postfix operand while admitting the unranked
parenthesis boundary. The fixture deliberately does not also declare a
`PGroup` production with the same `(p)` spelling: that would admit a second,
structurally distinct reading beside the WPDA's built-in transparent grouping.
See [runtime postfix admission](runtime-lexical-lattice.md#nonassociative-postfix-declarations)
for the generalized rule and its proof and codec boundaries.

The `token Scalar` regular expression at the top of `Terms` accepts individual
ASCII letters/digits and non-ASCII Unicode scalars; `token Nat` follows it.
Arbitrary scalars, including metacharacters and whitespace, remain expressible
through typed `Scalar` holes. This first concrete surface does not promise an
escape sublanguage, character classes, anchors, captures, backreferences,
lookaround, flags, lazy/possessive operators, or PCRE replacement-string parsing.
These are not silently recognized with different meanings. Unsupported syntax
must be rejected, not routed to a native regex engine.

The guest grammar declares no whitespace trivia of its own.
The lexer of an installed language skips the default whitespace prefix before each token.
The generated lexer does the same, so the two lexers accept the same guest text.
The default whitespace is space, tab, line feed, carriage return, and each non-ASCII scalar
that Unicode classifies as whitespace.
`fullMatch(p,t)` and `fullMatch(p, t)` therefore denote the same computation.
A whitespace scalar in guest text is trivia and is not a pattern literal, although the
`Scalar` token class contains the non-ASCII whitespace scalars.
Write a whitespace scalar through a typed `Scalar` hole.
A raw lexical mode keeps all its source bytes.
The rule is the image default whitespace prefix of 2026-12-04
([model](../../formal/rocq/runtime_grammar/theories/DefaultWhitespacePrefix.v),
[work log](../work-logs/2026-12-04-image-default-whitespace.md)).
Before that date the image lexer refused a formatting space, and this document required
computation syntax without formatting spaces.
Rholang whitespace outside the backticks follows the host grammar.
Native `Text` and `Scalar` hole values retain their whitespace as data and are never
lexed as guest source.

The required equations include alternative failure/idempotence, concatenation
failure/identity, and star of failure/epsilon. Plus, optionality and
bounded repetition elaborate through the declared reference expansions;
parentheses are syntax-level grouping with no capture or semantic constructor. The
rule implementation must establish correspondence to
[RegexGsltMatch](../../formal/rocq/runtime_grammar/theories/RegexGsltMatch.v),
not infer matching correctness from the three existing fixture rewrites.

## Sorts, carriers, and operation forms

The [existing constructor roster](installed-flt-judgments.md#regex-application-handoff)
remains authoritative for Pattern, Text, Scalar, Bool, Nat, MatchResult,
ReplacementTemplate, and the abstract computation states. The concrete
application adds an ordinary declared `Computation` sort for request,
continuation, and terminal constructors. This is a guest category, not a new
host language or a second machine.

| Operation | Request constructor and ordered fields | Guest request spelling | Declared observation | Terminal result |
|---|---|---|---|---|
| Nullable | `CallNullable(Pattern)` | `nullable(p)` | `Nullable` | `DoneBool(Bool)` |
| Derivative | `CallDerivative(Scalar, Pattern)` | `derivative(c,p)` | `Derivative` | `DonePattern(Pattern)` |
| Full match | `CallFullMatch(Pattern, Text)` | `fullMatch(p,t)` | `FullMatch` | `DoneBool(Bool)` |
| Search | `CallSearch(Pattern, Text)` | `search(p,t)` | `Search` | `DoneMatch(MatchResult)` |
| Replace first | `CallReplaceFirst(Pattern, ReplacementTemplate, Text)` | `replaceFirst(p,r,t)` | `ReplaceFirst` | `DoneText(Text)` |
| Replace all | `CallReplaceAll(Pattern, ReplacementTemplate, Text)` | `replaceAll(p,r,t)` | `ReplaceAll` | `DoneText(Text)` |

These are required guest productions, not source snippets claimed to execute
against the current fixture. Action IDs are respectively `nullable`,
`derivative`, `full-match`, `search`, `replace-first`, and `replace-all`. Each
action explicitly names its entry rewrite and uses the existing bounded
endomorphic normalization on `Computation`. Private continuation constructors
are declared and sorted through the same signature. The entry rule starts the
operation; normalization does not dispatch by guessing a constructor name.

Every listed `Done` constructor has codomain `Computation` and no outgoing
rewrite. Consequently each observation's declared result sort is
`Computation`, **not** the sort of the enclosed value. Applications extract the
enclosed result through a qualified structural FLT pattern. Deterministic
normalization claims require proof and runtime enforcement; finding the first
output does not establish determinism or completeness.

Text is the existing native String carrier; Scalar is a native String containing
exactly one valid Unicode scalar. Nat is the checked nonnegative subset of the
existing signed integer carrier. The carrier name alone does not enforce these
refinements. `BTrue` and `BFalse` are explicit constructors; native Boolean
intrinsic results require an explicit declared conversion, not tag coincidence.
Their guest spellings are `yes` and `no`, respectively, so they do not collide
with the shared lexer's native `true` and `false` terminals. For example,
`doneBool(yes)` denotes `DoneBool(BTrue)`; the authored Boolean projection
below, rather than the surface spelling, defines its host guard value.
`admits_variables` controls guest-language native variable productions; it
does not control FLT template metavariables. The Regex theory declares its
categories closed to native variables so an unquoted character is parsed as
a literal, while typed `Text`, `Scalar`, and `Pattern` FLT holes remain
structural inputs. Each hole must name an existing category, preserve its
declared category and occurrence ID, and receive a value admitted by that
category before construction publishes a term. A hole cannot turn its fill
into guest source text. Categories such as `Nat` need no native-variable
permission merely to support a typed structural hole; their carrier and
refinement checks still apply to fills.

Host String fills use the existing native reflection codec, declared carrier,
and structural fill admission. A raw host string is not already a reflected
guest Text. Quoted text literals, when offered by the guest grammar, use the
existing literal decoder. They do not open an additional text parser.

Receive holes capture guest subterms, including native-carrier leaves. Thus
`found` in `doneMatch(found(2,6,${found:Text}))` and `output` in
`doneText(${output:Text})` are reflected guest `Text` values, not host String
expressions. The application forwards those structural values unchanged; they
can fill another qualified `Text` hole under the same installed language.
Search and replacement assertions compare their exact payload and language
identity. They must not erase the FLT owner or reinterpret its private tag as
authority. Converting a guest value into a host scalar is a separate explicit
projection, not an implicit effect of pattern matching.

## Explicit Boolean projection and typed holes

The guest `Bool` category, its native carrier, and the host Boolean endpoint have different roles.

| Representation | Meaning |
|---|---|
| `BTrue` / `BFalse` | Constructors owned by the installed guest language |
| Optional `Bool = bool` carrier | Admission of native Boolean values into that guest category |
| `host::Bool` | An endpoint in the separately admitted host signature |
| `GBool(true)` / `GBool(false)` | Concrete Rholang Boolean values |
| `Sat3` | Predicate evidence: `Sat`, `Unsat`, or `DontKnow` |

The `GuestBoolean` rows explicitly relate `(BTrue)` to host `true` and `(BFalse)` to host `false`.
Their `<~>` arrows create two independently checked directions.
Round trips hold on those two declared pairs.
They do not provide an inverse for an arbitrary `Computation`.
A non-native guest category can use the same mechanism without declaring a Boolean carrier.

The `rho:mettail:flt:project` endpoint uses the exact relation name, direction, and result policy.
Its V3 request performs structural projection without preliminary guest normalization.
The [protocol specification](../design/plans/gslt-projection-rules.md#public-projection-protocol) defines the complete request, result, receipt, and limit schemas.
Named V2 terminal observations use a separate selector and retain their existing accepted-result or refusal semantics.
V2 omits candidates whose terminal predicate is uniformly false.
It returns `StuckNonterminal` if no candidate qualifies.
Unknown terminal evidence invalidates preparation, even when another candidate qualifies.

To obtain an authored guest constructor from a host value, first apply the declared reverse projection.
Use the returned guest value as the ordinary structural fill.
Existing checked native-carrier hole admission remains available for categories that declare the corresponding carrier.
The construction endpoint checks its installed owner and category.
A raw host Boolean does not satisfy a non-native guest Boolean category merely because its spelling is familiar.

An already published guest value remains immutable data and grants no authority.
Subsequent construction reauthorizes the installed handle, including its live host-profile dependency for a projected language.
Revoking either required authority prevents that new operation.
The [end-to-end evidence map](../design/audits/flt-boolean-e2e-proof-property-map.json) connects these requirements to model laws and concrete tests.

## Search and replacement observations

Full match consumes the entire logical text. Search selects the least starting
scalar position admitting a match, then the longest match at that position.
Thus `a|aa` searching `aa` returns the two-character match even though the
shorter alternative appears first. No prefix ranking or top-k truncation may
change this semantic choice.

The public `MatchFound(start,end,text)` fields contain zero-based **UTF-8 byte
offsets**, an exclusive end, and the exact matched substring. `NoMatch` is a
complete negative result, not resource exhaustion. Internal reference positions
count Unicode scalars; the concrete rules advance byte cursors using existing
UTF-8 intrinsics. They must preserve this correspondence:

```math
\mathrm{byteSpan}(s,[i,j)) =
[\mathrm{scalarByteOffset}(s,i),
 \mathrm{scalarByteOffset}(s,j)).
```

Here $`s`$ is the scalar sequence and $`[i,j)`$ its half-open reference span.
There is no Unicode normalization, case folding, grapheme-cluster indexing, or
byte-wise splitting of a scalar. For `λ+` searching `éλλx`, the scalar span is
`[1,3)` and the public byte span is `[2,6)`, with substring `λλ`.

Replacement is structural: `ReplacementEmpty`, `ReplacementLiteral(Text)`,
`ReplacementWhole`, and `ReplacementAppend(left,right)`. Their guest spellings
are `empty`, `literal(t)`, `whole`, and `append(l,r)`. They are not interpolated
replacement strings. `whole` denotes only the entire matched substring; there
are no capture groups in this profile.

Replace-first replaces the selected search result once; a miss returns the
original text. Replace-all searches the remaining original input, never its
generated replacement. A nonempty match advances to its end. An empty match
emits its replacement and, if input remains, copies exactly one original scalar
before continuing. An empty match at the end emits once and terminates. This
also applies at the end following a nonempty match. Output and any internal
span trace remain private until the complete bounded computation succeeds.

## Direct FLT predicates in `where`

The required expression is an explicitly qualified `Computation` FLT whose
guest body is `fullMatch(a(b|c)+,${text:Text})`, in the existing receive's
`where` position. The selector is the lexical installed handle `h`; the complete
FLT spelling is ``h:Computation`fullMatch(a(b|c)+,${text:Text})` ``. A receive
binds `text`, and its guarded continuation uses that received value only after
the predicate succeeds. The checked FLT and guard lowering admit this surface
form, and the inline application has passed the focused public-node route.
The broader acceptance cases below remain distinct obligations.

The host grammar admits the FLT. Its selector and category identify the installed
language and guest sort, but do not select an observation or make a guest term
truthy. The Regex theory authors a one-way projection from completed
`Computation` values to the host Boolean sort:

```rholang
projection CompletedBoolean : Computation ~> host::Bool {
  True : (DoneBool (BTrue)) ~> true;
  False : (DoneBool (BFalse)) ~> false;
}
```

The installed directed GSLT rewrite relation normalizes the guest computation
first. The guard then applies this checked projection to every complete normal
form. `DoneBool(BTrue)` projects to host `true`;
`DoneBool(BFalse)` projects to host `false`. Derivative, search, and replacement
results acquire no implicit Boolean meaning. The projection's `~>` direction
does not authorize a reverse conversion; bidirectional `<~>` behavior exists
only where the language explicitly authors it.

Select the direct relation by the FLT's exact guest category and one installed
guest-to-host Boolean projection from that category. The Data-free Regex theory
does not need an action descriptor or observation-role table for this guard.
Explicit action-backed observations remain a separate supported route. If the
projection is ambiguous, incomplete, or unavailable, the guard never chooses
the first candidate or invents `false`. Installed rights, resource bounds, and
the checked semantic service still govern execution. The compiled Rholang host
profile needs its own host-owned
`Bridge` grant; enabling that grant does not add `Bridge` to guest-language
rights. An optional
[`predicate_role`](observation-predicate-roles.md) can describe a separate
closed-term predicate contract, but this projected Regex guard does not require
one.

| Complete checked observation and projection | Predicate verdict |
|---|---|
| Nonempty roster, every projected value is host `true` | Proven true |
| Nonempty roster, every projected value is host `false` | Proven false |
| Mixed, unclassified, empty, or incomplete roster | Undetermined |
| Exhaustion, cancellation, invalid result, missing authority, stale handle, or execution failure | Undetermined with a retained diagnostic; no successful commit |

This classification preserves duplicate results and never selects one candidate
from an unresolved family. `NoTransition` or a stuck state is **not** a checked
false result. The full-match rules themselves must prove that their terminal
Boolean is correct. A completed `DoneBool(BFalse)` is a successful observation
carrying false, distinct from a failed semantic-service call.

Reuse the existing [where-guard substrate](semantic-predicates/18-the-where-guard-substrate-wire.md),
its opaque-atom resolver, tri-state connectives, refusal ledger, and commit
policy. Negating Undetermined must remain Undetermined. Dispatch follows the
formula's defined evaluation order and shared budget, not an eager unbounded
pass over all embedded semantic operations. Keep capability-bearing atoms
residual during compile-time discharge: a closed literal does not remove its
live authority or funding obligations.

Guard lowering retains the structural template and an explicit lexical capture
map, not an ordinary construction/reply-channel trampoline. Resolve receive
binders by identity and de Bruijn level, including joins, shadowing and repeated
holes. Reuse declared hole admission and native reflection. Hiding bound
variables inside an opaque list envelope is insufficient: current substitution
deliberately does not descend into that envelope.

The actual COMM commit must atomically validate the retained authority,
snapshot/evidence, and host funding obligations before consuming any joined
message or running the continuation. Existing guarded reply publication does
not by itself guard an ordinary receive. Do not hold authority locks while
executing the semantic kernel or acquire them recursively. The existing
[guarded-receive architecture](semantic-predicates/08-runtime-comm-enforcement.md)
is the composition point, not an alternate application protocol.

## Ordinary application and resource boundary

The application installs its inline module, obtains the named `Regex` export's
opaque handle, and binds it to `regex` for scoped FLTs. Its actionless
observations use the distinct eight-field request
`[2, handle, relationCategory, terminalJudgment, terminalProjection, input, limits, reply]`
on `rho:mettail:flt:observe-relation`. The older six-field v1
reduce/observe wire remains available for theories that declare named actions;
the Regex application does not require those declarations. The complete
[wire contract](installed-flt-judgments.md#installed-semantic-system-processes)
defines statuses, term/receipt pairing, finite errors and cumulative usage.

The same declared full-match relation is observed through that interface and
directly in a guard; their checked semantic results must agree. Structural result
patterns extract `DoneBool`, `DoneMatch`, and `DoneText` results for deterministic
output. The guarded example also sends a later matching message after an
initial mismatch, demonstrating that rejection left the receive installed and
the first message available.

All parser, construction, semantic, proof, frontier, term, output and boundary
allowances are bounded by the applicable installed, host and request policies.
Meter primitive traversal and private construction before work/allocation;
abstract reference functions that calculate metrics after computing are not a
runtime preallocation strategy. Natural arithmetic is checked. Exhaustion
returns a distinguished refusal, never a partial replacement or a Boolean
fallback. Logical work, semantic resource grade, validator demand and actual
settlement remain distinct. A pure regex theory does not acquire a Cost(G)
profile or funding authority by declaring one. The existing host funding gate
and its checked projection must govern the actual public-node execution.

### Resting-communication boundary

A standalone lookahead sandbox can fire a message and a receive that are
already at rest. Before the store changes, `commit_enabled_rendezvous` checks
each datum of the candidate again with the matcher's `get` hook.
`commit_enabled_rendezvous` then calls the `prepare_commit` hook, so an
installed predicate decides as in ordinary play (node
`rspace++/src/rspace/rspace/ops_resting.rs`). A space that is not CostV2
refuses the commit. No host work is metered (DR-131 extension to F1R3Lang,
user decision 1 of 2026-10-16). COMMs and stored bytes are the only charges.

## Required observable cases

Spans below are public byte offsets. Pattern spelling follows the profile above;
the rows are semantic test vectors, not runnable host code fragments.

| Case | Operation and input | Expected result |
|---|---|---|
| M1 | Full match `a(b\|c)+`, `abcb` | True |
| M2 | Full match `a(b\|c)+`, `ax` | False |
| M3 | Full match `a(b\|c)+`, `xab` | False, not substring search |
| M4 | Nullable `a?`; full match `.`, newline | True in each case |
| M5 | Full match `a{2,3}`, `a` / `aaa` / `aaaa` | False / true / false |
| M6 | `a{3,2}` | Denotes failure |
| D1 | Derivative `a`, `a+` | `DonePattern(a*)` |
| S1 | Search `a+`, `xaaab` | `MatchFound(1,4,"aaa")` |
| S2 | Search `a\|aa`, `aa` | `MatchFound(0,2,"aa")` |
| S3 | Search `a+`, `bc` | `NoMatch` |
| U1 | Search `λ+`, `éλλx` | `MatchFound(2,6,"λλ")` |
| U2 | Literal U+00E9 against U+0065 U+0301 | False; no normalization |
| R1 | Replace-first `a+`, literal `x`, `baac` | `bxc` |
| R2 | Replace-all `a+`, literal `x`, `aaba` | `xbx` |
| R3 | Replace-first `a+`, append literal `[` / whole / literal `]`, `baac` | `b[aa]c` |
| R4 | Replace-first `a+`, literal `x`, `bc` | `bc` |
| R5 | Replace-all `()`, literal `x`, `ab` | `xaxbx` |
| R6 | Replace-all `()`, literal `x`, `λ` | `xλx`; advances one scalar |
| R7 | Replace-all `a*`, literal `x`, `a` | `xx`; final empty match once |

Public-node acceptance additionally requires these distinct cases:

1. Direct full-match FLT in `where`: M1 fires once; M2 consumes nothing and
   leaves the continuation installed. A later matching message can fire it.
2. Exhaustion/cancellation in the same guard and under `not`: no successful
   commit, a distinguishable refusal, no partial join consumption or output.
3. Wrong handle/category, forged reflected data, stale/revoked authority,
   missing observation/reduction/projection rights, ambiguous observation or
   Boolean projection selection, and malformed hole fills: reject before effects;
   no alias or URI authority.
4. Join-order, lexical shadowing, repeated-hole and nested-scope witnesses:
   exact received text reaches the intended declared slot without source
   interpolation, capture or message reordering.
5. Exact and one-less work/output allowances: completed results or explicit
   bounded refusal, including replacement that would otherwise emit a prefix.
6. Complete duplicate, mixed, empty and incomplete result families: the
   predicate classification above, including negation; no early candidate cut.
7. A changed declared regex rule changes the actual observed behavior and
   full-language commitment. No native regex handler supplies the answer.
8. Actual eval/gRPC parser provenance, funding/effect admission and deterministic
   outputs: no legacy frontend, hidden fallback, or library-only substitute.
9. Unsupported adjacent-postfix spellings `a*?`, `a++`, and `a?+`: syntax
   rejection rather than reinterpretation as nested operators; `()` has exactly
   the declared epsilon meaning and is not an arbitrary retained-reading choice.

## Proof and implementation correspondence

The [nullable/derivative rule correspondence](regex-gslt-rule-correspondence.md)
maps the current inline declaration to its checked continuation models and
concrete tests, with explicit limits on what that evidence establishes.

The isolated nullable/derivative integration test passed all 26 cases on October 21, 2026.
The test used the action-bearing fixture and the generated Rholang entrypoint.
It compared each complete structural result with the declared expected term.
The LLVM test build took 579.83 seconds to run.

Parsing took 1.52 seconds, and installation took approximately 51 seconds.
Uncached term construction took approximately 16.5 seconds per term.
Cached expected terms took less than one millisecond, and semantic execution took milliseconds per case.
These measurements establish finite completion for this test. They do not identify the cause of an earlier full-suite timeout.

Run the isolated test with the same compiler configuration:

```sh
cargo test --locked \
  --config 'profile.test.package.rholang-runtime.codegen-backend="llvm"' \
  -p rholang-runtime --no-default-features \
  --features rholang-runtime,source-oracle --lib \
  practical_regex_gslt_executes_declared_rules_through_the_generated_rholang_entrypoint \
  -- --nocapture
```

The six existing `RegexGslt` models provide the signature, derivatives, search,
replacement, rule interpretation and finite oracles. The existing
[SemanticIntrinsics](../../formal/rocq/runtime_grammar/theories/SemanticIntrinsics.v)
model supplies UTF-8 cursor laws. The additional
[application contract](../../formal/rocq/runtime_grammar/theories/RegexGsltApplication.v)
composes valid search spans and ordered replacement spans with those byte-offset
laws and checks concrete examples from the table. These are proofs of the
specified reference model, not the emitted DDL, Rust code, wire decoder or node.

Before each nontrivial implementation boundary, prove its precise refinement:
rule/continuation execution to the reference functions; native carriers to
scalars and byte cursors; unique observation/projection selection and complete-result
classification; capture substitution; and atomic authority/funding commit.
Then test the real source correspondence, including the negative cases above.
Rocq compilation and a separate silent kernel check are both required, under
explicit memory limits with artifacts in `target/`.

Implementation order is the application contract,
[admitted frontend contract](rholang-frontend-admission-contract.md),
nullable/derivative rules, full match, search, replacement, application source,
and the existing neutral frontend/provider/public-node gates. The provider
matcher owns the retained predicate/capture descriptor, semantic-atom resolver,
and actual COMM authorization/funding handoff. Each needs its proof and focused
tests before the public application gate; it cannot be deferred as an optional
regex optimization. Broader language parity and later automata optimization
retain their campaign owners without replacing any required behavior here.
