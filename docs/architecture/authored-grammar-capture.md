# Retaining original grammar observations

Parser lowering intentionally discards source structure. For example, a lowered
optional sequence does not retain every distinction between its original binder
context, operation tree, and legacy grammar items. The original macro classifiers
can still inspect those distinctions. Runtime grammars therefore need to retain
the classifiers' inputs, not reconstruct Rust source from the lowered grammar or
implement another set of classification rules.

`AuthoredRuleStore` is that retained input: an owned, flat, typed arena inside
GrammarCore. A production's `authored` field identifies its original rule in the
arena. The arena is structural language data, not executable code, a parser, or
permission to execute a language.

## Source adapters and one shared traversal

The macro adapter borrows the existing `LanguageDef` rule roster before syntax
conversion. The runtime schema adapter borrows decoded, renamed declarations
before production lowering. Neither adapter reparses text. Both supply shallow
observations to
[`capture_authored_nodes`](../../grammar-core/src/authored_capture.rs).

The shared worker uses an explicit heap worklist with `Enter` and `Finish`
frames. On `Enter`, it checks the source identity, obtains one shallow node,
checks admission, and schedules that node's immediate references in field order.
On `Finish`, it resolves completed children, interns the source's name equality
class, and appends a checked owned node. A completed shared child is reused;
duplicate roots still occupy their original positions in the returned roster.
The worker publishes no store when an observation, admission, reference, cycle,
index, or allocation check fails.

All references point backward to already completed nodes. Owned cloning,
serialization, validation, and destruction consequently operate on flat node
storage, without recursively owned child nodes. This does not assert stack
safety for unrelated frontend or parser operations.

The source adapter preserves distinctions that classifiers observe:

| Observation | Retained meaning |
|---|---|
| Context or syntax availability | Absent and present-empty remain distinct. |
| Rule and field order | Original order and duplicate occurrences remain available. |
| Name equality | The adapter uses the source's equality relation; occurrence identity is not name equality. |
| Legacy items | Nonterminal kinds, binder categories, separators, and independently optional delimiters remain explicit. |
| Unsupported observations | A typed unsupported node permits the original classifier to refuse the shape; it does not invent semantics. |

Availability refers to the frontend's model, not to raw optional map keys.
The runtime value schema defaults an omitted term context to `[]`. Both spellings
therefore give a judgement rule a present context, matching the original macro
parser. Ordinary BNF rules have no context; accepted runtime BNF declarations
with nonempty contexts retain and validate those parameters. The macro adapter
separately preserves the actual AST's optional fields, including programmatically
constructed combinations. It does not impose runtime schema defaults on them.

Source identities are temporary memoization keys and are not serialized. Name
equality classes are assigned in deterministic traversal order. In particular,
hash-table iteration order does not select the serialized node or class order.

The macro frontend attaches all incoming rules to one `Arc`-owned store before
conversion. Collection rules synthesized later by that bridge have no fabricated
source reference. The incoming roster may itself contain rules synthesized by
earlier passes: an authored reference describes retained input, not a claim of
human authorship.

### Source declarations and final lexer bindings

The optional `AuthoredDeclarations` header retains category names, original
`NativeKind` observations, collection delimiters, token declarations, and named
mode rosters. Token rows are ordered global declarations first, then each mode's
declarations. Concatenating those rosters must give every source token position
exactly once. Duplicate declaration payloads remain distinct positions.

[`capture_authored_declarations`](../../grammar-core/src/authored_capture.rs)
appends category, token, and mode name occurrences after the rule roots and
invokes the same capture controller once. These names therefore share the
rule capture's identity memo and source-equality classes. The returned rule
positions do not change, and a zero-rule language can still retain declarations.
An explicit `LanguageSpec` owner preserves that zero-rule case through the
macro bridge; present rule owners must agree with it.

Source positions are not lexer token IDs. For example, several integer
declarations can share one built-in token; a rational declaration can produce
both a custom token and a typed-literal token. The separate
[`AuthoredDeclarationBindings`](../../grammar-core/src/authored_bindings.rs)
table records these actual lowering results. It never guesses them from token
names or normalized native carriers. Its private builder accepts each assignment
once; an explicitly absent auxiliary route is distinct from an unfinished slot.
Publication requires exact source/table cardinalities, matching category
spellings, valid token and mode IDs, and membership of both token routes in
their recorded modes.

This validation establishes structural associations, not decoder equivalence
or authority. The macro bridge records original builtin-selection outcomes and
typed-pattern insertion provenance at their existing source sites. Runtime
schema lowering also records IDs at its existing append sites. Its source
header lists explicit global tokens, literals, then mode tokens; its execution
order remains literals, explicit globals, then mode tokens. For example, one
explicit token and one literal occupy source rows 0 and 1, but their direct
IDs are 2 and 1 because the implicit `Identifier` occupies execution ID 0.
Source rows exclude implicit identifiers and synthesized terminal tokens.

The schema retains each scalar's native observation before lowering erases
width information. Canonical `BigRat` and `Fixed` map to the existing canonical
native kinds; other scalar symbols use the unchanged original classifier.
An omitted carrier remains absent, while collection and external carriers have
the original `NativeKind::Other` observation. The independent richer literal
observation retains exact scalar `NativeType` variants, records external
carriers as `CanonicalOpaque`, and remains unavailable for declared collections,
whose original synthesis branch skips native labeling. Their richer canonical
`Carrier` values remain separate. Literal names use the original first-match selector
once, with borrowed names until ordinary name capture copies them.

The [owned declaration reader](../../prattail/src/wpda_rule_analysis/authored_declarations.rs)
requires the store, declaration header, and binding table.
Its public constructor runs the existing GrammarCore and authored-store checks.
Its admitted constructor borrows the exact immutable store through the existing
`AdmittedRuntimeGrammar` token and reuses the original validation result.
The executable-image verifier produces this token.
Both paths retain the same handle checks and shared reader algorithms.
A missing store, header, or binding table remains an error.

A shallow keyed PathMap observation is `Other(original type handle)`.
The store retains the exact `KeyedPathMap` variant and ordered key/value edges,
including equal child handles.
A keyed node outside the selected rule cannot prevent an ordinary layout.
This observation does not authorize a keyed physical carrier or convert it into
a Map.
The legacy `KeyedPathMap` error variant remains for API compatibility.

The [local model](../../formal/rocq/prattail_wpda_runtime/theories/AdmittedAuthoredReader.v)
proves exact keyed identity, separation from Map observations, and unchanged
observations for other types.
The [property map](../../formal/rocq/prattail_wpda_runtime/property-maps/AdmittedAuthoredReader.json)
connects these laws and reused store laws to implementation properties.
Installed argument association and carrier publication remain separate tasks.
Neither retained observations nor final-ID bindings establish native decoder,
value, or arbitrary Rust-wrapper equivalence.

The reader feeds these retained fields directly to the existing category census,
native-literal selectors, and guest-mode worker. An external rule roster is
checked completely before census dispatch; its order and duplicate entries are
passed through unchanged. The caller must supply the original source roster,
not add later synthetic rules. Literal selection returns a source position;
looking up its binding is a separate operation. Guest opener matching uses the
retained spelling, while pushed-mode matching uses retained name-equality
classes. Thus `r#Open` is not silently treated as `Open`, and matching displayed
mode names do not override the source's equality relation.

Source data role and runtime variable permission are independent observations.
The macro retains its exact `is_data` source probe and its existing relation
`admits_variables = !is_data`. The DDL schema has no `Data`/`SpannedData` category
role: it retains a known non-data role, while `admits_variables` independently
controls variable authority. For example, closed `Nat` still needs its declared
numeric literal without admitting variables. The original native/collection
synthesis gates read the source role; variable synthesis and its FIRST gates
also respect the independent authority. Missing role observations are refused,
never inferred from a carrier, literal pattern or variable permission. The
[source-role model](../../formal/rocq/prattail_wpda_runtime/theories/SourceRoleVariableAuthority.v)
states the macro specialization, callback-order and prepayment laws. The low-level census callbacks,
like the original rule-reader callbacks, require handles from the validated
owner; the checked census entrypoint validates externally supplied rule IDs.

## Runtime admission

Untrusted runtime capture reuses the canonical limits and original string-charge
helper. It checks content sizes before copying shallow payloads. Its counters
are:

| Counter | Counted content |
|---|---|
| $`R`$ | Ordered root occurrences. |
| $`N`$ | First shallow node observations. |
| $`E`$ | Immediate typed-reference fields, including duplicate references. |
| $`Q`$ | Elements in retained name, parameter, syntax, and legacy-item vectors. |
| $`B`$ | UTF-8 bytes copied into retained string payloads. |
| $`W`$ | Declaration-row and literal-selector work plus original context-conversion event charges. |

A reference stored in a vector contributes to both $`E`$ and $`Q`$: these count
different dimensions. The existing node limit bounds $`N`$; the existing item
limit bounds $`R+E+Q+W`$. Per-string and aggregate string limits bound copied
payloads. These are conservative retained-content limits, not a claim that
capture accepts exactly the same domain as canonical value admission.

The worklist ceiling is derived from admitted content as $`R+N+E`$. The callback
also checks actual memo, store, and name-class lengths before growth. Finishing
moves string payloads and remaps references; it does not charge their content
again. All counter arithmetic is checked. These bounds concern logical lengths,
not allocator capacities, physical bytes, or resident memory.

For judgement rules, the schema adapter invokes the original context converter
once after precharging the rule node. Parameter visits, optional frames, and
item construction each add one unit to $`W`$; each binding adds two. A generated
legacy item adds one reference to $`E`$ and one vector element to $`Q`$, but no
new rule node. Names remain borrowed until ordinary name capture; actual
separator copies pass the original string gate before construction. Bindings
are still constructed and charged even though this retained projection keeps
only the item roster. BNF copying and context presence are unchanged. The
[schema converter model](../../formal/rocq/prattail_wpda_runtime/theories/SchemaContextItemsProjection.v)
composes these checks with the original finite execution and capture bounds.

Declaration capture prepays the contents of the header, its remapped row
vectors, and the pending and finalized binding vectors. It includes every
declaration-name occurrence in the combined root count before allocation.
Collection-delimiter strings pass the same string gate before copying. Each
literal prepays a category-count upper bound before calling the original
first-match selector; context conversion adds to this work rather than resetting
it. The [schema declaration model](../../formal/rocq/prattail_wpda_runtime/theories/SchemaDeclarationCaptureProjection.v)
connects these counts to the actual vector phases and source/execution roster
positions. This is conservative logical-content admission, not allocator or
instruction accounting.

## Commitments and trust boundaries

The arena affects the grammar commitment because it contains classifier inputs.
It is not diagnostic provenance. GrammarCore ABI 6, LanguageCore ABI 6, and the exact
`mettail-language-core-value/7` envelope require the authored fields to be
present. Explicit unavailability is allowed; silently missing fields are not.
See [identity and compatibility](observation-predicate-roles.md#identity-and-compatibility).

Transport checks typed references and production label/category associations.
Those checks alone do **not** establish agreement between retained observations
and every redundant lowered syntax, classification, or reduction field. Installed
dispatch must consume the shared original derivation as its authority, or check
that correspondence before trusting redundant fields. Retention and transport
alone do not establish runtime parser equivalence or authorize installation.
Declared category and native-literal metadata, and the original
context-to-legacy-item conversion, remain separate inputs to that shared
derivation. The capture worker does not recreate those algorithms or make
their input correspondence automatic.

## Shared descriptor consumers

Retaining observations is useful only when both frontends can feed the original
derivation. The shared [prefix worker](../../prattail/src/wpda_rule_analysis/prefix.rs)
contains the original FIRST traversal: the token predicates with which a category
can begin. It follows category projections through a FIFO queue, skips categories
already visited, and preserves the original order of native, variable, collection,
and declared-rule contributions. The macro adapter still supplies its original
native helpers and Rust token quotation; an owned backend must supply corresponding
observations and predicates, not parse those quotations.

FIRST rows are deduplicated by the original rendered pattern-and-guard key. The
first complete row survives, including its optional guard and provenance flags.
This is preservation of the existing descriptor policy, **not** a proof of
end-to-end ambiguity preservation or permission to truncate parse candidates.
The [FIRST projection model](../../formal/rocq/prattail_wpda_runtime/theories/OriginalFirstSetProjection.v)
proves the finite source-observation substitution and callback order, with the
unfinished state preserved when proof instrumentation runs out of steps.

The shared [grouping worker](../../prattail/src/wpda_rule_analysis/grouping.rs)
likewise retains the original bounded schedule. It collects direct infix and
projection sources, then follows one infix hop from each projection source only
when fewer than four distinct projection sources exist. It is not a transitive
closure. Original category ordering, first-name lookup, narrowing casts, and
callback order remain unchanged; checked runtime index-width admission is a
separate obligation. The [grouping projection model](../../formal/rocq/prattail_wpda_runtime/theories/GroupingSourceDescriptorProjection.v)
covers this exact schedule, including faults and repeated observations.

The original [context-to-items converter](../../grammar-core/src/context_items.rs)
is also shared. It derives the legacy grammar-item roster still observed by the
original classifiers; it does not parse source or infer a context from lowered
syntax. Its outer loop and heap-backed optional-group iterator frames preserve
the original distinction: top-level abstractions emit binder/body items and
binding indices, while abstractions inside optional groups emit only body items.
Partial arrow types retain the original index behavior; this conversion alone
does not validate that every recorded index identifies an emitted item. The
[context projection proof](../../formal/rocq/prattail_wpda_runtime/theories/TermContextItemsProjection.v)
preserves these outputs and observation order. Its input reader is shared with
the existing parameter traversal; the AST adapter is reused by macro generation.

The converter's fallible entrypoint adds admission at the same loop sites; it
does not perform a second traversal. It admits each parameter occurrence before
reading it, each optional frame before growth, each item before construction,
and each binding before allocation. The original AST entrypoint delegates with
infallible admission. A runtime caller must supply a finite policy and shallow,
immutable readers; private output is returned only on success.

Charging occurrences matters even for validated backward-only arenas: two
optional-group references can share a child, and repeated sharing can make a
small arena describe an exponentially large traversal. Arena size alone is not
a bound on that work. The
[context admission model](../../formal/rocq/prattail_wpda_runtime/theories/ContextItemsAdmission.v)
proves budget conservation, first-unpaid-event refusal, and exact successful
publication over the original event schedule. Its trace is mathematical proof
instrumentation, not a trace allocated by the converter. Allocation failure
remains a separate refusal; logical charges do not establish physical memory
usage or the lawfulness of arbitrary constructors.

### Legacy rule normalization

The original [legacy rule normalizer](../../ast/src/legacy_rule_normalization.rs)
converts supported BNF item rosters into a term context and syntax pattern. It
first refuses rules that already have either field, then scans for unsupported
nonterminal kinds before its original forward construction pass. Pending
binders, generated parameter names, fixed collection names, and every original
semantic refusal retain their existing order. It does not parse source or
reconstruct a Rust AST.

`try_normalize_legacy_rule_with` adds admission inside those same two loops.
It checks each item visit before reading the item, and each construction site
before argument clones, string copies, output reservation, or construction.
No extra scan or runtime event log is allocated. Both entrypoints run one worker
that is generic over two further policies. The
[allocation policy](../../grammar-core/src/allocation_policy.rs) reserves each
output slot before it is written: the checked entrypoint reserves fallibly
(`AllocationFailure`), and the original static entrypoint
`normalize_legacy_rule_with` reserves through the aborting standard methods
(`Infallible`). The parameter counter advances the fresh-name counter before its
constructor: the checked entrypoint refuses at `usize::MAX`, and the static
entrypoint, which also admits every event, uses an item-bounded counter that has
no overflow value. That bound is argued by the code, not by a proof. The build
pass advances the counter once for each `Category` item, and once more when that
item consumes a pending binder, which one earlier `Binder` item set and no other
item consumes. Every advance therefore belongs to a distinct item, so at most
$`n`$ advances occur, where $`n`$ is `items_len()`, and every successor the
counter takes is at most $`n`$, which a `usize` holds. The static entrypoint's
admission, allocation, and counter errors are thus all uninhabited. The
admission policy must separately cover the actual shallow adapter costs.

`Ok(None)` means the original normalizer refused the shape; it is not a resource
error. Admission, reservation, and counter failures return distinct errors.
Neither refusal nor error returns a partial context/syntax pair. Constructors
must stage any effects privately; this interface alone cannot enforce that law
for arbitrary adapters. The [admission model](../../formal/rocq/prattail_wpda_runtime/theories/LegacyNormalizationAdmission.v)
composes the original normalization proof with checked debit and prefix laws.
The [adapter tests](../../ast/tests/legacy_rule_normalization_adapter.rs) check
the original output/callback fixtures and denial before each of 40 reached sites
in a mixed binder, literal, and collection fixture.

The [owned normalization adapter](../../prattail/src/wpda_rule_analysis/authored_normalization.rs)
consumes one validated `AuthoredRuleStore` in constant time. It records the
original arena length and accepts only original rule handles during that
session. It calls the shared normalizer once. Its constructor callbacks stage
fixed-depth parameter and syntax recipes, keeping fallible arena effects outside
those callbacks. A semantic refusal returns the original handle without building
a name index. An error consumes the private session and returns no partial store.

On successful normalization, the adapter lazily indexes source names. This
adapter supports the original producers' profile: equal spellings correspond
exactly to equal source classes. It checks both directions without strengthening
the generic arena invariant or renumbering existing classes. Original names and
nodes remain untouched. Generated `p0`, `p1`, and `elems` spellings reuse an
existing representative when present; otherwise a checked class above the
current maximum is added. Raw `r#p0` remains distinct from `p0`. A hit at the
maximum class succeeds; only a required extension can overflow. Hash-table
iteration never determines node IDs, representatives, or class numbers.

Materialization proceeds as follows:

1. Admit and reserve each known-length output roster once.
2. Resolve generated names and append the original constructors' shallow child
   nodes before their owners: base/arrow/collection types and parameters, or
   source-free separator operations. Every collection kind retains the original
   single-element `Collection` representation, including Map and PathMap.
3. Admit each original legacy-item payload before copying it.
4. Append complete parameter and syntax rosters, then one new rule retaining the
   original label, category, and legacy items. Publish the session and new handle
   together. Existing rules and the declaration header are never overwritten.

Independently optional collection delimiters are checked at the reached original
preflight item. A half-present pair is unsupported; both absent retain the
original semantic refusal, and present empty strings remain present. Existing
context/syntax presence gates run first. There is no preliminary grammar scan
that changes this refusal order.

The [materialization model](../../formal/rocq/prattail_wpda_runtime/theories/AuthoredNormalizationMaterialization.v)
connects the concrete recipes, name-index reads and class extension, checked
append, original-handle boundary, and final publication. Derived name IDs may
reuse representatives: the claim is spelling/equality and reader correspondence,
not identical occurrence IDs or serialized bytes from a separately recaptured
AST. The [adapter tests](../../prattail/src/wpda_rule_analysis/authored_normalization/tests.rs)
exercise these positive and refusal boundaries. Callers still supply finite
admission policies covering actual copies, indexing, and construction. Logical
admission is not a physical memory guarantee or a proof of arbitrary callback
behavior; this adapter alone does not activate installed parser generation.

### Reusing synthetic rule construction

The [shared synthetic builder](../../prattail/src/wpda_rule_analysis/synthetic.rs)
contains one scheduling implementation. Its fallible entrypoint consumes a
`TrySynthesisAdapter`; the original macro entrypoint forwards its existing
callbacks through an infallible adapter. The adapter also chooses the
[allocation policy](../../grammar-core/src/allocation_policy.rs) of the
builder's reservations (`TrySynthesisAdapter::Allocation`): the infallible
adapter reserves through the aborting standard methods (`Infallible`), so the
macro entrypoint has no allocation error, and the owned adapter reserves
fallibly (`AllocationFailure`). User payloads need not implement `Clone`: the
original clone callback controls their single retained copy.

| Phase | Preserved behavior |
|---|---|
| User rules | Clone admitted categories in source order, then normalize grouped rows. Duplicate category names select the last bucket. |
| Native literals | Preserve the original literal-block probe even when its result does not gate synthesis. Declared collections skip native labeling. |
| Collections | Move callback-owned metadata; remove all trailing opening parentheses and insert one separate parenthesis when needed. |
| Variables | Inspect the current bucket and stop at the first variable rule or callback error. Earlier synthesized variables remain visible. |
| Binder applications | Preserve both declaration axes and their duplicates; emit Apply then MApply per pair. Clone the vector kind only after Apply succeeds. |
| Lambdas | Run the original separate lambda pass after every application pair. |

Admission occurs inline before each reached operation. Fixed-size rosters are
reserved once; dynamically growing category rows retain amortized vector
growth. Admission, callback, and reservation failures return distinct errors.
Neither partial rows nor the consumed owner are returned on failure.
`SyntheticRuleAdmission.v` proves concrete event-fold correspondence with the
existing recipe driver, prefix stopping, and exact logical debit conservation.
Its owner-projection premise remains a source-adapter obligation; the proof
does not certify arbitrary callbacks or physical memory consumption.

The owned normalization session accepts those original recipes through
`materialize_synthetic`. It reuses the existing name index, parameter and
syntax materializers, and checked append operation. A private category input
distinguishes retained name handles from generated spellings. Spellings resolve
after the parameter name—or after binder and body names—and before the existing
type-node batch. Existing handles add no lookup or reorder normalization.

The same terminal commit helper appends each present parameter/syntax sequence,
then the rule. Absent sequences stay absent; present empty sequences remain
present. Generated rules cannot subsequently enter the original-rule
normalization API. Unsupported public recipe shapes return explicit errors.
The [synthetic materialization bridge](../../formal/rocq/prattail_wpda_runtime/theories/AuthoredSyntheticMaterialization.v)
proves this extension and its exact existing-normalization instance. Tests use
recipes from the original builder, not a second test implementation of it.

These workers derive descriptors. They do not recognize guest input, execute
semantic rewrites, or establish that installed parsing already uses the shared
WPDA walker. That integration requires its own transition and consumer checks.

### Owned synthesis and source occurrences

The [owned synthesis adapter](../../prattail/src/wpda_rule_analysis/authored_synthesis.rs)
connects retained GrammarCore observations to that same builder. Its input is
the checked core, an ordered roster of original production indices, and one
admission policy. The roster is explicit: the macro bridge can append auxiliary
collection productions after capturing original rules, so enumerating every
lowered production or filtering on flags is not equivalent to the original
input. An empty roster is valid for a declaration-only language, and repeated
indices remain repeated occurrences.

The adapter performs four bounded phases:

1. Admit source validation, check each selected occurrence, and pass its rule
   handle to the existing category census in the supplied order.
2. Admit the input rosters and their string copies. Copy the source arena once
   after admission, creating one consuming normalization/materialization session.
3. Run the original synthesis worker. Each user payload retains both its caller
   roster ordinal and original production index while normalization changes only
   its current rule handle. Successful normalization records that payload in its
   private, write-once ordinal slot, before returning to the original worker.
   Synthesized payloads have an explicit synthetic origin, not an invented
   source index. Label, collection, and binder callbacks reuse the existing
   helpers at their original call sites.
4. Check category and category-local rule counts against the descriptor index
   widths and require every source-ordinal slot to be filled. Publish the complete
   store, categories, grouped rows, source-ordered rows, and policy owner.
   Any error returns none of those partial outputs.

For example, source occurrences `[1, 0, 1]` retain that order when their rules
belong to one category. Both occurrences of production 1 still identify its
original reduction metadata, even if their normalized arena handles differ.
Caller-roster ordinal, source production identity, arena identity, and
category-local descriptor index are separate coordinates. The two occurrences
of production 1 have distinct ordinal slots. Source-order finalization does not
sort production indices, scan synthesized buckets, or normalize rules again.

The adapter's admission events describe actual operation sites. Whole-helper
events prepay their supplied source domain, including temporary storage and
string work; they are not constant-cost tokens. One policy spans source staging,
the original builder, and all owned callbacks. A production caller must supply
a finite policy: accepting every event is appropriate for a bounded test oracle,
not an untrusted runtime installation. Grammar content limits are not a substitute
for a compilation-work budget. Logical admission does not bound physical RSS.

The [composition model](../../formal/rocq/prattail_wpda_runtime/theories/AuthoredSynthesisComposition.v)
proves the explicit occurrence/origin relation, immutable source metadata,
append-only store correspondence, and success-only publication, using the
existing synthesis laws. Its callback correspondence assumptions remain local
implementation obligations. [Differential tests](../../macros/tests/support/owned_synthesis_reuse.rs)
compare the original macro builder with the owned adapter through actual
LanguageSpec/GrammarCore projection: complete retained rule shapes, category
and row order, name-equality relations, and source origins. They do not establish
equivalence of unretained Rust payloads or installed parser execution.

### Binding-power inputs and checked assignment

The [shared infix projection](../../prattail/src/wpda_rule_analysis/infix_projection.rs)
uses the existing shallow rule-reader interfaces for both macro and owned
inputs. It copies only the original classifier's observations: exact names and
flags, top-level parameter and syntax positions, immediate base types, and
separator payloads. Unsupported entries remain `Other`; an optional group is
not flattened and a nested collection is not mistaken for its inner base type.
The classifier and its binding-power algorithm remain the original ones.

Binding-power input order is the caller's original rule order, not the grouped
result-category order. For example, Add and Mul returning Int, and Eq returning
Bool, can all operate on Int operands. Grouping their results
before assigning precedence would move Eq relative to Mul. The explicit
source-order view prevents that change while allowing the parser's category
tables to keep their grouped rows. Associativity and shared-level metadata are
read from the original production identified by each payload.

The projection refuses `NonAssociative`, which the original right-associative
Boolean cannot represent. It does not reinterpret that declaration as left
associativity or change the language schema. Prefix precedence is not read at
this boundary; a later consumer of the retained wider integer must check its
own representable range. The
[owned projection model](../../formal/rocq/prattail_wpda_runtime/theories/AuthoredInfixProjection.v)
reuses the original classifier observation laws and proves ordered, duplicate-
preserving publication from the write-once slots. Concrete reader correspondence
is also exercised by the [macro differential fixtures](../../macros/tests/support/owned_infix_reuse.rs).

The [binding-power worker](../../prattail/src/binding_power.rs) exposes a fallible
entrypoint with one whole-domain admission callback before grouping or copying.
It retains the original sorted category traversal and separate infix and postfix
passes. Checked additions occur at the original six arithmetic sites; even the
postfix-gap initialization remains observable when there are no postfix rules.
For example, 125 distinct infix levels fit, while 126 overflow at postfix-gap
initialization. This is a bound on representable levels, not on rule count:
thousands of operators sharing one level can still fit.

Errors identify the arithmetic site and sorted category ordinal and return no
partial table. The static entrypoint forwards to the same worker and reports
overflow explicitly. The [arithmetic model](../../formal/rocq/prattail_wpda_runtime/theories/BindingPowerAdmission.v)
proves equality of every successful checked table with the original mathematical
assignment. Tests additionally compare complete descriptor payloads against an
independently preserved, test-only copy of the original implementation. These
interfaces do not by themselves establish a finite installed-compilation policy
or activate the runtime WPDA consumer.

### Atomic and unary descriptors without another classifier

The [owned atomic adapter](../../prattail/src/wpda_rule_analysis/authored_atomic.rs)
calls the existing infix observation projection, the shared legacy-item map,
and the original atomic classifier. The legacy map retains every position:
unsupported binder or collection items remain `Other`, and all seven stored
nonterminal kinds are copied directly, never inferred again from their names.
Judgement syntax keeps its existing priority over legacy items; a rejected
judgement does not retry the legacy path.

The unary-prefix helper remains in the AST crate, below the parser analysis
dependency. Its original public function and the owned reader call one generic
implementation of the same predicate. The helper inspects only the immediate
parameter and type, not optional children or nested collection elements. Its
name comparisons use rendered spelling, including raw identifier prefixes,
not retained equality classes. It still copies the trigger before checking the
final parameter reference, even when that last check rejects the rule.

Literal resolution stays lazy and opaque. The owned callback receives the
exact retained singleton Category name handle; the macro callback keeps its
original identifier and native resolver. This adapter does not evaluate a
literal, reconstruct source, or establish native payload equivalence by itself.
It requires no declaration header when the injected resolver needs none.

One admission callback prepays the complete operation before source reads and
copies. The existing infix projection's explicit `NonAssociative` refusal is
propagated; this is a restriction of the current shared projection interface,
not a claim that atomic decisions depend on associativity. No flag is silently
reinterpreted. Installed-compiler integration must handle the richer profile
without weakening its existing semantics.

The [unary reader model](../../formal/rocq/prattail_wpda_runtime/theories/UnaryPrefixReaderProjection.v)
proves result and read/copy-order correspondence and composes it with the
existing atomic classifier model. The [owned differential fixtures](../../macros/tests/support/owned_atomic_reuse.rs)
extend the unchanged macro baselines, including literal callback handles,
unsupported positions, raw spelling, and admission refusal. These checks do
not establish installed-parser cutover or a finite production resource policy.

### Collection descriptors from the same readers

The [collection projection](../../prattail/src/wpda_rule_analysis/collection_projection.rs)
uses the same shallow reader interfaces, but retains the original collection
classifier's stricter separator rule: a separator operation with a source
expression remains `Other`. Infix projection deliberately ignores that source
field. Sharing the readers does not make these two observations interchangeable.
Collection kinds are borrowed during projection; the existing classifier clones
the kind only after its original parameter checks. Optional groups remain
unsupported positions rather than being flattened.

The [owned collection adapter](../../prattail/src/wpda_rule_analysis/authored_collection.rs)
requires the declaration header from the reader's own validated arena. Missing
header data is an error. One caller admission prepays projection, classification,
the possible declaration scan and their temporary storage before any of that
work. Structural nonmatches remain successful `None` results. The caller must
supply a valid rule handle and a budget policy for its admitted domain; this
adapter does not itself define the installed compiler's numeric budget.

Declaration lookup occurs only after structural classification succeeds. It
finds the first result-category declaration by captured name identity, then
inspects that declaration's collection metadata. A matching noncollection
declaration blocks later duplicates. This is distinct from the spelling-based
parameter and separator comparison inside the classifier.

The shared key/value separator resolver inspects declared spelling only for
map-like container kinds. An absent spelling defaults to `:`, while an empty
declared spelling stays empty. The caller chooses which kind to supply:

- A collection literal uses its **result declaration's** kind. A missing
  declaration yields no pair separator, even for a map-shaped rule.
- A collection slot inside a binder uses the **slot's own** kind. A vector slot
  cannot acquire a pair separator from an enclosing map category.

The [reader model](../../formal/rocq/prattail_wpda_runtime/theories/CollectionReaderProjection.v)
composes these observation and admission laws with the existing collection
classifier proof. Macro-versus-owned fixtures test concrete capture and reader
correspondence. This boundary neither reconstructs source syntax nor activates
the installed parser on its own.

### Checked binder descriptor widths

The original binder classifier and optional-body frame machine expose fallible
entrypoints that distinguish a structural nonmatch from an unrepresentable
descriptor. They run the same worklists and inspect the same fields; there is
no separate validator that tries to predict their decisions.

The checks occur at the original numeric operations:

- Collection-slot counters use checked `u8` increments in the main plain and
  mapped separator branches and inside optional bodies.
- Optional-group counters use checked `u32` increments before entering a child.
- The completed action list uses checked `u8` conversion after the original
  empty-result gates and before descriptor publication.

An action count of 255 fits. A collection counter of 254 can advance to 255,
but a counter already at 255 cannot advance again. These are representation
limits at specific operations, not an arbitrary cap on source grammar size.

Ordering remains significant. Main plain-separator lookup runs before its slot
increment. A mapped separator validates its body before checking the slot.
Inside an optional body, the close delimiter is checked before the slot
increment, and separator lookup runs only after that increment succeeds.
Numeric failure returns no descriptor; previously completed callback effects
and caller-visible optional counters are not rolled back.

The checked main entrypoint propagates optional numeric errors instead of
reporting them as nonmatches. Compatibility wrappers retain the original
`None` behavior for already-checked optional/group exhaustion. Main-slot and
final-arity overflow now produce explicit failure in the static wrapper; no
equivalence is claimed with the old out-of-range debug-panic or release-wrap
behavior. Representable classifier results remain unchanged.

[BinderNumericAdmission](../../formal/rocq/prattail_wpda_runtime/theories/BinderNumericAdmission.v)
proves the local numeric refinements against the existing binder and optional
models, including the actual returned arity field. Original descriptor and
lifecycle tests remain the normal-domain reference. The new boundary tests
exercise failure ordering and propagation. Numeric checks do not replace
whole-domain work and allocation admission at an owned compilation boundary.

The [owned binder adapter](../../prattail/src/wpda_rule_analysis/authored_binder.rs)
uses the validated rule reader and its own declaration header, admits the whole
operation once, and calls that same checked binder worker. Header absence,
admission refusal, numeric refusal, and a structural nonmatch remain distinct.
Result-category delimiter lookup stays lazy; separator selection receives the
actual binder-slot kind, preserving the distinction described above.

Guest-body lookup is shared with the existing declaration reader. Both use
the same header-token adapter and original guest-mode helper, retaining opener
spelling, captured mode identity, declaration order and duplicates. The adapter
does not construct another `GrammarCore`, revalidate the same arena, or rebuild
source syntax. The existing declaration-reader and binder correspondence laws
apply to these unchanged observations; the admission wrapper reuses the
collection-reader model's general header/admit/worker law.

### Shared binder-presence traversal

The AST predicates and PraTTaIL parameter iterator share the original
[parameter worklist](../../grammar-core/src/term_param_walk.rs). Optional groups
are expanded with heap-backed frames; the worker preserves leaf payloads,
optional flags, and the original first/second observation order. Binder queries
short-circuit on the first matching leaf. A rule still obtains its legacy-item
slice after checking its context, even when the context already contains a
binder, preserving the original observation schedule.

Fallible queries admit reads, frame reservation, pushes, pops, and observations
before those operations. They consume their private worklist on error rather
than returning a failed iterator that could resume. AST callers reuse their
existing reader with infallible admission; owned synthesis forwards the same
finite-policy boundary through its retained reader. The
[binder projection model](../../formal/rocq/prattail_wpda_runtime/theories/BinderPresenceProjection.v)
relates this schedule to the original finite predicate equations. Focused tests
check denial at every reached event and traversal plus cleanup at 20,000 levels
on a 64 KiB thread stack; they do not claim termination for arbitrary cyclic
reader implementations.

### Collection declaration observations

The shared [collection declaration helpers](../../grammar-core/src/collection_declaration.rs)
retain the original AST selection policy. The source adapter supplies borrowed
declarations, rules, and items, with the original name equality:

1. Find the first matching category declaration. If it declares a collection,
   return its native element probe immediately, including a `None` result.
2. Otherwise, find only the first matching constructor rule. Return its first
   collection item's element, or `None` if that rule has no collection item.
   A later matching rule is not a fallback.

The original shallow native probe remains in the AST library; the macro helper
delegates to it. It observes the first generic argument of the final type path
segment, not an inferred semantic element type. Consequently `HashMap<Key, Value>`
selects `Key`, and a nested `Vec<Vec<Proc>>` selects `Vec`. No Rust type source is
rendered, parsed again, or inferred from an opaque carrier name.

The five original delimiter constructors and declared collection labels are
shared without changing their fields:

| Declared kind | Opening | Closing | Item separator | Key/value separator | Label |
|---|---|---|---|---|---|
| List | `list(` | `)` | `,` | absent | `ListLit` |
| Bag | `bag(` | `)` | `,` | absent | `BagLit` |
| Map | `map(` | `)` | `,` | `:` | `MapLit` |
| Set | `Set(` | `)` | `,` | absent | `SetLit` |
| Pathmap | `pathmap(` | `)` | `,` | `:` | `PathmapLit` |

These functions do not replace explicit delimiters, fill absent schema fields,
or erase present empty strings. For example, the original positional custom Map
form can retain an absent key/value separator, while the dictionary `Pathmap` form
supplies `:` when omitted. Declared collection labels are also distinct from
native-carrier labels: the original native `HashSet` label is `BagLit`, whereas
a declared Set uses `SetLit`. Reusing one policy as the other would change behavior.

The [collection observation model](../../formal/rocq/prattail_wpda_runtime/theories/CollectionDeclarationProjection.v)
proves ordered source/reader substitution and these refusal boundaries, reusing
the existing synthesis materialization laws. The
[original-source baselines](../../ast/tests/collection_category_observations.rs)
and shared callback tests exercise the exact helper behavior. This extraction
does not itself supply missing native observations to runtime declarations or
establish complete native-carrier parity.

### Atomic prefix rows

The shared [atomic-prefix worker](../../prattail/src/wpda_rule_analysis/atomic_prefix.rs)
consumes the existing atomic classifier's descriptor; it does not classify the
rule again. Six leaf cases request the original token predicates. A patterned
literal delegates once with the original home-category policy and retains every
returned row, guard, duplicate, and position. Projection, prefix-unary,
prefix-operator, multi-literal nullary, and non-atomic shapes emit no atomic rows;
their existing dispatch paths remain responsible for them.

The same module owns the original unified prefix descriptor vocabulary, with
opaque token payloads instead of a dependency on Rust token quotation. The macro
adapter still supplies those quotations. The shared left-binding-power lookup
also preserves the first operator row satisfying the original label, result,
and source-category comparisons. The
[atomic descriptor model](../../formal/rocq/prattail_wpda_runtime/theories/AtomicPrefixDescriptorProjection.v)
proves callback order and row/field preservation. It does not cover the surrounding
multi-pass bucket driver or transition execution.

The surrounding [prefix-bucket driver](../../prattail/src/wpda_rule_analysis/prefix_bucket.rs)
is shared separately. It preserves the original schedule: cross-category
sources, first local classification pass, delayed atomic-row insertion, then
the second local classification pass. Global authored rules and indexed local
rules remain separate rosters; the latter can contain synthesized rules.
Classification is repeated at the original second-pass sites, not cached.
The existing lexical-compatibility checks retain their per-row short-circuit
order. The [driver projection model](../../formal/rocq/prattail_wpda_runtime/theories/OriginalPrefixBucketDriverProjection.v)
proves finite callback and descriptor correspondence. Rust transition emission
remains in the original backend and is outside this model's claim.

### Checked prefix observations

The FIRST (possible initial-token) and identifier workers expose
`TryFirstSetContext` and `TryIdentSummaryContext`; the bucket driver adds
`TryPrefixBucketContext`. Each observation returns `Result`, distinguishing a
successful absence, such as `Ok(None)`, from an error. The original public
interfaces forward through these same worker bodies using `Infallible`, Rust's
type with no possible error values. There is no second traversal implementation.

For example, when a non-atomic rule starts with a parameter, a successful binder
lookup may supply its leading category. Only `Ok(None)` consults the original
legacy-item fallback. An error returns immediately, without that fallback or
any later context observation. Similarly, the three purity scans remain
separate and short-circuit at their original sites; introducing checked reads
does not combine scans or cache repeated classifications.

All output remains local until the worker returns `Ok`. Failed calls return the
original error, not an empty FIRST set or partially constructed bucket map.
Effects inside a callback are not rolled back. Allocation and panic recovery
are separate concerns; this interface does not promise transactional callbacks
or introduce a new runtime fuel limit.

The [callback-failure model](../../formal/rocq/prattail_wpda_runtime/theories/PrefixCallbackFailure.v)
proves preservation under all-successful callbacks and exact first-error
termination for response-sensitive continuations. It reuses the original
algorithm models rather than re-deriving FIRST or bucket construction. Its
Rust correspondence obligation is explicit: source review checks observation
order, and [failure-injection tests](../../macros/tests/support/prefix_fallible_context.rs)
exercise every reached callback position across all 23 context methods. They
compare complete successful outputs with the infallible wrappers, while the
existing original-behavior fixtures remain the independent baseline. These
checks do not establish installed-parser cutover, which requires its own
integration evidence.

### Owned prefix compilation

The [owned prefix context](../../prattail/src/wpda_rule_analysis/authored_prefix.rs)
feeds captured grammar data into that same checked driver. It keeps three
rosters separate: original authored occurrences for FIRST and identifier
analysis, normalized original occurrences for infix and binding-power analysis,
and category-local normalized or synthetic rules for indexed prefix branches.
Each rule carries its occurrence identity, so repeated references to one arena
handle do not overwrite precedence metadata or lose source positions.

The caller admits the whole operation before validation, staging, classification
and copying. The context checks source-store compatibility, occurrence mappings
and representable indices, and rejects unavailable retained observations. A
test's infallible admission callback is not a production resource policy.

[Neutral pattern constructors](../../prattail/src/wpda_rule_analysis/prefix_pattern.rs)
replace Rust quotations with typed payloads at the existing constructor sites.
They preserve quotation-key equality, not merely token-matching equivalence:
the guest `Custom(ref __k)` and native `Custom(__cat)` patterns stay distinct,
whereas the shared integer pattern stays identical across its original sites.
Bucket traversal follows the separate insertion-order roster; enum ordering
does not stand in for Rust quotation ordering. The
[key model](../../formal/rocq/prattail_wpda_runtime/theories/PrefixKeyObservation.v)
proves preservation of complete first payloads and ordered descriptor insertion
under equality-reflecting keys. Constructor differentials supply the concrete
quotation correspondence.

The [literal eligibility helper](../../prattail/src/wpda_rule_analysis/native_literal.rs)
is also shared with the macro backend. It retains the first name-identity
lookup, native presence, family lookup, label generation, and explicit-before-
default evaluation eligibility. Its [source model](../../formal/rocq/prattail_wpda_runtime/theories/NativeLiteralEligibility.v)
preserves this order. Prefix construction needs evaluation presence, not an
executable evaluator; decoder and evaluation provenance remain in the existing
Core token bindings. Neither a bucket nor a native-kind tag grants authority.

This artifact supplies ordered prefix descriptors. Transition execution, owned
engine metadata and installed-parser activation are separate consumers; producing
the artifact does not by itself demonstrate parsing through the original walker.

### Native literals, identifiers, and guest modes

The shared [native-literal worker](../../prattail/src/wpda_rule_analysis/native_first.rs)
preserves the original category and declaration lookups. Native-type absence is
different from a present type classified as `Other`. Built-in native families
are selected directly; a custom family additionally requires the first eligible
authored literal declaration with an evaluation body. Runtime adapters must not
infer these observations from a normalized carrier or a generated token name.
The macro adapter retains the original Rust quotations and evaluation payloads.
The [native projection model](../../formal/rocq/prattail_wpda_runtime/theories/NativeFirstDescriptorProjection.v)
covers lookup short-circuiting, ordered pattern/guard construction, and the
distinct home-category and FIRST-set integer policies. It does not prove that a
runtime decoder implements an arbitrary native carrier.

`NativeKind` itself and its original ordered promotion tables live in
[`grammar-core`](../../grammar-core/src/native_kind.rs); AST re-exports that
same enum. The core classifier accepts an already observed last path-segment
spelling, not Rust source. AST retains the original shallow `syn::Type` access
through the `NativeKindFromSynType` extension trait. Rust callers of
`NativeKind::from_syn_type` import both identifiers from `mettail_ast::language`.
No AST dependency, type parser, or new promotion algorithm enters the core.
The [native-kind projection model](../../formal/rocq/prattail_wpda_runtime/theories/NativeKindProjection.v)
preserves the original classifier, tables, and queue behavior; it does not prove
that the tables' numeric embeddings or runtime decoder implementations are valid.

The original [literal-name selector](../../grammar-core/src/literal_name.rs)
also uses the shared native-kind table. It inspects only the first category
equal to the original literal name, even if that category has no native type.
A standard token variant is constructed with the original literal occurrence's
span; otherwise the original name is cloned. The AST keeps those constructors,
its surrounding declaration validation, and its token metadata moves. The
[literal-name model](../../formal/rocq/prattail_wpda_runtime/theories/LiteralNameProjection.v)
preserves this lazy lookup and constructor schedule without assuming that name
equality is spelling equality or defining a new runtime carrier policy.

Constructor labels use a different existing classification:
[`NativeType`](../../grammar-core/src/native_type.rs) retains all 25 original
code-generation variants, including collection wrappers and `Other(String)`.
It is not a replacement for `NativeKind`. The macro keeps its shallow
`syn::Type` probes through `NativeTypeFromSynType`; the shared core receives
their observations rather than parsing or reconstructing Rust types.

The shared [label helpers](../../grammar-core/src/constructor_labels.rs) keep
the byte-vector probe first. A byte-vector result selects `BytesLit` without
calling native classification. Otherwise the original integer test and native
match select the label, including the ordered `HashSetLit` and `PathMapLit`
opaque-name cases. The selected constructor is called once. Variable labels
use the first Unicode scalar's full uppercase expansion, followed by `Var`;
they do not truncate that expansion to one byte or character. For example,
`ßuffix` produces `SSVar`.

The observation-based entrypoint distinguishes `ExactNativeType` from
`CanonicalOpaque`. Exact observations enter the same original native match;
the existing macro API is a wrapper around that entrypoint. A canonical
external carrier exposes no Rust wrapper spelling, so its positive opaque
observation selects the generic `Lit` constructor without inventing an
`Other` string or inspecting its registry identifier. Opaque is not a synonym
for a missing observation. The byte-vector probe still precedes and can skip
either observation, and the selected constructor retains its result or error.

The [opaque-label refinement model](../../formal/rocq/prattail_wpda_runtime/theories/CanonicalOpaqueLabelProjection.v)
proves exact preservation for the existing native path and only label/outcome
equivalence between opaque input and genuinely generic `Other` cases.
`HashSetLit` and `PathMapLit` remain distinct.

`try_generate_literal_label_observed` adds typed callback failure to that same
selector. Its byte probe, native observation, and constructor each return a
`Result`; the first error returns immediately without invoking later callbacks.
For example, a true byte probe still constructs `BytesLit` when native metadata
is unavailable, because the native callback is never reached. A false byte probe
requires a successful native observation; unavailable data must not be converted
to `CanonicalOpaque`. The total APIs forward through infallible wrappers, so
their generic return value remains unchanged even when it is itself a `Result`.
The [fallible-label model](../../formal/rocq/prattail_wpda_runtime/theories/FallibleConstructorLabelProjection.v)
proves the callback order, exact error propagation, and preservation of the
existing state, result, and trace for total observations. These interface laws
do not establish decoder equivalence or installed-parser integration.

Each retained category carries four independent `SourceObservation` fields:
the source data-role predicate, the byte-vector predicate, the optional literal-native observation, and the
optional native collection element. `Unavailable` differs from `Known(None)`.
The macro captures the existing source probes directly, including the original
clone-returning element probe; the temporary identifiers live through the same
name-equality capture worker. No rendered native type is reparsed.

The canonical schema retains scalar widths before carrier lowering erases them.
An external carrier has a positive opaque observation regardless of its registry
identifier. A collection retains its current renamed key category as the first
element, not a map's value category; its native-label probes are unavailable.
An absent carrier supplies known absence. Capture visits a known-present element
immediately after its category name, using the existing typed name resolver and
store validation. Original rule-root positions and final declaration bindings
are unchanged, although additional name nodes can change arena indices.

Runtime header admission prepays four shallow-observation work units per
category and the exact extra element-root count before building the roster.
An `Other` payload uses the existing string-copy gate; name payloads are charged
once by ordinary capture. These are logical content bounds, not physical memory
or instruction counts. The
[retained-observation model](../../formal/rocq/prattail_wpda_runtime/theories/AuthoredNativeObservationsProjection.v)
composes the existing capture, mapping and admission laws. Source tests check
original probe parity, renamed keys, exact wire fields and version rejection.
This transport is input to the shared derivation, not proof that installed
runtime parsing has already switched to that derivation.

The [constructor-label model](../../formal/rocq/prattail_wpda_runtime/theories/ConstructorLabelProjection.v)
preserves the lazy observation and constructor schedule. Its scope is label
selection, not decoder equivalence, serialized native metadata, allocation
failure, or arbitrary callback correctness. The
[original-behavior fixtures](../../macros/tests/support/constructor_label_baselines.rs)
check the actual macro helpers, including qualified types, unsupported shapes,
byte-vector argument gates, raw identifiers, and Unicode expansion.

The prefix worker also contains the original identifier summaries: whether a
category has a home variable reading, which categories have an identifier FIRST
contribution, and whether a source's identifier readings are variable-only.
The latter uses explicit category/rule frames and the original pure-projection
test; it is not unrestricted transitive delegation. The
[identifier projection model](../../formal/rocq/prattail_wpda_runtime/theories/OriginalIdentSummaryProjection.v)
preserves that existing decision procedure, including its ordered legacy-item
reads and cycle handling. This is not a new justification for parse pruning.

A same-category leading rule must pass the purity check before cycle handling.
For example, an identifier-led infix rule has structure beyond its variable operand.
Its projection remains available when the leading category admits identifiers.
A pure self projection reuses the visited-category check.
A category without an identifier entry does not create structural identifier evidence.
The shared classifier supplies both generated prefix buckets and owned runtime descriptors.

The [structural identifier property map](../../formal/rocq/prattail_wpda_runtime/property-maps/StructuralIdentifierRoutes.json)
connects three local branch laws to arbitrary-category implementation properties.
The properties cover pure self and mutual cycles, structural tails, transitive sources, and categories without identifier entries.
Existing source-projection laws retain ordered observations and failure behavior.
The [pre-implementation receipt](../../formal/rocq/prattail_wpda_runtime/evidence/20261113-ident-structural-r1/proof-before-rust.json)
records compilation and the independent kernel check before the Rust change.

The shared [guest-mode worker](../../prattail/src/wpda_rule_analysis/guest.rs)
selects the first matching opener token, then its pushed mode, then that mode's
tokens which push the same mode. A missing push on the first matching opener
does not cause a search for a later duplicate. Returned opener names retain
order and duplicates. Token-name matching, mode-name equality, and output-name
rendering remain distinct operations, as captured by the
[guest projection model](../../formal/rocq/prattail_wpda_runtime/theories/GuestModeDescriptorProjection.v).
For example, identical rendered mode names cannot substitute for source name
equality. An owned adapter must retain that equality rather than strip
qualifiers from lowered lexer names.

## Owned descriptor assembly

[`OwnedWpdaDescriptors`](../../prattail/src/wpda_rule_analysis/authored_descriptors.rs)
owns the synthesized source store and the original derivation outputs together.
This prevents the transition adapter from inventing a second classification or
normalization procedure. Raw source occurrences, normalized source occurrences,
and category-local synthetic rule coordinates are distinct; duplicate source
occurrences retain their own positions.

The assembly calls the existing binding-power, label-index, prefix, grouping,
traversal, collection, factoring, mixfix, and Parikh workers. Parikh analysis
computes token-class requirements using the original fixed-point loops; it does
not replace recognition. The occurrence reader can borrow a rule handle by
value or by reference while forwarding the same source observations.

The caller admits the complete finite helper domain before validation, copying,
or derivation. A failed source observation or descriptor encoding returns an
error without publishing a partial artifact. This logical work-admission
interface does not itself supply the installed compiler's finite budget, nor
does it promise recovery from physical allocator failure.

The original factoring switches retain their relationship: mixfix factoring is
active only when both prefix factoring and mixfix cohorts are enabled. Numeric
cast participation is a checked source observation, not a guess from lowered
reduction metadata. Missing observations cannot be replaced with `false`.

The [owned cast adapter](../../prattail/src/wpda_rule_analysis/authored_cast.rs)
calls the original cast-participation worker. Source body presence and an
explicit `Fold` annotation are retained separately; a later lowering default
does not create a source annotation. Native lookup by retained name identity
is distinct from the original lookup through a newly constructed identifier.
The latter remains an explicit checked producer callback, not an inferred
spelling comparison. An object-category election with tied maximum counts
returns an error; a unique maximum agrees with the original election.
The [cast observation model](../../formal/rocq/prattail_wpda_runtime/theories/CastSourceObservation.v)
specifies this observation order and refusal boundary. It does not establish
the producer callback's source correspondence or implement numeric evaluation.

Factoring allocates synthetic spine identifiers at the original allocation
sites using checked addition. An unrepresentable identifier records a hard
refusal and cannot publish a wrapped identifier or a partial parser image.
The original later callbacks and recovery ceilings remain in effect. The
[ordinal model](../../formal/rocq/prattail_wpda_runtime/theories/FactoringOrdinalAdmission.v)
proves exact representable allocation and refusal without counter advancement.

The [traversal marker model](../../formal/rocq/prattail_wpda_runtime/theories/TraversalMarkerProjection.v)
connects optional-before-binder marker allocation to dense identifiers and
last-write coordinate lookup. The
[collection assembly model](../../formal/rocq/prattail_wpda_runtime/theories/CollectionAssemblyProjection.v)
distinguishes delayed duplicate-key conflicts from immediate callback failure:
after a conflict, original descriptor discovery continues, but no conflicting
table is published. The
[factoring emission model](../../formal/rocq/prattail_wpda_runtime/theories/FactoringEmissionData.v)
preserves the pure descriptor writes extracted from the original interleaved
Rust quotation loop. These models cover the stated interfaces, not an entire
generated parser.

Descriptor assembly does not establish runtime parser cutover. Actual fork
ordinals must still come from the original transition-emission schedule; a
grammar rule index is not a branch ordinal. The owned image must subsequently
use the existing WPDA walker and installed-language entrypoint. No independent
recognizer or textual reconstruction is part of this artifact.

### Borrowed walker descriptors and term categories

The existing `CollectionSpec` and `FrameCtx` records borrow their delimiter
strings from the grammar owner. Generated engines retain static literal
storage; owned engines can return views of their immutable descriptor storage.
`GeneratedCollectionSpec::as_borrowed` projects every field without copying or
interning strings. Wrapper-rule slices, cast keywords, and collection separators
likewise borrow from the engine. These lifetime changes do not alter transition
decisions, delimiter precedence, or the innermost-frame lookup.

After an action produces a term, `SemanticBuilder::top_term` borrows the last
main-stack payload and its stored debug tag. It does not clone, consume, search
below a non-term, or enter an optional scope. `WpdaEngine::term_category` defaults
to the original type-name lookup, preserving generated-engine behavior. An
engine whose categories share one Rust carrier can instead inspect that
carrier's explicit category index; a debug tag is not category evidence.

Both existing walker observation sites retain their order: execute the action,
check its result, observe the output category, then consume the result. The
[category-observation model](../../formal/rocq/prattail_wpda_runtime/theories/TermCategoryObservation.v)
proves static-default equivalence including lookup state, and conditional
carrier-index observation without guessing from tags. Rust tests exercise both
actual walker sites and verify exact payload borrows. These interface laws do
not establish the complete owned engine or installed-language integration.

## Verification boundaries

The Rocq models separate obligations rather than treating an interface test as
an end-to-end proof:

- [Store projection](../../formal/rocq/prattail_wpda_runtime/theories/AuthoredRuleStoreProjection.v)
  specifies typed postorder references and owned-reader observations.
- [Capture projection](../../formal/rocq/prattail_wpda_runtime/theories/AuthoredRuleCaptureProjection.v)
  specifies the shared worklist, identity reuse, root order, and failure boundary.
- [Transport projection](../../formal/rocq/prattail_wpda_runtime/theories/AuthoredRuleTransportProjection.v)
  specifies owner association, field forwarding, and exact-format commitments.
- [Runtime admission](../../formal/rocq/prattail_wpda_runtime/theories/AuthoredRuntimeCaptureAdmission.v)
  derives logical-size bounds using the existing work-budget and capture models.
- [Schema context projection](../../formal/rocq/prattail_wpda_runtime/theories/SchemaAuthoredContextProjection.v)
  preserves runtime default-key equivalence while distinguishing it from the
  macro adapter's raw optional-field contract.
- [Extended capture composition](../../formal/rocq/prattail_wpda_runtime/theories/AuthoredExtendedCaptureComposition.v)
  checks the same finite-run controller with both arrow children and the
  multi-binder child retained. Ordered declaration-name roots use that same
  capture run and name table. Concrete adapters must separately establish their
  correspondence to those source observations.
- [Declaration binding](../../formal/rocq/prattail_wpda_runtime/theories/AuthoredDeclarationBindingProjection.v)
  separates immutable source rows from write-once final-ID association and
  checks complete token-roster coverage before publication. It does not infer
  the provenance of an arbitrary supplied ID.
- [Declaration reader](../../formal/rocq/prattail_wpda_runtime/theories/AuthoredDeclarationReaderProjection.v)
  composes existing validation results with ordered rule checks, original
  census/native/guest worker substitution, source-position lookup, and the
  macro-only category-role producer relation. The source-role model above
  separates this relation from DDL variable authority. Neither model reproves the Core validator or
  establish runtime resource admission. The [reader tests](../../prattail/src/wpda_rule_analysis/authored_declarations/tests.rs)
  exercise these boundaries with validated fixtures, nonidentity final token
  bindings, duplicate source rows, raw names, and rejection cases.

Concrete source-adapter tests remain necessary to connect each frontend to these
models. These proofs do not establish hash injectivity, arbitrary callback
lawfulness, physical allocator behavior, or completeness of the original parser.
