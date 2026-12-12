# Explicit rewrite families

An endpoint-only rewrite family describes a child transition inside a fixed constructor context.
The shared checker converts this declaration into an edit plan for existing rewrite premises.
It does not execute transitions or construct a second syntax tree.
This document also specifies the M1 extension for named rewrite graphs, first-class derivations, transformers, and generic typed contexts.
[Implemented named graphs, typed equations and graph steps](#implemented-named-graphs-typed-equations-and-graph-steps) gives the implemented part of that extension.

![Rewrite-family checking and publication](rewrite-families.svg)

## Proposed named rewrite sort

Status: partly implemented.
Module text, the primary DDL, the `language!` macro and canonical data accept the header `Rewrites R(Proc)`.
The installed kernel executes the `Fst`, `Snd`, `Body` and `Scope` rules below over a named graph.
[Status of each form](#status-of-each-form) gives the evidence.
The implementation also accepts the parameterized spelling documented below.

A language declares its process category and rewrite-sort name once.
The rewrite sort describes directed steps between processes in that category.
For example, `R` names the rewrite sort over `Proc`.
The source projection `s` and target projection `t` both return a `Proc`.

The proposed DDL block header makes that declaration explicit:

```text
Rewrites R(Proc) {
  Scope(f:[Name -> R]):
    (New ^x.(s (f x))) ~> (New ^x.(t (f x)));
}
```

Here, `R(Proc)` declares the name `R` and its process category.
Individual family types use the name `R` without a type argument.
The block contains rule declarations. The family `f` supplies rewrite witnesses indexed by bound names.
The constructor `New` binds a `Name` within a `Proc` body.
Both projections use the same bound name and preserve the enclosing binder.

The corresponding proposed `language!` spelling retains its existing rule header:

```text
rewrites R(Proc) {
  Scope . f:[Name -> R] |-
    (New ^x.(s (f x))) ~> (New ^x.(t (f x)));
}
```

The block header in these examples is implemented.
The installed kernel runs the `Scope` rule of these examples over a named graph (T33, T34).
The language supplies all category and constructor names.
Another language can select `P` or `Term` as its process category.
The implementation must not infer this role from a hardcoded name.
Function domains remain independently typed, so a family can depend on names or processes while its endpoints remain processes.

The declaration resolver must check the following conditions:

- The selected process category exists in the composed language signature.
- Each rewrite-sort name has one unambiguous endpoint-sort declaration in its scope.
- The resolver rejects rewrite-sort names that collide with ordinary category names or conflicting declarations.
- Each family endpoint has its declaration's endpoint sort.
- Every rule in the named block has both endpoints in the declared endpoint sort.
- For endpoint-only family uses, both projections preserve the same family, ordered lexical arguments, and surrounding constructor context.
- Existing blocks without this declaration retain their current interpretation.

For endpoint-only family uses, the resolver supplies the existing explicit family descriptor together with the exact named graph.
For this example, the endpoint-checking descriptor is `["arrow", "Name", ["rewrite", "Proc"]]`.
The descriptor alone does not retain the graph identity.
The named family plan retains that identity separately.
The shared checker then performs its existing normalization into transition premises.
The diagram above describes those existing downstream checks.
The endpoint-only fragment reuses the existing parser generator and transition engine.
First-class rewrite values have the additional contract below.

The existing normalization, lexical binding, freshness, premise ordering, atomic publication, and root-projection proofs remain applicable.
Before implementation, declaration resolution needs proofs for unique carrier selection, collision refusal, exact descriptor conversion, and unchanged legacy declarations.
The proofs must establish the declared endpoint sort for both endpoints of every rule in the named block.
Property tests must exercise these laws through the macro, module, generated DDL, and canonical adapters.
The implementation must preserve the existing rejection of unsupported executable types.

This proposal follows Mike's distinguished process and rewrite sorts.
The broader definition in Williams and Stay permits a graph for each sort, while its process-calculus example uses one graph over processes.
See [Native Type Theory, Definition 3 and Example 5](https://doi.org/10.4204/EPTCS.372.9).
The parameterized implementation therefore has a general mathematical interpretation, but Mike's interface does not need repeated endpoint parameters.

### Mike's context rules

The proposal must express all four context rules in Mike's report.
In the lambda language, `App` takes two `P` terms and returns a `P` term.
`Lam` takes a `[P -> P]` body and returns a `P` term.

```text
Rewrites R(P) {
  Fst(r:R, q:P):
    (App (s r) q) ~> (App (t r) q);
  Snd(p:P, r:R):
    (App p (s r)) ~> (App p (t r));
  Body(f:[P -> R]):
    (Lam ^x.(s (f x))) ~> (Lam ^x.(t (f x)));
}
```

In the separate pi language, `New` takes an `[N -> P]` body and returns a `P` term.

```text
Rewrites R(P) {
  Scope(f:[N -> R]):
    (New ^x.(s (f x))) ~> (New ^x.(t (f x)));
}
```

These constructor names are examples, not reserved names.
The macro form uses `rewrites R(P)` with its existing rule headers.
For example, the headers are `Body . f:[P -> R] |-` and `Scope . f:[N -> R] |-`.
The source and target expressions remain the same.

The first two rules use a rewrite with no family argument.
The `Body` family has a process argument, while the `Scope` family has a name argument.
Every source and target remains a process.

| Proposed context type | Existing canonical descriptor |
|---|---|
| `R` | `["rewrite", "P"]` |
| `[P -> R]` | `["arrow", "P", ["rewrite", "P"]]` |
| `[N -> R]` | `["arrow", "N", ["rewrite", "P"]]` |

The application `f x` denotes a child transition within the lexical scope of `x`.
Both endpoints can depend on `x`.
The premise must match the actual source body in that scope.
The result must replace that body with the corresponding target under the same binder.
A transition in an unrelated subterm cannot satisfy this premise.
The `Fst` rule preserves the right argument, and the `Snd` rule preserves the left argument.

Acceptance requires these checks:

- Prove exact named resolution, collision refusal, unchanged legacy declarations, and process typing for both rule endpoints before implementation.
- Preserve the scoped child-transition premise during normalization.
- Compare all four rules with independently authored ordinary-premise rules through the macro, module, generated DDL, and canonical adapters.
- Generate category names, constructor names, binder names, and bodies that depend on binders.
- Check exact one-step results, unchanged siblings, and preserved binder dependencies.
- Reject incorrect argument types, mismatched lexical arguments, escaped binders, and non-process endpoints.
- Isolate each context rule and reject its step when only an unrelated subterm can make the required child transition.
- Test execution as well as parsing.

With both `Fst` and `Snd` installed, either rule can independently authorize its own step.
A negative check for `Fst` must not reject a valid `Snd` result.

The existing scoped-equivalence proofs support the normalization into ordinary transition premises.
These proofs do not establish a general higher-order evaluator or universal substitution laws.
The named declaration must reuse the existing checker and transition machinery.

### First-class rewrite transformers

Status: partly implemented.
Module text, the primary DDL and canonical data keep a field of type `[R -> R]`.
The `language!` macro stores it as `Arc<R>`, as [Stored transformer fields](#stored-transformer-fields) describes.
Installation refuses such a field while it has concrete syntax.
Transformer application, derivation equality and higher-graph execution remain proposed.
The four `Fst`, `Snd`, `Body`, and `Scope` examples above remain requirements.
Mike's additional example requires rewrite evidence that can occur in constructor fields and function types.

The named declaration `Rewrites R(Proc)` binds one process category and its rewrite sort.
Resolve this binding throughout the containing composed language before checking constructor signatures.
Thus, `Terms` can refer to `R` even when the named rewrite block occurs later.
Existing composition rules must reject conflicting bindings and ambiguous references.
Without a named declaration, an ordinary category named `R` retains its current meaning.

With this declaration, Mike's proposed constructor uses the existing bracketed arrow notation:

```text
MakeXForm . xform:[R -> R] |- "K" "<" xform ">" : RewriteTransformer;
```

The `language!` macro accepts this declaration inside `terms` and stores the field as `Arc<R>`.
Its signature is $`\mathsf{MakeXForm} : [R \to R] \to \mathsf{RewriteTransformer}`$.
Module text and the generated DDL keep that signature in the canonical value.
Installation refuses the field while it has concrete syntax.
`RewriteTransformer` remains a language-declared category.
The name `MakeXForm` and the presentation `K<...>` have no built-in behavior.

#### Rewrite evidence and endpoints

An `R` value denotes one directed rewrite derivation between processes in the declared process category.
Its source `s(r)` and target `t(r)` both have that category.
A context rule with child premises still supplies one parent step.
The proposal does not add identity edges or sequential composition of steps automatically.

The derivation retains its declared rule identity, typed arguments, and required premise evidence.
Open `R` variables are hypotheses in a typed lexical context.
A closed rewrite value requires a valid instance of an admitted rule, with every required premise satisfied.
A pair of process endpoints alone cannot construct rewrite evidence.
Constructors with a result of type `R` must therefore correspond to admitted rewrite rules.
An unrelated term constructor cannot manufacture an edge merely by declaring that result type.

Different derivations can have equal endpoints.
Preserve those derivations as distinct values unless applicable declared equations identify them.
Such equations must preserve both endpoints under the declared process equality.
Let $`P`$ denote the declared process category.
Let $`=_R`$ denote rewrite equality and $`=_P`$ denote process equality.

```math
r =_R r' \;\Longrightarrow\;
s(r) =_P s(r') \;\land\; t(r) =_P t(r').
```

Equations compare admitted derivations.
They cannot certify invalid derivations or remove the premise evidence required by a retained derivation.
Existing lexical renaming and function conversion retain their existing meanings.
Do not define rewrite equality as equality of endpoint pairs.
Do not use transient allocation identifiers or work counters as derivation identity.

Rewrite values are symbolic evidence, not execution receipts.
The existing [transition receipt](../../dovetail-runtime/src/semantic_transition_kernel.rs) records a checked execution and its accounting information.
The adapter proof must establish how an admitted derivation corresponds to that evidence.
Copying, storing, projecting, or substituting a rewrite value does not execute its represented process transition or grant host authority.

#### Function and constructor meaning

The type `[R -> R]` denotes an ordinary typed function from rewrite evidence to rewrite evidence.
It does not denote a rewrite whose endpoints are rewrites.
It also does not require the output rewrite to preserve the input rewrite's endpoints.
For example, the identity function returns its argument.
A function can also return a different valid rewrite using the declared rewrite constructors.

Use the existing abstraction and application operations.
For a body $`e`$ and an argument $`d`$, application uses capture-avoiding substitution:

```math
(\lambda r.e)(d) = e[d/r].
```

The argument and result both have type `R`.
Typing, lexical scope, and the language's declared equations govern the function body.
This proposal does not add a function-equality procedure or infer function behavior from its printed syntax.

`MakeXForm` stores this function as a constructor field.
Existing constructor matching exposes the field.
Ordinary typed application then applies the extracted function to an `R` argument.
Neither `MakeXForm` nor a `RewriteTransformer` value becomes callable automatically.
A language can declare an application operation for its wrapper using existing constructors and equations.

A context lift is one specific kind of rewrite transformer.
For a fixed process $`q`$, the function $`\lambda r.\mathsf{Fst}(r,q)`$ uses the declared `Fst` rewrite constructor.
Its endpoints satisfy:

```math
\begin{aligned}
s(\mathsf{Fst}(r,q)) &= \mathsf{App}(s(r),q), \\
t(\mathsf{Fst}(r,q)) &= \mathsf{App}(t(r),q).
\end{aligned}
```

These equations follow from that context rule.
The same-context requirement applies when a function claims to lift a context.
It is not an extra restriction on every function of type `[R -> R]`.
`Body` and `Scope` retain their existing pointwise meaning under the same lexical binder.
Their input functions have types `[P -> R]` and `[N -> R]` respectively.

#### Checked elaboration and compatibility

The resolver must distinguish stored values from the existing transition-family fragment before normalization.
A constructor parameter, such as `xform`, is an ordinary typed value.
An ordinary matched field in a rewrite rule also supplies a value binding.
A value binding permits repeated uses, endpoint projections, and application when its type is a function.
These uses do not turn its binding into a family.

A context variable introduced solely through the admitted paired `s` and `t` occurrences supplies a transition-family binding.
Reject conflicting binding roles and attempts to use an unbound transition-family witness as a stored value.
Ambiguous binding roles also require an explicit diagnostic.
A failed family check must never trigger a retry as an ordinary value.

Only the endpoint-only family fragment converts named types to the current family descriptors.
For example, its `R` converts to `["rewrite", "Proc"]`.
Its `[Name -> R]` converts to `["arrow", "Name", ["rewrite", "Proc"]]`.
An ordinary stored function instead retains the registered function type `["arrow", "R", "R"]`.
Erasing that function into a child-transition premise would discard its value and is invalid.

Keep `FamilyAsValue` for the current erasure-only checker.
Keep the family checker restrictions on paired occurrences, lexical arguments, typed contexts, and unsupported executable forms.
Preserve the existing explicit `Rewrite(P)` interface and ordinary blocks during named-syntax implementation.
The value path requires its own checked correspondence to the existing typed term machinery.
Its admission must not depend on exceptions from the family path.

#### Existing machinery and proof boundary

The [macro generator](../../macros/src/gen/types/enums.rs) already supplies `Lam`, `MLam`, `Apply`, and `MApply` variants for admitted category/domain pairs.
The shared [eligibility calculation](../../macros/src/logic/common.rs) also controls related syntax and term operations.
Reuse that calculation, existing `Scope` fields, and existing capture-avoiding substitution.
Do not add a separate lambda representation or evaluator for rewrite transformers.

The [canonical core](../src/theory_rule.rs) already has registered `Function` sorts and typed `Abstraction` and `Substitution` nodes.
The [compiler](../../mettail-elab/src/theory_compile.rs) and [validator](../src/language_core.rs) already check domain and codomain correspondence.
Use these contracts for `[R -> R]` after the named graph and rewrite-evidence boundary are established.
The generated Rust type of an arrow field `f:[A -> B]` is `std::sync::Arc<B>`, where `B` is the generated enum of the codomain.
For a graph codomain, the macro declares a [graph carrier category](#stored-transformer-fields).
This storage does not establish execution of Mike's example.

The current family proofs establish the endpoint-only normalization into existing transition premises.
They do not establish first-class rewrite values, rewrite equality, or transformer application.
The [scope-instantiation proof](../../formal/rocq/rho_bridge/theories/MonikerScopeInstantiation.v) supplies a substitution component, not the complete new correspondence proof.
No new parser generator or replacement transition engine is proposed.

Represent admitted derivation syntax through existing typed constructor, abstraction, and substitution carriers, together with checked rule metadata.
Keep execution receipts separate.
Prove this representation correspondence before implementation without adding a separate witness evaluator.

Before implementation, verify the following obligations and extract their invariants into implementation properties.
Compile each required proof and run an independent kernel check before the corresponding source change.
Use the existing macro, module, generated DDL, and canonical adapters for the relevant source properties.

| Proof obligation | Required behavior properties |
|---|---|
| Named resolution and declaration order | Rename `P`, `N`, and `R`. Place the declaration before and after its uses. Check conflicts, process endpoints, and unchanged legacy declarations. |
| Rewrite introduction and exact evidence | Construct admitted base and premise-bearing derivations. Reject an endpoint pair, an unsatisfied premise, and an unrelated constructor returning `R`. |
| Derivation identity and projection | Preserve distinct derivations with equal endpoints. Check endpoint-compatible rewrite equations. Reject equations that bypass validity or required premises. |
| Typed abstraction, application, and storage | Store and extract an identity transformer. Apply it to a derivation. Test a `Fst` lift and capture-avoiding substitution under nested binders. |
| Family/value separation and atomic refusal | Preserve stored function types and repeated value projections. Normalize only the checked family fragment. Reject conflicting binding roles without partial publication or fallback. |
| Conservativity for the four context rules | Reuse independent ordinary-premise controls for `Fst`, `Snd`, `Body`, and `Scope`. Check scoped dependencies, unchanged siblings, and isolated unrelated-transition negatives. |

These checks concern the proposed extension.
They do not change the acceptance scope of the already tested endpoint-only family implementation.

## Integrated M1 implementation plan

Status: partly implemented, with implementation tracked in M1 tasks 11977–11983.
[Implemented named graphs, typed equations and graph steps](#implemented-named-graphs-typed-equations-and-graph-steps) gives the implemented forms.
The other forms of this plan remain proposed.
The existing endpoint-only implementation remains the compatibility baseline.
The plan includes all four context rules, stored transformers, nested rewrite graphs, and generic freshness derived from typing contexts.
Each task requires formal verification before Rust changes and behavioral properties for every applicable formal invariant.

### Primary DDL and shared frontend contract

The F1r3lang DDL is the primary application interface for this extension.
Every feature must work through the existing generated host parser and structural DDL lowerer.
The resulting canonical language passes through installation and the existing semantic kernel.
Macro tests alone cannot satisfy this requirement.

The macro, module, generated DDL, and canonical data interfaces share one checked graph, type, and lexical-context contract.
Their surface punctuation can differ, but their declarations must retain equivalent typed meanings and one-step behavior.
Full type transport includes constructor fields, equation contexts, and rewrite contexts.
Supporting arrows only in rewrite headers does not support Mike's stored transformer.

| Interface | Required integration |
|---|---|
| Primary F1r3lang DDL | Extend the existing generated grammar and structural lowering for named graphs, recursive field types, and typed equation contexts. Execute installed examples. |
| `language!` macro | Reuse the existing type generator, scopes, and term operations for the same declarations and behavior. |
| Module authoring | Preserve graph declarations, complete field types, contexts, and binding roles through composition and canonical encoding. |
| Canonical `language/3` data | Retain the same registered graph identities, recursive types, lexical dependencies, and evidence checks without source reparsing. |

No feature requires an opaque source block, a `Data` escape, or another parser.
The ordinary generated parser remains the host entrypoint.

### One declaration, explicit type aliases

The first declaration identifies the distinguished process category and its rewrite sort:

```text
Rewrites R(Proc) {
  ...
}
```

Here, `R` and `Rewrite(Proc)` name the same declared rewrite sort.
The explicit spelling does not create a graph implicitly.
The resolver must find exactly one matching graph declaration in the composed signature.
It must reject conflicting names, ambiguous aliases, and declaration cycles.
An ordinary category named `Rewrite` retains its existing meaning outside this declared graph interface.

Mike's transformer example therefore has these equivalent signatures:

```text
MakeXForm . xform:[R -> R] |-
  "K" "<" xform ">" : RewriteTransformer;

MakeXForm . xform:[Rewrite(Proc) -> Rewrite(Proc)] |-
  "K" "<" xform ">" : RewriteTransformer;
```

These are alternative spellings of one declaration, not two constructors to install together.
The brackets follow the existing MeTTaIL arrow notation.
The shared resolver establishes the graph binding before it checks either signature.
No constructor name or process-category spelling has special implementation behavior.

Module text, the primary DDL and the `language!` macro accept both spellings.
The composed schema resolves `Rewrite(Proc)` to `R`.
The macro stores an arrow field in the existing function carrier of its codomain, `std::sync::Arc<B>`.
The shared higher-order generation demand counts function fields, so a language needs no unrelated authored binder.
A stored graph field uses the [graph carrier category](#stored-transformer-fields).

### Explicit nested rewrite graphs

Declare another graph when rewrites themselves have declared transitions:

```text
Rewrites R2(R) {
  ...
}
```

Here, `R2` and `Rewrite(Rewrite(Proc))` denote the same declared sort.
Further finite levels use the same declaration and resolution rules.
Every level must trace to the distinguished process graph through an acyclic declaration chain.
The source and target of an `R2` derivation are valid `R` derivations.
They are not process terms and cannot enter the process graph through an implicit conversion.

The proposed contract is an explicitly declared directed graph on valid derivations.
For example, assume the language declares `Mark : Proc -> Proc`:

```text
Rewrites R(Proc) {
  First(p:Proc): (Mark p) ~> p;
  Second(p:Proc): (Mark p) ~> p;
}

Rewrites R2(R) {
  Prefer(p:Proc): (First p) ~> (Second p);
}
```

`First` and `Second` denote distinct checked derivation constructors tied to the two admitted rules.
`Prefer` supplies a declared transition between those derivations.
Its execution must preserve valid evidence at both endpoints.
The same kernel checks and executes the selected graph.

A function of type `[R -> R]` remains different from an `R2` derivation.
Storing or applying the function does not create a transition between its argument and result.
The language must declare that transition when it needs one.

One semantic choice remains explicit in this proposal.
Mike has not specified whether nested rewrites must connect only parallel derivations.
Parallel derivations have equal process sources and equal process targets.
The recommended M1 contract permits a declared directed edge between valid derivations without inferring this additional restriction.
A parallel-only coherence contract would require an explicit boundary law.

This recommendation follows the internal-graph presentation in [Native Type Theory, Definition 3](https://arxiv.org/html/2102.04672).
The paper distinguishes basic edges from paths with composition.
The nested declaration does not automatically add identities, composition, inverses, interchange, or globularity laws.
Here, globularity would require a higher edge to preserve the lower source and target boundaries.
Any such law must be declared and checked before the implementation uses it.

### Typing contexts establish freshness

Freshness is a general lexical-context property for equations and directed rewrite rules in any admitted language.
It does not require a named rewrite graph, scope extrusion, or a particular constructor.
The same property applies to ordinary terms, collections, stored functions, derivation values, and every declared rewrite level.

A context records the lexical dependencies permitted for each binding.
Matching and substitution must check those dependencies in actual values, including captured environments and retained premise evidence.
Weakening extends a context with a fresh binder without adding that binder to an existing value's permitted dependencies.
A newly introduced binder therefore cannot capture an ambient value.
The value can still contain other free names from its original context.

A type such as `p:Proc` does not establish freshness without these scope checks.
The absence of the spelling `x` from a source expression does not establish freshness either.
Endpoint projections can omit dependencies that remain in a derivation's premise evidence.
Check the complete retained evidence when admitting a derivation under a new binder.
Retain explicit checks or refuse admission when the representation cannot establish the required dependency fact.
Do not assume that an opaque payload has no free dependencies.

Mike's scope-extrusion example uses an explicit typing context:

```text
Equations {
  ScopeExtrusion(p:Proc, q:[Name -> Proc]):
    (Par p (New q))
      == (New ^x.(Par p (eval q x)));
}
```

The corresponding macro form retains the existing typed equation header and `=`:

```text
ScopeExtrusion . p:Proc, q:[Name -> Proc] |-
  (Par p (New q)) = (New ^x.(Par p (eval q x)));
```

These examples specify the intended extension across the existing frontends.
The parameter `p` belongs to the ambient typing context.
The RHS introduces `x` as a fresh binder relative to that context.
The body `q` can depend on `x` through its typed application.
The parameter `p` can contain other free names.
The fresh binder cannot capture any free name in `p`.
The reverse equation direction must preserve the same restriction.

Freshness follows from lexical scope and capture-avoiding substitution, not from a textual name search.
The implementation must derive checked dependency evidence from the context.
Both equation directions and directed rewrite application must preserve that evidence.
The existing binder-float classifier must consume that evidence without losing its current side conditions.
The classifier of the macro path does so for the typed scope form, as [Binder float under a typing context](#binder-float-under-a-typing-context) describes.
Keep explicit freshness checks when the context does not prove the required condition.

The macro AST, module text, the generated DDL and the canonical equation compiler retain typed contexts.
The canonical compiler still needs a proved extension for an introduced RHS binder that has no existing context slot.
That compiler extension is part of batch MS3.
Reuse existing `Scope`, abstraction, application, and substitution operations.
Arrow syntax alone does not establish general higher-order matching or eta equality.

### Composition requirements

These features form one extension with shared resolution, typing, and scope rules.
Each later feature must preserve the earlier feature's evidence and lexical dependencies.

| Composition | Required behavior |
|---|---|
| Scoped families and derivation values | Preserve the actual child premise, lexical arguments, and full derivation evidence under the binder. |
| Stored transformers and generic freshness | Preserve captured dependencies through constructor storage, extraction, and application. Fresh binders cannot capture stored values. |
| Nested graphs and generic freshness | Apply the same dependency checks to valid derivations at each level, including their retained premises. |
| Named aliases and legacy families | Resolve declared value aliases before value-type validation. Keep legacy family restrictions for unresolved markers and endpoint-only family bindings. Never retry a failed family as a value. |
| Equations and rewrite evidence | Preserve derivation validity and typed endpoints when admitted equations identify evidence values. |

Task 11983 must exercise these features together in one composed signature through the primary F1r3lang DDL.
The fixture must execute a scoped context rule, store and apply a transformer, and execute an explicitly declared higher rewrite.
It must also apply an equation whose context establishes freshness without an explicit annotation.
Independent controls must check exact one-step results, retained evidence, and captured dependencies.
Negative variants must reject capture, escaped premise dependencies, wrong graph levels, and unresolved aliases.
Equivalent macro, module, and canonical cases must preserve these results.
Separate feature examples remain useful controls, but cannot replace this composed execution.

### Formal verification before implementation

The integrated extension has a checked formal model. Its implementation remains in progress.
The existing endpoint-family proofs establish only their documented fragment.
They do not establish the new value types, generic freshness, stored transformers, or nested graphs.

Before any Rust implementation of this extension, verify one integrated syntax and semantics model.
Task 11977 owns this initial formal stage under parent task 11803.
The model must specify declaration resolution, typing, binding roles, elaboration, and operational meaning for all proposed features.
Prove the modeled frontend elaborations against independent source semantics and audited existing contracts.
This does not establish correspondence with unwritten Rust.
Verify each implementation refinement before its source changes.
Map every applicable invariant to a behavior property before implementation, then run those properties against the completed code.

The common dependency theorem must connect authored contexts to matching and reconstruction.
It must cover context extension, shadowing, weakening, substitution, both equation directions, and directed rule application.
It must also cover generated family premises, stored function environments, and complete derivation evidence at every declared level.
The composition proof must show that each feature preserves these laws when the features occur together.

Compile the complete proof dependency closure, inspect exported assumptions, and pass an independent proof-kernel check before implementation starts.
Record the exact model sources, assumptions, existing-code correspondences, and proof-to-property map in pgmcp.
Every applicable formal invariant must have an implementation behavior property.
The initial checkpoint requires all these proofs, not only a signature-resolution proof.

Resolve model failures in the design before implementing the affected behavior.
If implementation needs a semantic change, revise and verify the model before implementing that change.
Later implementation details require checked refinements before their source changes when the initial model does not already cover them.
Existing machinery and proofs remain the first reuse candidates within their established assumptions.

### Ordered tasks and acceptance

Task 9302 remains the active implementation task through its stable completion boundary.
The following tasks then execute in dependency order.
Carrier projection is not a semantic prerequisite for rewrite graphs, so the tracker does not add a false dependency.
M1 dependency edges accept `claimed_done`, as requested by the user.

| Task | Concrete result | Dependencies | Formal invariants and behavior properties |
|---|---|---|---|
| 11977 — Formal foundation and declarations | Verify the integrated model, then implement shared graph resolution and complete type transport | None | Complete composition and frontend correspondence, unique resolution, alias identity, declaration order, renaming, conflict and cycle refusal, legacy preservation |
| 11978 — Scoped context rules | Executable `Fst`, `Snd`, `Body`, and `Scope` | 11977 | Exact child premises, binder dependencies, unchanged siblings, one-step correspondence, unrelated-transition refusal |
| 11979 — Generic typed contexts | Context-derived freshness for equations and directed rules | 11977 | Weakening, substitution, capture avoidance, complete value dependencies, equation-direction safety, conditional-rule equivalence |
| 11980 — Derivation values | Checked introduction, endpoint operations, and evidence equality | 11977–11979 | Valid premise evidence, typed endpoints, derivation identity, compatible equations, family/value separation, no added authority |
| 11981 — Function fields | Typed storage, extraction, and application of `MakeXForm` | 11980 | Shared generation demand, field typing, captured environments, substitution, ordinary function controls |
| 11982 — Nested graphs | Actual `R2` execution and further finite levels | 11980, 11981 | Level typing, valid evidence, alias identity, cycle refusal, graph separation, unchanged process execution |
| 11983 — Integration | Composed execution through the primary DDL and equivalent frontend examples | 11978–11982 | Exact one-step behavior, complete evidence, captured dependencies, refusal parity, and equivalent admitted signatures across all four interfaces |

Each implementation task reuses existing proofs when their assumptions and source correspondence hold.
Changed proofs require compilation, exported assumption checks, and an independent kernel check before Rust changes.
Every applicable invariant must map to an implementation behavior property.
Proof results and test results remain separate evidence.
The implementation must pass the relevant example, negative, property, and integration tests.

The final checks include actual transformer application and nested rewrite execution.
Parsing examples or comparing final normal forms cannot replace one-step behavior checks.
Documentation must explain the implemented syntax, semantic boundaries, formal models, and property evidence under the pgmcp guidelines.
No replacement parser, evaluator, or language-specific rewrite handler is part of this plan.

## Implemented named graphs, typed equations and graph steps

Status: implemented for the forms that [Status of each form](#status-of-each-form) marks with tests.
The proposal sections above keep the forms that are not implemented.
This section gives the syntax, the data, the checks and the execution of the implemented forms.

### Terms of the implemented forms

| Term | Meaning |
| --- | --- |
| Module text | The `.module` source language that [`mettail_elab::parse`](../../mettail-elab/src/parse.rs) reads. |
| Primary DDL | The theory syntax inside a Rholang process. The generated Rholang grammar parses it. `DdlLowerPlan` lowers it to a wire value of the schema `mettail-ddl-ast/2`. |
| Canonical value | The `language/2` or `language/3` value that the elaborator writes. A theory that declares a rewrite graph gives `language/3`. |
| Rewrite graph | A sort that `Rewrites R(Proc) { … }` declares. `R` is its name and `Proc` is its endpoint. |
| Member | A rule of the block of a graph. Its canonical rewrite record has the field `"graph": "R"`. |
| Unnamed relation | The rules of the blocks `Rewrites { … }`. These rules are members of no graph. |
| Family binding | A context binding whose type is a graph, such as `r:R`. The rule uses it only through `(s r)` and `(t r)`. |
| Derivation constructor | The constructor that registration reserves for a member. It has the name of the rule, and its result sort is the graph. |
| Derivation value | A closed term of a graph sort, such as `(First t)` for a closed `Proc` term `t`. |
| Typed equation | An equation with a header `Name(x:T, …):`. The header gives the equation a name and a typing context. |
| Typing context | The ordered typed variables of a header. |
| Stored transformer | A term field of a function type over a graph, such as `xform:[R -> R]`. |
| Graph carrier category | The object category that the `language!` macro declares for a graph that a term field names. |

### Authoring flow

![Named graph and typed equation authoring: frontends, elaboration, schema, lowering and execution](rewrite-graph-authoring.svg)

The [diagram source](rewrite-graph-authoring.puml) is PlantUML.
Module text and the primary DDL reach one theory syntax tree.
The module parser reads module text directly.
The primary DDL goes through the generated Rholang grammar, the structural lowering and the wire decoder.
The elaborator checks the tree and writes one canonical value.
The composed schema resolves each `Rewrite(P)` alias to its graph.
Grammar and theory lowering then give a `LanguageCore` with graph sorts, member rosters and derivation constructors.
The installed language runs family premises and graph steps.
Each red box is a stage that can refuse the declaration.

### Status of each form

The labels T1 to T41 refer to the [tests of these forms](#tests-of-the-implemented-forms).

| Form | Module text and primary DDL | `language!` macro | Runtime | Tests |
| --- | --- | --- | --- | --- |
| Named graph `Rewrites R(Proc) { … }` | Parsed, decoded and elaborated to `rewrite_graphs` and the rule field `graph` | `rewrites R(Proc) { … }`; default execution leaves members out ([macro graphs](macro-rewrite-graphs.md)) | Members run in family premises and in graph steps | T12, T17, T20, T26–T31 |
| Context rules `Fst` and `Snd` over `r:R` | Elaborated as members | Declared as members | Executed by the installed kernel | T26–T31 |
| Context rules `Body` and `Scope` over `[P -> R]` and `[N -> R]` | Elaborated as members; a family type ends in the graph | Declared as members | Executed by the installed kernel through the [scope bridge](scope-bridge.md) | T33–T35, T38, T41 |
| Higher graph `Rewrites R2(R) { … }` | The elaborator admits it when the block of `R` precedes it; no test | Declarations admitted | No test executes a higher graph | T6 (macro declaration only) |
| Typed equation `Name(x:T, …): l == r;` | Name and typing context kept in the canonical record | Existing typed header `Name . x:T \|- l = r;` | The canonical equation compiler lowers the context | T14–T23 |
| Complete field and context types | The nine type forms below, in term fields and equation contexts | Existing type syntax | Admitted by the composed schema | T9, T10, T13, T21 |
| Binder field `^x.p:[A -> B]` | Kept with its complete scope type | Existing binder syntax | As before | T8, T21 |
| Rules with binders on installed terms | Unchanged | Unchanged | The [scope bridge](scope-bridge.md) opens installed scopes with fresh atoms, closes them, allocates right-side binders and applies stored scopes | T33–T40 |
| Stored transformer `xform:[R -> R]` | Kept as `["arrow", "R", "R"]` | Stored as `Arc<R>` in a graph carrier category | Installation refuses it with concrete syntax; application is proposed | T5–T7, T11, T20 |
| Derivation value `(First t)` | — | No derivation constructor | The installed adapter converts and reflects it at the graph sort | T24, T25 |
| One step of one graph | — | — | [`rho:mettail:flt:step`](../../docs/architecture/installed-flt-judgments.md#graph-step-endpoint) | T26–T32 |
| Freshness from a typing context | Context kept | Binder float of the typed scope form | Explicit premises remain for the other forms | T1–T3 |

Derivation equality, transformer application and higher-graph execution remain proposed.
[Current limits](#current-limits-of-the-implemented-forms) lists the refusals that tests fix.

### Module-text syntax

The productions below extend the existing module grammar.
`Ident` is an identifier token, and `ast` is the existing rule-side term syntax.
A type name can also be a keyword spelling, such as `Types`.

```ebnf
named-graph     = "Rewrites" , Ident , "(" , Ident , ")" , "{" , { rewrite-entry } , "}" ;
rewrite-decl    = Ident , [ "(" , [ binding-list ] , ")" ] , ":" ,
                  { "if" , Ident , "~>" , Ident , "then" } ,
                  ast , "~>" , ast , ";" ;
equation        = [ equation-header ] , { "if" , Ident , "#" , Ident , "then" } ,
                  ast , "==" , ast , ";" ;
equation-header = Ident , "(" , [ binding-list ] , ")" , ":" ;
binding-list    = typed-name , { "," , typed-name } , [ "," ] ;
typed-name      = Ident , ":" , type ;
term-binding    = "^" , Ident , "." , Ident , ":" , type
                | typed-name ;
type            = ( Ident
                  | "[" , type , "->" , type , "]"
                  | ( "HashBag" | "Set" | "List" | "Rewrite" ) , "(" , type , ")"
                  | ( "Map" | "PathMap" ) , "(" , type , "," , type , ")" ) ,
                  { "*" } ;
```

A `rewrite-entry` is a `rewrite-decl` or a projection declaration.
The elaborator refuses a projection inside a named graph.
The parser reads an equation header when the equation starts with an identifier and `(`.
An equation without a header keeps the legacy form.
In a term field and in an equation context, an unknown head `X(` at the top of the type is the error `UnknownCollection`.
An unknown head inside a type is a parse error.
A binder field needs a scope type `[A -> B]`.
In rule sides, `(s r)` and `(t r)` are the endpoints of a family binding `r`.
The form `(eval f a)` with two arguments is substitution in both frontends.
With one argument, `(eval f)` stays an ordinary S-expression.

The nine type forms have these canonical values:

| Source type | Canonical value |
| --- | --- |
| `A` | `"A"` |
| `[A -> B]` | `["arrow", "A", "B"]` |
| `A*` | `["multi", "A"]` |
| `HashBag(A)` | `["bag", "A"]` |
| `Set(A)` | `["set", "A"]` |
| `List(A)` | `["vec", "A"]` |
| `Map(A, B)` | `["map", "A", "B"]` |
| `PathMap(A, B)` | `["pathmap", "A", "B"]` |
| `Rewrite(A)` | `["rewrite", "A"]` |

The following module text declares one graph, a stored transformer, two unnamed rules and a typed equation.
Its module text and its DDL value give one canonical value, and the composed schema admits that value (T20).
Installation refuses `MakeXForm`, as [Current limits](#current-limits-of-the-implemented-forms) explains.

```text
Theory Composition() {
  Types { Proc; Name; noadmit RewriteTransformer; noadmit Job; }
  Terms {
    PZero . |- "0" : Proc;
    Mark . p:Proc |- "mark" "(" p ")" : Proc;
    App . p:Proc, q:Proc |- "app" "(" p "," q ")" : Proc;
    PPar . p:Proc, q:Proc |- "par" "(" p "," q ")" : Proc;
    PNew . ^x.p:[Name -> Proc] |- "new" x "." p : Proc;
    MakeXForm . xform:[R -> R] |- "K" "<" xform ">" : RewriteTransformer;
    IdSeed . |- "idseed" : RewriteTransformer;
    Run . k:RewriteTransformer, d:R |- "run" "(" k "," d ")" : Job;
    Ran . d:R |- "ran" "(" d ")" : Job;
  }
  Rewrites R(Proc) {
    First(p:Proc): (Mark p) ~> p;
    Fst(r:R, q:Proc): (App (s r) q) ~> (App (t r) q);
  }
  Rewrites {
    MkId: (IdSeed) ~> (MakeXForm ^r.r);
    ApplyXForm(xform:[R -> R], d:R): (Run (MakeXForm xform) d) ~> (Ran (eval xform d));
  }
  Equations {
    ScopeExtrusion(p:Proc, q:[Name -> Proc]):
      (PPar p (PNew q)) == (PNew ^x.(PPar p (eval q x)));
  }
}
```

The terms use `R` before its header.
A graph name in a field type or a typing context waits until the end of the theory call.
A category name must be declared before its use.

### Wire forms and canonical records

The wire decoder of the primary DDL accepts these forms:

| Source form | Wire value |
| --- | --- |
| `Rewrites R(Proc) { rules }` | `["rewrites-named", "R", "Proc", ["sequence", rule, …]]` |
| `Name(x:T, …): if a # b then l == r;` | `["equation-typed", "Name", ["sequence", ["rewrite-binding", "x", T], …], ["sequence", ["freshness", "a", "b"], …], l, r]` |
| `if a # b then l == r;` | `["equation", ["sequence", ["freshness", "a", "b"], …], l, r]` |
| Term field `x:T` | `["binding", "x", T]` |
| Binder field `^x.p:[D -> C]` with two category names | `["binder", "x", "p", "D", "C"]` |
| Binder field `^x.p:T` with another scope type | `["binder-typed", "x", "p", T]` |

`T` is a canonical type value or a legacy sort tag, such as `["sort-category", "Proc"]`.
A `binder-typed` value without a scope type is refused: "a binder field needs a scope type `[A -> B]`".
An `equation-typed` value with a wrong arity or a context entry other than `rewrite-binding` is refused (T15).

The elaborator writes each equation as one canonical record:

| Source | `name` | `context` | `premises` |
| --- | --- | --- | --- |
| Header with variables | The header name | `[["typed", x, T], …]` in declaration order | `[["fresh", a, b], …]` |
| Header with no variables, `Name():` | The header name | Absent | As above |
| No header | `Equation` followed by the element identity number, such as `Equation7` | Absent | As above |

A term field `x:T` becomes `["param", "x", T]`.
A binder field becomes `["binder", "x", "p", T]`, where `T` is the complete scope type.
For example, `ScopeExtrusion` above has this canonical record:

```json
{
  "context": [["typed", "p", "Proc"], ["typed", "q", ["arrow", "Name", "Proc"]]],
  "left": ["PPar", "p", ["PNew", "q"]],
  "name": "ScopeExtrusion",
  "premises": [],
  "right": ["PNew", ["^", "x", ["PPar", "p", ["eval", "q", "x"]]]]
}
```

The test of both DDL carriers (T23) also checks complete context types.
For `Scoped(f:[Name -> Rewrite(Proc)], s:HashBag(List(Proc)), t:Map(Name, Proc*), g:[R -> R]): if x # a then if y # b then (PPar a b) == (PPar b a);`, the record has these fields:

```json
{
  "context": [
    ["typed", "f", ["arrow", "Name", ["rewrite", "Proc"]]],
    ["typed", "s", ["bag", ["vec", "Proc"]]],
    ["typed", "t", ["map", "Name", ["multi", "Proc"]]],
    ["typed", "g", ["arrow", "R", "R"]]
  ],
  "left": ["PPar", "a", "b"],
  "name": "Scoped",
  "premises": [["fresh", "x", "a"], ["fresh", "y", "b"]],
  "right": ["PPar", "b", "a"]
}
```

### Elaboration checks

| Condition | Result | Test |
| --- | --- | --- |
| A binder field without a scope type, such as `^x.p:List(Proc)` | `Parse` in module text; wire refusal | T8 |
| A category used before the block that declares it | `UndeclaredCategory` | T9 |
| A field type whose base name is no category and no graph, such as `[Nope -> Proc]` or `List(List(Nope))` | `UndeclaredCategory` | T10 |
| A graph named in an equation context before its header | Accepted | T12 |
| A graph name that no block of the theory declares | `UndeclaredCategory` at the end of the theory call | T12 |
| A `Rewrite(P)` alias with no graph over `P` | The composed schema refuses the value | T13 |
| Two equations with one name in one theory | `RepeatLabel`: "equation `E` is declared twice in this theory" | T14 |
| Two joined theories that each add an equation with one name | `JoinCollision` | T18 |
| A malformed header, such as `Eq(x:P) x == y;` or `Eq(x:[P -> Q): x == y;` | `Parse` | T19 |
| A graph name that repeats a category or a graph | `RepeatLabel` | — |
| A graph endpoint that no preceding block declares | `UndeclaredCategory` | — |
| A projection inside a named graph | `Value` | — |

Composition keeps typed equations.
An imported theory keeps the declaration order of its equations.
An export rename, such as `Elem => Proc`, renames the categories in their contexts (T17).
Two theories that add distinct equation names over one shared base join, and the shared equation stays one element (T18).

### Graph membership and graph steps

Every rule belongs to exactly one relation: the unnamed relation or one named graph.
A premise of a rule runs one relation:

- A family premise whose registration names the graph `G` runs the members of `G`.
- A family premise that names no graph (a legacy family) runs the unnamed relation.
- An authored premise `S ~> T` runs the unnamed relation.

The elaborator refuses an unnamed rule that holds a named family.
A rule cannot hold both a family use and an authored premise.
The [graph selection](../../dovetail-runtime/src/semantic_transition_kernel/graph_selection.rs) of the kernel implements these rules.

The installed endpoint [`rho:mettail:flt:step`](../../docs/architecture/installed-flt-judgments.md#graph-step-endpoint) returns one step of one named graph.
Its request names the graph, for example `"R"`, and gives a term of the endpoint sort.
The reply lists every step of a member of that graph, each with its step receipt.
The graph sort selects the graph; the endpoint sort never selects it.
Thus two graphs over `Proc` give separate steps, and the unnamed relation gives no step.

For example, the [graph step tests](../../rholang-runtime/src/language_install/tests/graph_step.rs) install this theory:

```text
Rewrites R(Proc) {
  First(p:Proc): (Mark p) ~> p;
  Second(p:Proc): (Mark p) ~> p;
  Fst(r:R, q:Proc): (App (s r) q) ~> (App (t r) q);
  Snd(p:Proc, r:R): (App p (s r)) ~> (App p (t r));
}
Rewrites Q(Proc) {
  Peel(p:Proc): (Mark (Mark p)) ~> (Mark p);
}
Rewrites {
  Unnamed(p:Proc): (Mark p) ~> (App p p);
}
```

On `mark(0)`, the step of `R` gives `0` twice, one entry from `First` and one from `Second`.
The step of `Q` gives nothing, because `Peel` needs `mark(mark(p))`.
The unnamed rule gives `app(0,0)` through its own action, but no graph step gives it.

### Derivation values

Each member reserves one derivation constructor, as [Stored source registrations](#stored-source-registrations-and-semantic-images) describes.
M1 adds no concrete syntax for derivation values.
A derivation value is the S-expression of its rule label at the graph sort.
The [installed adapter](../../docs/architecture/installed-flt-judgments.md#installed-constructor-and-sort-bindings) converts `(First t)` at `R` and reflects it back.
It refuses that value at the endpoint `Proc`, and it refuses a `Proc` term at `R` (T24).
Ordinary syntax of the same language still converts (T25).
A graph step refuses a derivation value as its input, because its input sort is the endpoint (T27).

### Stored transformer fields

The `language!` macro declares a graph carrier category for each graph that a term field names.
The pass `LanguageDef::declare_graph_carrier_categories` runs after graph validation, alias normalization and family normalization.
The category admits variables and has no native or collection carrier.
A function field `f:[A -> B]` stores `std::sync::Arc<B>`, so `xform:[R -> R]` stores `Arc<R>`.
The pass declares no derivation constructor.
A language whose term fields name no graph keeps its categories (T6).

In the macro tests, the graph is `Steps` over `Proc`, and the field is `xform:[Steps -> Steps]`.
The function demand includes the pair `(Steps, Steps)`, although the language declares no binder (T7).
Before the carrier pass, field validation refuses the field, because the pair has no generated carrier.
After the pass, the field has its carrier.
The identity transformer `(MakeXForm ^r.r)` is stored as `Steps::LamSteps` over its bound variable (T5).
Two binder spellings give equal transformers.
A variable of the carrier parses: `K < r >` parses, and its display parses back (T4).

Module text and the primary DDL keep `xform:[R -> R]` as `["arrow", "R", "R"]`.
The composed schema admits it.
Installation refuses it, as the next section explains.

### Binder float under a typing context

The binder-float classifier of the macro path accepts the typed scope form of a float equation.
On one side the binder constructor `B` takes a variable `q`, as `B(q)`.
On the other side the same position holds `(eval q x)`, where `x` is the binder that this side introduces.
The typing context declares `q` with the scope type of `B`, for example `q:[Name -> Proc]` for `PNew . ^x.p:[Name -> Proc]`.

The side that introduces `x` makes `x` fresh with respect to the typing context.
Thus the context supplies `x # v` for each floated-past variable `v` that it declares.
It also supplies `x # ...rest` for a floated-past collection rest that it declares.
A floated-past variable that the context does not declare still needs its explicit premise (T3).
The collection form over a bag needs its rest covered by the context or by a premise (T2).
The lambda form `B(^x.P)` keeps its explicit premise, because `x` is bound on both sides (T1).
The classifier does not recognize the form for a binder that only the syntax items declare.

### Current limits of the implemented forms

- **A stored graph function with concrete syntax.** Installation refuses a term field of type `[R -> R]` that has concrete syntax, with the error kind `Resolution` (T11).
  Grammar lowering gives an arrow field the grammar category of its codomain, and a rewrite graph has no grammar category.
- **The display of a graph lambda.** The display `^r.{r}` of a stored graph lambda does not parse back (T5).
  The generated lambda syntax parses only at the primary category, and the lexer has the `^` token only when a term rule has a binder.
- **The right-hand binder of `ScopeExtrusion`.** A binder that only the right side introduces is a rule variable with `local_binder` set, and the image compiler accepts it.
  The installed kernel allocates a fresh atom for it and closes it into a stored scope ([scope bridge](scope-bridge.md)).
  An equation action that runs the reverse direction of `ScopeExtrusion` is not exercised; the composed fixture of batch 6 owns it.
  Theory validation refuses that direction's left side `(New ^x.(Par p (eval q x)))` as a non-linear variable, although the kernel matches the pattern ([scope bridge](scope-bridge.md)).
- **Multiple binders.** A scope of a `multiple` function sort fails closed on the installed route, because `^` and `eval` are unary.
  Application with several arguments goes with the stored transformer fields of batch 5.
- **Guest selectors under a binder.** Opening a scope fails closed when a guest selector names the opened binder.
- **Judgment route.** A judgment pattern `^x.p` does not match an installed scope.
- **Untested forms.** No test executes a higher graph such as `Rewrites R2(R)`.

### Tests of the implemented forms

| Label | Test | Location |
| --- | --- | --- |
| T1 | `lambda_form_float_keeps_its_explicit_premise_under_a_typing_context` | [binder float](../../ast/src/analysis/binder_float.rs) |
| T2 | `typed_scope_extrusion_over_the_bag_needs_its_rest_covered` | Same file |
| T3 | `typed_scope_float_is_accepted_exactly_when_its_freshness_is_covered` | Same file; property |
| T4 | `carrier_variables_parse_and_round_trip_display` | [graph transformer carrier](../../macros/tests/graph_transformer_carrier.rs) |
| T5 | `identity_transformer_is_stored_in_the_graph_carrier` | Same file |
| T6 | `carrier_pass_leaves_languages_without_stored_graphs_unchanged` | [function demand](../../macros/tests/support/function_demand.rs) |
| T7 | `sole_transformer_field_supplies_demand_before_carrier_registration` | Same file |
| T8 | `a_binder_field_needs_a_scope_type` | [typed value tests](../../mettail-elab/src/wire/typed_value_tests.rs) |
| T9 | `a_category_declared_after_its_term_stays_refused` | Same file |
| T10 | `a_field_type_that_names_no_category_and_no_graph_is_refused` | Same file |
| T11 | `a_graph_function_field_with_concrete_syntax_is_refused_at_installation` | Same file |
| T12 | `a_graph_named_in_an_equation_context_before_its_header_is_accepted` | Same file |
| T13 | `an_unresolved_rewrite_alias_is_refused_by_the_composed_schema` | Same file |
| T14 | `a_repeated_equation_name_is_refused` | Same file |
| T15 | `a_typed_equation_wire_with_a_malformed_context_is_refused` | Same file |
| T16 | `eval_with_two_arguments_is_substitution_in_both_frontends` | Same file |
| T17 | `imported_typed_equations_keep_their_order_and_follow_an_export_rename` | Same file |
| T18 | `independently_introduced_typed_equations_with_one_name_do_not_join` | Same file |
| T19 | `malformed_typed_equation_headers_in_module_text_are_parse_errors` | Same file |
| T20 | `mike_fixture_module_text_equals_its_ddl_value` | Same file |
| T21 | `module_text_and_ddl_wire_give_one_canonical_value_for_complete_types` | Same file; property, 64 cases |
| T22 | `typed_equation_with_a_category_context_lowers_to_a_language_core` | Same file |
| T23 | `typed_equation_contexts_reach_the_canonical_language_through_both_carriers` | [DDL context tests](../../rholang-runtime/src/ddl_ast/context_tests.rs) |
| T24 | `derivation_values_round_trip_at_their_graph_sort` | [optional grammar tests](../../rholang-runtime/src/installed_flt/optional_grammar_tests.rs); property, 32 cases |
| T25 | `registered_derivations_leave_ordinary_installed_syntax_available` | Same file |
| T26 | `graph_step_kernel_refuses_a_relation_sort_other_than_the_graph_endpoint` | [graph step tests](../../rholang-runtime/src/language_install/tests/graph_step.rs) |
| T27 | `graph_step_refuses_unknown_names_categories_and_wrong_levels` | Same file |
| T28 | `graph_step_rosters_agree_with_a_structural_oracle_and_with_the_rule_actions` | Same file; property, 48 cases |
| T29 | `unnamed_rewrites_and_other_graphs_stay_outside_a_graph_step` | Same file |
| T30 | `language_definitions_are_distinct_but_share_one_runtime` | [language installation](../../rholang-runtime/src/language_install.rs) |
| T31 | `graph_step_endpoint_returns_every_step_of_graph_r_and_no_unnamed_step` | [rewrite graph slice](../../rholang-runtime/tests/rewrite_graph_slice.rs) |
| T32 | `graph_step_results_round_trip_in_kernel_order_with_complete_receipts` | [receipt codec](../../rholang-runtime/src/semantic_wire/receipt.rs) |
| T33 | `scope_and_body_step_a_child_under_one_and_two_binders` | [scope bridge slice](../../rholang-runtime/tests/scope_bridge_slice.rs) |
| T34 | `the_graph_step_of_r_opens_the_scope_like_the_action` | Same file |
| T35 | `forward_extrusion_moves_the_sibling_without_capture` | Same file |
| T36 | `two_binders_in_one_rule_and_a_right_side_binder_are_closed_exactly` | Same file |
| T37 | `capture_and_escape_are_refused_and_their_controls_step` | Same file |
| T38 | `the_family_rule_equals_its_authored_twin_and_refuses_an_unrelated_child` | Same file |
| T39 | `generated_dependency_check_is_check_dependency_bound` | [scope bridge properties](../../dovetail-runtime/src/semantic_transition_kernel/tests/scope_bridge_properties.rs); property, 64 cases |
| T40 | `generated_stored_beta_is_moniker_instantiation` | Same file; property, 64 cases |
| T41 | `scope_and_body_families_pass_the_label_check` | [family label tests](../../mettail-elab/src/interp/family_label_tests.rs) |

The property tests use a generator and an independent oracle.
The contracts in [`formal/rocq/rewrite_extension/contracts/`](../../formal/rocq/rewrite_extension/contracts/) list, for each checked theorem, the tests that mirror it.
A row is `passed` only when its tests show the complete statement; a row whose tests show part of it stays `planned`.
`RewriteDdlLoweringTransport.json` lists T13, T20, T21, T23 and T31 for the DDL forms.
`RewriteModuleExtensionTransport.json` lists T13, T17, T18, T20, T21 and T22 for the module forms.
`RewriteGraphLevelClosure.json` lists T13, T28, T29 and T31 for graph membership and graph execution.
`RewriteRuleContextBoundary.json`, `RewriteScopedFamilyEvidence.json`, `RewriteCompiledContextP10Mapping.json` and `RewriteStoredFunctionSafety.json` list T33 to T40 and the other scope bridge tests for the rows that the bridge mirrors; the [property map](../../formal/rocq/rewrite_extension/property-maps/ScopeBridge.json) names each row.
The rows of `RewriteIntegratedExtension.json` list no test.
T4 to T7 show only the carrier that these rows need, and T1 to T3 mirror no contract row.

## Implemented endpoint-only baseline

The following sections describe the existing endpoint-family path.
Their restrictions do not define the proposed first-class value path.
A declared graph alias must resolve to an ordinary registered sort before value-type validation.
Unresolved legacy family markers retain their existing refusals, and failed family validation never triggers a value fallback.

### Current surface meaning

An explicit family has the type `Rewrite(P)` or an ordered function type that ends in `Rewrite(P)`.
Here, `P` denotes the endpoint category.
Function domains denote the types of lexical arguments.

```text
Body . f:[Name -> Rewrite(Proc)] |-
  (New ^x.(s (f x))) ~> (New ^x.(t (f x)));
```

The source projection `s` selects the child before its transition.
The target projection `t` selects the child after that transition.
Both projections must refer to the same declared family and the same ordered lexical arguments.
Each family must occur exactly once on each side.

The corresponding ordinary rule has fresh source and target metavariables.
The compiler appends the source type and the existing transition premise.
The target remains a derived premise variable.

```text
Body . child_source:Proc, | child_source ~> child_target |-
  (New ^x.child_source) ~> (New ^x.child_target);
```

The names in this example are explanatory.
The allocator selects names that do not collide with authored names or other generated names.
Existing runtime substitution, capture handling, and transition execution retain their contracts.

The canonical context decoder recognizes the same explicit family marker in rule-context data:

```text
["typed", "f", ["arrow", "Name", ["rewrite", "Proc"]]]
```

Each domain and the result must pass the existing ordinary type decoder.
Nested arrows and collections retain their complete canonical values.
The family marker is valid only at the terminal rewrite-context codomain.
Ordinary term types, equation contexts, and intrinsic output types retain their existing rules.
A category named `Rewrite` remains an ordinary category.

This syntax check does not establish executable support for every type.
The executable context decoder still rejects `multi`.
The generated live DDL transports complete context types.
The canonical compiler adapter normalizes families before ordinary context compilation.
[Runtime properties](../../dovetail-runtime/tests/rewrite_families.rs) compare canonical family execution with independently authored ordinary rules.

### Context transport

The elaborator stores each rewrite context type as a validated canonical value.
The type payload is private and has no mutable accessor.
Canonical encoding copies this payload exactly.
Ordinary term sorts and intrinsic output bindings retain their existing representation.

The existing `.module` parser accepts these context type forms:

| Source type | Canonical value |
|---|---|
| `A` | `"A"` |
| `[A -> B]` | `["arrow", "A", "B"]` |
| `A*` | `["multi", "A"]` |
| `HashBag(A)` | `["bag", "A"]` |
| `Set(A)` | `["set", "A"]` |
| `List(A)` | `["vec", "A"]` |
| `Map(A, B)` | `["map", "A", "B"]` |
| `PathMap(A, B)` | `["pathmap", "A", "B"]` |
| `Rewrite(A)` | `["rewrite", "A"]` |

Term fields and equation contexts use the same nine forms, as [Module-text syntax](#module-text-syntax) describes.
Ordinary constructors can nest without losing their complete arguments.
The family marker retains the terminal-codomain restriction described above.
Repeated postfix markers remain distinct.
For example, `[A -> B]*` differs from `[A -> B*]`.

The parser uses explicit frames and a value stack.
Each finish frame combines completed children in their original order.
The renderer also uses explicit frames and preserves constructor names, argument order, brackets, and postfix positions.
Neither operation requires recursive calls for nested types.

Context type names use the existing token spellings.
Thus, canonical names such as `Types`, `Data`, `Theory`, and `Nil` retain their names in this position.
The canonical identifier validator still rejects reserved Rust keywords.
Quoted strings and numeric literals cannot supply type names.
Bare `Rewrite`, `Map`, and `PathMap` remain category names.

The wire decoder accepts complete canonical context types and the existing shallow sort tags.
It accepts the same types in term fields and in typed equation contexts.
Legacy category, bag, set, and list payloads retain their exact canonical values and context order.
Intrinsic outputs still use the existing ordinary sort decoder.

Source and wire context types have a maximum depth of 256.
A category has depth one.
Each constructor adds one to its deepest child.
Tag strings and wire framing do not add type depth.

Wire depth admission runs before type validation.
If an input exceeds the depth limit and also has malformed types, the depth error takes precedence.
Direct canonical validation does not inherit this source and wire restriction.

### Shared checker

[`plan_rewrite_families`](../src/rewrite_family.rs) accepts borrowed node, name, and sort handles through `RewriteFamilyReader`.
It returns a complete `RewriteFamilyPlan` or one error.
The reader must describe immutable, finite, admitted source trees.
Repeated handles represent separate occurrences.

The checker first examines explicit family projections.
Their declarations supply the endpoint types, including when a projection occupies the root.
Other nodes use the existing constructor signature for type information.
The checker rejects disagreement with an expected type.

Matching unknown child types disable replacement throughout that child subtree.
Later constructor inference cannot enable replacement again.
The checker still compares the subtree and includes its names in the census.
An unknown child does not disable its typed siblings.
Only the root projection can use a declared family result without parent type evidence.

The paired traversal compares constructor positions and ordinary payloads.
It gives each paired binder a separate lexical identity.
Arguments resolve to the nearest active binder, including typed ambient inputs.
Arguments must be distinct and must include every binder introduced along the occurrence path.
Ambient inputs need not all occur in the argument list.

The checker preserves each unique binder spelling.
It renames repeated spellings only when no surviving authored variable position refers to that spelling.
This preserves existing typed-context aliases and premise references.
Ambiguous references cause refusal with both source locations.
The AST diagnostic also identifies the binder name and its index within the abstraction.

Computational metasyntax disables family replacement throughout its descendants.
This includes mapping, zipping, substitution, and indexed operations.
The traversal still examines their pattern operands for names and forbidden family uses.
Literal payloads and opaque guard data do not become pattern operands.

## Reader contract

| Observation | Required meaning |
|---|---|
| `kind` | Describe the original node without traversing its children. |
| `child_count`, `child_at` | Enumerate all pattern children in their original operand order. |
| `binder_at` | Enumerate abstraction binders in original order. |
| `variable_count`, `variable_at` | Enumerate additional variable reads and declarations in the node payload. |
| `same_header` | Compare node kinds and every non-child payload exactly. |
| `same_name`, `name_is` | Use the same identifier equality as the destination compiler. |
| `valid_sort` | Check the complete type against the authoritative signature. |
| `node_sort`, `child_sort` | Supply the existing constructor result and parameter types. |
| `abstraction_sorts` | Supply the declared binder domain and body codomain. |

`Variable` nodes expose their primary name through `kind`.
They have no pattern children or additional variable fields.
Application names are constructor labels unless an explicit family declaration identifies a projection operand.
Constructor labels enter the reserved-name census but do not count as variable references.

Additional variable observations include collection remainders, index variables, substitution variables, and map parameters.
The adapter separately supplies every structured premise read and declaration.
This includes transition targets, intrinsic outputs, and quantified parameters.
It also reserves every constructor label, including labels absent from the rule.

The checker obtains abstraction body types directly from `abstraction_sorts`.
It does not depend on a second abstraction interpretation in `child_sort`.
An adapter must preserve optional parameter distinctions and existing legacy declaration normalization.
The AST adapter collects the existing declaration leaves once per constructor.
Indexed access preserves declaration order, complete type handles, and optional flags.
Generated Rust field order does not determine semantic parameter order.

A native collection element must identify a complete declared category.
A qualified category path retains the existing lookup behavior.
Nested generic carriers and associated types provide no child-sort evidence through the existing shallow lookup.
The adapter preserves those ordinary subtrees and refuses family holes beneath them.
Map entries also require complete entry-sort evidence.

## Edit plan and publication

An occurrence number is the zero-based preorder position in the original pattern.
The left and right patterns have separate counters.
Every original pattern node counts, including nodes inside a replaced projection.
`subtree_end` is the exclusive occurrence number after that projection subtree.

An adapter can consume the original subtree before replacement.
Alternatively, it can replace the root and advance directly to `subtree_end`.
Both methods preserve all later edit positions.
Binder edits also identify the binder index within an abstraction.

The plan stores family results in declaration order.
Adapters remove explicit family declarations, preserve ordinary context entries, and append typed source inputs.
They preserve authored premises and append generated transition premises in declaration order.
Existing validation and runtime limits still apply to the normalized result.

An empty declaration roster returns an empty plan without reading either pattern.
Thus ordinary rules can retain different left and right sides.
Adapters must apply edits privately and publish only after the complete rule batch succeeds.

## Retained named-family evidence

The shared planner retains the checked source observations needed by both compiler adapters.
`RewriteFamilyDeclaration<N, S, G>` accepts an optional graph identity of type `G`.
The caller resolves and classifies the declaration before it selects the family path.
The planner copies the selected graph without inferring it from the endpoint sort or containing rule.
Legacy family declarations use `None`.

`NormalizedFamily<G>` retains the following fields in declaration order:

| Field | Meaning |
| --- | --- |
| `context_index` | Position in the original authored context. |
| `graph` | Exact graph selected by the existing role classifier, or `None` for a legacy family. |
| `source`, `target` | Fresh endpoint names allocated by the existing shared allocator. |
| `source_location`, `target_location` | Paired original projection locations, with side, preorder occurrence, and child path. |
| `scope` | Complete visible context followed by introduced binders in lexical order. |
| `arguments` | Checked argument origins in authored call order. |

A `BindingOrigin::Context` identifies an original context position.
A `BindingOrigin::Binder` identifies the abstraction occurrence on each side and its binder index.
Binder names can repeat in distinct scopes without identifying the same binding.
These coordinates describe the original source, before any generated binder rename.
The existing `BinderRename` entries use the same abstraction coordinates.

The scope and argument vectors serve different purposes.
The scope contains ambient declarations even when the family does not pass them as arguments.
The argument vector retains the exact call order and the selected lexical bindings.
For example, `f(y, x)` retains that order even when the enclosing binders introduce `x` before `y`.
A local `x` retains its binder origin when it shadows an ambient declaration with the same name.

Context positions must be unique within and across the ambient and family declaration lists.
The planner refuses a duplicate position with `DuplicateDeclaration` before traversal.
Its empty-family fast path still returns an empty plan without reading the source patterns.
Allocation failure, invalid context, or a late family refusal returns no partial plan.

The original complete types remain in the caller's `ClassifiedBinding` roster.
Adapters join that roster through `context_index` and retain the selected graph when they construct a named family declaration.
The shared planner does not allocate compiler slots or evidence constructors.
The macro and canonical adapters currently supply the legacy `None` value.
Their named-family integration remains a separate component requirement.

The [property map](../../formal/rocq/rewrite_extension/property-maps/NamedFamilyPlanning.json) records the applicable existing laws and exact behavior tests.
The [proof reuse record](../../formal/rocq/rewrite_extension/evidence/20261114-named-family-planning-r1/proof-reuse.json) checks unchanged formal sources before implementation.
Tests compare `Fst`, `Snd`, `Body`, and `Scope` plans with independent ordinary-premise normalization expectations.
Additional properties cover graph separation, declaration order, shadowing, repeated names, multiple binders, and refusal cases.
These checks cover shared planning. Adapter execution and runtime evidence checks retain their separate task owners.

## Source binding readers

The AST and canonical readers implement `RewriteBindingReader` for the existing shared classifier.
They preserve source traversal order and report child scopes and payload roles.
The classifier returns the original declaration, original type handle, selected role, and complete ordered occurrence list.
These reader implementations do not activate named-family normalization or change executable syntax admission.

| Source position | Matching behavior | Local scope |
| --- | --- | --- |
| Declared constructor child | Preserve the incoming matching position. | None. |
| Collection element or canonical product factor | Preserve the incoming matching position. | None. |
| Single or multiple abstraction body | Preserve the incoming matching position. | Ordered abstraction binders. |
| Map source | Read references without creating matched origins. | None. |
| Map body | Read references without creating matched origins. | Ordered map parameters. |
| Substitution, zip, indexed element, or unknown application child | Read references without creating matched origins. | None. |

The shared classifier suppresses matching inside endpoint projections and computational ancestors.
Only an unshadowed occurrence in a matching position on the left can supply a matched origin.
A matched named-graph value can have additional value, application, or projection uses.
An endpoint-only named family retains its exact graph identity.
A legacy family cannot become an ordinary value.

Collection remainder payloads supply matched origins on the left and references on the right.
Substitution variable payloads are references.
Map parameter payloads declare local binders and do not count as outer variable uses.
An AST indexed pattern references its collection and matches its index.
The index remains visible on the right. It does not create a body-local lexical scope.
The indexed element child does not create a matched origin for this classifier.
These observations do not add indexed-pattern execution support.

Canonical strings remain variables even when their spelling also names a constructor.
Canonical constructor applications use list heads.
The AST retains its existing distinction between declared constructor names and variable names.
Invalid child or payload lookups return errors. Missing binder lookups return no name.
Malformed canonical nodes fail through the existing decoder or shared reader checks.
A failure returns no partial classified roster and leaves the original source unchanged.

The [AST property map](../../formal/rocq/rewrite_extension/property-maps/SourceBindingReaderAst.json) connects the existing laws to actual-reader properties.
The [canonical property map](../../formal/rocq/rewrite_extension/property-maps/SourceBindingReaderCanonical.json) records the corresponding canonical checks.
The [proof reuse record](../../formal/rocq/rewrite_extension/evidence/20261114-binding-readers-r1/proof-reuse.json) records the formal source checks made before these implementations.
The properties compare complete occurrence lists, including side, preorder coordinate, payload index, and use kind.
They cover child-local shadowing, repeated uses, graph preservation, computational positions, source namespaces, and refusal cases.

## Original context preparation

The macro and canonical adapters prepare each original rewrite context before binding classification.
Each result retains the declaration name, original type, and original context position.
A separate field holds the complete normalized value type when one exists.
The classifier borrows the original type from this retained result.

| Original type position | Prepared interpretation |
| --- | --- |
| Declared graph name or arrow chain ending in that graph | Named candidate with the exact declared graph identity. |
| Graph inside a collection, map, refinement, multiplicity, or arrow domain | Ordinary candidate unless the complete arrow codomain ends in a graph. |
| Terminal legacy `Rewrite(P)` with one declared graph over `P` | Named candidate after alias resolution. |
| Terminal legacy `Rewrite(P)` without a declared graph over `P` | Legacy family with its complete ordered descriptor. |
| Terminal legacy `Rewrite(Vec(P))` or another structural result | Legacy family with its original structural result. |
| Ambiguous alias or unresolved alias inside an ordinary type | Error with no partial preparation result. |

For example, let graph `R` have endpoint `P` and graph `S` have endpoint `R`.
Then `[N -> Rewrite(P)]` prepares as `[N -> R]`, while `Rewrite(Rewrite(P))` prepares as `S`.
The original types remain available in both results.
`Vec(Rewrite(P))` prepares as `Vec(R)` and remains an ordinary candidate.
`[Rewrite(P) -> P]` prepares as `[R -> P]` and also remains ordinary.
Two graphs over `P` remain distinct when named explicitly. They make `Rewrite(P)` ambiguous.

Preparation does not select the final binding role.
The existing classifier recognizes a matched graph value as an ordinary value.
Endpoint-only uses select a family and retain the exact graph identity.
A context-only value escape fails. A failed family check never retries as an ordinary value.
The original context index remains a source coordinate, separate from any later compiled variable position.

Canonical `language/2` contexts use the existing legacy decoder.
They cannot gain declared-alias interpretation through this operation.
Canonical `language/3` contexts use the complete admitted registry and existing value-type normalization.
The canonical adapter retains the exact raw type and name from each three-field `typed` entry.
The macro adapter retains the complete `TypedParam`, including refinement metadata and unary path-map structure.
Macro ordinary-type admission remains the responsibility of the existing later checks.

These preparation operations supply the next normalization stage.
They do not change public rewrite admission or activate graph-qualified execution.
The preparation properties check complete output types, original declarations, source order, registry order, idempotence, and atomic refusal.
Properties also pass prepared declarations through both existing source readers and the shared classifier.
The formal basis uses existing graph-normalization and binding-role laws.
The [proof reuse record](../../formal/rocq/rewrite_extension/evidence/20261116-context-preparation-r1/proof-reuse.json) predates the implementation.
The [AST property map](../../formal/rocq/rewrite_extension/property-maps/ContextPreparationAst.json) records the macro checks.
The [canonical property map](../../formal/rocq/rewrite_extension/property-maps/ContextPreparationCanonical.json) records the canonical checks and version boundary.

## Name allocation and limits

Generated names use the prefix `__mettail_rewrite_` and a canonical decimal counter.
The counter advances before a candidate can be returned.
A reserved candidate causes another checked advance.
The shared counter prevents collisions between generated binders, sources, and targets.

The final counter value cannot produce a name because its successor is not representable.
Counter exhaustion and allocation failure return errors without a plan.
All checker vectors use fallible reservations.
The checker does not impose a new language-specific capacity or replace existing input admission limits.

## Verification boundary

The [Rocq models](../../formal/rocq/rewrite_family/README.md) contain 206 theorem statements across fifteen modules.
The extraction maps every theorem to a behavior group.
The models distinguish authored family semantics from existing transition-premise semantics.

The [checker tests](../tests/rewrite_family.rs) cover arbitrary signatures, nested contexts, declaration order, lexical scope, collisions, and refusal cases.
The allocator tests compare candidate selection with an independent finite oracle and exercise counter exhaustion.
These checks establish the shared checker boundary.
Each source adapter must also establish its reader contract, complete name census, edit correspondence, and existing compiler behavior.

The [AST adapter tests](../../ast/tests/rewrite_families.rs) compare normalized output with independently authored ordinary rules.
They cover nested binders, declaration order, complete types, optional slots, premise names, raw identifiers, and atomic batch failure.

The macro and reconstruction entrypoints invoke the same adapter after composition.
The [generated-language tests](../../languages/tests/rewrite_families.rs) compare macro and reconstruction fingerprints.
They also execute declared transitions under nested binders through the existing Dovetail report API.
The tests require complete reports, exact result keys, and transition-firing evidence.
The structural `normalize()` method retains its existing purpose and does not execute general directed rewrite rules.

The [canonical adapter](../../mettail-elab/src/theory_compile/rewrite_family.rs) supplies borrowed observations to the same planner.
Canonical strings remain variables, including names that match constructor labels.
The adapter uses registered sort identities and ordered descriptor fields.
It removes family declarations and appends typed source inputs and transition premises in declaration order.
The existing compiler allocates target variables with the Derived role.
The public lowering boundary validates the private result before publication.

The [canonical context tests](../../mettail-elab/src/schema/rule_context.rs) cover exact ordinary values, ordered complete family types, and invalid nested markers.
They also check equation and intrinsic exclusion and a 2048-level context on a 256 KiB thread stack.

The [transport tests](../../mettail-elab/tests/rewrite_context.rs) compare canonical, source, and wire context values with independently generated inputs.
They check keyword names, exact legacy payloads, argument order, nested-marker refusal, and the source and wire depth boundary.
Deep rendering and cleanup also run on a 256 KiB thread stack.
These tests establish transport behavior, not executable family normalization or registered-sort resolution.

Run the focused AST and generated-language tests from the repository root:

```sh
cargo test -p ast --test rewrite_families
cargo test -p ast --lib rewrite_family::tests
cargo test -p languages --no-default-features --features dovetail-codegen --test rewrite_families
cargo test -p mettail-elab --lib schema::rule_context::tests
cargo test -p mettail-elab --test rewrite_context
```

These generated-language tests establish Dovetail execution and propagation.
The canonical runtime properties check one-step premise execution through the public compiler and existing transition matcher.

The proofs do not establish that an external guard evaluator tolerates arbitrary numeric slot changes.
They do not add first-class rewrite values or family transitions inside computational metasyntax.

The generated DDL shares its recursive type category across rewrite contexts, equation contexts, ordinary fields, and binder fields.
Intrinsic output bindings retain their existing ordinary sort category.
Named tokens carry category names and type constructor words through existing generated token capture.
These tokens have priority zero and preserve the host keyword reservation policy.
Bare constructor words remain category names when no argument list follows.

Structural lowering selects legacy wire tags only for an outer category or a shallow bag, set, or list.
Extended types contain canonical children in authored order.
The existing wire decoder checks depth before type validation and publication.
The lowering uses the existing task stack and both existing output carriers.
The [generated transport tests](../../rholang-runtime/src/ddl_ast/context_tests.rs) check these boundaries.

## Runtime binder projection

The transition matcher identifies each substitution key by its activation and variable ID.
An activation identifies one rule invocation or local comprehension scope.
Projection visits declared variables in order and retains each present key from the root rule activation.
The variable role does not determine scope.
Thus, a matched abstraction binder remains available when the runtime reconstructs the output.

Fresh comprehension activations keep local parameter keys outside the projected domain.
Grounding can still read local terms needed to compute a retained root value.
The existing grounding operation and publication boundary remain authoritative.
If grounding fails, projection returns the error without a partial result.

The ordinary-rule regression reproduces this requirement without explicit family syntax.
Generated runtime properties compare family rules with independent ordinary-premise rules and expected output graphs.
The projection properties also check declaration order, duplicate-key precedence, all variable roles, local scope separation, and exact refusal.

```sh
cargo test -p mettail-elab --lib theory_compile::rewrite_family::tests
cargo test -p dovetail-runtime --lib root_projection
cargo test -p dovetail-runtime --test rewrite_families
```


## Generated primary DDL extension

The primary DDL grammar accepts named rewrite blocks, recursive constructor fields, and named typed equations.
The [grammar properties](../../languages/tests/rholang_ddl_extension.rs) compare complete generated syntax trees with independent expected trees.
These productions use the existing generated parser and token captures.
The structural lowering keeps the declaration data in the existing DDL envelope.
The [wire decoder](../../mettail-elab/src/wire.rs) decodes these forms, and the elaborator admits them.
[Implemented named graphs, typed equations and graph steps](#implemented-named-graphs-typed-equations-and-graph-steps) gives their checks and current limits.

| Declaration | Primary DDL form | Retained information |
| --- | --- | --- |
| Named graph | `Rewrites R(Proc) { ... }` | Graph name, endpoint name, ordered rules |
| Higher graph | `Rewrites R2(R) { ... }` | Explicit lower graph name |
| Function field | `xform:[Rewrite(Proc) -> Rewrite(Proc)]` | Both recursive arrow children |
| Binder field | `^x.body:[Name -> Proc]` | Binder name, body name, complete type |
| Typed equation | `Eq(p:Proc): p == p;` | Equation name, ordered context, endpoints |
| Empty typed context | `Eq(): p == p;` | Present empty context, distinct from an untyped equation |

Each rewrite block can follow a base theory or start with an implicit `Empty` base.
The endpoint in a graph header is a name. A nested alias belongs in a field type or typing context.
Field types support category names, arrows, multiplicity, bags, sets, lists, rewrite aliases, maps, and path maps.
The grammar retains duplicates for later semantic admission.
It does not create graph declarations from aliases or infer freshness from a type name.

Typed equations can retain explicit freshness clauses:

```text
Equations {
  Eq(p:Proc): if x # p then (Wrap p) == p;
}
```

The two untyped equation forms remain available.
Existing anonymous rewrite blocks and typed rewrite rules retain their productions.
The old category-arrow binder retains its four-string wire representation.
Other complete binder types use the checked `binder-typed` representation.

The [F04G contract](../../formal/rocq/rewrite_extension/contracts/RewriteDdlGrammarExtension.json) maps every grammar-model invariant to behavior tests.
The [lowering contract](../../formal/rocq/rewrite_extension/docs/DdlLowering.md) specifies the corresponding wire and resource obligations.
Grammar acceptance alone does not establish executable rewrite evidence, transformer application, or freshness semantics.

The [shared graph resolver](named-rewrite-graphs.md) implements namespace admission, rooted identities, and recursive alias normalization.

See [Macro rewrite graph declarations](macro-rewrite-graphs.md) for macro source transport and default rule selection.


## Retained normalization and compilation results

A family declaration has two distinct coordinates.
The original context position identifies the authored declaration.
The normalized context position identifies the computational variable after family expansion.
These positions can differ because ordinary declarations precede generated source variables.

The AST operation `normalize_rewrite_family_rules` returns one owned result for each source rule.
Each result retains the original rule position, original premise count, prepared declarations, binding roles, use census, and checked family plan.
The plan retains graph identity, paired source locations, lexical scope, ordered arguments, and generated endpoint names.
The existing normalizer applies its pattern edits once.

The canonical operation `compile_surface_rules_retained` returns compiled equations and owned rewrite results.
Its caller supplies a local staged theory.
The preparation step reuses registered context sorts before the compiler creates its signature.
The existing sort constructor creates missing supported types.
Registered map sorts retain their declared product element.
Executable context types still reject multiplicity markers, including markers inside resolved aliases.
A failure returns no compiled batch. The caller must discard its staged theory on failure.
The input rules remain unchanged.

Each canonical result owns one compiled arena.
Ordinary associations retain the original position, actual normalized context position, and actual variable ID.
Family associations retain actual source and target variable IDs, premise order, premise root ID, and the transition at that root.
The compiler extracts these associations before it transfers ownership of the arena.
Nested premises can make a premise root ID differ from its position in the root list.

For `f:[Name -> R]`, where `R` has endpoint `Proc`, the prepared call type remains `[Name -> R]`.
The family descriptor has domain `Name` and endpoint `Proc`.
A matched value of type `R` remains an ordinary value.
Distinct graphs with the same endpoint retain distinct identities.
A legacy family retains an absent graph identity.

The existing publication operations call the retained operations once.
Canonical publication retains named family metadata for graph-selected rules in the source registration table.
A graphless named family still requires its separate family publication path.
A refusal leaves the destination unchanged.

These return boundaries supply the existing derivation registration work.
They do not establish stored derivation execution, graph-qualified matching, or complete primary DDL admission.
The canonical outer schema still needs its existing parent task to connect extended context validation to retained publication.

The [AST property map](../../formal/rocq/rewrite_extension/property-maps/RetainedFamilyOutputAst.json) records the reused laws and behavior checks.
The [canonical property map](../../formal/rocq/rewrite_extension/property-maps/RetainedFamilyOutputCanonical.json) also covers actual compiler associations.
The tests compare scoped and collection families with independent ordinary-premise rules.
They cover declaration order, duplicate premises, ordinary graph values, aliases, legacy families, and failure without partial rule publication.


## Source registration descriptors

A source registration descriptor connects an authored graph selection to its actual compiled rule.
The descriptor borrows the staged theory, declared graph, and retained compiler result.
It reads the complete variable list, endpoints, and ordered premise roots from the existing arena.
It does not copy the arena or infer a public constructor signature from the variable list.

The compiler retains two rule positions.
The batch position identifies the original input record.
The absolute source position identifies the rule in the prospective existing-prefix-plus-batch sequence.
Before publication, the new rule does not yet occupy that position in the staged theory.
For example, three existing rules make batch positions zero and two correspond to source positions three and five.
A graphless rule between those positions remains in the sequence and contributes no descriptor.

The source validator checks the complete batch before it returns descriptors.
It checks authored graph names, both endpoint sorts, original declarations, compiler variables, and exact ordered family premise associations.
Distinct graphs with the same endpoint remain distinct.
Nested premises can have root identifiers that differ from their positions in the ordered root list.
Repeated premises retain their separate positions.
Declared collection remainders retain the role assigned by the existing compiler.

A graph-owned rule can contain an admitted legacy endpoint-only family.
The descriptor retains that family's original type and exact generated premise association.
It does not invent a graph or ordinary value type for the family.
The existing bare publication path uses the same source validation before it adds graph membership.
A refusal leaves the destination theory unchanged.

These descriptors prepare registration metadata.
They do not establish complete symbolic evidence registration or authorize execution.
The source table and semantic image retain these associations as described below.
The [source registration property map](../../formal/rocq/rewrite_extension/property-maps/SourceRewriteRegistration.json) identifies the reused formal obligations and implementation tests.


## Stored source registrations and semantic images

Each graph-selected rule reserves one actual typed constructor before rule compilation.
The constructor name is the rule name. Its result is the selected graph.
An existing constructor with that name causes refusal before publication.
Graphless rules reserve no derivation constructor.

The constructor arguments follow the original declaration order.
Each prepared declaration with a value sort contributes one argument.
A named family retains its complete function type, such as `[Name -> R]`.
A legacy endpoint family has no ordinary value argument. Its ordered premise association remains mandatory.
The complete compiled variable list stays in the source arena.

`TheoryCoreV1::rewrite_registrations` stores constructor and source indices, graph identity, original premise count, and original context rows.
Each context row retains its original type, value sort, call position, and actual compiled variable or family association.
A family row also retains its original normalization coordinates and ordered arguments.
Original type expressions and pattern coordinates record source provenance. They do not independently authorize execution.

For example, an original context `f:[Name -> R], q:Proc` produces constructor arguments `[Name -> R], Proc`.
The normalized arena can place `q` before the generated family source variable.
The stored original positions and normalized variable associations preserve this difference.
The validator checks complete coverage, exact constructor signatures, graph assignments, variables, and ordered family premises.

The semantic image resolves these source references to its actual typed identifiers.
Two programs precede each source rewrite for every equation.
Thus, equation count two and rewrite index three select program seven.
The validator also requires that program's actual origin to be `Rewrite { source: 3 }`.

The image retains exact context metadata and commitments to original type expressions.
It uses the same source-bound commitment mechanism as existing guard payloads.
The source artifact retains the complete original type values.
The image decoder requires that authoritative source artifact.
It compares incoming registration bytes against the shared encoder's source-derived output before returning a record.
This comparison checks every field, tag, count, and vector position without another metadata decoder.
Truncation, mismatched bytes, and trailing bytes cause refusal.

Source admission checks context, coordinate, name, sort-reference, and original-type payload limits before image projection.
Image admission applies the corresponding cumulative metadata limits.
Host projection retains the base registration vector while it appends host and projection records.

The complete source schema is `mettail-language-core-value/8`, and the theory ABI is six.
The semantic image ABI and compiler ABI are seven.
The language ABI remains six because its fingerprint already includes the theory fingerprint.
The primitive substrate ABI remains one.
Older source schemas and image versions do not satisfy current admission.

The [registration property map](../../formal/rocq/rewrite_extension/property-maps/RegistrationStorage.json) connects the formal laws to behavior properties.
The [source-domain proof](../../formal/rocq/rewrite_extension/theories/RewriteRegistrationCallDomain.v) checks declaration retention and constructor arguments.
The [image-frame proof](../../formal/rocq/rewrite_extension/theories/RewriteRegistrationImageFrame.v) checks exact prefix comparison, suffix retention, and refusal without publication.
Existing source-registration and graph-position laws remain applicable.
Complete witness admission, endpoint projection, transformer execution, and graph-qualified matching remain separate components.

Source occurrence positions refer to the original syntax before projection normalization.
A wide projection can disappear during normalization, so its following source position can exceed the compiled arena size.
Registration preserves these positions with checked wire conversion.
Image admission bounds the total stored coordinates before projection allocates memory.
Nested image vectors and strings use fallible allocation and return the existing allocation error.

### Source coordinates during installed value adoption

`SemanticMachineTermV1.source_roots` retains the machine node for each node in the exact canonical input.
Under machine image ABI 2, a node that occurs only inside withheld subterms has no machine node.
Its entry is the sentinel `SEMANTIC_MACHINE_UNPROJECTED_SOURCE` (`u32::MAX`), as the [inert withheld subterm contract](inert-withheld-subterms.md#63-projection) describes.
The existing projector computes this table while it emits nodes.
It returns the table with the machine forest.

Auxiliary nodes make source indices different from machine indices.
For example, source roots `[1, 3, 6]` map source node `2` to machine node `6`.
Requested source roots `[2, 0, 2]` become machine roots `[6, 1, 6]`.
The requested order and repeated occurrences remain unchanged.
The table also retains source nodes that are not requested roots.

The Dovetail loader retains the same table in `SemanticEGraphProjection`.
Its `source_class(source)` method performs two checked lookups:

```text
source index -> source_roots[source] -> node_classes[machine root]
```

The method allocates no storage.
Different source nodes can resolve to the same e-class when the existing loader shares equal machine nodes.
A missing source index and the sentinel return `None`.
The loader admits the sentinel, and it rejects every other invalid machine root and source tables that exceed `max_projected_nodes`.
It reserves the retained table through the existing fallible allocator.
A failure returns no partial projection.

The verified projector supplies the table from the same canonical input and projection context.
The raw machine loader only checks supplied coordinates.
It cannot establish source ownership or nominal function sorts without the original source and installed context.
Physical machine operators remain distinct from installed theory operators.
Complete value adoption retains those separate obligations.

This result is ephemeral and has no serialized codec.
The change does not alter image versions or fingerprints.
Existing source-coordinate proofs cover this connection.
The [property map](../../formal/rocq/runtime_grammar/property-maps/InstalledSourceRoots.json)
records the applicable laws and tests.
The [proof reuse receipt](../../formal/rocq/runtime_grammar/evidence/20261117-source-roots-r1/proof-reuse.json)
binds them to the checked integrated proof sources.
The [component result](../../formal/rocq/runtime_grammar/evidence/20261117-source-roots-r1/result.json)
records the source hashes and passing scoped checks.

Run the focused checks from the workspace root:

```sh
cargo test -p mettail-grammar-core --lib semantic_machine:: -- --test-threads=1
cargo test -p dovetail-runtime --lib semantic_machine_projection:: -- --test-threads=1
```

### Shared source field layout

The macro generator and owned source reader use the same field-layout worker.
The worker is in `prattail::wpda_rule_analysis::field_layout`.
The macro `field_layout` and `capture_layout` functions retain their existing result types and behavior.

A physical position is an index in the generated field list.
A semantic argument ordinal is an index in declaration order after optional groups are flattened.
These indices can differ.
For declarations `a:Expr, b:Expr` and syntax order `b a b`, physical positions are `0, 1, 2`.
Their semantic argument ordinals are `1, 0, 1`.
Repeated syntax occurrences remain separate fields.

Each parameter slot retains its original parameter handle.
Macro handles use pointer identity.
Owned handles use the original `AuthoredParamId` within one validated immutable store.
The worker does not inspect or reconstruct parameter types.
Nested functions and refined types retain their original source handles.

Name lookup uses exact spelling, separately from the reader's existing name equality classes.
The first declaration-order spelling match wins.
If that match is the selected scope, the syntax walk omits it and stops that lookup.
It does not search for a later parameter with the same spelling.
Completion then appends omitted parameters and the selected scope through the existing algorithm.

Parameter optionality comes from declaration ancestry.
Capture optionality comes from syntax ancestry.
Token and guest captures do not acquire parameter identity or argument ordinals, even when their names match parameters.
`argument_ordinal_in` requires the first matching original handle and the same declaration optionality.

Scope selection examines only top-level declarations.
The first multiple abstraction has priority over the first single abstraction.
With a syntax pattern, the selected scope follows the other fields.
Without a syntax pattern, the worker preserves declaration order.
An empty syntax pattern remains different from an absent pattern.

This extraction preserves the existing infallible macro entry.
Installed runtime callers do not yet use it.
The owning fallible entry requires separate admission and publication checks before runtime integration.
The existing owned-reader validation boundary, including its keyed PathMap refusal, remains unchanged.

The [lookup proof](../../formal/rocq/rewrite_extension/theories/RewriteOwnedFieldLayout.v)
preserves first-match behavior and connects successful lookups to the existing layout proof.
The [proof receipt](../../formal/rocq/rewrite_extension/evidence/20261118-owned-field-layout-r1/proof-result.json)
records compilation, assumption checks, and independent kernel checking before Rust changes.
Existing field-layout and field-provenance proofs retain responsibility for order, source handles, and argument associations.

Run the focused source correspondence checks from the workspace root:

```sh
cargo test -p macros --lib gen::capture:: -- --test-threads=1
```

### Owning parameter fold

`grammar_core::term_param_walk::try_fold_term_param_leaves` owns the original parameter iterator and its accumulator.
The admission callback and leaf callback receive the same mutable context in sequence.
The iterator remains private and cannot resume after an error.
The caller can use one admission policy for parameter operations and leaf operations.

The leaf callback returns `ControlFlow::Continue(())` or `ControlFlow::Break(())`.
`Break` returns the accumulator immediately and performs no later parameter read.
An iterator or callback error returns no accumulator.
The function drops the private accumulator, including changes made before a callback error.
The caller must keep partial layout buffers private and account for its own callback effects.

The [fold proof](../../formal/rocq/rewrite_extension/theories/RewriteFieldLayoutFold.v) reuses the original source worker.
Its successful callback correspondence premises remain obligations of each caller.
Proof fuel supplies a finite execution witness. It adds no Rust execution limit.
The proof does not establish complete field-layout callbacks or physical memory bounds.
The [property map](../../formal/rocq/rewrite_extension/property-maps/FieldLayoutFold.json) connects each wrapper law to behavior checks.

Run the focused fold checks from the workspace root:

```sh
cargo test -p mettail-grammar-core --lib term_param_walk::tests:: -- --test-threads=1
```

Owned source graphs can repeat one parameter handle under different Optional groups.
Reader validation checks references but does not require consistent Optional ancestry.
Completion preserves the existing last matching scope slot.
The argument query checks the first matching handle, then checks its Optional flag.
A flag mismatch returns no argument ordinal.

The [completion proof](../../formal/rocq/rewrite_extension/theories/RewriteFieldLayoutCompletion.v) preserves this concrete loop without a consistency assumption.
Its connection to the existing `produced_layout` model requires `SourceParameters` and `ConsistentDeclarations`.
Those are existing proof premises, not new reader rejection rules.
The shared-handle property and mixed-Optional example check this distinction.

### Fallible parameter operations

The shared layout uses the existing owning parameter fold for declaration collection, spelling lookup, and argument ordinal lookup.
The scope scan checks top-level multi-abstractions before single abstractions.
Nested Optional groups do not become top-level scope candidates.

`try_argument_ordinal_in` accepts one admission callback.
The callback receives `FieldLayoutEvent` at each parameter read, identity observation, comparison, and ordinal increment.
The query returns `Result<Option<usize>, FieldLayoutError<E>>`.
Capture slots return `Ok(None)` without reading parameters.
A matching handle with a different Optional flag also returns `Ok(None)`.
That mismatch stops the query before later declarations.

Private declaration and lookup operations use the same callback and error type.
Declaration collection retains source order, repeated handles, inherited Optional flags, and complete type handles.
Lookup compares spelling and stops at the first match.
It does not use the authored name identity or equality class.

Admission precedes each named effect.
A borrowed spelling requires a successful reservation before copying.
An owned spelling moves into the slot.
Slot reservation precedes slot insertion.
An admission, allocation, index, or size failure returns an error and drops the owned accumulator.

The [callback proof](../../formal/rocq/rewrite_extension/theories/RewriteFieldLayoutCallbacks.v) reuses the existing parameter reader and owning fold.
Its source-run connection establishes the exact declaration roster used by lookup and ordinal selection.
The guard lists are mathematical traces.
The Rust implementation calls admission inline and does not allocate an event list.
Proof fuel does not impose a runtime limit.

The installed-reader guarantee covers borrowed spellings and worker-controlled reservations.
The proof does not bound allocations inside arbitrary reader implementations or establish a physical memory bound.
The complete fallible entry uses these callbacks during syntax traversal and layout publication.
The [invariant map](../../formal/rocq/rewrite_extension/property-maps/FieldLayoutCallbacks.json) connects the proof declarations to behavior tests.

### Complete fallible field layout

`try_field_layout_in` returns the complete layout or one `FieldLayoutError`.
The entry owns the work stack, slots, declaration roster, and reached-parameter set.
An error drops these buffers and returns no partial layout.
The existing `field_layout_in` wrapper admits every event and uses the same algorithm.

The syntax walk preserves source order.
Optional syntax groups affect capture slots.
Parameter slots retain their declared Optional flag.
A named syntax occurrence selects the first declaration with the same spelling.
If that declaration is the selected scope parameter, the walk omits the occurrence without searching later declarations.

The syntax walk retains the existing operation rules.
A bare `Sep` selects its collection parameter.
A `Sep` with a `Map(Zip(...))` source selects the left collection.
Other operation shapes do not add fields.
Map bodies and right collections do not add fields.

Completion uses the parameter identities present in the syntax slots.
Capture names cannot suppress parameter completion.
Missing declarations retain their source order and repeated occurrences.
The selected scope parameter appears last, using its last declaration occurrence.
Without a syntax pattern, the layout retains declaration order.

The callback admits syntax reads, work-stack operations, spelling copies, set operations, slot insertion, and final publication.
Each growable buffer reserves capacity before insertion.
Default token names check the byte count for `__tok_` and the token spelling before allocation.
The callback receives `PublishLayout` only after the complete layout exists.
A refusal returns immediately and performs no later callback.
The callback must account for its own effects.

The [syntax proof](../../formal/rocq/rewrite_extension/theories/RewriteFieldLayoutSyntax.v) connects the concrete walk to the existing field-provenance model.
It reuses the parameter, owning-fold, and completion proofs.
Successful admission preserves the complete concrete layout.
The established `SourceParameters` and `ConsistentDeclarations` premises still apply to the abstract argument-association theorem.
The implementation accepts validated owned graphs with repeated handles and mixed Optional ancestry.

The [invariant map](../../formal/rocq/rewrite_extension/property-maps/FieldLayoutSyntax.json) covers each proof declaration.
Generated behavior tests compare the layout with an independent source oracle.
Additional checks refuse each reached event and check the exact callback prefix.
The macro tests compare both readers with the original recursive layout.

These checks cover worker-controlled operations and validated readers.
They do not bound allocations inside arbitrary reader methods or establish an allocator memory bound.
The installed argument-association and carrier-publication tasks consume this shared entry.

Run the focused complete-layout checks from the workspace root:

```sh
cargo test -p prattail --lib wpda_rule_analysis::field_layout::tests:: -- --test-threads=1
cargo test -p macros --lib gen::capture:: -- --test-threads=1
```
