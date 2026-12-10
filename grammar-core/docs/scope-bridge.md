# The scope bridge: rule binders over installed scopes

This page describes the kernel bridge that lets a rewrite rule with nominal
binders match, rebuild and apply installed terms whose binders are locally
nameless (F1R3Lang M1: the `Body` and `Scope` context rules, freshness from
typing contexts, and application of a stored function).

The module is [`scope_bridge.rs`](../../dovetail-runtime/src/semantic_transition_kernel/scope_bridge.rs).
Its tests are the [unit tests](../../dovetail-runtime/src/semantic_transition_kernel/tests/scope_bridge.rs),
the [generated properties](../../dovetail-runtime/src/semantic_transition_kernel/tests/scope_bridge_properties.rs),
the [elaborator tests](../../mettail-elab/src/interp/family_label_tests.rs) and the
[installed-route slice](../../rholang-runtime/tests/scope_bridge_slice.rs) with its
[fixture](../../rholang-runtime/tests/fixtures/scope_bridge_slice.rho).

## 1. Terms used in this document

| Term | Meaning |
|---|---|
| Nominal binder | A binder that a rule names: `^x.body` compiles to `Apply { Abstraction { sort }, slots: [x], arguments: [body] }`, and the body refers to the rule variable `x`. |
| Locally nameless scope | The installed form of a binder: `Scope { sort, multiple: false, arity: 1 }` with one child, the body. The body refers to its binder through `Bound`. |
| `Bound(d)` | `StoredFieldHead::Bound { sort, depth: d, slot: 0 }`. The index `d` counts the stored scopes between the occurrence and its binder (de Bruijn index). |
| Free name | `StoredFieldHead::Free { sort }` with the children `[U64 identity, Optional(Text)]`. |
| Frame | One execution of one rule on one redex: the redex, the substitution and the premise tasks (`ActionFrame`). A premise starts a child frame whose redex is the premise source. |
| Crossing depth `$`c`$` | While a traversal walks a scope body from its root, the number of stored scopes it has passed. |
| Atom | A free name that the bridge creates for one binder of one frame: `Free { sort }[identity, Absent]` with an identity that the frame's terms do not use. |
| Floor | `identity_floor(T)`: one more than the largest `Free` or `SelectorFree` identity in the terms `T`, or 0. |
| Allowance | The binders whose atoms a variable's value may contain (§4.5). |
| Escape | A frame output that still contains an atom of that frame (§4.6). |
| Request | A scope that one matching pass needs opened, or an atom it needs closed, before it can continue (§5). |

The symbol `$`\mathrm{fn}(t)`$` denotes the set of free-name identities in the
term `$`t`$`.

## 2. Why a bridge

A rule program and an installed term describe the same binder in two ways.
Before the bridge, the consequence was this: the unifier compares operators
exactly (`unify_all`), so an `Abstraction` pattern never met a stored `Scope`,
no rule could open a binder on the installed route, and no rule could build one.

Rewriting the shared de Bruijn leaves in place is not an option. The e-graph
hash-conses `Bound(d)` leaves, so one leaf serves unrelated contexts at
different depths, and a rewrite that moves a subterm across a binder would need
an index shift with no confluent definition over a shared-leaf graph. The
derivation record [ambient binder](../../docs/architecture/dovetail/ambient-binder/README.md) §2 gives
the capture witness. The verified alternative (§3 of that record) is to open
the binder with a fresh name, act on the open term, and close it again with
locally recomputed indices. The bridge applies that architecture to the
semantic kernel: open and close build new e-classes and never edit a shared
leaf.

![One binder, two representations](scope-bridge-representations.svg)

The [diagram source](scope-bridge-representations.puml) is PlantUML.

## 3. Placement in the execution

![Installed reduce with a scoped rule (one frame and one premise frame)](scope-bridge-flow.svg)

The [diagram source](scope-bridge-flow.puml) is PlantUML.

## 4. Operations and their laws

### 4.1 Open

For a locally closed body `$`b`$` of a unary scope and a value `$`v`$`:

```math
\mathrm{open}_c(\mathsf{Bound}(d), v) =
\begin{cases}
v & \text{if } d = c,\\
\mathsf{Bound}(d) & \text{if } d < c,\\
\text{refused (not locally closed)} & \text{if } d > c,
\end{cases}
```

```math
\mathrm{open}_c(\mathsf{Scope}[b], v) = \mathsf{Scope}[\mathrm{open}_{c+1}(b, v)],
\qquad
\mathrm{open}_c(f(t_1, \ldots, t_n), v) = f(\mathrm{open}_c(t_1, v), \ldots, \mathrm{open}_c(t_n, v)).
```

The bridge opens a scope with `$`\mathrm{open}_0`$`. A `Bound` of the right
depth must have slot 0 and the scope's domain sort; anything else is refused as
invalid evidence. A guest `SelectorBound` payload that names the opened frame
fails closed with `PremiseEvaluationUnavailable` (§10).

### 4.2 Close

For an atom `$`a`$`:

```math
\mathrm{close}_c(a, a) = \mathsf{Bound}(c),
\qquad
\mathrm{close}_c(\mathsf{Scope}[b], a) = \mathsf{Scope}[\mathrm{close}_{c+1}(b, a)],
```

and `$`\mathrm{close}_c`$` maps every other node to itself with closed children. The
bridge wraps `$`\mathrm{close}_0(t, a)`$` in a new `Scope { function, false, 1 }`.
The atom must be a `Free` node of the function's domain sort.

**Law L1 (round trip).** If `$`a \notin \mathrm{fn}(b)`$`, then
`$`\mathrm{close}_0(\mathrm{open}_0(b, a), a) = b`$`. In the e-graph the closed
scope is the same e-class as the original scope, because both are hash-consed.
Mirrors `closing_and_opening_a_representable_binder_preserves_its_identity` and
`nominal_frame_encoding_refines_existing_moniker_closing`
(`TypedRewriteContext.v`). Test:
`generated_open_is_the_moniker_open_and_close_restores_the_scope`.

### 4.3 Beta

A template `(eval q a)` whose function value is a stored scope
`$`\mathsf{Scope}[b]`$` evaluates to `$`\mathrm{open}_0(b, a)`$`. Any other function
value keeps the structural `Substitution` node, as before.

**Law L2 (instantiation).** For a closed argument `$`a`$`,
`$`\mathrm{open}_0(b, a) = \mathrm{instantiate}\ 0\ a\ b`$`, where `instantiate`
is the definition of `MonikerScopeInstantiation.v`. Closed means no `Bound`
outside the argument's own scopes, so the shift of `instantiate` is the
identity, and a locally closed body never takes the `Gt` branch. Mirrors
`instantiation_is_debruijn_substitution`,
`nominal_replacement_commutes_with_existing_moniker_instantiation` and
`registered_unary_beta_refines_existing_capture_avoiding_substitution`. Tests:
`generated_stored_beta_is_moniker_instantiation`,
`stored_beta_opens_the_function_scope_with_the_argument`.

### 4.4 Atoms and freshness

The atoms of one frame are allocated consecutively from the floor of the
frame's redex:

```math
\mathrm{floor}(T) = 1 + \max\{\, i \mid \mathsf{Free}[i] \text{ or } \mathsf{SelectorFree}[i] \text{ occurs in } T \,\},
```

and `$`\mathrm{floor}(T) = 0`$` when no name occurs in `$`T`$`.

A right-side local binder takes its atom from the floor of the substitution
values and the construction environments, and later local binders of the same
template take the next identities.

**Law L3 (freshness).** An atom allocated for a frame does not occur in the
frame's redex, in any value of its substitution, or in any premise target:
values are subterms of opened redex bodies, and a premise target contains only
names of its source (the child frame's escape scan removes the child's own
atoms). Two frames may choose the same identity only when neither frame's terms
contain the other's atom, so the coincidence is unobservable. Mirrors
`allocated_rhs_binding_has_requested_sort_freshness_and_bound` and
`rhs_allocation_preserves_observed_ambient_values`. Tests:
`generated_local_binders_are_fresh_and_keep_ambient_names_free`,
`a_right_side_local_binder_closes_a_fresh_atom`.

`freshness_holds(egraph, a, t)` decides `$`a \notin \mathrm{fn}(t)`$` by class
equality. MS3 lets it search through stored heads and stored scalars, which
bind no name; before MS3 it failed closed on them.

**Law L4.** `freshness_holds(a, t)` holds exactly when `$`a \notin \mathrm{fn}(t)`$`.
Mirrors `checked_freshness_requires_complete_observation` and
`support_membership_matches_independent_free_dependency`. Test:
`generated_freshness_is_exactly_absence_of_the_free_name`.

### 4.5 Dependency allowance

Let `$`A_F`$` be the atoms of frame `$`F`$`, one per opened binder `$`x`$`, written
`$`a_x`$`. For a rule variable `$`v`$` with value `$`\sigma(v)`$`:

```math
\mathrm{allow}(v) = \mathrm{dependency\_scope}(v) \;\cup\;
\begin{cases}
\mathrm{enclosing}(v) & \text{if } v \text{ is the source of a Transition premise},\\
\varnothing & \text{otherwise,}
\end{cases}
```

where `$`\mathrm{enclosing}(v)`$` is the set of binders that enclose an occurrence
of `$`v`$` in the left side. The match is admitted exactly when

```math
\forall x.\; a_x \in \mathrm{fn}(\sigma(v)) \implies x \in \mathrm{allow}(v)
```

for every bound non-binder variable. This is `check_dependency_bound` with the
atoms as the observed binder identities.

The second case is the premise-source allowance. The elaborator gives a context
entry `dependency_scope = []`, and a family normalizes to an ordinary rule whose
source is a context entry. `CoreStep` (`RewriteFamilyNormalization.v`) runs the
premise in `ambient ++ introduced_scope`, and `SelectedFamilySupport` allows the
child to depend on the occurrence arguments, which the family checker requires
to include every binder on the occurrence path. Without the extension the
`Scope` rule could never step a body that mentions its name.

A premise target needs no extension: by Law L3 its names are names of its
source, so it stays inside the source's allowance.

**Law L5.** The kernel check equals `check_dependency_bound` over generated
rules with one to three binders, generated allowances and both premise
settings. Mirrors `dependency_allowance_check_is_exact`,
`new_binders_cannot_capture_an_existing_allowance` and
`reverse_capture_refuses_the_dependency_assignment`. Tests:
`generated_dependency_check_is_check_dependency_bound`,
`an_ambient_context_entry_cannot_depend_on_the_binder`,
`a_pattern_variable_under_the_binder_may_depend_on_it`,
`a_premise_source_may_depend_on_its_enclosing_binder`.

### 4.6 Escape

At frame completion the output must not contain an atom of the frame. A frame
that fails this check is dropped; an action whose every branch is dropped this
way reports `PremiseRefuted`. Atoms are recognized structurally: binder
variables whose value is a `Free` node at or above the floor of the frame's
redex. A nominal binder leaf is never such a node, so the nominal route keeps
its behavior.

**Law L6.** The scan reports an escape exactly when the output contains the
frame's atom. Mirrors `an_escaped_child_dependency_refuses_selected_family_support`
and `accepted_family_has_no_escaped_argument` (`RewriteScopedFamilyEvidence.v`, `R/formal/rocq/rewrite_family/theories/RewriteFamilyNormalization.v`).
Tests: `generated_output_escapes_exactly_when_it_keeps_the_frame_atom`,
`an_output_that_keeps_the_frame_atom_escapes`, and the `Leak` replies of the
installed slice.

### 4.7 Scope extrusion and capture

Forward extrusion moves an ambient sibling under a binder. The kernel runs it
in two shapes, and both open the binder, act on the open term and close it:

- With a nominal body, `(Par p (New ^x.q)) ~> (New ^x.(Par p q))`, the left side
  opens the scope with `$`a_x`$` and the right side closes `$`a_x`$` over
  `Par(p, q)`.
- In the typed form of `rewrite-families.md`,
  `Extrude(p:Proc, q:[Name -> Proc]): (Par p (New q)) ~> (New ^x.(Par p (eval q x)))`,
  `q` binds the whole stored scope; the right side allocates a local atom for
  `x` (§6), applies `q` to it by beta (§4.3) and closes it.

Because the atom is fresh for every value of the frame (Law L3), closing never
captures a name of `p`.

**Law L7.** The result equals `$`\mathsf{Lam}(\mathsf{Par}(\uparrow p, b))`$` in the
oracle, and the free names of the result are those of `p` and `b`. Mirrors
`scope_extrusion_preserves_dependencies_exactly_when_fresh` and
`checked_scope_extrusion_requires_complete_freshness`. Tests:
`generated_forward_extrusion_keeps_the_sibling_names_free`, the replies
`extrude par(0,new x.use(x))` and `scope new a.par(use(a),new x.use(x))`. In
the second one a wrong atom choice would let `x` capture `a`.

Reverse extrusion, `Narrow(p:Proc): (New ^x.(Par p q)) ~> (Par p (New ^x.q))`,
opens the binder and is refused by §4.5 when the ambient-only `p` mentions the
bound name (`a_reverse_scope_extrusion_match_cannot_capture_ambient_dependencies`).
Replies: `narrow new x.par(use(x),use(x))` (refused) and
`narrow new x.par(0,use(x))` (control). The typed form with `(eval q x)` on the
left side is refused by theory validation (§4.8).

### 4.8 The pattern `(eval q x)`

In a left side, `(eval q x)` with `x` bound to an atom `$`a_x`$` of the current
frame matches any value `$`t`$` with `$`q := \mathsf{Scope}[\mathrm{close}_0(t, a_x)]`$`.
This is the unique solution in Miller's pattern fragment for one bound-variable
argument. Any other argument keeps the earlier operator mismatch. Test:
`a_miller_pattern_closes_the_atom_out_of_the_matched_value`.

Theory validation does not yet admit this pattern in an authored rule: a left
side that uses its own binder inside `(eval q x)`, such as
`(New ^x.(Par p (eval q x)))`, is refused as
`Theory(NonLinearVariable { variable: "x" })` when the language installs. The
reverse direction of the typed `ScopeExtrusion` equation therefore needs that
validation rule settled before it can run (§10).

## 5. Matching protocol

The Horn evaluator holds `&EGraph`, and an opening creates e-classes. Each
matching pass therefore records what it cannot answer, and the transition Horn
block materializes the requests between passes.

![Multi-pass Horn matching of one rule against one redex](scope-bridge-passes.svg)

The [diagram source](scope-bridge-passes.puml) is PlantUML.

**Termination.** A request is recorded only when its key is absent from the
table, and materialization adds every recorded key, so each non-final pass
adds at least one key. A key is a pair of a scope class and a binder variable
(or of a value and an atom). The scope classes are those of the redex and of
opened bodies; an opened body contains only copies of scopes nested strictly
inside the opened one, so the nesting depth along every pattern path strictly
decreases, and the number of keys is bounded by the number of pattern binders
times the number of scope occurrences in the redex. Every pass also charges the
work budget.

**Completeness.** In the final pass no pair is answered by a request, so every
`Abstraction`-versus-`Scope` and every bridged `(eval q x)` pair met during
unification was answered from the table. The final pass is therefore the
unification that opens lazily, and its solutions are complete.

## 6. Construction

`instantiate_rule_term` builds a right side with an explicit task stack. For
`Apply { Abstraction { sort }, slots: [x], arguments: [body] }`:

1. If `x` is bound to an atom (a left binder reused on the right), evaluate the
   body in the current environment and close that atom.
2. If `x` is unbound, it is a right-side local binder
   (`theory_compile.rs:2152-2172`, `local_binder: true`; the image compiler
   removes it from the free variables at `theory_image_compiler.rs:1517-1528`).
   Allocate an atom, bind it in a new construction environment, evaluate the
   body there, and close the atom.
3. If `x` holds any other value, keep the nominal construction.

Closing happens innermost first, so in `^x.(^y.body)` the inner close turns
`$`a_y`$` into `Bound(0)` and the outer close finds `$`a_x`$` at crossing depth 1.

A rule builds a constructor such as `New` as a plain constructor node. The
installed adapter reads back a constructor with a binder field through its
authored stored layout (`^stored/1/<layout>`), because such a constructor has no
whole argument carrier: its source fields split binder and body. A result
therefore reads back exactly as the published template of the same term
(`installed_flt.rs`, `positional_layout`).

## 7. Literate pseudocode

The traversal that both open and close use (`rewrite_under_frame`):

```text
procedure REWRITE-UNDER-FRAME(root, rewrite)
  ▷ rewrite is Open(replacement, domain) or Close(atom, identity, domain)
  stack ← [Visit(root, 0)]; values ← []; memo ← {}
  while stack is not empty:
    charge one unit of work
    task ← pop(stack)
    if task = Visit(class, c):
      if memo has (class, c): push memo[(class, c)] to values; continue
      step ← REBUILD-STEP(class, c, rewrite)
        ▷ Keep | Replace(v) | Bind | Descend(op, children, c')
        ▷ c' = c + 1 under a stored Scope, c otherwise
      if step = Descend(op, children, c'):
        push Finish(class, c, op, children, |values|)
        push Visit(child, c') for each child, last child first
        continue
      result ← class | v | new Bound(domain, c, 0)
      memo[(class, c)] ← result; push result to values
    if task = Finish(class, c, op, children, base):
      rebuilt ← values[base ..]; truncate values to base
      if rebuilt = children: result ← class          ▷ sharing preserved
      else:
        re-sort rebuilt when op is a Bag, Set, Map or PathMap
        result ← add node op(rebuilt)
      memo[(class, c)] ← result; push result to values
  return the single value
```

The pass loop of §5 is the transition Horn block of
`match_transition_rules_accounted` (edit E-3).

## 8. Fail-closed cases

| Case | Result | Reason |
|---|---|---|
| `Abstraction` against a `multiple` scope | `Undetermined(PremiseEvaluationUnavailable)` | `^` and `eval` are unary (§10). |
| Guest `SelectorBound` of the opened frame | `Undetermined(PremiseEvaluationUnavailable)` | The guest meaning of a selector is not verified (§10). |
| `Bound` deeper than the crossing depth | `Undetermined(InvalidImageEvidence)` | The term is not locally closed. |
| Closing an atom of another sort | `Undetermined(InvalidImageEvidence)` | The function's domain fixes the atom sort. |
| Identity overflow at `u64::MAX` | `Undetermined(InputLimitExceeded)` | `exhausted_rhs_allocation_returns_no_binding`. |
| Node budget | `Undetermined(EGraphNodeBudgetExhausted)` | Opened and closed bodies count against the private node limit. |
| Dependency outside the allowance | match refused (`NoTransition` when no match remains) | §4.5. |
| Escaped atom | branch refused (`PremiseRefuted` when no branch remains) | §4.6. |

## 9. Tests and the property map

| Test | Kind | Mirrors |
|---|---|---|
| `generated_open_is_the_moniker_open_and_close_restores_the_scope` | property, 64 cases | L1 |
| `generated_freshness_is_exactly_absence_of_the_free_name` | property, 64 cases | L4 |
| `generated_dependency_check_is_check_dependency_bound` | property, 64 cases | L5 |
| `generated_stored_beta_is_moniker_instantiation` | property, 64 cases | L2 |
| `generated_local_binders_are_fresh_and_keep_ambient_names_free` | property, 64 cases | L3 |
| `generated_forward_extrusion_keeps_the_sibling_names_free` | property, 64 cases | L7 |
| `generated_output_escapes_exactly_when_it_keeps_the_frame_atom` | property, 64 cases | L6 |
| unit tests of `tests/scope_bridge.rs` (18) | unit | protocol, construction, fail-closed cases, slot refusal, budget and cancellation |
| `scope_and_body_families_pass_the_label_check`, the `Rewrite(P)` spelling and two negatives | unit | family types with domains pass the elaborator's label check |
| `scope_bridge_slice` (7 tests, 14 replies) | installed route | the MS3 gate, the authored ordinary twin of `Scope`, an unrelated child |

The [property map](../../formal/rocq/rewrite_extension/property-maps/ScopeBridge.json)
names the theorem that each test mirrors. The tests check the Rust behavior
against the formal laws; the Rust behavior itself is not proved in Rocq.

## 10. Limits after MS3

These limits are deliberate for M1.

- **Multiple binders.** A scope of a `multiple: true` function sort fails
  closed with `PremiseEvaluationUnavailable`, in matching, in closing and in
  beta, because `^` and `eval` are unary. Application with several arguments
  goes with the stored transformer fields of batch 5.
- **Map and comprehension binders.** Their parameters are lexical, not
  de Bruijn frames, and never meet the bridge; their behavior is unchanged.
- **Guest selectors.** A `Payload(SelectorBound)` that names the opened frame,
  or a `Payload(SelectorFree)` that names the atom being closed, fails closed
  with `PremiseEvaluationUnavailable`.
- **Unions of atom classes.** Every traversal requires one node per e-class.
  An e-graph union that merges an atom with another class fails closed with
  `InvalidImageEvidence`.
- **Judgment route.** The judgment evaluator keeps the operator mismatch for
  an `Abstraction` pattern against a stored `Scope`; its behavior is unchanged.
- **Published substitution.** A rule that opened a scope publishes the atom as
  its binder's value in the transition substitution. Outputs never contain
  atoms.
- **Equation actions.** An equation action that runs the reverse direction of
  `ScopeExtrusion` is not exercised; the composed fixture of batch 6 owns it.
  The rewrite rules `Extrude` and `Narrow` of the MS3 fixture run both
  directions.
- **`(eval q x)` on a left side.** The kernel matches it (§4.8), and theory
  validation refuses it as a non-linear variable; batch 6 settles the rule.

## 11. References

- N. G. de Bruijn, "Lambda calculus notation with nameless dummies, a tool for
  automatic formula manipulation, with application to the Church-Rosser
  theorem", *Indagationes Mathematicae* 75(5), 1972.
  [doi:10.1016/1385-7258(72)90034-0](https://doi.org/10.1016/1385-7258(72)90034-0)
- A. Charguéraud, "The Locally Nameless Representation", *Journal of
  Automated Reasoning* 49(3), 2012.
  [doi:10.1007/s10817-011-9225-2](https://doi.org/10.1007/s10817-011-9225-2)
- D. Miller, "A Logic Programming Language with Lambda-Abstraction, Function
  Variables, and Simple Unification", *Journal of Logic and Computation* 1(4),
  1991. [doi:10.1093/logcom/1.4.497](https://doi.org/10.1093/logcom/1.4.497)
- A. M. Pitts, *Nominal Sets: Names and Symmetry in Computer Science*,
  Cambridge University Press, 2013.
  [doi:10.1017/CBO9781139084673](https://doi.org/10.1017/CBO9781139084673)
- C. Williams and M. Stay, "Native Type Theory", EPTCS 372, 2022.
  [doi:10.4204/EPTCS.372.9](https://doi.org/10.4204/EPTCS.372.9)
