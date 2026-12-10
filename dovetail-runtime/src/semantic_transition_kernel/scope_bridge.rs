//! Bridge between the nominal binders of rule programs and the locally
//! nameless scopes of installed terms (F1R3Lang M1, batch MS3: leaves 12357,
//! 12359 and 12365).
//!
//! # Two representations of one binder
//!
//! A rule program names its binders. The left side `(New ^x.p)` compiles to
//! `Apply { Abstraction { sort }, slots: [x], arguments: [p] }`, and a body
//! refers to the bound name through the rule variable `x`.
//!
//! An installed term stores the same binder without a name. A
//! `StoredFieldHead::Scope { sort, multiple: false, arity: 1 }` node has one
//! child, the body. An occurrence of the bound name is
//! `StoredFieldHead::Bound { sort, depth, slot: 0 }`, where `depth` counts the
//! stored scopes between the occurrence and its binder. A free name is
//! `StoredFieldHead::Free { sort }` with the children `[U64 identity,
//! Optional(Text)]`.
//!
//! The unifier compares operators exactly, so before this module an
//! `Abstraction` pattern never matched a stored `Scope`.
//!
//! # The three operations
//!
//! - **Open** replaces, in the body of a scope, every `Bound` of the opened
//!   frame by a value. The occurrence at crossing depth `c` (the number of
//!   stored scopes passed since the body root) refers to the frame exactly
//!   when its `depth` equals `c`. A smaller depth refers to an inner scope and
//!   stays. A larger depth cannot occur in a locally closed term and fails
//!   closed.
//! - **Close** is the inverse for an atom. It replaces the atom by
//!   `Bound { depth: c, slot: 0 }` and wraps the result in a new `Scope`.
//! - **Beta** of `(eval q a)` whose function value is a stored scope is open
//!   with the argument `a`. For a closed argument this is
//!   `MonikerScopeInstantiation.instantiate 0 a body`.
//!
//! Both traversals rebuild only the classes whose children change and
//! memoize on `(class, crossing)`, so shared subterms of the e-graph stay
//! shared and each pair is visited once. They never rewrite a hash-consed
//! leaf in place; the derivation record
//! `docs/architecture/dovetail/ambient-binder/README.md` §2 shows why an
//! in-place de Bruijn rewrite over shared leaves is unsound.
//!
//! # Atoms
//!
//! An atom is a stored `Free` node with an `Absent` pretty name and an
//! identity that no `Free` node and no `SelectorFree` payload of the frame's
//! redex uses (`identity_floor`). Atoms of one frame are allocated
//! consecutively from that floor. A right-side local binder takes its atom
//! from the floor of the substitution values. An atom is therefore fresh for
//! every value it can meet, which is the condition of `allocate_rhs_binding`
//! in `TypedRewriteContext.v`.
//!
//! # Matching protocol
//!
//! The Horn evaluator reads an immutable graph. When an `Abstraction` pattern
//! meets a stored `Scope`, `scope_bridge_equations` looks up the opened body
//! in the evaluator's `ScopeOpenings`. If it is present, the binder variable
//! is bound to the atom and the body pattern is unified with the opened body.
//! If it is absent, the evaluator records a request and drops the branch. The
//! caller then materializes every request with the mutable graph and unifies
//! again from the start. Each pass adds at least one opening, and the redex
//! has finitely many scopes, so the loop ends; the last pass has no request
//! and its solutions are complete.
//!
//! The same protocol answers the pattern `(eval q x)` when `x` is bound to an
//! atom of this evaluation: `q` is the scope that closes the atom out of the
//! matched value (Miller's pattern fragment, one bound-variable argument).
//!
//! # Dependencies and escape
//!
//! After matching, `admits_dependencies` checks every variable value against
//! its allowance: its `dependency_scope`, extended for the source of a
//! `Transition` premise by the binders that enclose its left occurrences
//! (deviation D2 of the MS3 notes; `CoreStep` runs a premise in
//! `ambient ++ introduced_scope`). This is `check_dependency_bound` with the
//! atoms as the observed binder identities. At frame completion
//! `output_escapes` refuses an output that still contains an atom of the
//! frame.
//!
//! # Formal anchors
//!
//! `R/formal/rocq/rewrite_extension/theories/TypedRewriteContext.v`:
//! `check_dependency_bound` (242), `dependency_allowance_check_is_exact`
//! (252), `allocate_rhs_binding` (364),
//! `closing_and_opening_a_representable_binder_preserves_its_identity` (470),
//! `nominal_replacement_commutes_with_existing_moniker_instantiation` (1349),
//! `a_reverse_scope_extrusion_match_cannot_capture_ambient_dependencies`
//! (1625). `R/formal/rocq/rho_bridge/theories/MonikerScopeInstantiation.v`:
//! `instantiate`. The generated property tests in
//! `tests/scope_bridge.rs` mirror them; Rust behavior is not proved (ruling
//! D9).

use std::cmp::Ordering;

use super::*;
use mettail_grammar_core::{TheoryImagePremiseFormV1, TheoryVariableRoleV1};

/// Exact machine tag of `TheoryImageOperatorV1::Abstraction` (`view_ground`).
const ABSTRACTION_TAG: u8 = 1;
/// Exact machine tag of `TheoryImageOperatorV1::Substitution` (`view_ground`).
const SUBSTITUTION_TAG: u8 = 2;
/// Exact machine tag of `TheoryImageOperatorV1::Collection` (`view_ground`).
const COLLECTION_TAG: u8 = 3;

// ------------------------------------------------------------------ atoms

/// Whether `operator` is a stored head or a stored scalar. Such a node binds
/// no name, so a freshness search continues into its children.
pub(super) fn is_stored_field_operator(operator: &FramedSemanticOperator) -> bool {
    let segments = operator.payload_segments();
    operator.stable_discriminant() == THEORY_OPERATOR_DISCRIMINANT
        && segments.len() == 2
        && segments[0].as_slice() == THEORY_STORED_FIELD_DOMAIN
}

/// The unsigned scalar stored in the childless class `class`.
fn stored_unsigned<C>(
    egraph: &EGraph<FramedSemanticOperator>,
    class: EClassId,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<u64, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let [node] = egraph.nodes(egraph.find(class)) else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    if !node.children.is_empty() {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    match stored_scalar_view(&node.op, work, work_limit, is_cancelled)? {
        Some(RuntimeLiteralRef::Integer(value)) => {
            u64::try_from(value).map_err(|_| SemanticMatchUndetermined::InvalidImageEvidence)
        },
        _ => Err(SemanticMatchUndetermined::InvalidImageEvidence),
    }
}

/// The smallest identity above every `Free` identity and every
/// `SelectorFree` identity reachable from `roots`, or 0 when there is none.
pub(super) fn identity_floor<C>(
    egraph: &EGraph<FramedSemanticOperator>,
    roots: &[EClassId],
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<u64, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let mut pending = Vec::new();
    pending
        .try_reserve_exact(roots.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    pending.extend(roots.iter().map(|root| egraph.find(*root)));
    let mut visited = BTreeSet::new();
    let mut highest = None;
    while let Some(class) = pending.pop() {
        charge_work(work, work_limit, is_cancelled)?;
        let class = egraph.find(class);
        if !visited.insert(class) {
            continue;
        }
        let [node] = egraph.nodes(class) else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        if let Some(
            StoredFieldHead::Free { .. } | StoredFieldHead::Payload(StoredPayloadTag::SelectorFree),
        ) = StoredFieldHead::decode(&node.op, node.children.len())
        {
            let identity =
                stored_unsigned(egraph, node.children[0], work, work_limit, is_cancelled)?;
            highest = Some(highest.map_or(identity, |current: u64| current.max(identity)));
            continue;
        }
        pending
            .try_reserve(node.children.len())
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        pending.extend(node.children.iter().map(|child| egraph.find(*child)));
    }
    match highest {
        None => Ok(0),
        Some(highest) => highest
            .checked_add(1)
            .ok_or(SemanticMatchUndetermined::InputLimitExceeded),
    }
}

/// Add the atom `Free { sort }[identity, Absent]`.
pub(super) fn add_atom(
    egraph: &mut EGraph<FramedSemanticOperator>,
    sort: TheorySortId,
    identity: u64,
) -> Result<EClassId, SemanticMatchUndetermined> {
    let scalar = encode_stored_scalar(&TheoryLiteralV1::Integer(i128::from(identity)))?;
    let identity = egraph
        .try_add_with_budget(ENode::leaf(scalar))
        .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)?;
    let absent = egraph
        .try_add_with_budget(ENode::new(
            StoredFieldHead::Payload(StoredPayloadTag::Absent).encode()?,
            Vec::new(),
        ))
        .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)?;
    let mut children = Vec::new();
    children
        .try_reserve_exact(2)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    children.push(egraph.find(identity));
    children.push(egraph.find(absent));
    let atom = egraph
        .try_add_with_budget(ENode::new(StoredFieldHead::Free { sort }.encode()?, children))
        .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)?;
    Ok(egraph.find(atom))
}

/// The identity of `class` when it is a stored `Free` node of sort `sort`.
fn free_identity<C>(
    egraph: &EGraph<FramedSemanticOperator>,
    class: EClassId,
    sort: Option<TheorySortId>,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<Option<u64>, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let [node] = egraph.nodes(egraph.find(class)) else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    match StoredFieldHead::decode(&node.op, node.children.len()) {
        Some(StoredFieldHead::Free { sort: actual }) if sort.is_none_or(|sort| sort == actual) => {
            stored_unsigned(egraph, node.children[0], work, work_limit, is_cancelled).map(Some)
        },
        _ => Ok(None),
    }
}

// ------------------------------------------------------ open and close

/// What one traversal of a scope body replaces.
#[derive(Clone, Copy)]
enum FrameRewrite {
    /// Replace each `Bound` of the opened frame by `replacement`.
    Open {
        replacement: EClassId,
        domain: TheorySortId,
    },
    /// Replace the atom by a `Bound` of the new frame.
    Close {
        atom: EClassId,
        identity: u64,
        domain: TheorySortId,
    },
}

/// The decision for one visited class.
enum RebuildStep {
    Keep,
    Replace(EClassId),
    Bind,
    Descend {
        operator: FramedSemanticOperator,
        children: Vec<EClassId>,
        inner: u32,
    },
}

enum RebuildTask {
    Visit {
        class: EClassId,
        crossing: u32,
    },
    Finish {
        class: EClassId,
        crossing: u32,
        operator: FramedSemanticOperator,
        children: Vec<EClassId>,
        value_base: usize,
    },
}

/// One traversal request of `rewrite_under_frame`.
struct FrameRewriteRequest<'image> {
    image: &'image TheorySemanticImageV1,
    root: EClassId,
    rewrite: FrameRewrite,
    limits: TermConstructionLimits,
}

fn rebuild_step<C>(
    egraph: &EGraph<FramedSemanticOperator>,
    class: EClassId,
    crossing: u32,
    rewrite: FrameRewrite,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<RebuildStep, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    if let FrameRewrite::Close { atom, .. } = rewrite {
        if class == atom {
            return Ok(RebuildStep::Bind);
        }
    }
    let [node] = egraph.nodes(class) else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    let head = StoredFieldHead::decode(&node.op, node.children.len());
    match head {
        Some(StoredFieldHead::Bound { sort, depth, slot }) => {
            return match (rewrite, depth.cmp(&crossing)) {
                (_, Ordering::Less) => Ok(RebuildStep::Keep),
                (FrameRewrite::Open { replacement, domain }, Ordering::Equal)
                    if slot == 0 && sort == domain =>
                {
                    Ok(RebuildStep::Replace(replacement))
                },
                // A deeper reference, or one into the frame that close is
                // creating, is not locally closed.
                _ => Err(SemanticMatchUndetermined::InvalidImageEvidence),
            };
        },
        Some(StoredFieldHead::Payload(StoredPayloadTag::SelectorBound)) => {
            let depth = stored_unsigned(egraph, node.children[0], work, work_limit, is_cancelled)?;
            return match (rewrite, depth.cmp(&u64::from(crossing))) {
                (_, Ordering::Less) => Ok(RebuildStep::Keep),
                // A guest selector of the opened frame has no verified free
                // form, so the bridge fails closed (MS3 notes, open point 4).
                (FrameRewrite::Open { .. }, Ordering::Equal) => {
                    Err(SemanticMatchUndetermined::PremiseEvaluationUnavailable)
                },
                _ => Err(SemanticMatchUndetermined::InvalidImageEvidence),
            };
        },
        Some(StoredFieldHead::Payload(StoredPayloadTag::SelectorFree)) => {
            if let FrameRewrite::Close { identity, .. } = rewrite {
                let selected =
                    stored_unsigned(egraph, node.children[0], work, work_limit, is_cancelled)?;
                if selected == identity {
                    return Err(SemanticMatchUndetermined::PremiseEvaluationUnavailable);
                }
            }
            return Ok(RebuildStep::Keep);
        },
        Some(StoredFieldHead::Free { .. }) => return Ok(RebuildStep::Keep),
        _ => {},
    }
    if node.children.is_empty() {
        return Ok(RebuildStep::Keep);
    }
    let inner = match head {
        Some(StoredFieldHead::Scope { .. }) => crossing
            .checked_add(1)
            .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?,
        _ => crossing,
    };
    let mut children = Vec::new();
    children
        .try_reserve_exact(node.children.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    children.extend(node.children.iter().map(|child| egraph.find(*child)));
    Ok(RebuildStep::Descend {
        operator: node.op.clone(),
        children,
        inner,
    })
}

/// Restore the canonical child order of a rebuilt unordered collection.
fn recanonicalize<C>(
    image: &TheorySemanticImageV1,
    operator: &FramedSemanticOperator,
    egraph: &mut EGraph<FramedSemanticOperator>,
    children: &mut Vec<EClassId>,
    limits: TermConstructionLimits,
    work: &mut u64,
    is_cancelled: &mut C,
) -> Result<(), SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let Some([COLLECTION_TAG, payload @ ..]) = exact_theory_operator_bytes(operator) else {
        return Ok(());
    };
    if payload.len() != 9 {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    let kind = decode_runtime_collection_kind(payload[8])?;
    if kind == CollectionKind::List {
        return Ok(());
    }
    let collection = TheoryImageOperatorV1::Collection {
        sort: TheorySortId(read_u32(&payload[..4])),
        element: TheorySortId(read_u32(&payload[4..8])),
        kind,
    };
    canonicalize_collection_children(
        CollectionCanonicalization {
            image,
            operator: &collection,
            pathmap_mode: None,
            limits,
        },
        egraph,
        children,
        work,
        is_cancelled,
    )
}

fn push_value(
    values: &mut Vec<EClassId>,
    value: EClassId,
) -> Result<(), SemanticMatchUndetermined> {
    values
        .try_reserve(1)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    values.push(value);
    Ok(())
}

/// Apply `request.rewrite` to the scope body `request.root` with an explicit
/// stack. The result shares every class whose children do not change.
fn rewrite_under_frame<C>(
    request: FrameRewriteRequest<'_>,
    egraph: &mut EGraph<FramedSemanticOperator>,
    work: &mut u64,
    is_cancelled: &mut C,
) -> Result<EClassId, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let FrameRewriteRequest { image, root, rewrite, limits } = request;
    let mut tasks = Vec::new();
    tasks
        .try_reserve_exact(1)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    tasks.push(RebuildTask::Visit { class: egraph.find(root), crossing: 0 });
    let mut values = Vec::new();
    let mut memo = BTreeMap::new();
    while let Some(task) = tasks.pop() {
        charge_work(work, limits.work, is_cancelled)?;
        match task {
            RebuildTask::Visit { class, crossing } => {
                let class = egraph.find(class);
                if let Some(done) = memo.get(&(class, crossing)) {
                    push_value(&mut values, *done)?;
                    continue;
                }
                let result = match rebuild_step(
                    egraph,
                    class,
                    crossing,
                    rewrite,
                    work,
                    limits.work,
                    is_cancelled,
                )? {
                    RebuildStep::Keep => class,
                    RebuildStep::Replace(replacement) => egraph.find(replacement),
                    RebuildStep::Bind => {
                        let FrameRewrite::Close { domain, .. } = rewrite else {
                            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                        };
                        let bound =
                            StoredFieldHead::Bound { sort: domain, depth: crossing, slot: 0 };
                        let added = egraph
                            .try_add_with_budget(ENode::new(bound.encode()?, Vec::new()))
                            .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)?;
                        egraph.find(added)
                    },
                    RebuildStep::Descend { operator, children, inner } => {
                        tasks
                            .try_reserve(children.len().saturating_add(1))
                            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                        let visits = clone_copy_slice(&children)?;
                        tasks.push(RebuildTask::Finish {
                            class,
                            crossing,
                            operator,
                            children,
                            value_base: values.len(),
                        });
                        for child in visits.into_iter().rev() {
                            tasks.push(RebuildTask::Visit { class: child, crossing: inner });
                        }
                        continue;
                    },
                };
                memo.insert((class, crossing), result);
                push_value(&mut values, result)?;
            },
            RebuildTask::Finish {
                class,
                crossing,
                operator,
                children,
                value_base,
            } => {
                let mut rebuilt =
                    take_construction_values(&mut values, value_base, children.len())?;
                let result = if rebuilt == children {
                    class
                } else {
                    recanonicalize(
                        image,
                        &operator,
                        egraph,
                        &mut rebuilt,
                        limits,
                        work,
                        is_cancelled,
                    )?;
                    let added = egraph
                        .try_add_with_budget(ENode::new(operator, rebuilt))
                        .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)?;
                    egraph.find(added)
                };
                memo.insert((class, crossing), result);
                push_value(&mut values, result)?;
            },
        }
    }
    match values.as_slice() {
        [value] => Ok(*value),
        _ => Err(SemanticMatchUndetermined::InvalidImageEvidence),
    }
}

/// Open the unary stored scope `scope` with `replacement`.
pub(super) struct OpenScope<'image> {
    pub(super) image: &'image TheorySemanticImageV1,
    pub(super) scope: EClassId,
    pub(super) replacement: EClassId,
    pub(super) limits: TermConstructionLimits,
}

/// Open a stored scope: its body with every `Bound` of its frame replaced by
/// `request.replacement`. A multiple scope fails closed, because `^` and
/// `eval` are unary.
pub(super) fn open_scope<C>(
    request: OpenScope<'_>,
    egraph: &mut EGraph<FramedSemanticOperator>,
    work: &mut u64,
    is_cancelled: &mut C,
) -> Result<EClassId, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let OpenScope { image, scope, replacement, limits } = request;
    let scope = egraph.find(scope);
    let (sort, body) = {
        let [node] = egraph.nodes(scope) else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        match StoredFieldHead::decode(&node.op, node.children.len()) {
            Some(StoredFieldHead::Scope { sort, multiple: false, arity: 1 }) => {
                (sort, node.children[0])
            },
            Some(StoredFieldHead::Scope { multiple: true, .. }) => {
                return Err(SemanticMatchUndetermined::PremiseEvaluationUnavailable);
            },
            _ => return Err(SemanticMatchUndetermined::InvalidImageEvidence),
        }
    };
    let TheorySortKindImageV1::Function { domain, .. } = runtime_sort_kind(image, sort)? else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    let domain = *domain;
    rewrite_under_frame(
        FrameRewriteRequest {
            image,
            root: body,
            rewrite: FrameRewrite::Open {
                replacement: egraph.find(replacement),
                domain,
            },
            limits,
        },
        egraph,
        work,
        is_cancelled,
    )
}

/// Close the atom `atom` out of `body` into a new scope of sort `function`.
pub(super) struct CloseScope<'image> {
    pub(super) image: &'image TheorySemanticImageV1,
    pub(super) body: EClassId,
    pub(super) atom: EClassId,
    pub(super) function: TheorySortId,
    pub(super) limits: TermConstructionLimits,
}

/// Close an atom: a new `Scope { function, false, 1 }` whose body is
/// `request.body` with the atom replaced by the frame's `Bound`.
pub(super) fn close_scope<C>(
    request: CloseScope<'_>,
    egraph: &mut EGraph<FramedSemanticOperator>,
    work: &mut u64,
    is_cancelled: &mut C,
) -> Result<EClassId, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let CloseScope { image, body, atom, function, limits } = request;
    let TheorySortKindImageV1::Function { domain, multiple, .. } =
        runtime_sort_kind(image, function)?
    else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    if *multiple {
        return Err(SemanticMatchUndetermined::PremiseEvaluationUnavailable);
    }
    let domain = *domain;
    let atom = egraph.find(atom);
    let identity = free_identity(egraph, atom, Some(domain), work, limits.work, is_cancelled)?
        .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
    let closed = rewrite_under_frame(
        FrameRewriteRequest {
            image,
            root: body,
            rewrite: FrameRewrite::Close { atom, identity, domain },
            limits,
        },
        egraph,
        work,
        is_cancelled,
    )?;
    let mut children = Vec::new();
    children
        .try_reserve_exact(1)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    children.push(closed);
    let scope = StoredFieldHead::Scope {
        sort: function,
        multiple: false,
        arity: 1,
    };
    let added = egraph
        .try_add_with_budget(ENode::new(scope.encode()?, children))
        .ok_or(SemanticMatchUndetermined::EGraphNodeBudgetExhausted)?;
    Ok(egraph.find(added))
}

// ------------------------------------------------------ Horn matching

/// One request that a pass could not answer from the immutable graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ScopeRequest {
    /// Open `scope` with the atom of `binder`.
    Open {
        scope: EClassId,
        binder: ScopedClauseVariable,
        domain: TheorySortId,
    },
    /// Close `atom` out of `body` into a scope of sort `function`.
    Close {
        body: EClassId,
        atom: EClassId,
        function: TheorySortId,
    },
}

/// The openings of one rule's Horn matching against one redex. The default
/// value is disabled: an evaluator that never materializes requests keeps the
/// earlier operator mismatch.
#[derive(Default)]
pub(super) struct ScopeOpenings {
    enabled: bool,
    next_identity: Option<u64>,
    atoms: BTreeMap<ScopedClauseVariable, EClassId>,
    atom_classes: BTreeSet<EClassId>,
    opened: BTreeMap<(EClassId, ScopedClauseVariable), EClassId>,
    closed: BTreeMap<(EClassId, EClassId), EClassId>,
    requests: Vec<ScopeRequest>,
    requested: BTreeSet<ScopeRequest>,
}

impl ScopeOpenings {
    /// The table of a transition rule's Horn matching, whose caller
    /// materializes the requests between passes.
    pub(super) fn enabled() -> Self {
        Self { enabled: true, ..Self::default() }
    }

    /// Whether the last pass recorded a request.
    pub(super) fn has_requests(&self) -> bool {
        !self.requests.is_empty()
    }

    fn request(&mut self, request: ScopeRequest) -> Result<(), SemanticMatchUndetermined> {
        if self.requested.insert(request) {
            self.requests
                .try_reserve(1)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            self.requests.push(request);
        }
        Ok(())
    }

    fn allocate_identity<C>(
        &mut self,
        egraph: &EGraph<FramedSemanticOperator>,
        redex: EClassId,
        work: &mut u64,
        work_limit: u64,
        is_cancelled: &mut C,
    ) -> Result<u64, SemanticMatchUndetermined>
    where
        C: FnMut() -> bool,
    {
        let next = match self.next_identity {
            Some(next) => next,
            None => identity_floor(egraph, &[redex], work, work_limit, is_cancelled)?,
        };
        self.next_identity = Some(
            next.checked_add(1)
                .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?,
        );
        Ok(next)
    }

    /// Materialize every request of the last pass with the mutable graph.
    pub(super) fn materialize<C>(
        &mut self,
        image: &TheorySemanticImageV1,
        egraph: &mut EGraph<FramedSemanticOperator>,
        redex: EClassId,
        work: &mut u64,
        limits: TermConstructionLimits,
        is_cancelled: &mut C,
    ) -> Result<(), SemanticMatchUndetermined>
    where
        C: FnMut() -> bool,
    {
        let requests = std::mem::take(&mut self.requests);
        for request in requests {
            charge_work(work, limits.work, is_cancelled)?;
            match request {
                ScopeRequest::Open { scope, binder, domain } => {
                    let atom = match self.atoms.get(&binder) {
                        Some(atom) => *atom,
                        None => {
                            let identity = self.allocate_identity(
                                egraph,
                                redex,
                                work,
                                limits.work,
                                is_cancelled,
                            )?;
                            let atom = add_atom(egraph, domain, identity)?;
                            self.atoms.insert(binder, atom);
                            self.atom_classes.insert(atom);
                            atom
                        },
                    };
                    let opened = open_scope(
                        OpenScope { image, scope, replacement: atom, limits },
                        egraph,
                        work,
                        is_cancelled,
                    )?;
                    self.opened.insert((egraph.find(scope), binder), opened);
                },
                ScopeRequest::Close { body, atom, function } => {
                    let scope = close_scope(
                        CloseScope { image, body, atom, function, limits },
                        egraph,
                        work,
                        is_cancelled,
                    )?;
                    self.closed
                        .insert((egraph.find(body), egraph.find(atom)), scope);
                },
            }
        }
        Ok(())
    }
}

/// One side of an operator mismatch in `unify_all`.
#[derive(Clone, Copy)]
pub(super) struct ScopeBridgeSide<'side> {
    pub(super) term: HornTermRef,
    pub(super) operator: &'side FramedSemanticOperator,
    pub(super) arguments: &'side [HornTermRef],
}

impl<C> HornEvaluator<'_, C>
where
    C: FnMut() -> bool,
{
    /// The equations that replace one operator mismatch between a rule
    /// pattern and a ground installed term, or `None` when the mismatch is
    /// not a scope bridge case or the pass must first materialize a request.
    pub(super) fn scope_bridge_equations(
        &mut self,
        left: ScopeBridgeSide<'_>,
        right: ScopeBridgeSide<'_>,
        sort: TheorySortId,
        substitution: &HornSubstitution,
    ) -> Result<Option<Vec<(HornTermRef, HornTermRef)>>, SemanticMatchUndetermined> {
        if !self.scope_openings.enabled {
            return Ok(None);
        }
        for (pattern, ground) in [(left, right), (right, left)] {
            let HornTermRef::Ground { class, .. } = ground.term else {
                continue;
            };
            if matches!(pattern.term, HornTermRef::Ground { .. }) {
                continue;
            }
            match exact_theory_operator_bytes(pattern.operator) {
                Some([ABSTRACTION_TAG, function @ ..]) if function.len() == 4 => {
                    let Some(StoredFieldHead::Scope { sort: scope_sort, multiple, arity }) =
                        StoredFieldHead::decode(ground.operator, ground.arguments.len())
                    else {
                        continue;
                    };
                    if TheorySortId(read_u32(function)) != sort || scope_sort != sort {
                        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
                    }
                    if multiple || arity != 1 {
                        return Err(SemanticMatchUndetermined::PremiseEvaluationUnavailable);
                    }
                    return self.opened_scope_equations(
                        pattern.arguments,
                        class,
                        ground.arguments,
                        sort,
                    );
                },
                Some([SUBSTITUTION_TAG, payload @ ..]) if payload.len() == 8 => {
                    return self.closed_body_equations(
                        pattern.arguments,
                        class,
                        TheorySortId(read_u32(&payload[4..])),
                        substitution,
                    );
                },
                _ => {},
            }
        }
        Ok(None)
    }

    /// `^x.body` against a stored scope: bind `x` to the atom and unify the
    /// body pattern with the opened body.
    fn opened_scope_equations(
        &mut self,
        pattern_arguments: &[HornTermRef],
        scope: EClassId,
        ground_arguments: &[HornTermRef],
        function: TheorySortId,
    ) -> Result<Option<Vec<(HornTermRef, HornTermRef)>>, SemanticMatchUndetermined> {
        let TheorySortKindImageV1::Function { domain, codomain, .. } =
            runtime_sort_kind(self.image, function)?
        else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        let (domain, codomain) = (*domain, *codomain);
        let [HornTermRef::Variable { variable: binder, sort: binder_sort }, body_pattern] =
            pattern_arguments
        else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        let [HornTermRef::Ground { sort: body_sort, .. }] = ground_arguments else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        if *binder_sort != domain || *body_sort != codomain {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        let scope = self.egraph.find(scope);
        let opened = self.scope_openings.opened.get(&(scope, *binder)).copied();
        let atom = self.scope_openings.atoms.get(binder).copied();
        let (Some(opened), Some(atom)) = (opened, atom) else {
            self.charge()?;
            self.scope_openings
                .request(ScopeRequest::Open { scope, binder: *binder, domain })?;
            return Ok(None);
        };
        let mut equations = Vec::new();
        equations
            .try_reserve_exact(2)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        // The binder equation comes first, so that every occurrence of the
        // binder in the body pattern meets the atom.
        equations.push((
            HornTermRef::Variable { variable: *binder, sort: domain },
            HornTermRef::Ground { class: atom, sort: domain },
        ));
        equations.push((*body_pattern, HornTermRef::Ground { class: opened, sort: codomain }));
        Ok(Some(equations))
    }

    /// `(eval q x)` against a ground value `body`, where `x` is bound to an
    /// atom of this evaluation: `q` is the scope that closes the atom out of
    /// `body`. Any other argument keeps the earlier mismatch.
    fn closed_body_equations(
        &mut self,
        pattern_arguments: &[HornTermRef],
        body: EClassId,
        function: TheorySortId,
        substitution: &HornSubstitution,
    ) -> Result<Option<Vec<(HornTermRef, HornTermRef)>>, SemanticMatchUndetermined> {
        let [function_pattern, argument_pattern] = pattern_arguments else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        let argument = self.view(*argument_pattern, substitution)?;
        let HornTermRef::Ground { class: argument, .. } = argument.term else {
            return Ok(None);
        };
        let atom = self.egraph.find(argument);
        if !self.scope_openings.atom_classes.contains(&atom) {
            return Ok(None);
        }
        let body = self.egraph.find(body);
        let Some(scope) = self.scope_openings.closed.get(&(body, atom)).copied() else {
            self.charge()?;
            self.scope_openings
                .request(ScopeRequest::Close { body, atom, function })?;
            return Ok(None);
        };
        let mut equations = Vec::new();
        equations
            .try_reserve_exact(1)
            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
        equations.push((*function_pattern, HornTermRef::Ground { class: scope, sort: function }));
        Ok(Some(equations))
    }
}

// ------------------------------------------- dependencies and escape

/// The atoms of one frame: binder variables bound to a stored `Free` node
/// whose identity is at or above the floor of the frame's redex. Every other
/// binder value (a nominal binder leaf, or a name of the redex) is not an
/// atom, so the nominal route keeps its earlier behavior.
fn frame_atoms<C>(
    rule: &TheoryRuleProgramV1,
    substitution: &ActionSubstitution,
    redex: EClassId,
    egraph: &EGraph<FramedSemanticOperator>,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<Vec<(TheoryVariableId, EClassId)>, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let mut candidates = Vec::new();
    for declaration in &rule.variables {
        if declaration.role != TheoryVariableRoleV1::Binder {
            continue;
        }
        let Some(value) = action_lookup(substitution, declaration.id) else {
            continue;
        };
        let value = egraph.find(value);
        if let Some(identity) = free_identity(egraph, value, None, work, work_limit, is_cancelled)?
        {
            candidates
                .try_reserve(1)
                .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
            candidates.push((declaration.id, value, identity));
        }
    }
    if candidates.is_empty() {
        return Ok(Vec::new());
    }
    let floor = identity_floor(egraph, &[redex], work, work_limit, is_cancelled)?;
    let mut atoms = Vec::new();
    atoms
        .try_reserve_exact(candidates.len())
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    atoms.extend(
        candidates
            .into_iter()
            .filter(|(_, _, identity)| *identity >= floor)
            .map(|(binder, atom, _)| (binder, atom)),
    );
    Ok(atoms)
}

/// Whether `variable` is the source of a `Transition` premise of `rule`.
fn is_premise_source(rule: &TheoryRuleProgramV1, variable: TheoryVariableId) -> bool {
    rule.premises.iter().any(|premise| {
        matches!(
            premise.form,
            TheoryImagePremiseFormV1::Transition { source, .. } if source == variable
        )
    })
}

/// The binders of `Abstraction` patterns that enclose an occurrence of
/// `variable` in the left side of `rule`.
fn left_enclosing_binders<C>(
    rule: &TheoryRuleProgramV1,
    variable: TheoryVariableId,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<Vec<TheoryVariableId>, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    // Each scope row is (parent row, binder); a pending term carries the row
    // of its innermost enclosing binder.
    let mut scopes: Vec<(Option<usize>, TheoryVariableId)> = Vec::new();
    let mut pending: Vec<(mettail_grammar_core::TheoryTermId, Option<usize>)> = Vec::new();
    pending
        .try_reserve_exact(1)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    pending.push((rule.left, None));
    let mut enclosing = Vec::new();
    while let Some((term, scope)) = pending.pop() {
        charge_work(work, work_limit, is_cancelled)?;
        let node = rule
            .terms
            .get(term.0 as usize)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        let occurs = match &node.form {
            TheoryImageTermFormV1::Slot(slot) => *slot == variable,
            TheoryImageTermFormV1::Apply {
                operator, arguments, slots, remainder, ..
            } => {
                let inner = match (operator, slots.as_slice()) {
                    (TheoryImageOperatorV1::Abstraction { .. }, [binder]) => {
                        scopes
                            .try_reserve(1)
                            .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                        scopes.push((scope, *binder));
                        Some(scopes.len() - 1)
                    },
                    _ => scope,
                };
                pending
                    .try_reserve(arguments.len())
                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                pending.extend(arguments.iter().map(|argument| (*argument, inner)));
                *remainder == Some(variable)
                    || (!matches!(operator, TheoryImageOperatorV1::Abstraction { .. })
                        && slots.contains(&variable))
            },
            TheoryImageTermFormV1::Map { sources, body, .. } => {
                pending
                    .try_reserve(sources.len().saturating_add(1))
                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                pending.extend(sources.iter().map(|source| (*source, scope)));
                pending.push((*body, scope));
                false
            },
        };
        if !occurs {
            continue;
        }
        let mut row = scope;
        while let Some(index) = row {
            charge_work(work, work_limit, is_cancelled)?;
            let (parent, binder) = *scopes
                .get(index)
                .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
            if !enclosing.contains(&binder) {
                enclosing
                    .try_reserve(1)
                    .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                enclosing.push(binder);
            }
            row = parent;
        }
    }
    Ok(enclosing)
}

/// One matched substitution of `rule` against `redex`.
pub(super) struct DependencyCheck<'rule> {
    pub(super) rule: &'rule TheoryRuleProgramV1,
    pub(super) substitution: &'rule ActionSubstitution,
    pub(super) redex: EClassId,
}

/// `check_dependency_bound` for every bound variable: a value may contain the
/// atom of binder `b` only when `b` is in the variable's `dependency_scope`
/// or, for the source of a `Transition` premise, when `b` encloses one of its
/// left occurrences (MS3 deviation D2).
pub(super) fn admits_dependencies<C>(
    check: DependencyCheck<'_>,
    egraph: &EGraph<FramedSemanticOperator>,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<bool, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let DependencyCheck { rule, substitution, redex } = check;
    let atoms = frame_atoms(rule, substitution, redex, egraph, work, work_limit, is_cancelled)?;
    if atoms.is_empty() {
        return Ok(true);
    }
    for declaration in &rule.variables {
        if declaration.role == TheoryVariableRoleV1::Binder {
            continue;
        }
        let Some(value) = action_lookup(substitution, declaration.id) else {
            continue;
        };
        let enclosing = if is_premise_source(rule, declaration.id) {
            left_enclosing_binders(rule, declaration.id, work, work_limit, is_cancelled)?
        } else {
            Vec::new()
        };
        for (binder, atom) in &atoms {
            if declaration.dependency_scope.contains(binder) || enclosing.contains(binder) {
                continue;
            }
            if !freshness_holds(egraph, *atom, value, work, work_limit, is_cancelled)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// The output of one completed frame.
pub(super) struct EscapeScan<'rule> {
    pub(super) rule: &'rule TheoryRuleProgramV1,
    pub(super) substitution: &'rule ActionSubstitution,
    pub(super) redex: EClassId,
    pub(super) output: EClassId,
}

/// Whether the output still contains an atom of the frame: the escaped
/// dependency of `an_escaped_child_dependency_refuses_selected_family_support`.
pub(super) fn output_escapes<C>(
    scan: EscapeScan<'_>,
    egraph: &EGraph<FramedSemanticOperator>,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<bool, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let EscapeScan { rule, substitution, redex, output } = scan;
    let atoms = frame_atoms(rule, substitution, redex, egraph, work, work_limit, is_cancelled)?;
    for (_, atom) in &atoms {
        if !freshness_holds(egraph, *atom, output, work, work_limit, is_cancelled)? {
            return Ok(true);
        }
    }
    Ok(false)
}

// ------------------------------------------------- construction

/// How `instantiate_rule_term` builds one `Abstraction` node.
pub(super) enum AbstractionConstruction {
    /// The binder holds a value that is not an atom (the nominal route):
    /// keep the structural construction.
    Nominal,
    /// Evaluate the body in `environment`, then close `atom` into a stored
    /// scope.
    Scope {
        atom: EClassId,
        environment: Option<usize>,
    },
}

/// The atom allocator of one `instantiate_rule_term` call.
#[derive(Default)]
pub(super) struct LocalBinderAllocator {
    next_identity: Option<u64>,
}

/// The bindings visible to one template node: the construction environment
/// chain from `environment`, then the substitution.
#[derive(Clone, Copy)]
struct BindingScope<'scope> {
    environments: &'scope [TermConstructionEnvironment],
    environment: Option<usize>,
    substitution: &'scope ActionSubstitution,
}

impl LocalBinderAllocator {
    /// A fresh identity: above every name reachable from the substitution and
    /// from the construction environments, and above every earlier
    /// allocation of this call.
    fn allocate<C>(
        &mut self,
        scope: BindingScope<'_>,
        egraph: &EGraph<FramedSemanticOperator>,
        work: &mut u64,
        work_limit: u64,
        is_cancelled: &mut C,
    ) -> Result<u64, SemanticMatchUndetermined>
    where
        C: FnMut() -> bool,
    {
        let next =
            match self.next_identity {
                Some(next) => next,
                None => {
                    let bound = scope
                        .environments
                        .iter()
                        .map(|environment| environment.bindings.len())
                        .try_fold(scope.substitution.len(), usize::checked_add)
                        .ok_or(SemanticMatchUndetermined::OutputLimitExceeded)?;
                    let mut roots = Vec::new();
                    roots
                        .try_reserve_exact(bound)
                        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
                    roots.extend(scope.substitution.iter().map(|(_, class)| *class));
                    roots.extend(scope.environments.iter().flat_map(|environment| {
                        environment.bindings.iter().map(|(_, class)| *class)
                    }));
                    identity_floor(egraph, &roots, work, work_limit, is_cancelled)?
                },
            };
        self.next_identity = Some(
            next.checked_add(1)
                .ok_or(SemanticMatchUndetermined::InputLimitExceeded)?,
        );
        Ok(next)
    }
}

/// One `Abstraction` node of a template.
pub(super) struct AbstractionRequest<'request> {
    pub(super) image: &'request TheorySemanticImageV1,
    pub(super) function: TheorySortId,
    pub(super) slots: &'request [TheoryVariableId],
    pub(super) substitution: &'request ActionSubstitution,
    pub(super) environment: Option<usize>,
    pub(super) limits: TermConstructionLimits,
}

/// The value bound to `variable` in `scope`, without failing when it is
/// unbound. The chain walk is `construction_lookup`'s.
fn bound_value<C>(
    scope: BindingScope<'_>,
    variable: TheoryVariableId,
    egraph: &EGraph<FramedSemanticOperator>,
    work: &mut u64,
    work_limit: u64,
    is_cancelled: &mut C,
) -> Result<Option<EClassId>, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let mut environment = scope.environment;
    while let Some(index) = environment {
        charge_work(work, work_limit, is_cancelled)?;
        let frame = scope
            .environments
            .get(index)
            .ok_or(SemanticMatchUndetermined::InvalidImageEvidence)?;
        if let Some((_, class)) = frame.bindings.iter().find(|(name, _)| *name == variable) {
            return Ok(Some(egraph.find(*class)));
        }
        if frame.parent.is_some_and(|parent| parent >= index) {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        }
        environment = frame.parent;
    }
    Ok(action_lookup(scope.substitution, variable).map(|class| egraph.find(class)))
}

/// Decide how to build `^x.body`. A binder bound to an atom closes that atom
/// (a left binder reused on the right). An unbound binder is a right-side
/// local binder: it gets a fresh atom in a new environment
/// (`allocate_rhs_binding`). Any other value keeps the nominal construction.
pub(super) fn prepare_abstraction<C>(
    request: AbstractionRequest<'_>,
    environments: &mut Vec<TermConstructionEnvironment>,
    allocator: &mut LocalBinderAllocator,
    egraph: &mut EGraph<FramedSemanticOperator>,
    work: &mut u64,
    is_cancelled: &mut C,
) -> Result<AbstractionConstruction, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let AbstractionRequest {
        image,
        function,
        slots,
        substitution,
        environment,
        limits,
    } = request;
    let [binder] = slots else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    let TheorySortKindImageV1::Function { domain, multiple, .. } =
        runtime_sort_kind(image, function)?
    else {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    };
    let (domain, multiple) = (*domain, *multiple);
    let scope = BindingScope { environments, environment, substitution };
    let bound = bound_value(scope, *binder, egraph, work, limits.work, is_cancelled)?;
    if let Some(value) = bound {
        if free_identity(egraph, value, Some(domain), work, limits.work, is_cancelled)?.is_none() {
            return Ok(AbstractionConstruction::Nominal);
        }
        if multiple {
            return Err(SemanticMatchUndetermined::PremiseEvaluationUnavailable);
        }
        return Ok(AbstractionConstruction::Scope { atom: value, environment });
    }
    if multiple {
        return Err(SemanticMatchUndetermined::PremiseEvaluationUnavailable);
    }
    let identity = allocator.allocate(scope, egraph, work, limits.work, is_cancelled)?;
    let atom = add_atom(egraph, domain, identity)?;
    let mut bindings = Vec::new();
    bindings
        .try_reserve_exact(1)
        .map_err(|_| SemanticMatchUndetermined::AllocationFailed)?;
    bindings.push((*binder, atom));
    environments
        .try_reserve(1)
        .map_err(|_| SemanticMatchUndetermined::OutputLimitExceeded)?;
    let index = environments.len();
    environments.push(TermConstructionEnvironment { parent: environment, bindings });
    Ok(AbstractionConstruction::Scope { atom, environment: Some(index) })
}

/// One application `(eval f a)` of a template.
pub(super) struct StoredApplication<'request> {
    pub(super) image: &'request TheorySemanticImageV1,
    pub(super) function: TheorySortId,
    pub(super) children: &'request [EClassId],
    pub(super) limits: TermConstructionLimits,
}

/// Beta of an application whose function value is a stored scope: the opened
/// body with the argument. `None` keeps the structural `Substitution` node
/// (a nominal function value).
pub(super) fn apply_stored_scope<C>(
    request: StoredApplication<'_>,
    egraph: &mut EGraph<FramedSemanticOperator>,
    work: &mut u64,
    is_cancelled: &mut C,
) -> Result<Option<EClassId>, SemanticMatchUndetermined>
where
    C: FnMut() -> bool,
{
    let StoredApplication { image, function, children, limits } = request;
    let [function_value, argument] = children else {
        return Ok(None);
    };
    let function_value = egraph.find(*function_value);
    let scope_sort = {
        let [node] = egraph.nodes(function_value) else {
            return Err(SemanticMatchUndetermined::InvalidImageEvidence);
        };
        match StoredFieldHead::decode(&node.op, node.children.len()) {
            Some(StoredFieldHead::Scope { sort, .. }) => sort,
            _ => return Ok(None),
        }
    };
    if scope_sort != function {
        return Err(SemanticMatchUndetermined::InvalidImageEvidence);
    }
    open_scope(
        OpenScope {
            image,
            scope: function_value,
            replacement: *argument,
            limits,
        },
        egraph,
        work,
        is_cancelled,
    )
    .map(Some)
}
