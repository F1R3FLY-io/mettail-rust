//! Bounded structural paths to maximal installed reflected terms in a subject.
//!
//! The scan follows the model `LookaheadOccurrencePaths.v` (M0a of design 25)
//! in `formal/rocq/runtime_grammar/theories`. A path indexes the flattened
//! *children* of each visited term, starting at zero. The children of a `Par`
//! come in this order:
//!
//! 1. sends: the channel, then each datum;
//! 2. receives: the patterns and the source of each bind, then the body and
//!    the condition;
//! 3. news: the body, then the injections in key order;
//! 4. expressions, in slot order:
//!    - an operator gives its operands, and a method gives its target and
//!      then its arguments;
//!    - a list, a tuple or a set gives its items, and a map gives each key
//!      and then its value;
//!    - a PathMap gives, for each entry in trie order, the decoded key and
//!      then the value in map mode;
//!    - a zipper gives the entries of its PathMap, then one child for each
//!      element of its cursor;
//!    - a reflected list in a composite `Par` gives one synthesized child:
//!      the one-expression `Par` that holds the list alone;
//! 5. matches: the target, then the pattern, the body and the guard of each
//!    case;
//! 6. bundles: the body;
//! 7. connectives: the operands;
//! 8. conditionals: the condition, then the two branches.
//!
//! A missing optional field uses no index. In an exact list (a `Par` that is
//! one list expression and nothing else) the list gives its items, also when
//! its head is a reflected tag. Thus a lookup through an installed root keeps
//! the paths of the earlier scanner. At the subject root, a reflected list in
//! a composite `Par` gives no child. The roster names its expression slot
//! instead: the `["expr", index]` locator of a v3 claim.
//!
//! The innermost field that holds an occurrence sets its
//! [`OccurrenceClass`]. A synthesized child keeps the class of its parent.
//! The scan does not visit unforgeable names, `cost_signed_terms` or
//! `cost_stacks`. The path is structural. It grants no installed-language
//! authority.
//!
//! The scan is iterative. It keeps one explicit stack of levels and reads
//! each PathMap through a read zipper in trie order. It decodes one key at a
//! time and charges the key length to the [`ReflectedCodecBudget`] before it
//! decodes the key. Decoded keys and cursor elements live in an
//! [`OccurrenceArena`] that the caller owns.

use std::borrow::Cow;
use std::fmt;

use mettail_rholang_codegen::{parse_reflected_tag, DynamicReflectionError, ReflectedCodecBudget};
use models::rhoapi::connective::ConnectiveInstance;
use models::rhoapi::expr::ExprInstance;
use models::rhoapi::g_unforgeable::UnfInstance;
use models::rhoapi::{EPathMap, EZipper, Expr, Par};
use models::rust::canonical_path::{decode_trie_path, segment_extent, CodecError};
use models::rust::epathmap_trie_codec::EPathMapRepr;
use models::rust::pathmap_integration::{
    path_elements, segments_to_key, CursorKind, RholangMapPathMap, RholangSetPathMap,
};
// `get_val`, which `next_entry` calls, comes from the supertrait
// `ZipperReadOnlyValues` of its bound, so that trait needs no import.
use pathmap::zipper::{ReadZipperUntracked, ZipperMoving, ZipperReadOnlyIteration};
use prost::Message;

const INSTALLED_FINGERPRINT_PREFIX: &str = "mettail-grammar-core-v1:";
// Logical retained slots, independent of host pointer width or allocator.
const CHILD_SLOT_BYTES: usize = 8;
const MAP_KEY_SLOT_BYTES: usize = 8;
// One retained `u32` index of a child path.
const PATH_INDEX_BYTES: usize = 4;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ScanError {
    Budget(DynamicReflectionError),
    AllocationFailed,
    PathOverflow,
    /// A visited PathMap key is not a canonical `Par` path. The runtime
    /// encoder writes only canonical keys, so this key did not come from it.
    MalformedPathMapKey(CodecError),
    /// A visited zipper cursor has an unknown kind, a Bare kind without
    /// exactly one segment, a segment that is not one complete segment, or
    /// segments that do not decode as one path.
    MalformedZipper,
    /// An installed reflected root sits where the walk refuses one: in a
    /// host value of a composite state, or in a host child of a v3 subject.
    CompositeReflectedRoot,
    ReificationDepthExceeded,
}

impl fmt::Display for ScanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Budget(error) => write!(f, "subject occurrence scan: {error}"),
            Self::AllocationFailed => f.write_str("subject occurrence scan: allocation failed"),
            Self::PathOverflow => f.write_str("subject occurrence scan: child path overflow"),
            Self::MalformedPathMapKey(error) => write!(
                f,
                "subject occurrence scan: PathMap key is not a canonical Par path ({error:?})"
            ),
            Self::MalformedZipper => {
                f.write_str("subject occurrence scan: zipper cursor is malformed")
            },
            Self::CompositeReflectedRoot => {
                f.write_str("subject occurrence scan: reflected FLT is embedded in a composite Par")
            },
            Self::ReificationDepthExceeded => {
                f.write_str("host configuration exceeds checked reification depth")
            },
        }
    }
}

impl From<DynamicReflectionError> for ScanError {
    fn from(error: DynamicReflectionError) -> Self {
        Self::Budget(error)
    }
}

/// The class of an occurrence (record 12034). The innermost field that
/// holds the occurrence sets the class. The class does not depend on
/// admission. Admission uses the class to select the result of a v2 claim:
/// a slot, an inert occurrence or a refusal (`LookaheadEngine::admit_subject`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum OccurrenceClass {
    /// The subject root, or a reflected expression slot of the root.
    TopLevel,
    /// A receive body or condition, a `new` body, a match case body or
    /// guard, or a branch of a conditional.
    Latent,
    /// A receive pattern, a match case pattern, a connective operand, or the
    /// pattern of an `EMatches` expression.
    Pattern,
    /// Every other field: channels, data, operands, items, keys, values,
    /// cursor elements, `new` injections and bundle bodies.
    Data,
}

/// The role of the field that holds a child. A role is never `TopLevel`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FieldRole {
    Latent,
    Pattern,
    Data,
}

impl FieldRole {
    fn class(self) -> OccurrenceClass {
        match self {
            Self::Latent => OccurrenceClass::Latent,
            Self::Pattern => OccurrenceClass::Pattern,
            Self::Data => OccurrenceClass::Data,
        }
    }
}

/// How the walk reached a child: through a field with a role, or as the
/// synthesized child of a reflected list in a composite `Par`.
enum Step {
    Held(FieldRole),
    Synthesized(String),
}

/// `step_class` of the model: a held field sets the class, and a
/// synthesized step keeps the class of the parent.
fn step_class(parent: OccurrenceClass, step: &Step) -> OccurrenceClass {
    match step {
        Step::Held(role) => role.class(),
        Step::Synthesized(_) => parent,
    }
}

/// A term that the scan visits or reports.
#[derive(Debug, Clone, Copy)]
pub(crate) enum OccurrenceTerm<'s> {
    /// A `Par` of the subject, or a decoded key or cursor element in the
    /// [`OccurrenceArena`].
    Par(&'s Par),
    /// A reflected list expression of a composite `Par`. It stands for the
    /// one-expression `Par` that holds the list alone, which no node of the
    /// subject is. `items` are the items of the list.
    Reflected { expr: &'s Expr, items: &'s [Par] },
}

impl<'s> OccurrenceTerm<'s> {
    /// The `Par` that this term designates. Only a reflected expression
    /// allocates: [`term_at_path`] charges that copy before it makes it.
    pub(crate) fn to_par(self) -> Cow<'s, Par> {
        match self {
            Self::Par(term) => Cow::Borrowed(term),
            Self::Reflected { expr, .. } => {
                Cow::Owned(Par::default().with_exprs(vec![expr.clone()]))
            },
        }
    }
}

/// A maximal installed reflected root at a child path. `fingerprint` only
/// identifies a candidate. The selected owner's adapter validates the term.
pub(crate) struct SubjectOccurrence<'s> {
    pub(crate) path: Vec<u32>,
    pub(crate) term: OccurrenceTerm<'s>,
    pub(crate) fingerprint: String,
    pub(crate) class: OccurrenceClass,
}

/// A reflected guest occupying one exact expression slot of the submitted
/// top-level `Par`. Unlike a v2 child path, this locator names the `Expr`
/// itself, including when ordinary host processes are parallel siblings.
pub(crate) struct TopLevelExprOccurrence<'a> {
    pub(crate) index: usize,
    pub(crate) expr: &'a Expr,
    pub(crate) fingerprint: String,
    items: &'a [Par],
}

/// The complete roster of one subject: first the reflected expression slots
/// of the root in slot order (the `AtExpr` locators of the model), then the
/// maximal installed roots at strictly increasing child paths (the `AtPath`
/// locators). An installed subject is one occurrence at the empty path.
pub(crate) struct OccurrenceRoster<'s> {
    pub(crate) top_level_exprs: Vec<TopLevelExprOccurrence<'s>>,
    pub(crate) paths: Vec<SubjectOccurrence<'s>>,
}

impl OccurrenceRoster<'_> {
    pub(crate) fn is_empty(&self) -> bool {
        self.top_level_exprs.is_empty() && self.paths.is_empty()
    }

    /// The laws of the model that every roster satisfies: the slots and the
    /// paths increase strictly, no path is a prefix of a later path, each
    /// fingerprint is an installed fingerprint, each reported term is a
    /// reflected list, and only the empty path has class `TopLevel`.
    fn satisfies_scan_laws(&self) -> bool {
        // In sorted order a prefix of a later path is also a prefix of its
        // next path, so adjacent pairs are sufficient.
        self.top_level_exprs
            .windows(2)
            .all(|pair| pair[0].index < pair[1].index)
            && self
                .paths
                .windows(2)
                .all(|pair| pair[0].path < pair[1].path && !pair[1].path.starts_with(&pair[0].path))
            && self.paths.iter().all(|occurrence| {
                occurrence
                    .fingerprint
                    .starts_with(INSTALLED_FINGERPRINT_PREFIX)
                    && (occurrence.class == OccurrenceClass::TopLevel) == occurrence.path.is_empty()
                    && match occurrence.term {
                        OccurrenceTerm::Par(term) => {
                            crate::language_install::exact_list(term).is_some()
                        },
                        OccurrenceTerm::Reflected { items, .. } => !items.is_empty(),
                    }
            })
    }
}

/// Storage for the keys and cursor elements that one scan or lookup
/// decodes. The caller owns it, so a roster or a lookup result can borrow a
/// decoded term without a copy. It keeps every decoded term until it is
/// dropped.
pub(crate) struct OccurrenceArena {
    decoded: typed_arena::Arena<Par>,
}

impl OccurrenceArena {
    pub(crate) fn new() -> Self {
        Self { decoded: typed_arena::Arena::new() }
    }

    fn alloc(&self, term: Par) -> &Par {
        self.decoded.alloc(term)
    }
}

impl Default for OccurrenceArena {
    fn default() -> Self {
        Self::new()
    }
}

/// What the walk does at an installed root or a synthesized child.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RootRule {
    /// Report the root with its path and class, and do not enter it.
    Collect,
    /// Refuse the walk with [`ScanError::CompositeReflectedRoot`].
    Refuse,
    /// Enter the root as ordinary syntax. The clone preflight of a guest
    /// uses this rule: nested constructor tags are not owner claims.
    Enter,
}

#[derive(Debug, Clone, Copy)]
struct WalkRules {
    roots: RootRule,
    /// Refuse a node more than this many levels below the start node.
    max_depth: Option<usize>,
    /// Charge each visited `Par` as storage that one iterative clone copies.
    clone_footprint: bool,
    /// Charge one unit of work for each visited node.
    visit_charge: bool,
}

/// The occurrence scan of a subject (v1 and v2).
const OCCURRENCE_SCAN: WalkRules = WalkRules {
    roots: RootRule::Collect,
    max_depth: None,
    clone_footprint: false,
    visit_charge: true,
};

/// The host children of a v3 subject: no hidden guest, and the clone
/// preflight of the host part.
const HOST_SCAN: WalkRules = WalkRules {
    roots: RootRule::Refuse,
    max_depth: None,
    clone_footprint: true,
    visit_charge: true,
};

/// The clone preflight of guest syntax.
const GUEST_COPY: WalkRules = WalkRules {
    roots: RootRule::Enter,
    max_depth: None,
    clone_footprint: true,
    visit_charge: false,
};

/// The host values of a composite state before reification.
fn host_value_check(max_depth: usize) -> WalkRules {
    WalkRules {
        roots: RootRule::Refuse,
        max_depth: Some(max_depth),
        clone_footprint: true,
        visit_charge: false,
    }
}

/// Enumerate the complete occurrence roster of a subject (model
/// `scan_subject`). An installed subject is one occurrence at the empty
/// path, and the scan does not enter it. Otherwise the roster holds each
/// reflected expression slot of a composite root, then each maximal
/// installed root below the root in strictly increasing path order. The
/// descendants of a reported root are its guest syntax, not separate owner
/// claims. Native literal roots have no reflected tag and require an
/// explicit v2 binding plus adapter validation at the caller.
pub(crate) fn scan_installed_occurrences<'s, C: FnMut() -> bool>(
    subject: &'s Par,
    arena: &'s OccurrenceArena,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<OccurrenceRoster<'s>, ScanError> {
    budget.charge(1, 0)?;
    if let Some(fingerprint) = installed_root_fingerprint(subject, budget)? {
        // The retained empty path holds no index.
        budget.charge(1, 0)?;
        let mut paths = Vec::new();
        paths
            .try_reserve_exact(1)
            .map_err(|_| ScanError::AllocationFailed)?;
        paths.push(SubjectOccurrence {
            path: Vec::new(),
            term: OccurrenceTerm::Par(subject),
            fingerprint,
            class: OccurrenceClass::TopLevel,
        });
        return Ok(OccurrenceRoster { top_level_exprs: Vec::new(), paths });
    }
    let mut top_level_exprs = Vec::new();
    let sources = expand(OccurrenceTerm::Par(subject), true, budget, Some(&mut top_level_exprs))?;
    let paths = walk(sources, OccurrenceClass::TopLevel, OCCURRENCE_SCAN, &[], arena, budget)?;
    let roster = OccurrenceRoster { top_level_exprs, paths };
    debug_assert!(roster.satisfies_scan_laws());
    Ok(roster)
}

/// [`scan_top_level_reflected_exprs_granted`] with no granted language.
#[cfg(test)]
pub(crate) fn scan_top_level_reflected_exprs<'a, C: FnMut() -> bool>(
    subject: &'a Par,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Vec<TopLevelExprOccurrence<'a>>, ScanError> {
    scan_top_level_reflected_exprs_granted(subject, &[], budget)
}

/// Discover the complete top-level product subset. Reflected top-level
/// expressions are retained as guest candidates; every other child is walked
/// with the ordinary fail-closed scanner, so a nested or transported FLT is
/// never silently omitted from the owner roster. The walk enters PathMap
/// entries and zipper cursors, and a nested composite reflected list is a
/// root that the walk refuses.
///
/// A host child may hold an installed root of a language in `granted` (the
/// granted `Data` languages of a v4 request): it is an inert `Data`
/// occurrence, and the walk checks it as host data. Every other installed
/// root in a host child refuses the scan.
pub(crate) fn scan_top_level_reflected_exprs_granted<'a, C: FnMut() -> bool>(
    subject: &'a Par,
    granted: &[String],
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Vec<TopLevelExprOccurrence<'a>>, ScanError> {
    budget.charge(1, 0)?;
    charge_clone_footprint(subject, budget)?;
    let arena = OccurrenceArena::new();
    let mut found = Vec::new();
    match (installed_root_fingerprint(subject, budget)?, subject.exprs.as_slice()) {
        // An installed subject is one exact list expression and nothing
        // else: that expression is the guest, and there is no host child.
        (
            Some(fingerprint),
            [expr @ Expr {
                expr_instance: Some(ExprInstance::EListBody(list)),
            }],
        ) => {
            budget.charge(1, CHILD_SLOT_BYTES)?;
            found
                .try_reserve_exact(1)
                .map_err(|_| ScanError::AllocationFailed)?;
            found.push(TopLevelExprOccurrence {
                index: 0,
                expr,
                fingerprint,
                items: &list.ps,
            });
        },
        _ => {
            let sources = expand(OccurrenceTerm::Par(subject), true, budget, Some(&mut found))?;
            walk(sources, OccurrenceClass::TopLevel, HOST_SCAN, granted, &arena, budget)?;
        },
    }
    // The eventual iterative clone copies the reflected syntax too. Walk it
    // separately for resource preflight, without treating nested constructor
    // tags as independent owner claims inside the maximal guest root.
    for occurrence in &found {
        walk(
            held_items(occurrence.items)?,
            OccurrenceClass::Data,
            GUEST_COPY,
            &[],
            &arena,
            budget,
        )?;
    }
    Ok(found)
}

/// [`split_preflighted_top_level_exprs`] at one position.
#[cfg(test)]
pub(crate) fn split_preflighted_top_level_expr(subject: &Par, index: usize) -> Option<(Par, Par)> {
    let (host, mut guests) = split_preflighted_top_level_exprs(subject, &[index])?;
    Some((host, guests.pop()?))
}

/// Copy a fully preflighted subject and move the top-level expressions at
/// `indexes` into their guest slots (model `multi_split`). The caller must
/// first run the bounded complete scan: that scan pays for the iterative
/// `Par` clone and establishes that the selected expressions are the
/// admitted reflected guests. The indexes must increase strictly. The guests
/// come back in index order, each a one-expression `Par`, and the host keeps
/// every other expression in its order. `None` refuses an empty, unsorted or
/// out-of-range index list, so a caller-controlled locator stays fallible.
pub(crate) fn split_preflighted_top_level_exprs(
    subject: &Par,
    indexes: &[usize],
) -> Option<(Par, Vec<Par>)> {
    let last = *indexes.last()?;
    if last >= subject.exprs.len() || indexes.windows(2).any(|pair| pair[0] >= pair[1]) {
        return None;
    }
    let mut host = subject.clone();
    let mut guests = Vec::new();
    guests.try_reserve_exact(indexes.len()).ok()?;
    // Remove from the highest index down, so each lower index still names
    // its expression, then restore index order.
    for &index in indexes.iter().rev() {
        let mut guest = Par::default();
        guest.exprs.push(host.exprs.remove(index));
        guests.push(guest);
    }
    guests.reverse();
    Some((host, guests))
}

fn charge_clone_footprint<C: FnMut() -> bool>(
    term: &Par,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), ScanError> {
    // The composite scanner is a preflight for one iterative `Par` clone.
    // Charge fixed storage and flat scalar bytes before that allocation.
    budget.charge(1, std::mem::size_of::<Par>())?;
    for expr in &term.exprs {
        let bytes = match expr.expr_instance.as_ref() {
            Some(ExprInstance::GString(value) | ExprInstance::GUri(value)) => value.len(),
            Some(ExprInstance::GByteArray(value) | ExprInstance::GBigInt(value)) => value.len(),
            Some(ExprInstance::GBigRat(value)) => value
                .numerator
                .len()
                .saturating_add(value.denominator.len()),
            Some(ExprInstance::GFixedPoint(value)) => value.unscaled.len(),
            _ => 0,
        };
        budget.charge(1, std::mem::size_of::<Expr>().saturating_add(bytes))?;
    }
    for unforgeable in &term.unforgeables {
        let bytes = match unforgeable.unf_instance.as_ref() {
            Some(UnfInstance::GPrivateBody(value)) => value.id.len(),
            Some(UnfInstance::GDeployIdBody(value)) => value.sig.len(),
            Some(UnfInstance::GDeployerIdBody(value)) => value.public_key.len(),
            _ => 0,
        };
        budget.charge(1, std::mem::size_of_val(unforgeable).saturating_add(bytes))?;
    }
    Ok(())
}

/// [`validate_reifiable_host_par_granted`] with no granted language.
#[cfg(test)]
pub(crate) fn validate_reifiable_host_par<C: FnMut() -> bool>(
    root: &Par,
    max_depth: usize,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), ScanError> {
    validate_reifiable_host_par_granted(root, max_depth, &[], budget)
}

/// Resource-check one borrowed host value before canonical reification. The
/// current host reifier uses protobuf encoding for channel sort keys, so its
/// recursion is bounded here before it can see a hostile deep channel. An
/// installed FLT in the host side is never silently assigned to the retained
/// guest slot. The check enters PathMap entries and zipper cursors, and it
/// counts the levels of decoded keys and cursor elements in the depth too.
///
/// An installed root of a language in `granted` (the granted `Data`
/// languages of a v4 request) is an inert `Data` occurrence: the check
/// enters it as ordinary host data. Every other installed root is refused.
pub(crate) fn validate_reifiable_host_par_granted<C: FnMut() -> bool>(
    root: &Par,
    max_depth: usize,
    granted: &[String],
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), ScanError> {
    charge_clone_footprint(root, budget)?;
    match installed_root_fingerprint(root, budget)? {
        Some(fingerprint) if !granted.iter().any(|label| *label == fingerprint) => {
            return Err(ScanError::CompositeReflectedRoot);
        },
        Some(_) | None => {},
    }
    let arena = OccurrenceArena::new();
    let sources = expand(OccurrenceTerm::Par(root), false, budget, None)?;
    walk(
        sources,
        OccurrenceClass::Data,
        host_value_check(max_depth),
        granted,
        &arena,
        budget,
    )?;
    Ok(())
}

/// Resolve an explicit binding path with the numbering of the scan (model
/// `resolve`). The first level uses the root rule and every later level does
/// not. Each level is expanded completely before the index is selected, so
/// a malformed key or cursor anywhere in a visited level refuses the lookup,
/// also when the index is out of range. This also permits a bound native
/// literal, which has no reflected tag for [`scan_installed_occurrences`] to
/// discover on its own. A synthesized child resolves to an owned copy of the
/// one-expression `Par` that holds its list, and the copy is charged first.
pub(crate) fn term_at_path<'s, C: FnMut() -> bool>(
    subject: &'s Par,
    arena: &'s OccurrenceArena,
    path: &[u32],
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Option<Cow<'s, Par>>, ScanError> {
    let mut term = OccurrenceTerm::Par(subject);
    let mut at_root = true;
    budget.charge(1, 0)?;
    for &index in path {
        // A lookup does not track classes.
        let mut level = Level::new(expand(term, at_root, budget, None)?, OccurrenceClass::TopLevel);
        let mut selected = None;
        let mut position = 0u32;
        while let Some(child) = level.next_child(arena, budget)? {
            budget.charge(1, CHILD_SLOT_BYTES)?;
            if position == index {
                selected = Some(child.term);
            }
            position = position.checked_add(1).ok_or(ScanError::PathOverflow)?;
        }
        let Some(next) = selected else {
            return Ok(None);
        };
        term = next;
        at_root = false;
        budget.charge(1, 0)?;
    }
    materialize(term, arena, budget).map(Some)
}

fn materialize<'s, C: FnMut() -> bool>(
    term: OccurrenceTerm<'s>,
    arena: &'s OccurrenceArena,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Cow<'s, Par>, ScanError> {
    match term {
        OccurrenceTerm::Par(_) => {},
        OccurrenceTerm::Reflected { items, .. } => {
            // Preflight the one iterative copy: the new `Par`, the list
            // expression, and the syntax of the items.
            budget.charge(1, std::mem::size_of::<Par>())?;
            budget.charge(1, std::mem::size_of::<Expr>())?;
            walk(held_items(items)?, OccurrenceClass::Data, GUEST_COPY, &[], arena, budget)?;
        },
    }
    Ok(term.to_par())
}

/// The language fingerprint of an installed root: one exact reflected list
/// whose head is an installed tag. Activation admission selects the grant
/// of an activated root with it (record 14846).
pub(crate) fn installed_root_fingerprint<C: FnMut() -> bool>(
    term: &Par,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Option<String>, ScanError> {
    let Some(items) = crate::language_install::exact_list(term) else {
        return Ok(None);
    };
    reflected_list_fingerprint(items, budget)
}

/// The language fingerprint of a reflected list whose head is an installed
/// tag. The pre-scan of activation capture reads each top-level list and
/// each visited head with it (record 14846).
pub(crate) fn reflected_list_fingerprint<C: FnMut() -> bool>(
    items: &[Par],
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Option<String>, ScanError> {
    let Some(head) = items.first() else {
        return Ok(None);
    };
    if !head.sends.is_empty()
        || !head.receives.is_empty()
        || !head.news.is_empty()
        || !head.exprs.is_empty()
        || !head.matches.is_empty()
        || !head.bundles.is_empty()
        || !head.connectives.is_empty()
        || !head.conditionals.is_empty()
    {
        return Ok(None);
    }
    let [unforgeable] = head.unforgeables.as_slice() else {
        return Ok(None);
    };
    let Some(UnfInstance::GPrivateBody(private)) = unforgeable.unf_instance.as_ref() else {
        return Ok(None);
    };
    budget.charge(private.id.len(), private.id.len())?;
    let Ok(tag) = String::decode(private.id.as_slice()) else {
        return Ok(None);
    };
    let Some((fingerprint, _label)) = parse_reflected_tag(&tag) else {
        return Ok(None);
    };
    let Some(hex) = fingerprint.strip_prefix(INSTALLED_FINGERPRINT_PREFIX) else {
        return Ok(None);
    };
    if hex.len() != 64
        || !hex
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
    {
        return Ok(None);
    }
    budget.charge(fingerprint.len(), fingerprint.len())?;
    Ok(Some(fingerprint.to_owned()))
}

/// One source of children in a level. A held field or a synthesized child
/// is one child. A PathMap and a cursor give their children lazily, one
/// decoded key or cursor at a time.
enum Source<'n> {
    Held(FieldRole, &'n Par),
    Reflected {
        expr: &'n Expr,
        items: &'n [Par],
        fingerprint: String,
    },
    Entries(Entries<'n>),
    Cursor(&'n EZipper),
}

/// The trie of a nonempty PathMap, in its homogeneous specialization.
enum Entries<'n> {
    Set(&'n RholangSetPathMap),
    Map(&'n RholangMapPathMap),
}

struct Child<'s> {
    step: Step,
    term: OccurrenceTerm<'s>,
}

impl<'s> Child<'s> {
    fn data(term: &'s Par) -> Self {
        Self {
            step: Step::Held(FieldRole::Data),
            term: OccurrenceTerm::Par(term),
        }
    }
}

/// A PathMap or a cursor in progress. A suspended read zipper is the
/// continuation of its trie, as in `visit_canonical_par_tree` of `models`.
/// That visitor cannot do this scan: it gives no paths and no field roles,
/// it does not decode cursors, and it orders the fields of a `Par` in
/// another way. The read zippers are boxed because they are much larger
/// than a slice iterator.
enum Active<'s> {
    Set {
        zipper: Box<ReadZipperUntracked<'s, 'static, ()>>,
        started: bool,
    },
    Map {
        zipper: Box<ReadZipperUntracked<'s, 'static, Par>>,
        started: bool,
        value: Option<&'s Par>,
    },
    Elements(std::slice::Iter<'s, Par>),
}

impl<'s> Active<'s> {
    fn next_child<C: FnMut() -> bool>(
        &mut self,
        arena: &'s OccurrenceArena,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Option<Child<'s>>, ScanError> {
        match self {
            Self::Elements(elements) => Ok(elements.next().map(Child::data)),
            Self::Set { zipper, started } => match next_entry(&mut **zipper, started) {
                Some(_) => {
                    decode_key(zipper.path(), arena, budget).map(|key| Some(Child::data(key)))
                },
                None => Ok(None),
            },
            Self::Map { zipper, started, value } => {
                // In map mode the value of an entry follows its key.
                if let Some(held) = value.take() {
                    return Ok(Some(Child::data(held)));
                }
                let Some(entry_value) = next_entry(&mut **zipper, started) else {
                    return Ok(None);
                };
                let key = decode_key(zipper.path(), arena, budget)?;
                *value = Some(entry_value);
                Ok(Some(Child::data(key)))
            },
        }
    }
}

/// Move to the next entry in trie order and return its value, with the
/// `to_next_get_val` step of `EntryTrie::for_each_raw_set_entry` and
/// `EntryTrie::for_each_raw_map_entry`. That step never visits the root, so
/// the first call also reads a value at the root. Its key is the empty path,
/// which the codec refuses: the scan refuses such a trie instead of skipping
/// the entry.
fn next_entry<'s, V, Z: ZipperReadOnlyIteration<'s, V>>(
    zipper: &mut Z,
    started: &mut bool,
) -> Option<&'s V> {
    match std::mem::replace(started, true) {
        false => zipper.get_val().or_else(|| zipper.to_next_get_val()),
        true => zipper.to_next_get_val(),
    }
}

/// Charge one key and decode it into the arena.
fn decode_key<'s, C: FnMut() -> bool>(
    key: &[u8],
    arena: &'s OccurrenceArena,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<&'s Par, ScanError> {
    budget.charge(key.len(), key.len())?;
    let decoded = decode_trie_path(key).map_err(ScanError::MalformedPathMapKey)?;
    Ok(arena.alloc(decoded))
}

/// Decode the elements of a zipper cursor (design 25 section 3.1):
///
/// 1. get the kind from the wire value with `CursorKind::from_wire`, or
///    refuse;
/// 2. refuse a Bare cursor unless it has exactly one segment;
/// 3. require that each segment is exactly one complete segment;
/// 4. decode `segments_to_key(segments, true)`, the key of the list of the
///    cursor elements, and take its elements with `path_elements`.
///
/// Step 4 reads the elements of the path and not the entry that the cursor
/// addresses, so it does not depend on the kind. For a Bare cursor that
/// names `p` it gives `[p]`. The entry key of a cursor stays the job of
/// `cursor_entry_key`. The bytes of step 4 are charged before the segment
/// checks.
fn decode_cursor<'s, C: FnMut() -> bool>(
    zipper: &EZipper,
    arena: &'s OccurrenceArena,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<&'s [Par], ScanError> {
    let kind = CursorKind::from_wire(zipper.cursor_kind).ok_or(ScanError::MalformedZipper)?;
    let segments = zipper.current_path.as_slice();
    match (kind, segments) {
        (CursorKind::Bare, [_]) | (CursorKind::Split | CursorKind::Prefix, _) => {},
        (CursorKind::Bare, _) => return Err(ScanError::MalformedZipper),
    }
    // The split-list terminator is one byte.
    let mut length = 1usize;
    for segment in segments {
        length = length
            .checked_add(segment.len())
            .ok_or(ScanError::PathOverflow)?;
    }
    budget.charge(length, length)?;
    if !segments
        .iter()
        .all(|segment| segment_extent(segment) == Some(segment.len()))
    {
        return Err(ScanError::MalformedZipper);
    }
    let decoded = decode_trie_path(&segments_to_key(segments, true))
        .map_err(|_| ScanError::MalformedZipper)?;
    Ok(path_elements(arena.alloc(decoded)))
}

/// One level of the explicit stack: the remaining sources of one expanded
/// term, the source in progress, the class of the term and the index of its
/// next child.
struct Level<'s> {
    sources: std::vec::IntoIter<Source<'s>>,
    active: Option<Active<'s>>,
    class: OccurrenceClass,
    next_index: u32,
}

impl<'s> Level<'s> {
    fn new(sources: Vec<Source<'s>>, class: OccurrenceClass) -> Self {
        Self {
            sources: sources.into_iter(),
            active: None,
            class,
            next_index: 0,
        }
    }

    fn next_child<C: FnMut() -> bool>(
        &mut self,
        arena: &'s OccurrenceArena,
        budget: &mut ReflectedCodecBudget<'_, C>,
    ) -> Result<Option<Child<'s>>, ScanError> {
        loop {
            if let Some(active) = self.active.as_mut() {
                if let Some(child) = active.next_child(arena, budget)? {
                    return Ok(Some(child));
                }
                self.active = None;
            }
            let Some(source) = self.sources.next() else {
                return Ok(None);
            };
            match source {
                Source::Held(role, term) => {
                    return Ok(Some(Child {
                        step: Step::Held(role),
                        term: OccurrenceTerm::Par(term),
                    }));
                },
                Source::Reflected { expr, items, fingerprint } => {
                    return Ok(Some(Child {
                        step: Step::Synthesized(fingerprint),
                        term: OccurrenceTerm::Reflected { expr, items },
                    }));
                },
                Source::Entries(Entries::Set(trie)) => {
                    self.active = Some(Active::Set {
                        zipper: Box::new(trie.read_zipper()),
                        started: false,
                    });
                },
                Source::Entries(Entries::Map(trie)) => {
                    self.active = Some(Active::Map {
                        zipper: Box::new(trie.read_zipper()),
                        started: false,
                        value: None,
                    });
                },
                Source::Cursor(zipper) => {
                    self.active =
                        Some(Active::Elements(decode_cursor(zipper, arena, budget)?.iter()));
                },
            }
        }
    }
}

/// The depth-first walk below one expanded start term (model `scan_node`).
/// It visits the children of each level in order and applies `rules` to
/// each child. It keeps one stack of levels and one path, so the input
/// depth uses heap memory and no recursion. In `Collect` mode it returns
/// the maximal roots in strictly increasing path order.
fn walk<'s, C: FnMut() -> bool>(
    sources: Vec<Source<'s>>,
    class: OccurrenceClass,
    rules: WalkRules,
    granted: &[String],
    arena: &'s OccurrenceArena,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<Vec<SubjectOccurrence<'s>>, ScanError> {
    let mut found = Vec::new();
    let mut path = Vec::<u32>::new();
    let mut stack = Vec::new();
    stack
        .try_reserve(1)
        .map_err(|_| ScanError::AllocationFailed)?;
    stack.push(Level::new(sources, class));
    while let Some(level) = stack.last_mut() {
        let Some(child) = level.next_child(arena, budget)? else {
            stack.pop();
            path.pop();
            continue;
        };
        budget.charge(1, CHILD_SLOT_BYTES)?;
        let index = level.next_index;
        level.next_index = index.checked_add(1).ok_or(ScanError::PathOverflow)?;
        let child_class = step_class(level.class, &child.step);
        // The child is `stack.len()` levels below the start term.
        match rules.max_depth {
            Some(max_depth) if stack.len() > max_depth => {
                return Err(ScanError::ReificationDepthExceeded);
            },
            Some(_) | None => {},
        }
        let child_path_len = path.len().checked_add(1).ok_or(ScanError::PathOverflow)?;
        let child_path_bytes = child_path_len
            .checked_mul(PATH_INDEX_BYTES)
            .ok_or(ScanError::PathOverflow)?;
        match rules.roots {
            RootRule::Collect => budget.charge(1, child_path_bytes)?,
            RootRule::Refuse | RootRule::Enter => {},
        }
        if rules.visit_charge {
            budget.charge(1, 0)?;
        }
        // A synthesized `Par` does not exist yet. `materialize` charges its
        // copy when a lookup makes it.
        match (rules.clone_footprint, child.term) {
            (true, OccurrenceTerm::Par(term)) => charge_clone_footprint(term, budget)?,
            (true, OccurrenceTerm::Reflected { .. }) | (false, _) => {},
        }
        // `child_root` of the model: a synthesized child is a root, and a
        // held child is a root when its view says so.
        let root = match (rules.roots, child.step) {
            (RootRule::Enter, _) => None,
            (RootRule::Collect | RootRule::Refuse, Step::Synthesized(fingerprint)) => {
                Some(fingerprint)
            },
            (RootRule::Collect | RootRule::Refuse, Step::Held(_)) => match child.term {
                OccurrenceTerm::Par(term) => installed_root_fingerprint(term, budget)?,
                OccurrenceTerm::Reflected { .. } => None,
            },
        };
        match (rules.roots, root) {
            // A root of a language in `granted` is an inert Data occurrence
            // of a v4 request. The walk enters it as ordinary syntax, so its
            // nested tags, its size and its depth are checked like host data.
            (RootRule::Refuse, Some(fingerprint))
                if !granted.iter().any(|label| *label == fingerprint) =>
            {
                return Err(ScanError::CompositeReflectedRoot)
            },
            (RootRule::Collect, Some(fingerprint)) => {
                budget.charge(1, child_path_bytes)?;
                let mut child_path = Vec::new();
                child_path
                    .try_reserve_exact(child_path_len)
                    .map_err(|_| ScanError::AllocationFailed)?;
                child_path.extend_from_slice(&path);
                child_path.push(index);
                found
                    .try_reserve(1)
                    .map_err(|_| ScanError::AllocationFailed)?;
                found.push(SubjectOccurrence {
                    path: child_path,
                    term: child.term,
                    fingerprint,
                    class: child_class,
                });
            },
            (RootRule::Enter | RootRule::Refuse, Some(_)) | (_, None) => {
                let sources = expand(child.term, false, budget, None)?;
                stack
                    .try_reserve(1)
                    .map_err(|_| ScanError::AllocationFailed)?;
                path.try_reserve(1)
                    .map_err(|_| ScanError::AllocationFailed)?;
                path.push(index);
                stack.push(Level::new(sources, child_class));
            },
        }
    }
    Ok(found)
}

fn push_source<'n>(sources: &mut Vec<Source<'n>>, source: Source<'n>) -> Result<(), ScanError> {
    sources
        .try_reserve(1)
        .map_err(|_| ScanError::AllocationFailed)?;
    sources.push(source);
    Ok(())
}

fn push_entries<'n>(sources: &mut Vec<Source<'n>>, pathmap: &'n EPathMap) -> Result<(), ScanError> {
    // `representation` gives the trie of each mode through one match.
    // `EntryTrie::set_trie` panics on a map, and `map_trie` is an `Option`.
    match pathmap.representation() {
        EPathMapRepr::Empty => Ok(()),
        EPathMapRepr::Set(trie) => push_source(sources, Source::Entries(Entries::Set(trie))),
        EPathMapRepr::Map(trie) => push_source(sources, Source::Entries(Entries::Map(trie))),
    }
}

/// The children of an exact list: its items, each a `Data` field.
fn held_items(items: &[Par]) -> Result<Vec<Source<'_>>, ScanError> {
    let mut sources = Vec::new();
    sources
        .try_reserve_exact(items.len())
        .map_err(|_| ScanError::AllocationFailed)?;
    sources.extend(items.iter().map(|item| Source::Held(FieldRole::Data, item)));
    Ok(sources)
}

/// The sources of the children of one term in the canonical order (model
/// `expand`). At the root, a reflected list of a composite `Par` gives no
/// child, and `slots` records its expression slot. Below the root it gives
/// one synthesized child.
fn expand<'n, C: FnMut() -> bool>(
    term: OccurrenceTerm<'n>,
    at_root: bool,
    budget: &mut ReflectedCodecBudget<'_, C>,
    mut slots: Option<&mut Vec<TopLevelExprOccurrence<'n>>>,
) -> Result<Vec<Source<'n>>, ScanError> {
    let term = match term {
        OccurrenceTerm::Par(term) => term,
        // The synthesized `Par` is an exact list.
        OccurrenceTerm::Reflected { items, .. } => return held_items(items),
    };
    // In an exact list the list expression is the whole term, so the list
    // gives its items also when its head is a reflected tag.
    let composite = crate::language_install::exact_list(term).is_none();
    let mut sources = Vec::new();
    let fields = [
        term.sends.len(),
        term.receives.len(),
        term.news.len(),
        term.exprs.len(),
        term.matches.len(),
        term.bundles.len(),
        term.connectives.len(),
        term.conditionals.len(),
    ]
    .into_iter()
    .fold(0usize, usize::saturating_add);
    sources
        .try_reserve(fields)
        .map_err(|_| ScanError::AllocationFailed)?;
    macro_rules! held {
        ($role:expr, $value:expr) => {
            if let Some(value) = ($value).as_ref() {
                push_source(&mut sources, Source::Held($role, value))?;
            }
        };
    }
    for send in &term.sends {
        held!(FieldRole::Data, send.chan);
        for item in &send.data {
            push_source(&mut sources, Source::Held(FieldRole::Data, item))?;
        }
    }
    for receive in &term.receives {
        for bind in &receive.binds {
            for pattern in &bind.patterns {
                push_source(&mut sources, Source::Held(FieldRole::Pattern, pattern))?;
            }
            held!(FieldRole::Data, bind.source);
        }
        held!(FieldRole::Latent, receive.body);
        held!(FieldRole::Latent, receive.condition);
    }
    for new in &term.news {
        held!(FieldRole::Latent, new.p);
        let key_bytes = new
            .injections
            .len()
            .checked_mul(MAP_KEY_SLOT_BYTES)
            .ok_or(ScanError::PathOverflow)?;
        budget.charge(new.injections.len(), key_bytes)?;
        let mut keys = Vec::new();
        keys.try_reserve(new.injections.len())
            .map_err(|_| ScanError::AllocationFailed)?;
        keys.extend(new.injections.keys());
        keys.sort_unstable();
        for key in keys {
            push_source(&mut sources, Source::Held(FieldRole::Data, &new.injections[key]))?;
        }
    }
    for (index, expr) in term.exprs.iter().enumerate() {
        use ExprInstance::*;
        match expr.expr_instance.as_ref() {
            Some(ENotBody(op)) => held!(FieldRole::Data, op.p),
            Some(ENegBody(op)) => held!(FieldRole::Data, op.p),
            Some(EMultBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(EDivBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(EPlusBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(EMinusBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(ELtBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(ELteBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(EGtBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(EGteBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(EEqBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(ENeqBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(EAndBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(EOrBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(EModBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(EPercentPercentBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(EPlusPlusBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(EMinusMinusBody(op)) => {
                held!(FieldRole::Data, op.p1);
                held!(FieldRole::Data, op.p2);
            },
            Some(EMatchesBody(op)) => {
                held!(FieldRole::Data, op.target);
                held!(FieldRole::Pattern, op.pattern);
            },
            Some(EListBody(list)) => {
                let fingerprint = if composite {
                    reflected_list_fingerprint(&list.ps, budget)?
                } else {
                    None
                };
                match (fingerprint, at_root) {
                    (Some(fingerprint), true) => {
                        if let Some(slots) = slots.as_deref_mut() {
                            budget.charge(1, CHILD_SLOT_BYTES)?;
                            slots
                                .try_reserve(1)
                                .map_err(|_| ScanError::AllocationFailed)?;
                            slots.push(TopLevelExprOccurrence {
                                index,
                                expr,
                                fingerprint,
                                items: &list.ps,
                            });
                        }
                    },
                    (Some(fingerprint), false) => push_source(
                        &mut sources,
                        Source::Reflected { expr, items: &list.ps, fingerprint },
                    )?,
                    (None, _) => {
                        for item in &list.ps {
                            push_source(&mut sources, Source::Held(FieldRole::Data, item))?;
                        }
                    },
                }
            },
            Some(ETupleBody(tuple)) => {
                for item in &tuple.ps {
                    push_source(&mut sources, Source::Held(FieldRole::Data, item))?;
                }
            },
            Some(ESetBody(set)) => {
                for item in &set.ps {
                    push_source(&mut sources, Source::Held(FieldRole::Data, item))?;
                }
            },
            Some(EMapBody(map)) => {
                for pair in &map.kvs {
                    held!(FieldRole::Data, pair.key);
                    held!(FieldRole::Data, pair.value);
                }
            },
            Some(EMethodBody(method)) => {
                held!(FieldRole::Data, method.target);
                for argument in &method.arguments {
                    push_source(&mut sources, Source::Held(FieldRole::Data, argument))?;
                }
            },
            Some(EPathmapBody(pathmap)) => push_entries(&mut sources, pathmap)?,
            Some(EZipperBody(zipper)) => {
                if let Some(pathmap) = zipper.pathmap.as_ref() {
                    push_entries(&mut sources, pathmap)?;
                }
                push_source(&mut sources, Source::Cursor(zipper))?;
            },
            Some(
                GInt(_) | GBool(_) | GString(_) | GUri(_) | GByteArray(_) | GDouble(_)
                | GFloat32(_) | GUint64(_) | GInt32(_) | GUint32(_) | GUint16(_) | GUint8(_)
                | GBigInt(_) | GBigRat(_) | GFixedPoint(_) | EVarBody(_),
            )
            | None => {},
        }
    }
    for matched in &term.matches {
        held!(FieldRole::Data, matched.target);
        for case in &matched.cases {
            held!(FieldRole::Pattern, case.pattern);
            held!(FieldRole::Latent, case.source);
            held!(FieldRole::Latent, case.guard);
        }
    }
    for bundle in &term.bundles {
        held!(FieldRole::Data, bundle.body);
    }
    for connective in &term.connectives {
        match connective.connective_instance.as_ref() {
            Some(ConnectiveInstance::ConnAndBody(body) | ConnectiveInstance::ConnOrBody(body)) => {
                for item in &body.ps {
                    push_source(&mut sources, Source::Held(FieldRole::Pattern, item))?;
                }
            },
            Some(ConnectiveInstance::ConnNotBody(body)) => {
                push_source(&mut sources, Source::Held(FieldRole::Pattern, body))?;
            },
            Some(
                ConnectiveInstance::VarRefBody(_)
                | ConnectiveInstance::ConnBool(_)
                | ConnectiveInstance::ConnInt(_)
                | ConnectiveInstance::ConnString(_)
                | ConnectiveInstance::ConnUri(_)
                | ConnectiveInstance::ConnByteArray(_),
            )
            | None => {},
        }
    }
    for conditional in &term.conditionals {
        held!(FieldRole::Data, conditional.condition);
        held!(FieldRole::Latent, conditional.if_true);
        held!(FieldRole::Latent, conditional.if_false);
    }
    Ok(sources)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use mettail_rholang_codegen::reflected_tag_string;
    use models::rhoapi::{
        Bundle, Connective, ConnectiveBody, EMap, EMatches, If, KeyValuePair, ListParWithRandom,
        Match, MatchCase, New, Receive, ReceiveBind, Send,
    };
    use models::rust::canonical_path::encode_trie_path;
    use models::rust::pathmap_integration::par_to_path;
    use models::rust::rholang::implicits::GPrivateBuilder;
    use models::rust::utils::{new_gint_par, new_gstring_par, new_receive_par, new_send_par};
    use proptest::prelude::*;
    use rspace_plus_plus::rspace::hot_store::shard_of;
    use rspace_plus_plus::rspace::internal::Datum;

    fn fingerprint() -> String {
        format!("{INSTALLED_FINGERPRINT_PREFIX}{}", "a".repeat(64))
    }

    fn reflected(label: &str, children: Vec<Par>) -> Par {
        let tag = GPrivateBuilder::new_par_from_string(reflected_tag_string(&fingerprint(), label));
        let mut parts = vec![tag];
        parts.extend(children);
        crate::language_install::wire_list(parts)
    }

    /// A composite `Par`: a reflected list beside an ordinary expression.
    fn composite(label: &str, children: Vec<Par>) -> Par {
        let mut term = reflected(label, children);
        term.exprs
            .push(new_gint_par(0, Vec::new(), false).exprs.remove(0));
        term
    }

    fn gint(value: i64) -> Par {
        new_gint_par(value, Vec::new(), false)
    }

    fn gstring(text: &str) -> Par {
        new_gstring_par(text.to_string(), Vec::new(), false)
    }

    fn expr_par(instance: ExprInstance) -> Par {
        Par::default().with_exprs(vec![Expr { expr_instance: Some(instance) }])
    }

    fn set_par(keys: Vec<Par>) -> Par {
        expr_par(ExprInstance::EPathmapBody(EPathMap::from_set_iter(
            keys,
            Vec::new(),
            false,
            None,
        )))
    }

    fn map_par(entries: Vec<(Par, Par)>) -> Par {
        expr_par(ExprInstance::EPathmapBody(EPathMap::new_map(entries, Vec::new(), false, None)))
    }

    fn zipper_par(zipper: EZipper) -> Par {
        expr_par(ExprInstance::EZipperBody(zipper))
    }

    /// A zipper whose cursor the runtime encoder wrote for `path`.
    fn encoded_zipper(keys: Vec<Par>, path: &Par) -> EZipper {
        EZipper {
            pathmap: Some(EPathMap::from_set_iter(keys, Vec::new(), false, None)),
            current_path: par_to_path(path),
            cursor_kind: CursorKind::of(path).to_wire(),
            ..EZipper::default()
        }
    }

    fn send_par(channel: Par, data: Vec<Par>) -> Par {
        new_send_par(channel, data, false, Vec::new(), false, Vec::new(), false)
    }

    fn scan<'s>(
        subject: &'s Par,
        arena: &'s OccurrenceArena,
    ) -> Result<OccurrenceRoster<'s>, ScanError> {
        let mut work = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 8_000_000, &mut cancelled);
        scan_installed_occurrences(subject, arena, &mut budget)
    }

    fn lookup<'s>(
        subject: &'s Par,
        arena: &'s OccurrenceArena,
        path: &[u32],
    ) -> Result<Option<Cow<'s, Par>>, ScanError> {
        let mut work = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1_000_000, 8_000_000, &mut cancelled);
        term_at_path(subject, arena, path, &mut budget)
    }

    fn paths(roster: &OccurrenceRoster<'_>) -> Vec<Vec<u32>> {
        roster
            .paths
            .iter()
            .map(|occurrence| occurrence.path.clone())
            .collect()
    }

    /// The label of a reported reflected root, read from its head tag with
    /// the crate's one tag reader.
    fn label_of(term: &Par) -> String {
        let items = crate::language_install::exact_list(term).expect("a root is an exact list");
        let head = items.first().expect("a reflected list has a head tag");
        let tag = crate::native_contract::private_name_tag(head)
            .expect("the head tag is one private name");
        let (_, label) = parse_reflected_tag(&tag).expect("the tag is a reflected tag");
        label.to_string()
    }

    fn labels(roster: &OccurrenceRoster<'_>) -> Vec<String> {
        roster
            .paths
            .iter()
            .map(|occurrence| label_of(&occurrence.term.to_par()))
            .collect()
    }

    #[test]
    fn finds_maximal_roots_in_lexicographic_path_order() {
        let nested = crate::language_install::wire_list(vec![reflected("B", vec![])]);
        let subject = crate::language_install::wire_list(vec![
            reflected("A", vec![]),
            nested,
            reflected("C", vec![]),
        ]);
        let arena = OccurrenceArena::new();
        let found = scan(&subject, &arena).expect("bounded scan");
        assert!(found.top_level_exprs.is_empty());
        assert_eq!(paths(&found), [vec![0], vec![1, 0], vec![2]]);
        assert!(found
            .paths
            .iter()
            .all(|item| item.fingerprint == fingerprint() && item.class == OccurrenceClass::Data));

        let outer = reflected("Outer", vec![reflected("Inner", vec![])]);
        let found = scan(&outer, &arena).expect("outer root");
        assert_eq!(found.paths.len(), 1);
        assert!(found.paths[0].path.is_empty());
        assert_eq!(found.paths[0].class, OccurrenceClass::TopLevel);
        assert!(
            matches!(found.paths[0].term, OccurrenceTerm::Par(term) if std::ptr::eq(term, &outer))
        );
    }

    #[test]
    fn new_injection_paths_sort_keys_before_indexing() {
        let mut new = New {
            p: Some(Par::default()),
            ..New::default()
        };
        new.injections.insert("z".into(), reflected("Z", vec![]));
        new.injections.insert("a".into(), reflected("A", vec![]));
        let mut subject = Par::default();
        subject.news.push(new);
        let arena = OccurrenceArena::new();
        let found = scan(&subject, &arena).expect("bounded scan");
        assert_eq!(paths(&found), [vec![1], vec![2]]);
        assert_eq!(labels(&found), ["A", "Z"]);
    }

    #[test]
    fn explicit_path_can_select_native_literal_child() {
        let subject =
            crate::language_install::wire_list(vec![gint(7), reflected("Tagged", vec![])]);
        let arena = OccurrenceArena::new();
        let mut work = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 1000, 10_000, &mut cancelled);
        assert_eq!(
            term_at_path(&subject, &arena, &[0], &mut budget)
                .expect("bounded lookup")
                .as_deref(),
            Some(&gint(7)),
        );
        assert_eq!(
            term_at_path(&subject, &arena, &[2], &mut budget).expect("bounded lookup"),
            None
        );
    }

    #[test]
    fn scans_deep_lists_without_recursive_calls() {
        let mut subject = reflected("Leaf", vec![]);
        for _ in 0..512 {
            subject = crate::language_install::wire_list(vec![subject]);
        }
        let arena = OccurrenceArena::new();
        let found = scan(&subject, &arena).expect("iterative scan");
        assert_eq!(found.paths.len(), 1);
        assert_eq!(found.paths[0].path.len(), 512);
        assert!(found.paths[0].path.iter().all(|index| *index == 0));
    }

    #[test]
    fn empty_pathmap_has_no_hidden_occurrences() {
        let subject = expr_par(ExprInstance::EPathmapBody(EPathMap::default()));
        let arena = OccurrenceArena::new();
        assert!(scan(&subject, &arena)
            .expect("empty trie has no encoded keys")
            .is_empty());
    }

    #[test]
    fn set_and_map_key_flts_are_found() {
        let mut subject = set_par(vec![reflected("SetKey", vec![])]);
        subject.exprs.push(Expr {
            expr_instance: Some(ExprInstance::EPathmapBody(EPathMap::new_map(
                [(reflected("MapKey", vec![]), reflected("MapValue", vec![]))],
                Vec::new(),
                false,
                None,
            ))),
        });
        let arena = OccurrenceArena::new();
        let found = scan(&subject, &arena).expect("encoder-made keys decode");
        assert!(found.top_level_exprs.is_empty());
        assert_eq!(paths(&found), [vec![0], vec![1], vec![2]]);
        assert_eq!(labels(&found), ["SetKey", "MapKey", "MapValue"]);
        assert!(found
            .paths
            .iter()
            .all(|occurrence| occurrence.class == OccurrenceClass::Data));
        for occurrence in &found.paths {
            assert_eq!(
                lookup(&subject, &arena, &occurrence.path).expect("bounded lookup"),
                Some(occurrence.term.to_par()),
            );
        }
    }

    #[test]
    fn map_values_follow_trie_order() {
        // Inserted as c, a, b. The trie orders the keys a, b, c, and each
        // value follows its key.
        let subject = map_par(vec![
            (gstring("c"), reflected("C", vec![])),
            (gstring("a"), reflected("A", vec![])),
            (gstring("b"), reflected("B", vec![])),
        ]);
        let arena = OccurrenceArena::new();
        let found = scan(&subject, &arena).expect("encoder-made keys decode");
        assert_eq!(paths(&found), [vec![1], vec![3], vec![5]]);
        assert_eq!(labels(&found), ["A", "B", "C"]);
        assert_eq!(
            lookup(&subject, &arena, &[0])
                .expect("bounded lookup")
                .as_deref(),
            Some(&gstring("a"))
        );
        assert_eq!(
            lookup(&subject, &arena, &[4])
                .expect("bounded lookup")
                .as_deref(),
            Some(&gstring("c"))
        );
    }

    #[test]
    fn cursor_elements_follow_entries() {
        let cursor = crate::language_install::wire_list(vec![reflected("Element", vec![])]);
        let subject = zipper_par(encoded_zipper(vec![reflected("Entry", vec![])], &cursor));
        let arena = OccurrenceArena::new();
        let found = scan(&subject, &arena).expect("an encoder-made cursor decodes");
        assert_eq!(paths(&found), [vec![0], vec![1]]);
        assert_eq!(labels(&found), ["Entry", "Element"]);
        assert!(found
            .paths
            .iter()
            .all(|occurrence| occurrence.class == OccurrenceClass::Data));
    }

    #[test]
    fn deep_keys_scan_on_a_small_stack() {
        const DEPTH: usize = 2048;
        // Build and drop the deep subject on a large stack. Only the scan,
        // its decoded key and cursor element and its arena use the small
        // stack.
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(|| {
                let deep = || {
                    let mut term = reflected("Leaf", vec![]);
                    for _ in 0..DEPTH {
                        term = crate::language_install::wire_list(vec![term]);
                    }
                    term
                };
                // One deep stored key and one deep cursor element in one
                // zipper: the visitor gives the entry first, then the element.
                let cursor = crate::language_install::wire_list(vec![deep()]);
                let subject = zipper_par(encoded_zipper(vec![deep()], &cursor));
                let found = std::thread::scope(|scope| {
                    std::thread::Builder::new()
                        .stack_size(256 * 1024)
                        .spawn_scoped(scope, || {
                            let arena = OccurrenceArena::new();
                            let mut work = 0;
                            let mut cancelled = || false;
                            // Each child path is charged at its length, so the
                            // bytes grow with the square of the depth.
                            let mut budget = ReflectedCodecBudget::new(
                                &mut work,
                                10_000_000,
                                64_000_000,
                                &mut cancelled,
                            );
                            let roster = scan_installed_occurrences(&subject, &arena, &mut budget)
                                .expect("iterative scan of a deep key and a deep cursor");
                            roster
                                .paths
                                .iter()
                                .map(|occurrence| (occurrence.path.clone(), occurrence.class))
                                .collect::<Vec<_>>()
                        })
                        .expect("spawn the small-stack scan")
                        .join()
                        .expect("the scan does not overflow a small stack")
                });
                // The child index at the zipper, then index 0 at each level.
                let below = |child: u32| {
                    let mut path = Vec::with_capacity(DEPTH + 1);
                    path.push(child);
                    path.resize(DEPTH + 1, 0);
                    (path, OccurrenceClass::Data)
                };
                assert_eq!(found, [below(0), below(1)]);
            })
            .expect("spawn the builder thread")
            .join()
            .expect("deep subject construction and scan");
    }

    #[test]
    fn malformed_key_refuses_whole_scan() {
        // Legacy field 8 (`serialized_paths`) frames each key as a u32-LE
        // length and the key bytes. Its tag byte is (8 << 3) | 2.
        fn legacy_field_eight(keys: &[&[u8]]) -> Vec<u8> {
            let mut payload = Vec::new();
            for key in keys {
                payload.extend_from_slice(
                    &u32::try_from(key.len())
                        .expect("small test key")
                        .to_le_bytes(),
                );
                payload.extend_from_slice(key);
            }
            let mut wire = vec![0x42];
            prost::encoding::encode_varint(
                u64::try_from(payload.len()).expect("small test payload"),
                &mut wire,
            );
            wire.extend_from_slice(&payload);
            wire
        }

        // Control: an encoder-made key passes field 8, and the scan finds it.
        let key = encode_trie_path(&reflected("Keyed", vec![]));
        let decoded = EPathMap::decode(legacy_field_eight(&[key.as_slice()]).as_slice())
            .expect("an encoder-made key passes field 8");
        let subject = expr_par(ExprInstance::EPathmapBody(decoded));
        let arena = OccurrenceArena::new();
        let found = scan(&subject, &arena).expect("the key decodes");
        assert_eq!(paths(&found), [vec![0]]);
        assert_eq!(labels(&found), ["Keyed"]);

        // A reserved tag is not a canonical key. The node decoder refuses the
        // whole subject, so no scan can receive the key from the wire.
        let malformed: &[u8] = &[0xFF];
        assert!(
            EPathMap::decode(legacy_field_eight(&[key.as_slice(), malformed]).as_slice()).is_err()
        );

        // No public `models` constructor makes such a trie, so give the walk
        // a raw trie. The valid key comes first in trie order and holds an
        // occurrence. The malformed key after it refuses the whole scan, and
        // the scan returns no partial roster.
        let walk_trie = |trie: &RholangSetPathMap| {
            let arena = OccurrenceArena::new();
            let mut work = 0;
            let mut cancelled = || false;
            let mut budget =
                ReflectedCodecBudget::new(&mut work, 1_000_000, 8_000_000, &mut cancelled);
            walk(
                vec![Source::Entries(Entries::Set(trie))],
                OccurrenceClass::TopLevel,
                OCCURRENCE_SCAN,
                &[],
                &arena,
                &mut budget,
            )
            .map(|found| found.len())
        };
        let valid: RholangSetPathMap = [(key.clone(), ())].into_iter().collect();
        assert_eq!(walk_trie(&valid), Ok(1));
        let mixed: RholangSetPathMap = [(key.clone(), ()), (malformed.to_vec(), ())]
            .into_iter()
            .collect();
        assert!(matches!(walk_trie(&mixed), Err(ScanError::MalformedPathMapKey(_))));
        // A value at the trie root has the empty key, which no `Par` encodes.
        let rooted: RholangSetPathMap = [(Vec::new(), ()), (key, ())].into_iter().collect();
        assert!(matches!(walk_trie(&rooted), Err(ScanError::MalformedPathMapKey(_))));
    }

    #[test]
    fn unknown_cursor_kind_refuses() {
        let cursor = crate::language_install::wire_list(vec![reflected("Element", vec![])]);
        let control = zipper_par(encoded_zipper(Vec::new(), &cursor));
        assert_eq!(
            labels(&scan(&control, &OccurrenceArena::new()).expect("a known kind decodes")),
            ["Element"]
        );
        for wire in [3, u32::MAX] {
            let mut zipper = encoded_zipper(Vec::new(), &cursor);
            zipper.cursor_kind = wire;
            let subject = zipper_par(zipper);
            assert!(matches!(
                scan(&subject, &OccurrenceArena::new()),
                Err(ScanError::MalformedZipper)
            ));
        }
    }

    #[test]
    fn bare_cursor_needs_one_segment() {
        let element = gint(7);
        assert_eq!(CursorKind::of(&element), CursorKind::Bare);
        let one = zipper_par(encoded_zipper(Vec::new(), &element));
        assert!(scan(&one, &OccurrenceArena::new())
            .expect("one bare segment decodes")
            .is_empty());
        let segment = par_to_path(&element).remove(0);
        for segments in [Vec::new(), vec![segment.clone(), segment]] {
            let zipper = EZipper {
                current_path: segments,
                cursor_kind: CursorKind::Bare.to_wire(),
                ..EZipper::default()
            };
            assert!(matches!(
                scan(&zipper_par(zipper), &OccurrenceArena::new()),
                Err(ScanError::MalformedZipper)
            ));
        }
    }

    #[test]
    fn malformed_segment_refuses() {
        let first = par_to_path(&gint(1)).remove(0);
        let second = par_to_path(&gint(2)).remove(0);
        let mut glued = first.clone();
        glued.extend_from_slice(&second);
        assert_eq!(segment_extent(&glued), Some(first.len()));
        // Two segments in one, a reserved tag, and an empty segment.
        for segments in [vec![glued], vec![vec![0xFF]], vec![Vec::new()]] {
            let zipper = EZipper {
                current_path: segments,
                cursor_kind: CursorKind::Split.to_wire(),
                ..EZipper::default()
            };
            assert!(matches!(
                scan(&zipper_par(zipper), &OccurrenceArena::new()),
                Err(ScanError::MalformedZipper)
            ));
        }
    }

    #[test]
    fn undecodable_cursor_path_refuses() {
        // The segment scanner checks only the frame of a string, and the
        // decoder also checks UTF-8. Replace the two payload bytes of "ab".
        let mut segment = par_to_path(&gstring("ab")).remove(0);
        let length = segment.len();
        segment[length - 2] = 0xFF;
        segment[length - 1] = 0xFE;
        assert_eq!(
            segment_extent(&segment),
            Some(segment.len()),
            "the segment keeps a well-formed frame"
        );
        let zipper = EZipper {
            current_path: vec![segment],
            cursor_kind: CursorKind::Split.to_wire(),
            ..EZipper::default()
        };
        assert!(matches!(
            scan(&zipper_par(zipper), &OccurrenceArena::new()),
            Err(ScanError::MalformedZipper)
        ));
    }

    #[test]
    fn keys_inside_an_installed_root_are_not_decoded() {
        let long_key = gstring(&"k".repeat(4_096));
        let malformed_cursor = EZipper {
            cursor_kind: u32::MAX,
            ..EZipper::default()
        };
        let holder = reflected(
            "Holder",
            vec![set_par(vec![long_key.clone()]), zipper_par(malformed_cursor.clone())],
        );
        let small = |subject: &Par| {
            let arena = OccurrenceArena::new();
            let mut work = 0;
            let mut cancelled = || false;
            let mut budget = ReflectedCodecBudget::new(&mut work, 1_000, 1_000, &mut cancelled);
            scan_installed_occurrences(subject, &arena, &mut budget)
                .map(|roster| (paths(&roster), labels(&roster)))
        };

        // The installed subject is reported whole. Its key would exceed the
        // budget, and its cursor would refuse, if the scan entered the root.
        assert_eq!(small(&holder), Ok((vec![Vec::new()], vec!["Holder".to_string()])));
        let nested = send_par(gstring("channel"), vec![holder]);
        assert_eq!(small(&nested), Ok((vec![vec![1]], vec!["Holder".to_string()])));

        // Controls: outside an installed root the key is charged before it is
        // decoded, and the cursor refuses.
        assert!(matches!(small(&set_par(vec![long_key])), Err(ScanError::Budget(_))));
        assert_eq!(small(&zipper_par(malformed_cursor)), Err(ScanError::MalformedZipper));
    }

    /// Open item A1: the subject that the v1 scan and the v2 lookup refused
    /// before P1 now gives one `["expr", 0]` slot and no child path.
    #[test]
    fn composite_root_reports_reflected_expression_slots() {
        let embedded = composite("Embedded", vec![]);
        let arena = OccurrenceArena::new();
        let found = scan(&embedded, &arena).expect("a composite root scans");
        assert_eq!(found.top_level_exprs.len(), 1);
        assert_eq!(found.top_level_exprs[0].index, 0);
        assert!(std::ptr::eq(found.top_level_exprs[0].expr, &embedded.exprs[0]));
        assert_eq!(found.top_level_exprs[0].fingerprint, fingerprint());
        assert!(found.paths.is_empty());
        // At the root, the slot gives no child, and the integer has none.
        assert_eq!(lookup(&embedded, &arena, &[0]).expect("bounded lookup"), None);

        let mut subject = embedded.clone();
        subject.sends.push(Send {
            chan: Some(reflected("Channel", vec![])),
            ..Send::default()
        });
        let found = scan(&subject, &arena).expect("bounded scan");
        assert_eq!(found.top_level_exprs.len(), 1);
        assert_eq!(found.top_level_exprs[0].index, 0);
        // The send channel is child 0, and it is the only child of the root.
        assert_eq!(paths(&found), [vec![0]]);
        assert_eq!(labels(&found), ["Channel"]);
        assert_eq!(found.paths[0].class, OccurrenceClass::Data);
        assert_eq!(lookup(&subject, &arena, &[1]).expect("bounded lookup"), None);
    }

    #[test]
    fn nested_composite_gives_one_synthesized_child() {
        let subject = new_receive_par(
            Vec::new(),
            composite("Inner", vec![gint(5)]),
            false,
            false,
            0,
            Vec::new(),
            false,
            Vec::new(),
            false,
        );
        let arena = OccurrenceArena::new();
        let found = scan(&subject, &arena).expect("bounded scan");
        assert!(found.top_level_exprs.is_empty());
        assert_eq!(paths(&found), [vec![0, 0]]);
        // A synthesized step keeps the class of the receive body.
        assert_eq!(found.paths[0].class, OccurrenceClass::Latent);
        assert!(matches!(found.paths[0].term, OccurrenceTerm::Reflected { .. }));
        assert_eq!(labels(&found), ["Inner"]);

        // The lookup copies the one-expression Par that holds the list alone.
        let held = lookup(&subject, &arena, &[0, 0])
            .expect("bounded lookup")
            .expect("the synthesized child exists");
        assert!(matches!(held, Cow::Owned(_)));
        assert_eq!(held.into_owned(), reflected("Inner", vec![gint(5)]));
        // Below the synthesized child the paths number the list items: the
        // head tag, then the argument.
        assert_eq!(
            lookup(&subject, &arena, &[0, 0, 1])
                .expect("bounded lookup")
                .as_deref(),
            Some(&gint(5))
        );
        assert_eq!(lookup(&subject, &arena, &[0, 0, 2]).expect("bounded lookup"), None);
    }

    #[test]
    fn term_at_path_expands_each_level_fully() {
        let mut subject = send_par(gint(1), Vec::new());
        subject.exprs.push(Expr {
            expr_instance: Some(ExprInstance::EZipperBody(EZipper {
                cursor_kind: u32::MAX,
                ..EZipper::default()
            })),
        });
        let arena = OccurrenceArena::new();
        // The model `resolve` expands a whole level before it selects the
        // index, so a later malformed cursor refuses an earlier child and an
        // index out of range.
        assert_eq!(lookup(&subject, &arena, &[0]), Err(ScanError::MalformedZipper));
        assert_eq!(lookup(&subject, &arena, &[9]), Err(ScanError::MalformedZipper));
        assert!(
            matches!(lookup(&subject, &arena, &[]), Ok(Some(Cow::Borrowed(term))) if std::ptr::eq(term, &subject))
        );
    }

    #[test]
    fn field_kinds_set_occurrence_classes() {
        use OccurrenceClass::{Data, Latent, Pattern};
        let root = |label: &str| reflected(label, vec![]);
        let mut subject = Par::default();
        subject.sends.push(Send {
            chan: Some(root("SendChannel")),
            data: vec![root("SendDatum")],
            ..Send::default()
        });
        subject.receives.push(Receive {
            binds: vec![ReceiveBind {
                patterns: vec![root("ReceivePattern")],
                source: Some(root("ReceiveSource")),
                ..ReceiveBind::default()
            }],
            body: Some(root("ReceiveBody")),
            condition: Some(root("ReceiveCondition")),
            ..Receive::default()
        });
        subject.news.push(New {
            p: Some(root("NewBody")),
            injections: BTreeMap::from([("uri".to_string(), root("NewInjection"))]),
            ..New::default()
        });
        subject.exprs.push(Expr {
            expr_instance: Some(ExprInstance::EMatchesBody(EMatches {
                target: Some(root("MatchesTarget")),
                pattern: Some(root("MatchesPattern")),
            })),
        });
        subject.exprs.push(Expr {
            expr_instance: Some(ExprInstance::EMapBody(EMap {
                kvs: vec![KeyValuePair {
                    key: Some(root("EMapKey")),
                    value: Some(root("EMapValue")),
                }],
                ..EMap::default()
            })),
        });
        subject.exprs.push(Expr {
            expr_instance: Some(ExprInstance::EPathmapBody(EPathMap::new_map(
                [(root("PathMapKey"), root("PathMapValue"))],
                Vec::new(),
                false,
                None,
            ))),
        });
        let cursor = crate::language_install::wire_list(vec![root("CursorElement")]);
        subject.exprs.push(Expr {
            expr_instance: Some(ExprInstance::EZipperBody(encoded_zipper(Vec::new(), &cursor))),
        });
        subject.matches.push(Match {
            target: Some(root("MatchTarget")),
            cases: vec![MatchCase {
                pattern: Some(root("CasePattern")),
                source: Some(root("CaseBody")),
                guard: Some(root("CaseGuard")),
                ..MatchCase::default()
            }],
            ..Match::default()
        });
        subject.bundles.push(Bundle {
            body: Some(root("BundleBody")),
            ..Bundle::default()
        });
        subject.connectives.push(Connective {
            connective_instance: Some(ConnectiveInstance::ConnAndBody(ConnectiveBody {
                ps: vec![root("ConnectiveOperand")],
            })),
        });
        subject.conditionals.push(If {
            condition: Some(root("IfCondition")),
            if_true: Some(root("IfTrue")),
            if_false: Some(root("IfFalse")),
            ..If::default()
        });

        let arena = OccurrenceArena::new();
        let found = scan(&subject, &arena).expect("bounded scan");
        let classes: BTreeMap<String, OccurrenceClass> = found
            .paths
            .iter()
            .map(|occurrence| (label_of(&occurrence.term.to_par()), occurrence.class))
            .collect();
        let expected = BTreeMap::from([
            ("SendChannel".to_string(), Data),
            ("SendDatum".to_string(), Data),
            ("ReceivePattern".to_string(), Pattern),
            ("ReceiveSource".to_string(), Data),
            ("ReceiveBody".to_string(), Latent),
            ("ReceiveCondition".to_string(), Latent),
            ("NewBody".to_string(), Latent),
            ("NewInjection".to_string(), Data),
            ("MatchesTarget".to_string(), Data),
            ("MatchesPattern".to_string(), Pattern),
            ("EMapKey".to_string(), Data),
            ("EMapValue".to_string(), Data),
            ("PathMapKey".to_string(), Data),
            ("PathMapValue".to_string(), Data),
            ("CursorElement".to_string(), Data),
            ("MatchTarget".to_string(), Data),
            ("CasePattern".to_string(), Pattern),
            ("CaseBody".to_string(), Latent),
            ("CaseGuard".to_string(), Latent),
            ("BundleBody".to_string(), Data),
            ("ConnectiveOperand".to_string(), Pattern),
            ("IfCondition".to_string(), Data),
            ("IfTrue".to_string(), Latent),
            ("IfFalse".to_string(), Latent),
        ]);
        assert_eq!(found.paths.len(), expected.len(), "one occurrence for each field");
        assert_eq!(classes, expected);
    }

    #[test]
    fn host_validation_enters_pathmaps() {
        let check = |value: &Par| {
            let mut work = 0;
            let mut cancelled = || false;
            let mut budget =
                ReflectedCodecBudget::new(&mut work, 1_000_000, 8_000_000, &mut cancelled);
            validate_reifiable_host_par(value, 64, &mut budget)
        };
        assert_eq!(check(&set_par(vec![gint(1)])), Ok(()));
        assert_eq!(check(&map_par(vec![(gint(1), gstring("value"))])), Ok(()));
        assert_eq!(
            check(&set_par(vec![reflected("HiddenKey", vec![])])),
            Err(ScanError::CompositeReflectedRoot)
        );
        assert_eq!(
            check(&map_par(vec![(gint(1), reflected("HiddenValue", vec![]))])),
            Err(ScanError::CompositeReflectedRoot)
        );
        assert_eq!(
            check(&send_par(gint(1), vec![composite("HiddenSlot", vec![])])),
            Err(ScanError::CompositeReflectedRoot)
        );
        // The levels of a decoded key count in the depth.
        let mut deep = gint(0);
        for _ in 0..80 {
            deep = crate::language_install::wire_list(vec![deep]);
        }
        assert_eq!(check(&set_par(vec![deep])), Err(ScanError::ReificationDepthExceeded));
    }

    #[test]
    fn typed_top_level_scan_names_exact_expression_and_rejects_nested_guest() {
        let mut subject = reflected("Embedded", vec![]);
        subject.sends.push(Send::default());
        subject.exprs.insert(0, gint(7).exprs.remove(0));
        let mut work = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 100_000, 1_000_000, &mut cancelled);
        let found = scan_top_level_reflected_exprs(&subject, &mut budget)
            .expect("bounded top-level product scan");
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].index, 1);
        assert!(std::ptr::eq(found[0].expr, &subject.exprs[1]));
        assert_eq!(found[0].fingerprint, fingerprint());

        let mut nested = Par::default();
        nested.news.push(New {
            p: Some(reflected("Hidden", vec![])),
            ..New::default()
        });
        let mut work = 0;
        let mut budget = ReflectedCodecBudget::new(&mut work, 100_000, 1_000_000, &mut cancelled);
        assert!(matches!(
            scan_top_level_reflected_exprs(&nested, &mut budget),
            Err(ScanError::CompositeReflectedRoot)
        ));

        // A PathMap host child is entered, and a key that holds a guest is
        // refused like any other hidden guest.
        let mut keyed = composite("Guest", vec![]);
        keyed.exprs.push(Expr {
            expr_instance: Some(ExprInstance::EPathmapBody(EPathMap::from_set_iter(
                [gint(3)],
                Vec::new(),
                false,
                None,
            ))),
        });
        let mut work = 0;
        let mut budget = ReflectedCodecBudget::new(&mut work, 100_000, 1_000_000, &mut cancelled);
        assert_eq!(
            scan_top_level_reflected_exprs(&keyed, &mut budget)
                .expect("a host PathMap without a guest passes")
                .len(),
            1
        );
        let mut hidden = composite("Guest", vec![]);
        hidden.exprs.push(Expr {
            expr_instance: Some(ExprInstance::EPathmapBody(EPathMap::from_set_iter(
                [reflected("HiddenKey", vec![])],
                Vec::new(),
                false,
                None,
            ))),
        });
        let mut work = 0;
        let mut budget = ReflectedCodecBudget::new(&mut work, 100_000, 1_000_000, &mut cancelled);
        assert!(matches!(
            scan_top_level_reflected_exprs(&hidden, &mut budget),
            Err(ScanError::CompositeReflectedRoot)
        ));
    }

    /// Subjects that the runtime encoder could write: lists, installed
    /// roots, composite `Par`s, set and map PathMaps, zippers with encoded
    /// cursors, and sends, nested to a small depth.
    fn generated_subject() -> impl Strategy<Value = Par> {
        let leaf = prop_oneof![
            any::<i16>().prop_map(|value| gint(i64::from(value))),
            (0u8..4).prop_map(|label| reflected(&format!("Leaf{label}"), vec![])),
        ];
        leaf.prop_recursive(4, 48, 4, |inner| {
            prop_oneof![
                proptest::collection::vec(inner.clone(), 0..4)
                    .prop_map(crate::language_install::wire_list),
                (0u8..4, proptest::collection::vec(inner.clone(), 0..3))
                    .prop_map(|(label, items)| reflected(&format!("Node{label}"), items)),
                (0u8..4, proptest::collection::vec(inner.clone(), 0..3))
                    .prop_map(|(label, items)| composite(&format!("Slot{label}"), items)),
                proptest::collection::vec(inner.clone(), 0..4).prop_map(set_par),
                proptest::collection::vec((inner.clone(), inner.clone()), 0..3).prop_map(map_par),
                (
                    proptest::collection::vec(inner.clone(), 0..3),
                    proptest::collection::vec(inner.clone(), 0..3),
                )
                    .prop_map(|(keys, path)| {
                        let cursor = crate::language_install::wire_list(path);
                        zipper_par(encoded_zipper(keys, &cursor))
                    }),
                (inner.clone(), proptest::collection::vec(inner, 0..3))
                    .prop_map(|(channel, data)| send_par(channel, data)),
            ]
        })
    }

    /// The `Par` nodes that the walk visits with `RootRule::Enter`, each
    /// encoded, less the decoded cursor elements and the nodes below them,
    /// which only the walk visits. A reflected list of a composite `Par`
    /// stands for no node, so only its items count.
    fn entered_walk_nodes(subject: &Par) -> Vec<Vec<u8>> {
        use prost::Message;

        let mut work = 0;
        let mut cancelled = || false;
        let mut budget =
            ReflectedCodecBudget::new(&mut work, 100_000_000, 100_000_000, &mut cancelled);
        let arena = OccurrenceArena::new();
        // The encoded cursor elements that the walk has still to reach.
        let mut cursors: Vec<Vec<u8>> = Vec::new();
        let mut zippers = |par: &Par,
                           budget: &mut ReflectedCodecBudget<'_, _>,
                           cursors: &mut Vec<Vec<u8>>| {
            for expr in &par.exprs {
                if let Some(ExprInstance::EZipperBody(zipper)) = &expr.expr_instance {
                    for element in decode_cursor(zipper, &arena, budget).expect("an encoded cursor")
                    {
                        cursors.push(element.encode_to_vec());
                    }
                }
            }
        };
        let mut nodes = vec![subject.encode_to_vec()];
        zippers(subject, &mut budget, &mut cursors);
        let sources = expand(OccurrenceTerm::Par(subject), false, &mut budget, None)
            .expect("the walk expands the subject");
        let mut stack = vec![Level::new(sources, OccurrenceClass::Data)];
        while let Some(level) = stack.last_mut() {
            let Some(child) = level
                .next_child(&arena, &mut budget)
                .expect("the walk reads each child")
            else {
                stack.pop();
                continue;
            };
            if let OccurrenceTerm::Par(par) = child.term {
                let node = par.encode_to_vec();
                // Equal nodes have equal subtrees, so the first equal node
                // can stand for the cursor element in the multiset.
                if let Some(index) = cursors.iter().position(|cursor| *cursor == node) {
                    cursors.swap_remove(index);
                    continue;
                }
                nodes.push(node);
                zippers(par, &mut budget, &mut cursors);
            }
            let sources =
                expand(child.term, false, &mut budget, None).expect("the walk expands a child");
            stack.push(Level::new(sources, OccurrenceClass::Data));
        }
        assert!(cursors.is_empty(), "the walk visits each cursor element");
        nodes
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(128))]

        /// Audit B, item P1-1 (2026-12-10): with `RootRule::Enter`, the walk
        /// visits the `Par` nodes that N `visit_canonical_par_tree` visits,
        /// less the cursor elements, which only the walk decodes. The
        /// generated subjects have no cost field. This guards the second
        /// enumeration of the `Par` schema against drift of N `par_children`.
        #[test]
        fn entered_walk_visits_the_canonical_par_tree(subject in generated_subject()) {
            use models::rust::rholang::par_children::visit_canonical_par_tree;
            use prost::Message;

            let mut walked = entered_walk_nodes(&subject);
            let mut canonical = Vec::new();
            visit_canonical_par_tree(&subject, |node| canonical.push(node.encode_to_vec()))
                .expect("generated subjects have canonical PathMap keys");
            walked.sort();
            canonical.sort();
            prop_assert_eq!(walked, canonical);
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(128))]

        /// Rust extraction of the Rocq typed-locator and exact split/rejoin
        /// laws over arbitrary host expression bags and guest coordinates.
        #[test]
        fn exact_top_level_locator_splits_and_rejoins(
            host_values in proptest::collection::vec(any::<i64>(), 0..32),
            placement in any::<usize>(),
        ) {
            let index = placement % (host_values.len() + 1);
            let mut subject = Par::default();
            subject.exprs = host_values
                .into_iter()
                .map(|value| gint(value).exprs.remove(0))
                .collect();
            let guest = reflected("Guest", vec![]);
            subject.exprs.insert(index, guest.exprs[0].clone());

            let mut work = 0;
            let mut cancelled = || false;
            let mut budget =
                ReflectedCodecBudget::new(&mut work, 100_000, 1_000_000, &mut cancelled);
            let occurrences = scan_top_level_reflected_exprs(&subject, &mut budget)
                .expect("small generated subject fits the fixed scan budget");
            prop_assert_eq!(occurrences.len(), 1);
            prop_assert_eq!(occurrences[0].index, index);
            prop_assert!(std::ptr::eq(occurrences[0].expr, &subject.exprs[index]));
            prop_assert_eq!(&occurrences[0].fingerprint, &fingerprint());

            let (mut host, extracted) = split_preflighted_top_level_expr(&subject, index)
                .expect("the scanned coordinate exists");
            prop_assert_eq!(extracted.exprs.len(), 1);
            prop_assert_eq!(&extracted.exprs[0], &subject.exprs[index]);
            host.exprs.insert(index, extracted.exprs[0].clone());
            prop_assert_eq!(host, subject.clone());
            prop_assert!(split_preflighted_top_level_expr(&subject, subject.exprs.len()).is_none());
        }

        /// Rust extraction of `multi_split_rejoin` and
        /// `multi_split_picks_positions` (`LookaheadMultiSlot.v`): the scan
        /// finds every top-level reflected expression in order, the split at
        /// all of them picks exactly those expressions, and the rejoin at the
        /// same indexes restores the subject. Unordered, empty and
        /// out-of-range index lists are refused.
        #[test]
        fn multi_split_rejoin_roundtrip(
            host_values in proptest::collection::vec(any::<i64>(), 0..24),
            placements in proptest::collection::vec(any::<usize>(), 1..6),
        ) {
            let mut subject = Par::default();
            subject.exprs = host_values
                .into_iter()
                .map(|value| gint(value).exprs.remove(0))
                .collect();
            for (label, placement) in placements.iter().enumerate() {
                let index = placement % (subject.exprs.len() + 1);
                let guest = reflected(&format!("Guest{label}"), vec![]);
                subject.exprs.insert(index, guest.exprs[0].clone());
            }

            let mut work = 0;
            let mut cancelled = || false;
            let mut budget =
                ReflectedCodecBudget::new(&mut work, 100_000, 1_000_000, &mut cancelled);
            let occurrences = scan_top_level_reflected_exprs(&subject, &mut budget)
                .expect("small generated subject fits the fixed scan budget");
            prop_assert_eq!(occurrences.len(), placements.len());
            let indexes: Vec<usize> =
                occurrences.iter().map(|occurrence| occurrence.index).collect();
            prop_assert!(indexes.windows(2).all(|pair| pair[0] < pair[1]));

            let (mut host, guests) = split_preflighted_top_level_exprs(&subject, &indexes)
                .expect("the scanned coordinates exist");
            prop_assert_eq!(guests.len(), indexes.len());
            prop_assert_eq!(host.exprs.len() + guests.len(), subject.exprs.len());
            for (guest, index) in guests.iter().zip(&indexes) {
                prop_assert_eq!(guest.exprs.len(), 1);
                prop_assert_eq!(&guest.exprs[0], &subject.exprs[*index]);
            }
            for (guest, index) in guests.iter().zip(&indexes) {
                host.exprs.insert(*index, guest.exprs[0].clone());
            }
            prop_assert_eq!(host, subject.clone());

            let mut descending = indexes.clone();
            descending.reverse();
            prop_assert!(
                indexes.len() < 2
                    || split_preflighted_top_level_exprs(&subject, &descending).is_none()
            );
            prop_assert!(split_preflighted_top_level_exprs(&subject, &[]).is_none());
            prop_assert!(
                split_preflighted_top_level_exprs(&subject, &[subject.exprs.len()]).is_none()
            );
        }

        /// Unsupported nested transports are refused at every generated depth,
        /// rather than being mistaken for an unowned host-only request.
        #[test]
        fn nested_reflected_guest_never_disappears_from_the_scan(depth in 1usize..64) {
            let mut subject = reflected("Nested", vec![]);
            for _ in 0..depth {
                subject = crate::language_install::wire_list(vec![subject]);
            }
            let mut work = 0;
            let mut cancelled = || false;
            let mut budget =
                ReflectedCodecBudget::new(&mut work, 100_000, 1_000_000, &mut cancelled);
            prop_assert!(matches!(
                scan_top_level_reflected_exprs(&subject, &mut budget),
                Err(ScanError::CompositeReflectedRoot)
            ));
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        /// Model `scan_paths_strictly_increasing`, `scan_prefix_free`,
        /// `scan_strictly_sorted` and `occurrence_class_top_level_iff`, and
        /// `encoded_subject_no_codec_error` for encoder-made subjects.
        #[test]
        fn paths_injective_and_strictly_increasing(subject in generated_subject()) {
            let arena = OccurrenceArena::new();
            let found = scan(&subject, &arena).expect("an encoder-made subject scans");
            prop_assert!(found.top_level_exprs.windows(2).all(|pair| pair[0].index < pair[1].index));
            prop_assert!(found.paths.windows(2).all(|pair| pair[0].path < pair[1].path));
            for (position, earlier) in found.paths.iter().enumerate() {
                for later in &found.paths[position + 1..] {
                    prop_assert!(!later.path.starts_with(&earlier.path));
                }
            }
            prop_assert!(found
                .paths
                .iter()
                .all(|occurrence| (occurrence.class == OccurrenceClass::TopLevel) == occurrence.path.is_empty()));
        }

        /// Model `scan_term_at_path`: each reported path resolves to the
        /// reported term, and each slot names its expression.
        #[test]
        fn term_at_path_agrees_with_scan(subject in generated_subject()) {
            let arena = OccurrenceArena::new();
            let found = scan(&subject, &arena).expect("an encoder-made subject scans");
            for occurrence in &found.top_level_exprs {
                prop_assert!(std::ptr::eq(occurrence.expr, &subject.exprs[occurrence.index]));
            }
            for occurrence in &found.paths {
                let located = lookup(&subject, &arena, &occurrence.path)
                    .expect("the lookup expands the levels that the scan expanded")
                    .expect("each reported path exists");
                let reported = occurrence.term.to_par();
                prop_assert_eq!(located, reported);
            }
        }

        /// Model `encoded_subject_scan_total` on reified states: a state whose
        /// data the runtime encoder wrote rescans with no codec error. Each
        /// value gives the same number of occurrences inside a send as alone,
        /// and each of them is `Data`.
        #[test]
        fn reified_state_rescans(values in proptest::collection::vec(generated_subject(), 0..4)) {
            let mut state = crate::speculation::SpeculativeState::default();
            let mut expected = 0usize;
            for (index, value) in values.into_iter().enumerate() {
                // Alone, the root slots of a value are `AtExpr` locators. Below
                // a send, each of them is one synthesized child instead.
                expected += {
                    let arena = OccurrenceArena::new();
                    let alone = scan(&value, &arena).expect("an encoder-made value scans");
                    alone.top_level_exprs.len() + alone.paths.len()
                };
                let channel = gstring(&format!("c{index}"));
                let datum = Datum::create(
                    &channel,
                    ListParWithRandom {
                        pars: vec![value],
                        random_state: Vec::new(),
                        ..ListParWithRandom::default()
                    },
                    false,
                );
                state.data[shard_of(&channel)].insert(channel, vec![datum]);
            }
            let reified = crate::speculation::delivery::reify(&state).expect("a data-only state reifies");
            let arena = OccurrenceArena::new();
            let found = scan(&reified, &arena).expect("the runtime encoder wrote every key and cursor");
            prop_assert!(found.top_level_exprs.is_empty());
            prop_assert_eq!(found.paths.len(), expected);
            prop_assert!(found
                .paths
                .iter()
                .all(|occurrence| occurrence.class == OccurrenceClass::Data));
        }
    }

    #[test]
    fn exhausted_work_budget_refuses_before_visiting_root() {
        let subject = gint(1);
        let arena = OccurrenceArena::new();
        let mut work = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, 0, 100, &mut cancelled);
        assert!(matches!(
            scan_installed_occurrences(&subject, &arena, &mut budget),
            Err(ScanError::Budget(DynamicReflectionError::WorkLimit))
        ));
    }

    /// The schedule for `[1]`: visit the root (1 unit), one child slot (1
    /// unit, 8 bytes), its path of one index (1 unit, 4 bytes), and the visit
    /// of the child (1 unit). Total 4 units and 12 bytes, as before P1.
    #[test]
    fn child_and_path_slots_use_a_fixed_budget_schedule() {
        let subject = crate::language_install::wire_list(vec![gint(1)]);
        for (limit, bytes, expected) in [
            (4, 12, Ok(0)),
            (3, 12, Err(DynamicReflectionError::WorkLimit)),
            (4, 11, Err(DynamicReflectionError::PayloadByteLimit)),
        ] {
            let arena = OccurrenceArena::new();
            let mut work = 0;
            let mut cancelled = || false;
            let mut budget = ReflectedCodecBudget::new(&mut work, limit, bytes, &mut cancelled);
            let outcome = scan_installed_occurrences(&subject, &arena, &mut budget)
                .map(|found| found.top_level_exprs.len() + found.paths.len())
                .map_err(|error| match error {
                    ScanError::Budget(error) => error,
                    other => panic!("unexpected scan error: {other}"),
                });
            assert_eq!(outcome, expected);
        }
    }
}
