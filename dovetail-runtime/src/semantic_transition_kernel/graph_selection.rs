//! Select the rewrite relation that one transition premise runs.
//!
//! Every rewrite rule program belongs to exactly one relation: the unnamed
//! rewrite relation, or one named rewrite graph. The roster of a
//! `RewriteGraph` sort lists the members of that graph. A rule program on no
//! roster is unnamed.
//!
//! A transition premise runs exactly one of these relations:
//!
//! - A family premise whose registration names graph `g` runs the members of
//!   `g`.
//! - A family premise that names no graph (a legacy family) runs the unnamed
//!   relation.
//! - An authored `S ~> T` premise runs the unnamed relation.
//!
//! The registrations of an image are the only source of named family
//! premises: the elaborator refuses an unnamed rule that holds a named family.
//! `GraphSelection::restore` therefore reads the registrations once, checks
//! each one against its rule program and the graph rosters, and keeps one
//! sorted table from `(rule program, premise)` to the named graph. A premise
//! with no row in that table runs the unnamed relation. An image that declares
//! no rewrite graph has no table and keeps its earlier behavior exactly.
//!
//! The premise number in the table is the index into
//! `TheoryRuleProgramV1::premises`. The executor carries the same number in
//! `ActionPremiseTask::Evaluate` and publishes it in
//! `SemanticPremiseReceipt::Transition`. A registration also carries
//! `premise_index`, which is the ordinal of that premise in `premise_roots`.
//! The two numbers differ when a nested premise precedes a root in the arena.
//! Restoration checks `premise_roots[premise_index] == premise` and keys the
//! table on `premise`.
//!
//! Restoration never trusts the image. Each disagreement is the typed error
//! `TheoryPatternRestoreError::GraphMembership`. Selection grants no
//! authority: the unnamed relation and every named graph use one matcher
//! entry, and that entry requires the `Reduce` right.
//!
//! The language-level statement that these tables implement is
//! `CompiledFamilyRowsAt` in
//! `formal/rocq/rewrite_extension/theories/RewriteScopedFamilyEvidence.v`:
//! the generated premise of family `ordinal` is the root at
//! `original premises + ordinal`, that root is a `Transition` on the family's
//! source and target slots, and the selected child has registered evidence in
//! the graph that the family names.

use super::*;
use mettail_grammar_core::rewrite_family::NormalizedFamily;
use mettail_grammar_core::{TheoryImagePremiseFormV1, TheoryRewriteBindingV1};

/// The graph that one registered family premise names.
///
/// The derived order is `(rule, premise, graph)`, so a sorted table supports a
/// binary search on `(rule, premise)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct FamilyPremiseGraph {
    rule: TheoryRuleProgramId,
    /// Index into `TheoryRuleProgramV1::premises`, not an ordinal in
    /// `premise_roots`.
    premise: u32,
    graph: TheorySortId,
}

/// Immutable graph-selection tables of one restored image.
pub(super) struct GraphSelection {
    /// For each rule program, the rewrite graph whose roster holds it. `None`
    /// labels a member of the unnamed relation and every program that is not
    /// a rewrite.
    membership: Box<[Option<TheorySortId>]>,
    /// Sorted by `(rule, premise)`. The keys are unique.
    family_premises: Box<[FamilyPremiseGraph]>,
}

impl GraphSelection {
    /// Restore the tables of `image`. The result is `None` when the image
    /// declares no rewrite graph.
    ///
    /// The checks, in order:
    ///
    /// 1. The graph rosters label each rule program at most once
    ///    (`restore_graph_membership`).
    /// 2. The registration programs strictly increase. Each registration
    ///    names an existing rewrite program with the same source index, and
    ///    the roster of the registration's graph holds that program.
    /// 3. The registrations and the roster members correspond one to one, so
    ///    "registered in graph `g`" and "on the roster of `g`" are the same
    ///    set.
    /// 4. The generated premise of family `k` of a registration is the root
    ///    at ordinal `original_premise_count + k`. That root is the arena
    ///    premise that the family names, and the arena premise is the exact
    ///    `Transition` on the family's source and target variables.
    /// 5. A graph that a family names is a `RewriteGraph` sort whose endpoint
    ///    is the sort of the family's source variable.
    /// 6. No two named families of one rule program name the same premise.
    pub(super) fn restore(
        image: &TheorySemanticImageV1,
    ) -> Result<Option<Self>, TheoryPatternRestoreError> {
        let invalid = TheoryPatternRestoreError::GraphMembership;
        let Some(membership) = restore_graph_membership(image)? else {
            // A registration names a graph. An image with no graph sort has
            // no graph to name, so a registration is a contradiction.
            return match image.rewrite_registrations.as_slice() {
                [] => Ok(None),
                _ => Err(invalid),
            };
        };
        let named_family_count = image
            .rewrite_registrations
            .iter()
            .flat_map(|registration| &registration.context)
            .filter(|entry| {
                matches!(
                    &entry.binding,
                    TheoryRewriteBindingV1::Family {
                        plan: NormalizedFamily { graph: Some(_), .. },
                        ..
                    }
                )
            })
            .count();
        let mut family_premises = Vec::new();
        family_premises
            .try_reserve_exact(named_family_count)
            .map_err(|_| TheoryPatternRestoreError::Allocation)?;
        let mut previous_program = None;
        for registration in &image.rewrite_registrations {
            let program = registration.program;
            match previous_program.replace(program) {
                Some(previous) if previous >= program => return Err(invalid),
                _ => {},
            }
            let rule = image
                .rules
                .get(program.0 as usize)
                .filter(|candidate| candidate.id == program)
                .ok_or(invalid.clone())?;
            match (rule.origin, membership.get(program.0 as usize)) {
                (TheoryRuleOriginV1::Rewrite { source }, Some(Some(graph)))
                    if source == registration.source && *graph == registration.graph => {},
                _ => return Err(invalid),
            }
            let mut family_ordinal = registration.original_premise_count as usize;
            for entry in &registration.context {
                let TheoryRewriteBindingV1::Family {
                    source,
                    target,
                    premise_index,
                    premise,
                    plan,
                    ..
                } = &entry.binding
                else {
                    continue;
                };
                match rule.premise_roots.get(family_ordinal) {
                    Some(root)
                        if *root == premise.0 && *premise_index as usize == family_ordinal => {},
                    _ => return Err(invalid),
                }
                match rule.premises.get(premise.0 as usize).map(|node| &node.form) {
                    Some(TheoryImagePremiseFormV1::Transition {
                        source: premise_source,
                        target: premise_target,
                    }) if premise_source == source && premise_target == target => {},
                    _ => return Err(invalid),
                }
                if let Some(graph) = plan.graph {
                    let Some(TheorySortKindImageV1::RewriteGraph { endpoint, .. }) = image
                        .sorts
                        .get(graph.0 as usize)
                        .filter(|candidate| candidate.id == graph)
                        .map(|candidate| &candidate.kind)
                    else {
                        return Err(invalid);
                    };
                    match rule.variables.get(source.0 as usize) {
                        Some(declaration)
                            if declaration.id == *source && declaration.sort == *endpoint => {},
                        _ => return Err(invalid),
                    }
                    family_premises.push(FamilyPremiseGraph {
                        rule: program,
                        premise: premise.0,
                        graph,
                    });
                }
                family_ordinal = family_ordinal.checked_add(1).ok_or(invalid.clone())?;
            }
        }
        // The registration programs are distinct and each one is a roster
        // member, so equal counts make the correspondence one to one.
        let member_count = membership.iter().flatten().count();
        if image.rewrite_registrations.len() != member_count {
            return Err(invalid);
        }
        family_premises.sort_unstable();
        if family_premises.windows(2).any(|pair| {
            matches!(pair, [first, second]
                if first.rule == second.rule && first.premise == second.premise)
        }) {
            return Err(invalid);
        }
        // Both vectors are full to their exact reservations, so boxing them
        // does not reallocate.
        Ok(Some(Self {
            membership: membership.into_boxed_slice(),
            family_premises: family_premises.into_boxed_slice(),
        }))
    }

    /// The graph that the family premise at arena index `premise` of `rule`
    /// names. `None` means that the premise runs the unnamed relation.
    fn family_graph(&self, rule: TheoryRuleProgramId, premise: u32) -> Option<TheorySortId> {
        self.family_premises
            .binary_search_by_key(&(rule, premise), |entry| (entry.rule, entry.premise))
            .ok()
            .map(|index| self.family_premises[index].graph)
    }
}

impl SemanticTransitionMatcher {
    /// The membership table that rule selection reads. It is absent when the
    /// image declares no rewrite graph.
    pub(super) fn graph_membership(&self) -> Option<&[Option<TheorySortId>]> {
        self.graph_selection
            .as_ref()
            .map(|selection| &*selection.membership)
    }

    /// Match the rewrite relation that the `Transition` premise at arena index
    /// `premise` of `rule` runs on a source of sort `sort`.
    ///
    /// A registered family premise that names a graph runs the members of
    /// that graph. Every other premise runs the unnamed relation, through the
    /// same call that `match_rewrite_relation_accounted` makes. The `Reduce`
    /// check, the accounting and the limits are those of
    /// `match_selected_rewrite_relation_accounted` in both cases.
    pub(super) fn match_premise_relation_accounted<C>(
        &self,
        rule: TheoryRuleProgramId,
        premise: u32,
        sort: TheorySortId,
        request: SemanticActionMatchRequest<'_>,
        is_cancelled: C,
    ) -> (SemanticMatchDecision, u64, SetAutomatonStats)
    where
        C: FnMut() -> bool,
    {
        let graph = self
            .graph_selection
            .as_ref()
            .and_then(|selection| selection.family_graph(rule, premise));
        self.match_selected_rewrite_relation_accounted(graph, sort, request, is_cancelled)
    }
}
