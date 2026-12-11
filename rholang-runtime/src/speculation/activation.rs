//! Activation capture for lookahead (design report 27 sections 3.3, 5.1 and
//! 5.2, record 14846).
//!
//! A reflected installed root becomes active when the host evaluator puts it
//! in process position. Activation is part of the host step that runs the
//! body, and the trampoline COMMs of a latent FLT are administrative reduction
//! of that step (owner rule OQ10 (a)). The reducer drops a root in process
//! position, as ordinary evaluation does. The pre-scan of this module runs
//! before the reducer and reports each such root as an [`Activation`]. The
//! explorer admits it as a slot through the installed provider, or aborts.
//!
//! The pre-scan walks only the administrative region of one evaluated `Par`:
//!
//! 1. A top-level expression that is an installed root is a
//!    [`ActivationOrigin::Direct`] activation.
//! 2. A top-level `EVar` reads its value through the public N substitution,
//!    and the walk continues in that value as a process. A root that the walk
//!    finds there is a [`ActivationOrigin::Value`] activation, or a
//!    [`ActivationOrigin::Construct`] activation when the evaluated `Par` is
//!    the continuation of a confined reply of the administrative closure.
//! 3. The body of a `new` is walked under `env.shift(bind_count)`, as the N
//!    substitution walks it, so the new names stay opaque.
//!
//! The walk skips sends (their data stay data) and receives (their bodies stay
//! latent until a COMM fires them). A method, a match, a conditional, a bundle
//! or a cost-signed term evaluates its operands, and R cannot decide without
//! evaluation whether the result is a root. When such a term reaches an
//! installed tag after substitution, the evaluation aborts (owner answer OQ12
//! (a)). The pre-scan is therefore sound: it aborts where it cannot decide.
//!
//! The module also holds the confinement check of the administrative closure
//! (record 14845): only a confined reply fires as administrative reduction.

use std::borrow::Cow;

use mettail_rholang_codegen::ReflectedCodecBudget;
use models::rhoapi::expr::ExprInstance;
use models::rhoapi::tagged_continuation::TaggedCont;
use models::rhoapi::{Expr, Par};
use models::rust::rholang::par_children::visit_canonical_par_tree;
use rho_pure_eval::Env;
use rholang::rust::interpreter::substitute::{Substitute, SubstituteTrait};
use rspace_plus_plus::rspace::hot_store::shard_of;

use super::occurrences::{reflected_list_fingerprint, ScanError};
use super::{Rendezvous, ServiceReply, SpeculationError, SpeculativeState};

/// One installed root that an evaluation put in process position.
#[derive(Clone, Debug, PartialEq)]
pub struct Activation {
    /// The root: a one-expression `Par` that holds the reflected list.
    pub root: Par,
    /// Where the evaluation found the root.
    pub origin: ActivationOrigin,
}

/// Where an evaluation found an activated root (design report 27 section
/// 5.2). Admission reads the origin: a construct origin selects the root
/// category of its request, and its handle must equal the grant that the
/// fingerprint of the root selects.
#[derive(Clone, Debug, PartialEq)]
pub enum ActivationOrigin {
    /// A value received on the reply name of a construct or pattern request
    /// that the administrative closure fired: the handle and the root
    /// category of that request.
    Construct { handle: Par, category: String },
    /// A value that the evaluated body read from its environment.
    Value,
    /// A root written in the evaluated body.
    Direct,
}

/// A part of the administrative region that the pre-scan still has to walk,
/// with the environment of its free variables and the origin of the roots in
/// it.
struct Region<'b> {
    par: Cow<'b, Par>,
    environment: Env<Par>,
    origin: ActivationOrigin,
}

/// The refusal of an activation that the pre-scan or the admission cannot
/// accept. Error codes are append-only, so the refusal uses the code of every
/// installed lookahead refusal.
pub(crate) fn refusal(message: &'static str) -> SpeculationError {
    SpeculationError::Bootstrap(format!("lookahead activation: {message}"))
}

/// The pre-scan of design report 27 section 5.2: the installed roots that the
/// evaluation of `body` under `environment` puts in process position, in walk
/// order. `reply` is the recorded request when `body` is the continuation of a
/// confined reply, so the values that `body` reads come from that request.
///
/// An installed tag that a method, a match, a conditional, a bundle or a
/// cost-signed term of the region reaches refuses the evaluation (owner answer
/// OQ12 (a)).
pub(crate) fn administrative_roots(
    substitute: &Substitute,
    body: &Par,
    environment: &Env<Par>,
    reply: Option<&ServiceReply>,
) -> Result<Vec<Activation>, SpeculationError> {
    // The pre-scan adds no budget (D11 and D12). It reads each node of the
    // administrative region once, and the reducer evaluates and charges the
    // same region right after it. The codec budget only parses the tags, as
    // in `installed_flt.rs` `prepared_argument_plans`.
    let mut work = 0;
    let mut never_cancelled = || false;
    let mut budget =
        ReflectedCodecBudget::new(&mut work, u64::MAX, usize::MAX, &mut never_cancelled);
    let value_origin = match reply {
        Some(reply) => ActivationOrigin::Construct {
            handle: reply.handle.clone(),
            category: reply.category.clone(),
        },
        None => ActivationOrigin::Value,
    };
    let mut activated = Vec::new();
    let mut regions = vec![Region {
        par: Cow::Borrowed(body),
        environment: environment.clone(),
        origin: ActivationOrigin::Direct,
    }];
    while let Some(Region { par, environment, origin }) = regions.pop() {
        refuse_evaluated_roots(substitute, &par, &environment, &mut budget)?;
        for expr in &par.exprs {
            match expr.expr_instance.as_ref() {
                Some(ExprInstance::EListBody(list)) => {
                    match reflected_list_fingerprint(&list.ps, &mut budget) {
                        Ok(Some(_)) => activated.push(Activation {
                            root: Par::default().with_exprs(vec![expr.clone()]),
                            origin: origin.clone(),
                        }),
                        Ok(None) => {},
                        Err(error) => return Err(scan_refusal(error)),
                    }
                },
                Some(ExprInstance::EVarBody(_)) => {
                    let value = substitute.substitute_no_sort(
                        Par::default().with_exprs(vec![expr.clone()]),
                        0,
                        &environment,
                    )?;
                    // A variable that the environment does not bind is a
                    // `new` name: it stays opaque, and evaluating it puts no
                    // root in process position.
                    match value.exprs.as_slice() {
                        [Expr {
                            expr_instance: Some(ExprInstance::EVarBody(_)),
                        }] => {},
                        _ => regions.push(Region {
                            par: Cow::Owned(value),
                            // A value from the environment is closed.
                            environment: Env::new(),
                            origin: value_origin.clone(),
                        }),
                    }
                },
                _ => {},
            }
        }
        // Push the `new` bodies in reverse, so the walk visits them in order.
        match par {
            Cow::Borrowed(par) => {
                for new in par.news.iter().rev() {
                    if let Some(body) = new.p.as_ref() {
                        regions.push(Region {
                            par: Cow::Borrowed(body),
                            environment: environment.shift(new.bind_count),
                            origin: origin.clone(),
                        });
                    }
                }
            },
            // `Par` implements `Drop`, so its `new`s are taken, not moved.
            Cow::Owned(mut par) => {
                for new in std::mem::take(&mut par.news).into_iter().rev() {
                    regions.push(Region {
                        par: Cow::Owned(new.p.unwrap_or_default()),
                        environment: environment.shift(new.bind_count),
                        origin: origin.clone(),
                    });
                }
            },
        }
    }
    Ok(activated)
}

/// Refuse the evaluation when a method, a match, a conditional, a bundle or a
/// cost-signed term of `region` reaches an installed tag after the public N
/// substitution under `environment` (owner answer OQ12 (a)).
fn refuse_evaluated_roots<C: FnMut() -> bool>(
    substitute: &Substitute,
    region: &Par,
    environment: &Env<Par>,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<(), SpeculationError> {
    let methods: Vec<Expr> = region
        .exprs
        .iter()
        .filter(|expr| matches!(expr.expr_instance, Some(ExprInstance::EMethodBody(_))))
        .cloned()
        .collect();
    // `Par` implements `Drop`, so the evaluated terms are assigned, not moved.
    let mut evaluated = Par::default();
    evaluated.exprs = methods;
    evaluated.matches = region.matches.clone();
    evaluated.bundles = region.bundles.clone();
    evaluated.conditionals = region.conditionals.clone();
    evaluated.cost_signed_terms = region.cost_signed_terms.clone();
    evaluated.cost_stacks = region.cost_stacks.clone();
    if evaluated == Par::default() {
        return Ok(());
    }
    let substituted = substitute.substitute_no_sort(evaluated, 0, environment)?;
    match reaches_installed_tag(&substituted, budget) {
        Ok(false) => Ok(()),
        Ok(true) => Err(refusal(
            "a method, a match, a conditional, a bundle or a cost-signed term reaches an \
             installed root",
        )),
        Err(error) => Err(scan_refusal(error)),
    }
}

/// Whether some `Par` node of `term` is the head of an installed reflected
/// list: one installed tag and nothing else. A node that the visitor cannot
/// read counts as such a head, so the check fails closed.
fn reaches_installed_tag<C: FnMut() -> bool>(
    term: &Par,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<bool, ScanError> {
    let mut found = false;
    let mut failed = None;
    let read = visit_canonical_par_tree(term, |node| {
        if found || failed.is_some() {
            return;
        }
        match reflected_list_fingerprint(std::slice::from_ref(node), budget) {
            Ok(Some(_)) => found = true,
            Ok(None) => {},
            Err(error) => failed = Some(error),
        }
    });
    match failed {
        Some(error) => Err(error),
        None => Ok(found || read.is_err()),
    }
}

/// Whether an activated root holds an unforgeable name other than an
/// installed tag: a `GPrivate`, `GDeployId`, `GDeployerId` or `GSysAuthToken`
/// (ruling 9290). Such a root aborts its branch. A node that the visitor
/// cannot read counts as a name, so the check fails closed.
pub(crate) fn holds_name<C: FnMut() -> bool>(
    root: &Par,
    budget: &mut ReflectedCodecBudget<'_, C>,
) -> Result<bool, ScanError> {
    let mut found = false;
    let mut failed = None;
    let read = visit_canonical_par_tree(root, |node| {
        if found || failed.is_some() || node.unforgeables.is_empty() {
            return;
        }
        match reflected_list_fingerprint(std::slice::from_ref(node), budget) {
            Ok(Some(_)) => {},
            Ok(None) => found = true,
            Err(error) => failed = Some(error),
        }
    });
    match failed {
        Some(error) => Err(error),
        None => Ok(found || read.is_err()),
    }
}

fn scan_refusal(_error: ScanError) -> SpeculationError {
    refusal("the pre-scan could not read an installed tag")
}

// ══════════════════════════════════════════════════════════════════════════
// The confinement check of the administrative closure (record 14845)
// ══════════════════════════════════════════════════════════════════════════

/// Whether `rendezvous` is a confined reply: its one channel is a recorded
/// reply name with one datum and one linear single-bind continuation, and the
/// name occurs nowhere else in the store.
pub(super) fn is_confined_reply(
    rendezvous: &Rendezvous,
    replies: &[ServiceReply],
    state: &SpeculativeState,
) -> bool {
    let [channel] = rendezvous.channels.as_slice() else {
        return false;
    };
    let continuation = &rendezvous.continuation;
    replies.iter().any(|reply| reply.reply == *channel)
        // Only a private name can be confined: a program can compute a
        // public name at run time, so the store search below cannot find
        // every holder of it.
        && crate::language_install::single_private_name_id_ignoring_cache(channel).is_some()
        && !continuation.persist
        && continuation.peeks.is_empty()
        && continuation.patterns.len() == 1
        && rendezvous.data_candidates.len() == 1
        && state.data[shard_of(channel)]
            .get(channel)
            .map_or(0, Vec::len)
            == 1
        && user_waiting(state, channel) == 1
        && !name_occurs_elsewhere(state, channel)
}

/// The continuations of the program, not the installed system processes,
/// that wait on `channel` alone.
pub(super) fn user_waiting(state: &SpeculativeState, channel: &Par) -> usize {
    let group = vec![channel.clone()];
    state.continuations[shard_of(&group)]
        .get(&group)
        .map_or(0, Vec::len)
}

/// Whether the store holds `name` anywhere but as the channel of its one
/// datum and of its one waiting continuation: in a datum, a continuation
/// pattern or body, another channel or a join. A term that the visitor
/// cannot read counts as an occurrence, so the check fails closed.
fn name_occurs_elsewhere(state: &SpeculativeState, name: &Par) -> bool {
    let mentions = |par: &Par| {
        let mut found = false;
        let read = visit_canonical_par_tree(par, |node| {
            found |= node
                .unforgeables
                .iter()
                .any(|unforgeable| name.unforgeables.contains(unforgeable));
        });
        found || read.is_err()
    };
    let group = vec![name.clone()];
    for (channel, data) in state.data.iter().flat_map(|shard| shard.iter()) {
        if (channel != name && mentions(channel))
            || data
                .iter()
                .any(|datum| datum.a.pars.iter().any(|par| mentions(par)))
        {
            return true;
        }
    }
    for (channels, waiting) in state.continuations.iter().flat_map(|shard| shard.iter()) {
        if *channels != group && channels.iter().any(|channel| mentions(channel)) {
            return true;
        }
        for continuation in waiting {
            let body = match &continuation.continuation.tagged_cont {
                Some(TaggedCont::ParBody(body)) => body.body.as_ref(),
                _ => None,
            };
            if continuation
                .patterns
                .iter()
                .flat_map(|pattern| pattern.patterns.iter())
                .any(|par| mentions(par))
                || body.is_some_and(|par| mentions(par))
            {
                return true;
            }
        }
    }
    state
        .joins
        .iter()
        .flat_map(|shard| shard.iter())
        .any(|(channel, joins)| {
            (channel != name && mentions(channel))
                || joins
                    .iter()
                    .any(|join| *join != group && join.iter().any(|par| mentions(par)))
        })
}
