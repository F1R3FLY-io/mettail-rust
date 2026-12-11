//! Tests of activation capture and dynamic slots (design report 27 sections
//! 3.3, 4 and 5, record 14846).
//!
//! A latent installed FLT lowers to a trampoline. When its body runs, the
//! administrative closure constructs the root, the confined reply puts it in
//! process position, and the pre-scan reports it. The installed provider
//! admits it as a slot under the one grant of its language. The laws are
//! those of `formal/rocq/runtime_grammar/theories/LookaheadLatentActivation.v`
//! (M0e, revision r3), and
//! `formal/rocq/runtime_grammar/property-maps/LookaheadLatentActivation.json`
//! links each theorem to its test.

use super::administrative_closure_tests::{language_sandbox, lowered, public, receive, seed, send};
use super::*;
use crate::installed_flt::InstalledFltAdapter;
use crate::language_install::grammar_fingerprint_label;
use crate::language_install::tests::installed_flt_adapter_fixture;
use crate::speculation::activation::{administrative_roots, Activation, ActivationOrigin};
use crate::speculation::installed_provider::InstalledCheckedGuestProvider;
use crate::speculation::occurrences::{
    scan_installed_occurrences, OccurrenceArena, OccurrenceClass,
};
use crate::speculation::search::{Exploration, Explorer, Lookahead, TraceMode};
use crate::speculation::server::{AdmittedLookaheadBinding, GrantSet, RequestGrant};
use mettail_dovetail_runtime::SemanticInputLimits;
use mettail_grammar_core::{InstalledLanguage, LanguageRight, RuntimeTemplatePiece};
use mettail_rholang_codegen::ReflectedCodecBudget;
use models::rhoapi::expr::ExprInstance;
use models::rust::rholang::implicits::GPrivateBuilder;
use models::rust::utils::{
    new_boundvar_par, new_elist_par, new_emethod_expr, new_gint_par, new_new_par, new_send_par,
};
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::TestRunner;
use rholang::rust::interpreter::substitute::SubstituteTrait;

/// The number of generated cases of each property. Each case builds and
/// explores sandboxes, so the count stays small and the runner is
/// deterministic.
const CASES: usize = 6;

/// The Regex fixture owner and one grant of it with every right of its
/// token.
struct Owner {
    runtime: Arc<RholangLanguageRuntime>,
    token: Par,
    installed: Arc<InstalledLanguage>,
    grants: GrantSet,
}

fn owner() -> Owner {
    let (runtime, token, installed) = installed_flt_adapter_fixture();
    let handle = runtime
        .resolve_all(&token, &[])
        .expect("a live Regex grant");
    let fingerprint = grammar_fingerprint_label(installed.commitment().language_fingerprint);
    let mut grants = GrantSet::default();
    grants
        .insert(RequestGrant {
            token: token.clone(),
            handle,
            fingerprint,
            category: None,
        })
        .expect("one grant");
    Owner {
        runtime: Arc::new(runtime),
        token,
        installed,
        grants,
    }
}

impl Owner {
    /// The installed Regex `Pattern` FLT of `source`.
    fn root(&self, source: &str) -> Par {
        self.runtime
            .construct_template(
                &self.token,
                &[RuntimeTemplatePiece::Text(source.into())],
                &[],
                Some("Pattern"),
                &BTreeMap::new(),
            )
            .expect("installed Regex FLT")
    }

    /// `body`, lowered in `for(lang <- @"HANDLE"){ body }`, with `lang`
    /// bound to the token: the process that a request carries after the
    /// caller substituted its language name.
    async fn bound(&self, body: &str) -> Par {
        let receive = lowered(&format!(r#"for(lang <- @"HANDLE"){{ {body} }}"#));
        let body = receive.receives[0]
            .body
            .clone()
            .expect("the receive has a body");
        let sandbox = language_sandbox(&self.runtime).await;
        let substituted = sandbox
            .runtime
            .reducer
            .substitute
            .substitute_no_sort(body, 0, &Env::<Par>::new().put(self.token.clone()))
            .expect("substitute the language name");
        substituted
    }

    /// Explore `program` through the installed provider with `grants` and
    /// no request binding.
    async fn explore(&self, grants: GrantSet, program: Par, lookahead: Lookahead) -> Exploration {
        self.explore_bound(Vec::new(), grants, program, lookahead, seed(0))
            .await
    }

    async fn explore_bound(
        &self,
        bindings: Vec<AdmittedLookaheadBinding>,
        grants: GrantSet,
        program: Par,
        lookahead: Lookahead,
        rand: Blake2b512Random,
    ) -> Exploration {
        let sandbox = language_sandbox(&self.runtime).await;
        let host = RuntimeBudget::new(Cost::create(10_000_000, "activation tests"));
        let data = grants.labels(None);
        let provider = InstalledCheckedGuestProvider::new(
            Arc::clone(&self.runtime),
            bindings,
            data,
            grants,
            host,
        )
        .expect("an installed provider");
        let exploration = Explorer::with_checked_guest_provider(&sandbox, provider)
            .explore(program, rand, lookahead)
            .await
            .expect("an installed exploration");
        exploration
    }

    /// The request binding of the installed root at top-level expression
    /// `index` of `subject`, with the category of its root constructor (owner
    /// answer OQ1): the slot that re-rooting makes of it.
    fn top_level_binding(&self, subject: &Par, index: usize) -> AdmittedLookaheadBinding {
        let root = Par::default().with_exprs(vec![subject.exprs[index].clone()]);
        let mut work = 0;
        let mut cancelled = || false;
        let mut budget =
            ReflectedCodecBudget::new(&mut work, 10_000_000, 10_000_000, &mut cancelled);
        let adapter =
            InstalledFltAdapter::new(&self.installed, &mut budget).expect("checked adapter");
        let (category, sort) = adapter
            .root_category(&root, &mut budget)
            .expect("a readable root")
            .expect("one root category");
        let input = adapter
            .to_kernel(
                &root,
                category,
                SemanticInputLimits {
                    work: 1_000_000,
                    nodes: 10_000,
                    bytes: 1_000_000,
                },
                &mut budget,
            )
            .expect("checked guest term");
        AdmittedLookaheadBinding {
            path: Vec::new(),
            top_level_expr: Some(index),
            handle: self
                .runtime
                .resolve(&self.token, LanguageRight::Reduce)
                .expect("Reduce grant"),
            installed: Arc::clone(&self.installed),
            sort,
            category,
            context: 0,
            input,
        }
    }
}

/// Each leaf with a configuration: its trace and its guest slots.
fn configured(exploration: &Exploration) -> Vec<(&ReductionTrace, &CheckedGuestConfiguration)> {
    let mut leaves = Vec::with_capacity(exploration.success.len() + exploration.truncated.len());
    for leaf in &exploration.success {
        leaves.push((
            &leaf.trace,
            leaf.guest
                .as_ref()
                .expect("an installed leaf keeps its slots"),
        ));
    }
    for leaf in &exploration.truncated {
        leaves.push((
            &leaf.branch.trace,
            leaf.branch
                .guest
                .as_ref()
                .expect("an installed leaf keeps its slots"),
        ));
    }
    leaves
}

/// The number of host COMMs in `trace`.
fn host_steps(trace: &ReductionTrace) -> usize {
    trace
        .step_identities()
        .iter()
        .filter(|step| matches!(step, TraceStepIdentity::HostComm(_)))
        .count()
}

/// The messages of the failure leaves.
fn failures(exploration: &Exploration) -> Vec<&str> {
    exploration
        .failure
        .iter()
        .map(|leaf| leaf.message.as_str())
        .collect()
}

/// `@channel!(first, second)`.
fn send_two(channel: Par, first: Par, second: Par) -> Par {
    new_send_par(channel, vec![first, second], false, Vec::new(), false, Vec::new(), false)
}

/// `body` run by `for(x <- @"C"){ *x }` after `@"C"!(datum)`.
fn evaluated_datum(datum: Par) -> Par {
    send(public("C"), datum).append(receive(public("C"), new_boundvar_par(0, Vec::new(), false)))
}

/// The fingerprints of the inert roots of `configuration`: its `Data` and
/// `Latent` occurrences (model `inert_fingerprints`).
fn inert_fingerprints(configuration: &Par) -> Vec<String> {
    let mut work = 0;
    let mut cancelled = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, u64::MAX, usize::MAX, &mut cancelled);
    let arena = OccurrenceArena::new();
    let roster =
        scan_installed_occurrences(configuration, &arena, &mut budget).expect("a readable state");
    roster
        .paths
        .iter()
        .filter(|occurrence| {
            matches!(occurrence.class, OccurrenceClass::Data | OccurrenceClass::Latent)
        })
        .map(|occurrence| occurrence.fingerprint.clone())
        .collect()
}

/// The configurations of `trace`: the saturated root, then one for each
/// step.
fn configurations(trace: &ReductionTrace) -> Vec<Par> {
    let mut nodes = trace.processes();
    let first = nodes.len() - trace.len() - 1;
    nodes.drain(..first);
    nodes
}

/// A latent FLT in a receive body activates when the receive fires. The host
/// COMM is the only trace step, and the next configuration has one slot that
/// holds the constructed root (model `slots_after_host_edge`).
#[tokio::test]
async fn receive_body_flt_activates_one_slot() {
    mettail_runtime::clear_var_cache();
    let owner = owner();
    let program = lowered(r#"for(re <- @"HANDLE"){ re:Pattern`a+` }"#)
        .append(send(public("HANDLE"), owner.token.clone()));
    let exploration = owner
        .explore(owner.grants.clone(), program, Lookahead::Steps(1))
        .await;
    assert!(exploration.failure.is_empty(), "{:?}", failures(&exploration));
    let leaves = configured(&exploration);
    let [(trace, guest)] = leaves.as_slice() else {
        panic!("one branch, not {}", leaves.len());
    };
    assert!(matches!(trace.step_identities().as_slice(), [TraceStepIdentity::HostComm(_)]));
    let [slot] = guest.slots.as_slice() else {
        panic!("one activated slot, not {}", guest.slots.len());
    };
    assert_eq!(slot.value, owner.root("a+"));
    assert_eq!(slot.binding_index, 0, "the first owner record of a request with no binding");
    assert_eq!(
        guest.public_configuration.exprs, slot.value.exprs,
        "slot 0 has the locator [\"expr\", 0]"
    );
}

/// A persistent receive runs a fresh copy of its body for each COMM, so each
/// firing adds one slot, also for equal terms (model
/// `one_slot_per_activation`).
#[tokio::test]
async fn persistent_receive_activates_a_slot_per_firing() {
    mettail_runtime::clear_var_cache();
    let owner = owner();
    let program = lowered(r#"for(re <= @"HANDLE"){ re:Pattern`a+` }"#)
        .append(send(public("HANDLE"), owner.token.clone()))
        .append(send(public("HANDLE"), owner.token.clone()));
    let exploration = owner
        .explore(owner.grants.clone(), program, Lookahead::Steps(2))
        .await;
    assert!(exploration.failure.is_empty(), "{:?}", failures(&exploration));
    let root = owner.root("a+");
    let mut twice = 0;
    for (trace, guest) in configured(&exploration) {
        assert_eq!(guest.slots.len(), host_steps(trace), "one slot for each firing");
        if let [first, second] = guest.slots.as_slice() {
            twice += 1;
            assert!(first.value == root && second.value == root, "two instances of one term");
            assert_ne!(first.binding_index, second.binding_index, "each firing is a new instance");
        }
    }
    assert!(twice > 0, "a branch fires the receive twice");
}

/// `new` is administrative, so an FLT in a `new` body is active after the
/// saturation, before any step (model
/// `zero_bound_activates_administrative_roots`).
#[tokio::test]
async fn new_body_flt_is_active_at_zero_bound() {
    mettail_runtime::clear_var_cache();
    let owner = owner();
    let program = owner.bound(r#"new n in { lang:Pattern`a+` }"#).await;
    let exploration = owner
        .explore(owner.grants.clone(), program, Lookahead::Steps(0))
        .await;
    assert!(exploration.failure.is_empty(), "{:?}", failures(&exploration));
    let leaves = configured(&exploration);
    let [(trace, guest)] = leaves.as_slice() else {
        panic!("one root configuration, not {}", leaves.len());
    };
    assert_eq!(trace.len(), 0, "x!(P)[0] fires no step");
    let [slot] = guest.slots.as_slice() else {
        panic!("the new body activated its FLT");
    };
    assert_eq!(slot.value, owner.root("a+"));
}

/// The fill of a hole is the value that the receive binds when the body
/// runs, so each instance reads its own value.
#[tokio::test]
async fn hole_takes_the_value_bound_at_activation() {
    mettail_runtime::clear_var_cache();
    let owner = owner();
    let (first, second) = (owner.root("a+"), owner.root("b+"));
    // The expected slot: the template with the fill, built as the construct
    // service builds it.
    let grouped = |fill: &Par| {
        owner
            .runtime
            .construct_template(
                &owner.token,
                &[RuntimeTemplatePiece::Hole(0)],
                &[crate::language_install::NamedRuntimeTemplateHole {
                    id: 0,
                    name: "p".into(),
                    category: Some("Pattern".into()),
                }],
                Some("Pattern"),
                &BTreeMap::from([("p".to_string(), fill.clone())]),
            )
            .expect("installed Regex FLT with one fill")
    };
    let (grouped_first, grouped_second) = (grouped(&first), grouped(&second));
    // An untyped hole can be a `Pattern` or the `Scalar` of a literal, which
    // makes two weighted parses, so the hole names its category.
    let program = lowered(r#"for(re, @p <= @"HANDLE"){ re:Pattern`${p:Pattern}` }"#)
        .append(send_two(public("HANDLE"), owner.token.clone(), first.clone()))
        .append(send_two(public("HANDLE"), owner.token.clone(), second.clone()));
    let exploration = owner
        .explore(owner.grants.clone(), program, Lookahead::Steps(2))
        .await;
    assert!(exploration.failure.is_empty(), "{:?}", failures(&exploration));
    let mut both = 0;
    for (trace, guest) in configured(&exploration) {
        let values: Vec<&Par> = guest.slots.iter().map(|slot| &slot.value).collect();
        match (host_steps(trace), trace.len()) {
            (2, 2) => {
                both += 1;
                assert!(
                    values.contains(&&grouped_first) && values.contains(&&grouped_second),
                    "{values:?}"
                );
            },
            (1, 1) => {
                assert!(values == [&grouped_first] || values == [&grouped_second], "{values:?}")
            },
            _ => {},
        }
    }
    assert!(both > 0, "a branch fires both instances");
}

/// A data root is inert under its grant, and it activates under that grant
/// when a body evaluates it (refusal matrix row "Data root"). The pre-scan
/// reports it with origin `Value`.
#[tokio::test]
async fn data_flt_evaluated_by_a_body_activates_under_grant() {
    let owner = owner();
    let root = owner.root("a+");
    let program = evaluated_datum(root.clone());

    let inert = owner
        .explore(owner.grants.clone(), program.clone(), Lookahead::Steps(0))
        .await;
    let leaves = configured(&inert);
    let [(_, guest)] = leaves.as_slice() else {
        panic!("one root configuration, not {}", leaves.len());
    };
    assert!(guest.slots.is_empty(), "a data root under a grant is inert");

    let fired = owner
        .explore(owner.grants.clone(), program, Lookahead::Steps(1))
        .await;
    assert!(fired.failure.is_empty(), "{:?}", failures(&fired));
    let leaves = configured(&fired);
    let [(trace, guest)] = leaves.as_slice() else {
        panic!("one branch, not {}", leaves.len());
    };
    assert_eq!(host_steps(trace), 1);
    let [slot] = guest.slots.as_slice() else {
        panic!("the body activated the data root");
    };
    assert_eq!(slot.value, root);

    let sandbox = language_sandbox(&owner.runtime).await;
    let activated = administrative_roots(
        &sandbox.runtime.reducer.substitute,
        &new_boundvar_par(0, Vec::new(), false),
        &Env::<Par>::new().put(root.clone()),
        None,
    )
    .expect("the pre-scan reads the environment");
    assert_eq!(activated, vec![Activation { root, origin: ActivationOrigin::Value }]);
}

/// Two trampolines in nested `new` bodies settle in one host step, and each
/// root activates once: the closure scans each confined reply once.
#[tokio::test]
async fn nested_trampolines_activate_each_root_once() {
    mettail_runtime::clear_var_cache();
    let owner = owner();
    let program = lowered(
        r#"for(re <- @"HANDLE"){ new a in { re:Pattern`a+` | new b in { re:Pattern`b+` } } }"#,
    )
    .append(send(public("HANDLE"), owner.token.clone()));
    let exploration = owner
        .explore(owner.grants.clone(), program, Lookahead::Steps(1))
        .await;
    assert!(exploration.failure.is_empty(), "{:?}", failures(&exploration));
    let leaves = configured(&exploration);
    let [(_, guest)] = leaves.as_slice() else {
        panic!("one branch, not {}", leaves.len());
    };
    let values: Vec<Par> = guest.slots.iter().map(|slot| slot.value.clone()).collect();
    assert_eq!(values.len(), 2, "each trampoline activates its root once");
    assert!(values.contains(&owner.root("a+")) && values.contains(&owner.root("b+")));
}

/// An activation without exactly one grant of its language aborts its host
/// edge with one failure leaf (owner answer OQ3). A host-only lookahead has
/// no grant at all.
#[tokio::test]
async fn activation_without_grant_aborts() {
    mettail_runtime::clear_var_cache();
    let owner = owner();
    let program = lowered(r#"for(re <- @"HANDLE"){ re:Pattern`a+` | @"DONE"!(1) }"#)
        .append(send(public("HANDLE"), owner.token.clone()));

    let sandbox = language_sandbox(&owner.runtime).await;
    let host_only = Explorer::with_mode(&sandbox, TraceMode::EveryTrace)
        .explore(program.clone(), seed(0), Lookahead::Steps(1))
        .await
        .expect("a host-only exploration");
    assert!(host_only.success.is_empty() && host_only.truncated.is_empty());
    let [aborted] = host_only.failure.as_slice() else {
        panic!("one failure leaf: {:?}", failures(&host_only));
    };
    assert_eq!(aborted.trace.len(), 0, "the refused host edge is not a step");

    // The grants of the request name another language only.
    let mut grants = GrantSet::default();
    grants
        .insert(RequestGrant {
            token: owner.token.clone(),
            handle: owner
                .runtime
                .resolve_all(&owner.token, &[])
                .expect("a live handle"),
            fingerprint: grammar_fingerprint_label([0; 32]),
            category: None,
        })
        .expect("one grant");
    let granted = owner.explore(grants, program, Lookahead::Steps(1)).await;
    assert!(granted.success.is_empty() && granted.truncated.is_empty());
    let [aborted] = granted.failure.as_slice() else {
        panic!("one failure leaf: {:?}", failures(&granted));
    };
    assert!(aborted.message.contains("exactly one grant"), "{}", aborted.message);
}

/// A fill that holds a name makes the construction fail, and the error of
/// the construct service aborts the branch. An activated root that holds a
/// name aborts at admission (ruling 9290).
#[tokio::test]
async fn name_fill_aborts_at_activation() {
    mettail_runtime::clear_var_cache();
    let owner = owner();
    let name = GPrivateBuilder::new_par_from_string("activation-name-fill".into());
    let program = lowered(r#"for(re, @p <- @"HANDLE"){ re:Pattern`${p:Pattern}` }"#)
        .append(send_two(public("HANDLE"), owner.token.clone(), name.clone()));
    let filled = owner
        .explore(owner.grants.clone(), program, Lookahead::Steps(1))
        .await;
    assert!(filled.success.is_empty() && filled.truncated.is_empty());
    assert_eq!(filled.failure.len(), 1, "the construct error aborts the branch");

    let mut root = owner.root("a+");
    let Some(ExprInstance::EListBody(list)) = root.exprs[0].expr_instance.as_mut() else {
        panic!("an installed root is a reflected list");
    };
    list.ps.push(name);
    let held = owner
        .explore(owner.grants.clone(), evaluated_datum(root), Lookahead::Steps(1))
        .await;
    assert!(held.success.is_empty() && held.truncated.is_empty());
    let [aborted] = held.failure.as_slice() else {
        panic!("one failure leaf: {:?}", failures(&held));
    };
    assert!(aborted.message.contains("unforgeable name"), "{}", aborted.message);
}

/// A root that a method can return is a root that R cannot place without
/// evaluation, so the branch aborts (owner answer OQ12 (a)).
#[tokio::test]
async fn method_reached_root_aborts() {
    let owner = owner();
    let list = new_elist_par(vec![owner.root("a+")], Vec::new(), false, None, Vec::new(), false);
    let nth = Par::default().with_exprs(vec![new_emethod_expr(
        "nth".into(),
        new_boundvar_par(0, Vec::new(), false),
        vec![new_gint_par(0, Vec::new(), false)],
        Vec::new(),
    )]);
    let program = send(public("C"), list).append(receive(public("C"), nth));
    let exploration = owner
        .explore(owner.grants.clone(), program, Lookahead::Steps(1))
        .await;
    assert!(exploration.success.is_empty() && exploration.truncated.is_empty());
    let [aborted] = exploration.failure.as_slice() else {
        panic!("one failure leaf: {:?}", failures(&exploration));
    };
    assert!(aborted.message.contains("reaches an installed root"), "{}", aborted.message);
}

/// An activated slot reduces by the rules of the language of its grant, at
/// the locator `["expr", 0]`, and keeps its owner record.
#[tokio::test]
async fn activated_slot_steps_under_its_grant() {
    mettail_runtime::clear_var_cache();
    let owner = owner();
    let program = lowered(r#"for(re <- @"HANDLE"){ re:Pattern`a+` }"#)
        .append(send(public("HANDLE"), owner.token.clone()));
    let exploration = owner
        .explore(owner.grants.clone(), program, Lookahead::Steps(2))
        .await;
    assert!(exploration.failure.is_empty(), "{:?}", failures(&exploration));
    let root = owner.root("a+");
    let language = owner.installed.commitment().language_fingerprint;
    let mut stepped = 0;
    for (trace, guest) in configured(&exploration) {
        if let [TraceStepIdentity::HostComm(_), TraceStepIdentity::GuestRewrite(identity)] =
            trace.step_identities().as_slice()
        {
            stepped += 1;
            assert_eq!(identity.top_level_expr, Some(0));
            assert_eq!(identity.owner, language, "the slot steps under its grant");
            let [slot] = guest.slots.as_slice() else {
                panic!("one slot after one activation");
            };
            assert_eq!(slot.binding_index, 0, "a guest step keeps the owner record");
            assert_ne!(slot.value, root, "the guest step rewrote the slot");
        }
    }
    assert!(stepped > 0, "the activated slot has guest edges");
}

/// The source of a chain of host COMMs on `@"c0"`, `@"c1"`, ...: the body of
/// COMM `i` holds a latent FLT when `flts[i]` is set, and it enables COMM
/// `i + 1`. The chain runs in the body of `for(re <- @"HANDLE")`.
fn chain_source(flts: &[bool]) -> String {
    let mut body = String::from("Nil");
    for (index, flt) in flts.iter().enumerate().rev() {
        let root = if *flt { "re:Pattern`a+` | " } else { "" };
        body = format!(r#"@"c{index}"!(0) | for(_ <- @"c{index}"){{ {root}{body} }}"#);
    }
    format!(r#"for(re <- @"HANDLE"){{ {body} }}"#)
}

/// Model `host_projection_sound` and `host_projection_complete`: remove the
/// slots and the guest steps from each installed run, and the result is a
/// prefix of the ordinary run of the same program, which the single-trace
/// driver gives (it drops each active FLT, as ordinary evaluation does). One
/// installed run has the whole ordinary run.
#[tokio::test]
async fn host_projection_equals_host_only_exploration() {
    let owner = owner();
    let mut runner = TestRunner::deterministic();
    let strategy = proptest::collection::vec(any::<bool>(), 1..=2);
    for _ in 0..CASES {
        let flts = strategy
            .new_tree(&mut runner)
            .expect("a generated chain")
            .current();
        mettail_runtime::clear_var_cache();
        let program =
            lowered(&chain_source(&flts)).append(send(public("HANDLE"), owner.token.clone()));
        let comms = flts.len() + 1;

        let ordinary = language_sandbox(&owner.runtime).await;
        ordinary
            .saturate(program.clone(), seed(0))
            .await
            .expect("saturate the program");
        let BranchOutcome::Quiescent { state, trace } = ordinary.run_trace(comms, |_| 0).await
        else {
            panic!("the ordinary run completes the chain");
        };
        let ordinary_steps = trace.step_identities();
        let ordinary_host = delivery::reify(&state).expect("a reifiable host");

        let exploration = owner
            .explore(owner.grants.clone(), program, Lookahead::Steps(comms as u64 + 1))
            .await;
        assert!(exploration.failure.is_empty(), "{:?}", failures(&exploration));
        let mut complete = 0;
        for (trace, guest) in configured(&exploration) {
            let host: Vec<TraceStepIdentity> = trace
                .step_identities()
                .into_iter()
                .filter(|step| matches!(step, TraceStepIdentity::HostComm(_)))
                .collect();
            assert_eq!(host, ordinary_steps[..host.len()], "the host projection is ordinary");
            if host.len() == comms {
                complete += 1;
                let host_exprs = guest.public_configuration.exprs.len() - guest.slots.len();
                let mut projected = guest.public_configuration.clone();
                projected.exprs.truncate(host_exprs);
                assert_eq!(projected, ordinary_host, "the host state is the ordinary one");
            }
        }
        assert!(complete > 0, "the ordinary run lifts: {flts:?}");
    }
}

/// One generated administrative region and the activations that a reference
/// evaluator of design report 27 section 3.3 expects of it.
#[derive(Clone, Debug)]
enum Region {
    /// A root written in the body: `Direct`.
    Root(usize),
    /// A variable that names environment value `index`.
    Variable(usize),
    /// `new x in { regions }`: administrative.
    New(Vec<Region>),
    /// A send of the regions as data: never active.
    Send(Vec<Region>),
    /// A receive with the regions in its body: latent.
    Receive(Vec<Region>),
    /// A method whose target holds a root: the pre-scan refuses it.
    Method(usize),
}

/// One environment value: a root, a list that holds a root (a value, never
/// active), or the empty process.
#[derive(Clone, Copy, Debug)]
enum Bound {
    Root(usize),
    List(usize),
    Nil,
}

fn region_strategy() -> impl Strategy<Value = Region> {
    let leaf = prop_oneof![
        (0usize..3).prop_map(Region::Root),
        (0usize..3).prop_map(Region::Variable),
        (0usize..3).prop_map(Region::Method),
    ];
    leaf.prop_recursive(3, 12, 3, |inner| {
        prop_oneof![
            proptest::collection::vec(inner.clone(), 0..3).prop_map(Region::New),
            proptest::collection::vec(inner.clone(), 0..3).prop_map(Region::Send),
            proptest::collection::vec(inner, 0..3).prop_map(Region::Receive),
        ]
    })
}

fn bound_strategy() -> impl Strategy<Value = Bound> {
    prop_oneof![
        (0usize..3).prop_map(Bound::Root),
        (0usize..3).prop_map(Bound::List),
        Just(Bound::Nil),
    ]
}

/// The `Par` of `regions` at `depth` binders below the environment of
/// `values` (a `new` or a receive adds one binder).
fn region_par(regions: &[Region], depth: i32, values: usize, roots: &[Par]) -> Par {
    let mut par = Par::default();
    for region in regions {
        let next = match region {
            Region::Root(index) => roots[*index].clone(),
            Region::Variable(index) => {
                let bound = i32::try_from(values - 1 - index).expect("a small environment");
                new_boundvar_par(bound + depth, Vec::new(), false)
            },
            Region::New(body) => new_new_par(
                1,
                region_par(body, depth + 1, values, roots),
                Vec::new(),
                BTreeMap::new(),
                Vec::new(),
                Vec::new(),
                false,
            ),
            Region::Send(data) => send(public("S"), region_par(data, depth, values, roots)),
            Region::Receive(body) => {
                receive(public("R"), region_par(body, depth + 1, values, roots))
            },
            Region::Method(index) => Par::default().with_exprs(vec![new_emethod_expr(
                "nth".into(),
                new_elist_par(
                    vec![roots[*index].clone()],
                    Vec::new(),
                    false,
                    None,
                    Vec::new(),
                    false,
                ),
                vec![new_gint_par(0, Vec::new(), false)],
                Vec::new(),
            )]),
        };
        par = par.append(next);
    }
    par
}

/// The reference evaluator: the activations of `regions` by the table of
/// design report 27 section 3.3, or `None` when a method reaches a root.
fn reference(regions: &[Region], values: &[Bound], roots: &[Par]) -> Option<Vec<Activation>> {
    let mut activated = Vec::new();
    for region in regions {
        match region {
            Region::Root(index) => activated.push(Activation {
                root: roots[*index].clone(),
                origin: ActivationOrigin::Direct,
            }),
            Region::Variable(index) => match values[*index] {
                Bound::Root(root) => activated.push(Activation {
                    root: roots[root].clone(),
                    origin: ActivationOrigin::Value,
                }),
                Bound::List(_) | Bound::Nil => {},
            },
            Region::New(body) => activated.extend(reference(body, values, roots)?),
            Region::Send(_) | Region::Receive(_) => {},
            Region::Method(_) => return None,
        }
    }
    Some(activated)
}

/// The pre-scan agrees with the reference evaluator up to the walk order: the
/// same activations with the same origins, and a refusal exactly when a
/// method reaches a root.
#[tokio::test]
async fn prescan_matches_reference_evaluator() {
    let owner = owner();
    let roots = [owner.root("a+"), owner.root("b+"), owner.root("c+")];
    let sandbox = language_sandbox(&owner.runtime).await;
    let substitute = &sandbox.runtime.reducer.substitute;
    let mut runner = TestRunner::deterministic();
    let strategy = (
        proptest::collection::vec(region_strategy(), 0..4),
        proptest::collection::vec(bound_strategy(), 3..=3),
    );
    for _ in 0..CASES * 8 {
        let (regions, values) = strategy
            .new_tree(&mut runner)
            .expect("a generated region")
            .current();
        let body = region_par(&regions, 0, values.len(), &roots);
        let mut environment = Env::<Par>::new();
        for value in &values {
            environment = environment.put(match value {
                Bound::Root(index) => roots[*index].clone(),
                Bound::List(index) => new_elist_par(
                    vec![roots[*index].clone()],
                    Vec::new(),
                    false,
                    None,
                    Vec::new(),
                    false,
                ),
                Bound::Nil => Par::default(),
            });
        }
        let scanned = administrative_roots(substitute, &body, &environment, None);
        match (reference(&regions, &values, &roots), scanned) {
            (None, Err(_)) => {},
            (Some(mut expected), Ok(actual)) => {
                assert_eq!(expected.len(), actual.len(), "{regions:?} {values:?}");
                for activation in actual {
                    let position = expected
                        .iter()
                        .position(|candidate| *candidate == activation)
                        .unwrap_or_else(|| panic!("unexpected {activation:?} in {regions:?}"));
                    expected.swap_remove(position);
                }
            },
            (expected, actual) => {
                panic!("{regions:?} {values:?}: expected {expected:?}, scanned {actual:?}")
            },
        }
    }
}

/// Model `reroot_roundtrip_dynamic` with its Rust-fact premise
/// `new_roots_granted` (M0e r3). The public view of each reached
/// configuration, re-admitted with its slot expressions as top-level slots
/// under the same grants, saturates to the same configuration. Along each
/// trace, the injection and each host step make no inert root with a new
/// fingerprint: the stronger r2 form of the premise, which holds for programs
/// without constructions into data. Batch C1 extends the test to granted
/// constructions into data.
#[tokio::test]
async fn reroot_roundtrip_with_activated_slots() {
    let owner = owner();
    let mut runner = TestRunner::deterministic();
    let strategy = (proptest::collection::vec(any::<bool>(), 1..=2), any::<bool>());
    for _ in 0..CASES {
        let (flts, data) = strategy
            .new_tree(&mut runner)
            .expect("a generated program")
            .current();
        mettail_runtime::clear_var_cache();
        let mut program =
            lowered(&chain_source(&flts)).append(send(public("HANDLE"), owner.token.clone()));
        if data {
            program = program.append(evaluated_datum(owner.root("b+")));
        }
        let exploration = owner
            .explore(owner.grants.clone(), program.clone(), Lookahead::Steps(2))
            .await;
        assert!(exploration.failure.is_empty(), "{:?}", failures(&exploration));
        let subject = inert_fingerprints(&program);
        for (trace, guest) in configured(&exploration) {
            let nodes = configurations(trace);
            // `new_roots_granted` after the injection: no new fingerprint.
            for fingerprint in inert_fingerprints(&nodes[0]) {
                assert!(subject.contains(&fingerprint), "the injection forged {fingerprint}");
            }
            // `new_roots_granted` after each host step: no new fingerprint.
            for (step, pair) in trace.step_identities().iter().zip(nodes.windows(2)) {
                if let TraceStepIdentity::HostComm(_) = step {
                    let before = inert_fingerprints(&pair[0]);
                    for fingerprint in inert_fingerprints(&pair[1]) {
                        assert!(before.contains(&fingerprint), "a host step forged {fingerprint}");
                    }
                }
            }
            // `reroot_roundtrip_dynamic`
            let view = &guest.public_configuration;
            let host_exprs = view.exprs.len() - guest.slots.len();
            let bindings = (host_exprs..view.exprs.len())
                .map(|index| owner.top_level_binding(view, index))
                .collect();
            let rerooted = owner
                .explore_bound(
                    bindings,
                    owner.grants.clone(),
                    view.clone(),
                    Lookahead::Steps(0),
                    seed(1),
                )
                .await;
            let leaves = configured(&rerooted);
            let [(_, again)] = leaves.as_slice() else {
                panic!("one re-rooted configuration, not {}", leaves.len());
            };
            assert_eq!(again.public_configuration, guest.public_configuration);
            let values = |slots: &[GuestSlotState]| -> Vec<(Par, Vec<u8>)> {
                slots
                    .iter()
                    .map(|slot| (slot.value.clone(), slot.exact_key.clone()))
                    .collect()
            };
            assert_eq!(values(&again.slots), values(&guest.slots), "the slots re-admit");
        }
    }
}

/// Model `canonical_insert_keeps_order` and `canonical_order_ignores_terms`:
/// a host step appends the slots of its activations after the slots it
/// keeps, and a guest step changes its own slot in place. The public
/// configuration lists the slot expressions in slot order after the host.
#[tokio::test]
async fn canonical_slot_order_is_stable() {
    let owner = owner();
    let mut runner = TestRunner::deterministic();
    let strategy = proptest::collection::vec(0usize..3, 1..=2);
    let sources = ["a+", "b+", "c+"];
    for _ in 0..CASES {
        let picks = strategy
            .new_tree(&mut runner)
            .expect("a generated program")
            .current();
        mettail_runtime::clear_var_cache();
        let mut body = String::new();
        for (index, pick) in picks.iter().enumerate() {
            body.push_str(&format!(
                r#"@"k{index}"!(0) | for(_ <- @"k{index}"){{ re:Pattern`{}` }} | "#,
                sources[*pick]
            ));
        }
        let program = lowered(&format!(r#"for(re <- @"HANDLE"){{ {body}Nil }}"#))
            .append(send(public("HANDLE"), owner.token.clone()));
        let exploration = owner
            .explore(owner.grants.clone(), program, Lookahead::Steps(picks.len() as u64 + 1))
            .await;
        assert!(exploration.failure.is_empty(), "{:?}", failures(&exploration));
        for (trace, guest) in configured(&exploration) {
            let nodes = configurations(trace);
            for (step, pair) in trace.step_identities().iter().zip(nodes.windows(2)) {
                let (before, after) = (&pair[0].exprs, &pair[1].exprs);
                match step {
                    TraceStepIdentity::HostComm(_) => {
                        assert!(after.starts_with(before), "a host step keeps the slot order");
                    },
                    TraceStepIdentity::GuestRewrite(identity) => {
                        assert_eq!(before.len(), after.len());
                        let changed: Vec<usize> = (0..before.len())
                            .filter(|index| before[*index] != after[*index])
                            .collect();
                        let locator = identity
                            .top_level_expr
                            .and_then(|locator| usize::try_from(locator).ok());
                        assert!(changed.len() <= 1, "a guest step changes one slot");
                        assert!(
                            changed.iter().all(|index| Some(*index) == locator),
                            "a guest step changes its own slot"
                        );
                    },
                }
            }
            let slot_exprs: Vec<_> = guest
                .slots
                .iter()
                .map(|slot| slot.value.exprs[0].clone())
                .collect();
            assert!(guest.public_configuration.exprs.ends_with(&slot_exprs));
        }
    }
}
