//! Graph step service tests (F1R3Lang M1, rewrite syntax design, batch 2d).
//!
//! The language has two named graphs over one endpoint, `R` and `Q`, and one unnamed rewrite.
//! A generator draws closed `Proc` terms. Two independent oracles judge each `Step("R")` roster:
//! a structural one-step function written in this file (one entry per proof), and the union of
//! the rosters of the per-rule one-step actions. `Step("Q")` is judged by its own structural
//! oracle (same-endpoint graph isolation). Ruling D9: property tests with a generator and an
//! independent oracle.

use super::*;
use crate::installed_flt::InstalledFltAdapter;
use crate::semantic_service::{
    InstalledSemanticBundle, InstalledSemanticError, SemanticStepRequest, SemanticStepResult,
};
use mettail_dovetail_runtime::{
    SemanticInputLimits, SemanticMatchRefutation, SemanticTransitionDecision,
};
use mettail_elab::wire::ParsedDdl;
use mettail_grammar_core::TheorySortId;
use mettail_rholang_codegen::{reflect_ground_term_par, GroundTerm, ReflectedCodecBudget};
use proptest::prelude::*;
use proptest::test_runner::TestRunner;

const SOURCE: &str = r#"
    Module GraphStep {
      Theory Steps() {
        Types { noadmit Proc; }
        Terms {
          Zero . |- "0" : Proc;
          Zed . |- "z" : Proc;
          Mark . p:Proc |- "mark" "(" p ")" : Proc;
          App . p:Proc, q:Proc |- "app" "(" p "," q ")" : Proc;
        }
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
        Data({
          "rights": ["Parse", "Construct", "Reduce"],
          "oslf": {
            "effects": [{"name":"pure"}],
            "actions": [
              {"id":"first", "domain":["Proc"], "codomain":"Proc",
               "transition":["rewrite","First"], "effect":"pure", "grade":"Proc",
               "execution":"one_step"},
              {"id":"second", "domain":["Proc"], "codomain":"Proc",
               "transition":["rewrite","Second"], "effect":"pure", "grade":"Proc",
               "execution":"one_step"},
              {"id":"fst", "domain":["Proc"], "codomain":"Proc",
               "transition":["rewrite","Fst"], "effect":"pure", "grade":"Proc",
               "execution":"one_step"},
              {"id":"snd", "domain":["Proc"], "codomain":"Proc",
               "transition":["rewrite","Snd"], "effect":"pure", "grade":"Proc",
               "execution":"one_step"},
              {"id":"unnamed", "domain":["Proc"], "codomain":"Proc",
               "transition":["rewrite","Unnamed"], "effect":"pure", "grade":"Proc",
               "execution":"one_step"}
            ]
          }
        })
      }
      theory Steps()
    }
"#;

/// The one-step actions of the four members of `R`.
const R_ACTIONS: [&str; 4] = ["first", "second", "fst", "snd"];

/// A closed `Proc` term of the fixture language.
#[derive(Clone, Debug, PartialEq)]
enum StepTerm {
    Zero,
    Zed,
    Mark(Box<StepTerm>),
    App(Box<StepTerm>, Box<StepTerm>),
}

impl StepTerm {
    fn ground(&self) -> GroundTerm {
        match self {
            Self::Zero => GroundTerm::nullary("Zero"),
            Self::Zed => GroundTerm::nullary("Zed"),
            Self::Mark(inner) => GroundTerm::new("Mark", vec![inner.ground()]),
            Self::App(left, right) => GroundTerm::new("App", vec![left.ground(), right.ground()]),
        }
    }
}

fn step_term() -> impl Strategy<Value = StepTerm> {
    let leaf = prop_oneof![Just(StepTerm::Zero), Just(StepTerm::Zed)];
    leaf.prop_recursive(4, 24, 2, |inner| {
        prop_oneof![
            inner
                .clone()
                .prop_map(|term| StepTerm::Mark(Box::new(term))),
            (inner.clone(), inner)
                .prop_map(|(left, right)| StepTerm::App(Box::new(left), Box::new(right))),
        ]
    })
}

/// One step of `R`, one entry per proof. `First` and `Second` rewrite a root `Mark p` to `p`.
/// `Fst` and `Snd` lift one step of `R` under the left and the right argument of `App`.
fn r_successors(term: &StepTerm) -> Vec<StepTerm> {
    match term {
        StepTerm::Mark(inner) => vec![inner.as_ref().clone(), inner.as_ref().clone()],
        StepTerm::App(left, right) => {
            let lifted_left = r_successors(left)
                .into_iter()
                .map(|next| StepTerm::App(Box::new(next), right.clone()));
            let lifted_right = r_successors(right)
                .into_iter()
                .map(|next| StepTerm::App(left.clone(), Box::new(next)));
            lifted_left.chain(lifted_right).collect()
        },
        StepTerm::Zero | StepTerm::Zed => Vec::new(),
    }
}

/// One step of `Q`. `Peel` rewrites a root `Mark (Mark p)` to `Mark p`; `Q` has no lifting rule.
fn q_successors(term: &StepTerm) -> Vec<StepTerm> {
    match term {
        StepTerm::Mark(inner) => match inner.as_ref() {
            StepTerm::Mark(_) => vec![inner.as_ref().clone()],
            _ => Vec::new(),
        },
        _ => Vec::new(),
    }
}

/// Multiset equality without an order on `Par`.
fn same_multiset(mut left: Vec<Par>, right: &[Par]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    for item in right {
        match left.iter().position(|candidate| candidate == item) {
            Some(index) => {
                left.swap_remove(index);
            },
            None => return false,
        }
    }
    left.is_empty()
}

fn distinct(terms: Vec<Par>) -> Vec<Par> {
    let mut set = Vec::with_capacity(terms.len());
    for term in terms {
        if !set.contains(&term) {
            set.push(term);
        }
    }
    set
}

struct GraphStepFixture {
    runtime: RholangLanguageRuntime,
    token: Par,
    owner: String,
}

impl GraphStepFixture {
    fn new() -> Self {
        let service = Arc::new(LanguageInstallService::new(
            Arc::new(MemoryRegistry::default()),
            LanguageInstallPolicy::default(),
        ));
        let runtime = RholangLanguageRuntime::new(service);
        let module =
            mettail_elab::parse::parse_module(SOURCE).expect("the graph step module parses");
        let token = runtime
            .install(InstallCandidate::Ddl(ParsedDdl::Module(module)))
            .expect("the graph step language installs");
        let handle = runtime
            .resolve(&token, LanguageRight::Reduce)
            .expect("the token resolves with the Reduce right");
        let owner = grammar_fingerprint_label(handle.fingerprint());
        Self { runtime, token, owner }
    }

    fn par(&self, term: &StepTerm) -> Par {
        reflect_ground_term_par(&term.ground(), &self.owner)
    }

    fn step(
        &self,
        graph: &str,
        input: &Par,
    ) -> Result<Vec<SemanticStepResult>, InstalledSemanticError> {
        self.runtime
            .execute_semantic_step(
                SemanticStepRequest {
                    handle: &self.token,
                    graph,
                    input,
                    limits: SemanticServiceLimits::default(),
                },
                || false,
            )
            .outcome
    }

    /// The successors of one named action. A refused action has no successor.
    fn action_successors(&self, action: &str, input: &Par) -> Result<Vec<Par>, TestCaseError> {
        let report = self.runtime.execute_semantic(
            SemanticServiceRequest {
                handle: &self.token,
                operation: SemanticOperation::Reduce(action),
                input,
                limits: SemanticServiceLimits::default(),
            },
            || false,
        );
        match report.outcome {
            Ok(results) => Ok(results.into_iter().map(|result| result.term).collect()),
            Err(InstalledSemanticError::Refuted(_)) => Ok(Vec::new()),
            Err(error) => Err(TestCaseError::fail(format!("action {action}: {error:?}"))),
        }
    }

    fn check(&self, term: &StepTerm) -> Result<(), TestCaseError> {
        let input = self.par(term);
        let roster = self
            .step("R", &input)
            .map_err(|error| TestCaseError::fail(format!("Step(R) on {term:?}: {error:?}")))?;
        for (index, result) in roster.iter().enumerate() {
            prop_assert!(
                roster[index + 1..]
                    .iter()
                    .all(|other| other.receipt != result.receipt),
                "Step(R) on {:?} repeats one proof",
                term
            );
        }
        let terms: Vec<Par> = roster.into_iter().map(|result| result.term).collect();
        let expected: Vec<Par> = r_successors(term)
            .iter()
            .map(|next| self.par(next))
            .collect();
        prop_assert!(
            same_multiset(terms.clone(), &expected),
            "Step(R) on {:?} differs from the structural oracle",
            term
        );
        let mut union = Vec::new();
        for action in R_ACTIONS {
            union.extend(self.action_successors(action, &input)?);
        }
        prop_assert!(
            same_multiset(distinct(union), &distinct(terms)),
            "Step(R) on {:?} differs from the union of the per-rule actions",
            term
        );
        let isolated = self
            .step("Q", &input)
            .map_err(|error| TestCaseError::fail(format!("Step(Q) on {term:?}: {error:?}")))?;
        let isolated: Vec<Par> = isolated.into_iter().map(|result| result.term).collect();
        let expected: Vec<Par> = q_successors(term)
            .iter()
            .map(|next| self.par(next))
            .collect();
        prop_assert!(
            same_multiset(isolated, &expected),
            "Step(Q) on {:?} differs from the structural oracle",
            term
        );
        Ok(())
    }
}

#[test]
fn graph_step_rosters_agree_with_a_structural_oracle_and_with_the_rule_actions() {
    let fixture = GraphStepFixture::new();
    let mut runner = TestRunner::new(ProptestConfig::with_cases(48));
    if let Err(error) = runner.run(&step_term(), |term| fixture.check(&term)) {
        panic!("graph step rosters disagree: {error}");
    }
}

#[test]
fn unnamed_rewrites_and_other_graphs_stay_outside_a_graph_step() {
    let fixture = GraphStepFixture::new();
    let mark_zero = StepTerm::Mark(Box::new(StepTerm::Zero));
    let input = fixture.par(&mark_zero);
    let zero = fixture.par(&StepTerm::Zero);
    let roster = fixture.step("R", &input).expect("Step(R) on mark(0)");
    let terms: Vec<Par> = roster.into_iter().map(|result| result.term).collect();
    assert!(same_multiset(terms, &[zero.clone(), zero]), "First and Second each give 0");
    let isolated = fixture.step("Q", &input).expect("Step(Q) on mark(0)");
    assert!(isolated.is_empty(), "Peel needs mark(mark(p)); an empty roster is no successor");
    let unnamed = fixture
        .action_successors("unnamed", &input)
        .expect("the unnamed action on mark(0)");
    let app_zero_zero =
        fixture.par(&StepTerm::App(Box::new(StepTerm::Zero), Box::new(StepTerm::Zero)));
    assert!(same_multiset(unnamed, &[app_zero_zero]), "the unnamed rule gives app(0,0)");
}

#[test]
fn graph_step_refuses_unknown_names_categories_and_wrong_levels() {
    let fixture = GraphStepFixture::new();
    let input = fixture.par(&StepTerm::Mark(Box::new(StepTerm::Zero)));
    assert_eq!(
        fixture
            .step("Missing", &input)
            .expect_err("no sort is named Missing"),
        InstalledSemanticError::InvalidSelection("unknown rewrite graph")
    );
    assert_eq!(
        fixture
            .step("Proc", &input)
            .expect_err("Proc is a category, not a graph"),
        InstalledSemanticError::InvalidSelection("the named sort is not a rewrite graph")
    );
    // An R value is a derivation, not a term of the endpoint sort Proc.
    let derivation = reflect_ground_term_par(
        &GroundTerm::new("First", vec![GroundTerm::nullary("Zero")]),
        &fixture.owner,
    );
    assert!(matches!(
        fixture.step("R", &derivation),
        Err(InstalledSemanticError::InvalidSelection(_))
    ));
}

/// The kernel refuses a graph step whose relation sort is not the endpoint of the graph, and a
/// graph argument that is not a rewrite graph sort, before any matcher work. The service always
/// passes the selected endpoint, so this test calls the owner-bound roster bundle directly, as
/// `source_derivation.rs` does for the unnamed roster. The sort ids are the positions of the
/// theory sorts, found here without `select_rewrite_graph`.
#[test]
fn graph_step_kernel_refuses_a_relation_sort_other_than_the_graph_endpoint() {
    let fixture = GraphStepFixture::new();
    let handle = fixture
        .runtime
        .resolve(&fixture.token, LanguageRight::Reduce)
        .expect("the token resolves with the Reduce right");
    let installed = fixture
        .runtime
        .service()
        .table()
        .authorize(&handle, LanguageRight::Reduce)
        .expect("the installed language authorizes Reduce");
    let sort = |name: &str| {
        let position = installed
            .language_core()
            .theory
            .sorts
            .iter()
            .position(|sort| sort.name == name)
            .unwrap_or_else(|| panic!("the theory declares the sort {name}"));
        TheorySortId(u32::try_from(position).expect("a sort position fits in u32"))
    };
    let (proc, graph_r, graph_q) = (sort("Proc"), sort("R"), sort("Q"));
    let policy = fixture.runtime.service().policy().semantic_service;
    let limits = policy.effective(installed.language_core().theory.limits, policy);
    let mut work = 0;
    let mut cancelled = || false;
    let mut budget = ReflectedCodecBudget::new(
        &mut work,
        10_000_000,
        limits.boundary_payload_bytes,
        &mut cancelled,
    );
    let bundle = InstalledSemanticBundle::prepare_rewrite_roster(
        fixture.runtime.service().table(),
        &handle,
        &[LanguageRight::Reduce],
        &mut budget,
    )
    .expect("owner-bound matcher preparation");
    let cost = bundle
        .prepare_costed_roster_image(fixture.runtime.service().policy().semantic_image, &mut budget)
        .expect("the roster cost image prepares");
    let adapter = InstalledFltAdapter::new(&installed, &mut budget).expect("the installed adapter");
    let input = fixture.par(&StepTerm::Mark(Box::new(StepTerm::Zero)));
    let mut run = |graph: TheorySortId, relation: TheorySortId| {
        let admitted = adapter
            .to_kernel_at_sort(
                &input,
                proc,
                SemanticInputLimits {
                    work: limits.execution.work,
                    nodes: limits.execution.term_nodes,
                    bytes: limits.execution.term_bytes,
                },
                &mut budget,
            )
            .expect("mark(0) is a term of the endpoint Proc");
        bundle
            .execute_graph_step_roster_accounted(
                graph,
                relation,
                admitted,
                cost,
                limits.execution,
                || false,
            )
            .expect("the roster image and the cost image have one owner")
            .0
    };
    for (graph, successors) in [(graph_r, 2), (graph_q, 0)] {
        match run(graph, proc) {
            SemanticTransitionDecision::ProvenSteps(proven) => {
                assert_eq!(proven.occurrences.len(), successors, "graph {graph:?} on mark(0)");
            },
            _ => panic!("graph {graph:?} with its endpoint gives a proven roster"),
        }
    }
    for (graph, relation) in [
        (graph_r, graph_q),
        (graph_r, graph_r),
        (graph_q, graph_r),
        (proc, proc),
        (TheorySortId(u32::MAX), proc),
    ] {
        assert!(
            matches!(
                run(graph, relation),
                SemanticTransitionDecision::Refuted {
                    reason: SemanticMatchRefutation::RequestRejected,
                    ..
                }
            ),
            "graph {graph:?} with the relation sort {relation:?} is a malformed request"
        );
    }
}
