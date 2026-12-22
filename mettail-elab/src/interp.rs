//! The elaborator: evaluates a theory expression to a [`Presentation`].

#[cfg(test)]
mod family_label_tests;

use crate::ast::*;
use crate::canonical::RhoValue;
use crate::diag::{Diag, DiagKind};
use crate::pres::*;
use crate::resolve::{ModuleRef, Program};
use std::collections::{BTreeMap, HashMap, HashSet};

pub struct Interp<'a> {
    prog: &'a Program,
    next_id: u64,
    /// Base names that a term field or an equation context used before a
    /// category or a rewrite graph of that name existed. Each one must name a
    /// rewrite graph of the theory call that recorded it.
    pending_graph_names: Vec<PendingGraphName>,
}

/// A base name that waits for a rewrite graph header later in its theory.
struct PendingGraphName {
    name: Ident,
    /// The term or the equation that used the name, for the diagnostic.
    subject: String,
    span: crate::lex::Span,
}

/// Bindings in scope: `let`-bound names and theory parameters.
type Env = HashMap<String, Presentation>;

const MAX_THEORY_EVALUATION_STEPS: usize = 1_000_000;

impl<'a> Interp<'a> {
    pub fn new(prog: &'a Program) -> Interp<'a> {
        Interp {
            prog,
            next_id: 1,
            pending_graph_names: Vec::new(),
        }
    }

    fn fresh(&mut self) -> ElemId {
        let id = ElemId(self.next_id);
        self.next_id += 1;
        id
    }

    /// Elaborate the entry point: the last `theory ...` in the entry module.
    pub fn run(&mut self) -> Result<Presentation, Diag> {
        let entry = self.prog.entry_module();
        let inst = entry.entries().last().ok_or_else(|| {
            Diag::new(
                DiagKind::Resolution,
                format!("module `{}` has no `theory ...` instantiation to elaborate", entry.name),
                entry.span,
            )
        })?;
        let env = Env::new();
        self.eval(inst, &env, self.prog.entry_url())
    }

    /// Elaborate every `theory ...` entry in source order.
    ///
    /// Each entry gets a fresh interpreter so its presentation identities are
    /// independent of unrelated entries that happen to precede it. This is
    /// required for stable per-export canonical bytes and fingerprints.
    pub fn run_all(prog: &'a Program) -> Result<Vec<Presentation>, Diag> {
        Self::run_all_at(prog, prog.entry_url())
    }

    /// Elaborate every exported entry of any module in the already-resolved
    /// graph. This is used to prove that signed Registry projections agree
    /// with their source and exact dependency graph.
    pub(crate) fn run_all_at(
        prog: &'a Program,
        reference: &ModuleRef,
    ) -> Result<Vec<Presentation>, Diag> {
        let module = prog.module(reference).ok_or_else(|| {
            Diag::new(
                DiagKind::Resolution,
                format!("module `{reference}` is absent from the resolved graph"),
                crate::lex::Span { line: 0, col: 0 },
            )
        })?;
        let entry_count = module.entries().count();
        if entry_count == 0 {
            return Err(Diag::new(
                DiagKind::Resolution,
                format!("module `{}` has no `theory ...` instantiation to elaborate", module.name),
                module.span,
            ));
        }
        let mut presentations = Vec::with_capacity(entry_count);
        for expression in module.entries() {
            let mut interpreter = Self::new(prog);
            presentations.push(interpreter.eval(expression, &Env::new(), reference)?);
        }
        Ok(presentations)
    }

    pub fn eval(
        &mut self,
        e: &TheoryExpr,
        env: &Env,
        here: &ModuleRef,
    ) -> Result<Presentation, Diag> {
        enum Job {
            Eval {
                expression: TheoryExpr,
                env: Env,
                here: ModuleRef,
            },
            FinishCall {
                declaration: TheoryDecl,
                home: ModuleRef,
                span: crate::lex::Span,
                argument_count: usize,
                free: bool,
            },
            ExitCall {
                call: (ModuleRef, String),
                /// The number of pending graph names when the call began.
                pending_start: usize,
            },
            FinishFree,
            FinishLet {
                name: Ident,
                body: TheoryExpr,
                env: Env,
                here: ModuleRef,
            },
            FinishBuild {
                builder: Builder,
                span: crate::lex::Span,
            },
            FinishMeet(crate::lex::Span),
            FinishJoin(crate::lex::Span),
            FinishDiff(crate::lex::Span),
        }

        let mut jobs = vec![Job::Eval {
            expression: e.clone(),
            env: env.clone(),
            here: here.clone(),
        }];
        let mut values = Vec::<Presentation>::new();
        let mut active_calls = HashSet::<(ModuleRef, String)>::new();
        let mut steps = 0usize;
        let eval_pending_start = self.pending_graph_names.len();

        while let Some(job) = jobs.pop() {
            steps = steps.checked_add(1).ok_or_else(|| {
                Diag::new(
                    DiagKind::ResourceLimit,
                    "theory evaluation step counter overflowed",
                    crate::lex::Span { line: 0, col: 0 },
                )
            })?;
            if steps > MAX_THEORY_EVALUATION_STEPS {
                return Err(Diag::new(
                    DiagKind::ResourceLimit,
                    format!(
                        "theory evaluation exceeds the maximum of {MAX_THEORY_EVALUATION_STEPS} steps"
                    ),
                    crate::lex::Span { line: 0, col: 0 },
                ));
            }

            match job {
                Job::Eval { expression, env, here } => match expression {
                    TheoryExpr::Empty(_) => values.push(Presentation::empty()),
                    TheoryExpr::Free(path, span) => {
                        let (declaration, home) = self.prog.lookup(&path, &here, span)?;
                        jobs.push(Job::FinishCall {
                            declaration,
                            home,
                            span,
                            argument_count: 0,
                            free: true,
                        });
                    },
                    TheoryExpr::Apply { head, args, span } => {
                        if head.is_simple() && args.is_empty() {
                            if let Some(presentation) = env.get(head.last()) {
                                values.push(presentation.clone());
                                continue;
                            }
                        }
                        let (declaration, home) = self.prog.lookup(&head, &here, span)?;
                        let argument_count = args.len();
                        jobs.push(Job::FinishCall {
                            declaration,
                            home,
                            span,
                            argument_count,
                            free: false,
                        });
                        for argument in args.into_iter().rev() {
                            jobs.push(Job::Eval {
                                expression: argument,
                                env: env.clone(),
                                here: here.clone(),
                            });
                        }
                    },
                    TheoryExpr::Let { name, bound, body, .. } => {
                        jobs.push(Job::FinishLet {
                            name,
                            body: *body,
                            env: env.clone(),
                            here: here.clone(),
                        });
                        jobs.push(Job::Eval { expression: *bound, env, here });
                    },
                    TheoryExpr::Build { base, builder, span } => {
                        jobs.push(Job::FinishBuild { builder, span });
                        jobs.push(Job::Eval { expression: *base, env, here });
                    },
                    TheoryExpr::Meet(left, right, span) => {
                        jobs.push(Job::FinishMeet(span));
                        jobs.push(Job::Eval {
                            expression: *right,
                            env: env.clone(),
                            here: here.clone(),
                        });
                        jobs.push(Job::Eval { expression: *left, env, here });
                    },
                    TheoryExpr::Join(left, right, span) => {
                        jobs.push(Job::FinishJoin(span));
                        jobs.push(Job::Eval {
                            expression: *right,
                            env: env.clone(),
                            here: here.clone(),
                        });
                        jobs.push(Job::Eval { expression: *left, env, here });
                    },
                    TheoryExpr::Diff(left, right, span) => {
                        jobs.push(Job::FinishDiff(span));
                        jobs.push(Job::Eval {
                            expression: *right,
                            env: env.clone(),
                            here: here.clone(),
                        });
                        jobs.push(Job::Eval { expression: *left, env, here });
                    },
                },
                Job::FinishCall {
                    declaration,
                    home,
                    span,
                    argument_count,
                    free,
                } => {
                    if argument_count != declaration.params.len() {
                        return Err(Diag::new(
                            DiagKind::Resolution,
                            format!(
                                "theory `{}` expects {} argument(s), given {}",
                                declaration.name,
                                declaration.params.len(),
                                argument_count
                            ),
                            span,
                        ));
                    }
                    let first_argument =
                        values.len().checked_sub(argument_count).ok_or_else(|| {
                            Diag::new(
                                DiagKind::Resolution,
                                "theory evaluator lost an argument value",
                                span,
                            )
                        })?;
                    let arguments: Vec<_> = values.drain(first_argument..).collect();
                    let call_key = (home.clone(), declaration.name.clone());
                    if !active_calls.insert(call_key.clone()) {
                        return Err(Diag::new(
                            DiagKind::Resolution,
                            format!(
                                "recursive theory application is not admissible: {}::{}",
                                home, declaration.name
                            ),
                            span,
                        ));
                    }

                    // A declaration body sees only its parameters. Lexical
                    // capture from the call site would break pushout sharing.
                    let mut body_env = Env::new();
                    for (parameter, argument) in
                        declaration.params.into_iter().zip(arguments.into_iter())
                    {
                        body_env.insert(parameter.name, argument);
                    }
                    if free {
                        jobs.push(Job::FinishFree);
                    }
                    jobs.push(Job::ExitCall {
                        call: call_key,
                        pending_start: self.pending_graph_names.len(),
                    });
                    jobs.push(Job::Eval {
                        expression: declaration.body,
                        env: body_env,
                        here: home,
                    });
                },
                Job::ExitCall { call, pending_start } => {
                    active_calls.remove(&call);
                    let presentation = values.last().ok_or_else(|| {
                        Diag::new(
                            DiagKind::Resolution,
                            "theory evaluator lost a theory call value",
                            crate::lex::Span { line: 0, col: 0 },
                        )
                    })?;
                    self.check_pending_graph_names(presentation, pending_start)?;
                },
                Job::FinishFree => {
                    let presentation = values.pop().ok_or_else(|| {
                        Diag::new(
                            DiagKind::Resolution,
                            "theory evaluator lost a free-theory value",
                            crate::lex::Span { line: 0, col: 0 },
                        )
                    })?;
                    if let Some(core) = presentation.completed_core {
                        values.push(Presentation {
                            opaque_categories: core
                                .grammar
                                .categories
                                .into_iter()
                                .map(|category| category.name)
                                .collect(),
                            ..Presentation::default()
                        });
                    } else {
                        values.push(Presentation {
                            types: presentation.types,
                            exports: presentation.exports,
                            terms: Vec::new(),
                            equations: Vec::new(),
                            rewrites: Vec::new(),
                            projections: Vec::new(),
                            export_origins: presentation.export_origins,
                            opaque_categories: presentation.opaque_categories,
                            ..Presentation::default()
                        });
                    }
                },
                Job::FinishLet { name, body, mut env, here } => {
                    let bound = values.pop().ok_or_else(|| {
                        Diag::new(
                            DiagKind::Resolution,
                            "theory evaluator lost a let-bound value",
                            body.span(),
                        )
                    })?;
                    // Evaluated once: every consumer receives the same
                    // element identities, preserving categorical sharing.
                    env.insert(name, bound);
                    jobs.push(Job::Eval { expression: body, env, here });
                },
                Job::FinishBuild { builder, span } => {
                    let base = values.pop().ok_or_else(|| {
                        Diag::new(DiagKind::Resolution, "theory evaluator lost a base", span)
                    })?;
                    values.push(self.build(base, &builder, span)?);
                },
                Job::FinishMeet(span) => {
                    let right = values.pop().expect("meet right value is scheduled");
                    let left = values.pop().expect("meet left value is scheduled");
                    values.push(left.meet(&right, span)?);
                },
                Job::FinishJoin(span) => {
                    let right = values.pop().expect("join right value is scheduled");
                    let left = values.pop().expect("join left value is scheduled");
                    values.push(left.join(&right, span)?);
                },
                Job::FinishDiff(span) => {
                    let right = values.pop().expect("difference right value is scheduled");
                    let left = values.pop().expect("difference left value is scheduled");
                    values.push(left.diff(&right, span)?);
                },
            }
        }

        if values.len() != 1 {
            return Err(Diag::new(
                DiagKind::Resolution,
                "theory evaluator produced an invalid value stack",
                e.span(),
            ));
        }
        let presentation = values.pop().expect("checked one theory value");
        self.check_pending_graph_names(&presentation, eval_pending_start)?;
        Ok(presentation)
    }

    // ------------------------------------------------------------ builders

    fn build(
        &mut self,
        mut p: Presentation,
        b: &Builder,
        span: crate::lex::Span,
    ) -> Result<Presentation, Diag> {
        enum Job {
            Apply(Builder),
            FinishData {
                fragment: Presentation,
                fragment_id: ElemId,
                value: RhoValue,
            },
        }

        let result = (|| -> Result<Presentation, Diag> {
            let mut jobs = vec![Job::Apply(b.clone())];
            while let Some(job) = jobs.pop() {
                let Job::Apply(builder) = job else {
                    let Job::FinishData { mut fragment, fragment_id, value } = job else {
                        unreachable!()
                    };
                    p.opaque_categories.append(&mut fragment.opaque_categories);
                    p.opaque_labels.append(&mut fragment.opaque_labels);
                    p.data_derived.extend(
                        p.types
                            .iter()
                            .map(|entry| entry.id)
                            .chain(p.terms.iter().map(|entry| entry.id))
                            .chain(p.equations.iter().map(|entry| entry.id))
                            .chain(p.rewrites.iter().map(|entry| entry.id))
                            .chain(p.projections.iter().map(|entry| entry.id))
                            .filter(|id| id.0 > fragment_id.0),
                    );
                    p.data_derived_exports.extend(
                        p.export_origins
                            .iter()
                            .copied()
                            .filter(|id| id.0 > fragment_id.0),
                    );
                    p.canonical_fragments
                        .push(CanonicalFragment { id: fragment_id, value });
                    crate::canonical::presentation_to_value("DataFragment", &p)
                        .map_err(|error| Diag::new(DiagKind::Value, error.to_string(), span))?;
                    continue;
                };
                if p.completed_core().is_some() {
                    return Err(Diag::new(
                        DiagKind::Value,
                        "a completed LanguageCore cannot accept another builder",
                        span,
                    ));
                }
                p = match &builder {
                    // G1
                    Builder::Types(decls) => {
                        for d in decls {
                            if p.has_cat(&d.cat) {
                                return Err(Diag::new(
                                    DiagKind::RepeatLabel,
                                    format!("category `{}` is declared twice", d.cat),
                                    d.span,
                                ));
                            }
                            let id = self.fresh();
                            p.types.push(CatEntry {
                                id,
                                cat: d.cat.clone(),
                                admits_variables: d.admits_variables,
                                carrier: d.carrier.clone(),
                                span: d.span,
                            });
                        }
                        Ok(p)
                    },

                    Builder::Exports(exports) => {
                        for e in exports {
                            if !p.has_cat(&e.cat) {
                                // A category may be brought into being by being
                                // exported; record it, so `Empty Exports { Elem; }`
                                // still means something.
                                let id = self.fresh();
                                p.types.push(CatEntry {
                                    id,
                                    cat: e.cat.clone(),
                                    admits_variables: true,
                                    carrier: None,
                                    span: e.span,
                                });
                            }
                            let ext = e.as_name.clone().unwrap_or_else(|| e.cat.clone());
                            // Rename-on-export renames the category everywhere.
                            if let Some(new) = &e.as_name {
                                rename_cat(&mut p, &e.cat, new);
                            }
                            let internal = ext.clone();
                            if !p.exports.iter().any(|(_, x)| *x == ext) {
                                let id = self.fresh();
                                p.exports.push((internal, ext));
                                p.export_origins.push(id);
                            }
                        }
                        Ok(p)
                    },

                    Builder::Terms(declarations) => {
                        for declaration in declarations {
                            match declaration {
                                TermDecl::Rule(r) => {
                                    self.check_rule(&p, r)?;
                                    if p.has_label(&r.label) {
                                        return Err(Diag::new(
                                            DiagKind::RepeatLabel,
                                            format!(
                                                "label `{}` is declared twice in this theory",
                                                r.label
                                            ),
                                            r.span,
                                        ));
                                    }
                                    let id = self.fresh();
                                    p.terms
                                        .push(TermEntry { id, rule: r.clone(), span: r.span });
                                },
                                TermDecl::Token(token) => {
                                    if token.pattern.is_empty() {
                                        return Err(Diag::new(
                                            DiagKind::Value,
                                            "token regex must not be empty",
                                            token.span,
                                        ));
                                    }
                                    let (field, entry) = match p
                                        .types
                                        .iter()
                                        .find(|category| category.cat == token.name)
                                        .and_then(|category| category.carrier.as_deref())
                                    {
                                        Some(carrier) => {
                                            let kind = match carrier {
                                                "String" => "str",
                                                "BigInt" => "int",
                                                "bool" => "bool",
                                                _ => {
                                                    return Err(Diag::new(
                                                        DiagKind::Value,
                                                        format!("token `{}` has no default decoder for carrier `{carrier}`", token.name),
                                                        token.span,
                                                    ));
                                                },
                                            };
                                            (
                                                "literals",
                                                RhoValue::Map(BTreeMap::from([
                                                    (
                                                        "category".into(),
                                                        RhoValue::String(token.name.clone()),
                                                    ),
                                                    (
                                                        "pattern".into(),
                                                        RhoValue::String(token.pattern.clone()),
                                                    ),
                                                    (
                                                        "eval".into(),
                                                        RhoValue::List(vec![
                                                            RhoValue::String("carrier".into()),
                                                            RhoValue::String(kind.into()),
                                                            RhoValue::Map(BTreeMap::new()),
                                                        ]),
                                                    ),
                                                ])),
                                            )
                                        },
                                        None => (
                                            "tokens",
                                            RhoValue::Map(BTreeMap::from([
                                                (
                                                    "name".into(),
                                                    RhoValue::String(token.name.clone()),
                                                ),
                                                (
                                                    "pattern".into(),
                                                    RhoValue::String(token.pattern.clone()),
                                                ),
                                            ])),
                                        ),
                                    };
                                    p.canonical_fragments.push(CanonicalFragment {
                                        id: self.fresh(),
                                        value: RhoValue::Map(BTreeMap::from([(
                                            field.into(),
                                            RhoValue::List(vec![entry]),
                                        )])),
                                    });
                                },
                            }
                        }
                        Ok(p)
                    },

                    Builder::Replacements(reps) => {
                        for rep in reps {
                            let idx = match p.terms.iter().position(|e| e.rule.label == rep.target)
                            {
                                Some(i) => i,
                                None => {
                                    return Err(Diag::new(
                                        DiagKind::UnknownReplacementTarget,
                                        format!(
                                            "replacement target `{}` is not a label of this theory",
                                            rep.target
                                        ),
                                        rep.span,
                                    ))
                                },
                            };
                            // `bad/ReplacementShadows.module`: the new label must not
                            // collide with a *different* existing label.
                            if rep.rule.label != rep.target && p.has_label(&rep.rule.label) {
                                return Err(Diag::new(
                                    DiagKind::ReplacementShadows,
                                    format!(
                                        "replacement of `{}` introduces label `{}`, which already \
                                 exists in this theory",
                                        rep.target, rep.rule.label
                                    ),
                                    rep.span,
                                ));
                            }
                            self.check_rule(&p, &rep.rule)?;
                            let old_label = p.terms[idx].rule.label.clone();
                            // The ElemId is preserved: a replacement performed in a
                            // shared ancestor stays shared (see pres.rs).
                            p.terms[idx].rule = rep.rule.clone();
                            relabel(&mut p, &old_label, &rep.rule.label);
                        }
                        Ok(p)
                    },

                    Builder::Equations(eqs) => {
                        for eq in eqs {
                            let mut ls = Vec::new();
                            eq.lhs.labels(&mut ls);
                            eq.rhs.labels(&mut ls);
                            self.check_known(&p, &ls, "Equations", eq.span)?;
                            if let Some(header) = &eq.header {
                                self.check_equation_header(&p, header, eq.span)?;
                            }
                            let id = self.fresh();
                            p.equations.push(EqEntry { id, eq: eq.clone() });
                        }
                        Ok(p)
                    },

                    Builder::Rewrites(rws) => {
                        for entry in rws {
                            match entry {
                                RewriteEntry::Ordinary(rw) => {
                                    let mut ls = Vec::new();
                                    match graph_family_bindings(&p, rw).as_slice() {
                                        [] => {
                                            rw.lhs.labels(&mut ls);
                                            rw.rhs.labels(&mut ls);
                                        },
                                        families => {
                                            rule_side_labels(&rw.lhs, families, &mut ls);
                                            rule_side_labels(&rw.rhs, families, &mut ls);
                                        },
                                    }
                                    self.check_known(&p, &ls, "Rewrites", rw.span)?;
                                    if p.rewrites.iter().any(|e| e.rw.name == rw.name)
                                        || p.projections
                                            .iter()
                                            .any(|e| e.projection.name == rw.name)
                                    {
                                        return Err(Diag::new(
                                            DiagKind::RepeatLabel,
                                            format!("rewrite or projection `{}` is declared twice in this theory", rw.name),
                                            rw.span,
                                        ));
                                    }
                                    let id = self.fresh();
                                    p.rewrites.push(RwEntry { id, rw: rw.clone() });
                                },
                                RewriteEntry::Projection(projection) => {
                                    if !p.has_cat(&projection.guest) {
                                        return Err(Diag::new(
                                            DiagKind::UndeclaredCategory,
                                            format!("projection `{}` names undeclared guest category `{}`", projection.name, projection.guest),
                                            projection.span,
                                        ));
                                    }
                                    if p.rewrites.iter().any(|e| e.rw.name == projection.name)
                                        || p.projections
                                            .iter()
                                            .any(|e| e.projection.name == projection.name)
                                    {
                                        return Err(Diag::new(
                                            DiagKind::RepeatLabel,
                                            format!("rewrite or projection `{}` is declared twice in this theory", projection.name),
                                            projection.span,
                                        ));
                                    }
                                    let id = self.fresh();
                                    p.projections.push(ProjectionEntry {
                                        id,
                                        projection: projection.clone(),
                                    });
                                },
                            }
                        }
                        Ok(p)
                    },

                    // The header enters the presentation before its rules,
                    // so a family binding of a rule in this block can name
                    // the graph. The rules then take the ordinary path.
                    Builder::NamedRewrites { name, endpoint, entries } => {
                        if p.has_cat(name)
                            || p.rewrite_graphs.iter().any(|graph| graph.name == *name)
                        {
                            return Err(Diag::new(
                                DiagKind::RepeatLabel,
                                format!(
                                    "rewrite graph `{name}` repeats the name of a category or \
                                     rewrite graph of this theory"
                                ),
                                span,
                            ));
                        }
                        if !p.has_cat(endpoint)
                            && !p.rewrite_graphs.iter().any(|graph| graph.name == *endpoint)
                        {
                            return Err(Diag::new(
                                DiagKind::UndeclaredCategory,
                                format!(
                                    "rewrite graph `{name}` names endpoint `{endpoint}`, which \
                                     no preceding block declares"
                                ),
                                span,
                            ));
                        }
                        let mut members = Vec::with_capacity(entries.len());
                        for entry in entries {
                            match entry {
                                RewriteEntry::Ordinary(rule) => {
                                    let mut member = rule.clone();
                                    member.graph = Some(name.clone());
                                    members.push(RewriteEntry::Ordinary(member));
                                },
                                RewriteEntry::Projection(projection) => {
                                    return Err(Diag::new(
                                        DiagKind::Value,
                                        format!(
                                            "projection `{}` cannot be a member of rewrite \
                                             graph `{name}`",
                                            projection.name
                                        ),
                                        projection.span,
                                    ));
                                },
                            }
                        }
                        let id = self.fresh();
                        p.rewrite_graphs.push(RewriteGraphEntry {
                            id,
                            name: name.clone(),
                            endpoint: endpoint.clone(),
                            span,
                        });
                        jobs.push(Job::Apply(Builder::Rewrites(members)));
                        Ok(p)
                    },

                    Builder::Options(sections) => {
                        let mut oslf = BTreeMap::new();
                        for section in sections {
                            match section {
                                OptionSection::SemanticsLimits(assignments) => {
                                    if oslf.contains_key("limits") {
                                        return Err(Diag::new(
                                            DiagKind::Value,
                                            "Semantics.Limits is declared twice in one Options builder",
                                            span,
                                        ));
                                    }
                                    let mut limits = BTreeMap::new();
                                    for assignment in assignments {
                                        if !matches!(
                                            assignment.name.as_str(),
                                            "max_rule_variables"
                                                | "max_term_nodes"
                                                | "max_premise_nodes"
                                                | "max_proof_nodes"
                                                | "max_frontier"
                                                | "max_steps"
                                                | "max_grade_bits"
                                                | "max_output_nodes"
                                                | "max_output_bytes"
                                        ) {
                                            return Err(Diag::new(
                                                DiagKind::Value,
                                                format!(
                                                    "unknown Semantics.Limits field `{}`",
                                                    assignment.name
                                                ),
                                                assignment.span,
                                            ));
                                        }
                                        if limits
                                            .insert(
                                                assignment.name.clone(),
                                                RhoValue::Integer(i128::from(assignment.value)),
                                            )
                                            .is_some()
                                        {
                                            return Err(Diag::new(
                                                DiagKind::Value,
                                                format!(
                                                    "Semantics.Limits field `{}` is declared twice",
                                                    assignment.name
                                                ),
                                                assignment.span,
                                            ));
                                        }
                                    }
                                    oslf.insert("limits".into(), RhoValue::Map(limits));
                                },
                            }
                        }
                        if !oslf.is_empty() {
                            let id = self.fresh();
                            p.canonical_fragments.push(CanonicalFragment {
                                id,
                                value: RhoValue::Map(BTreeMap::from([(
                                    "oslf".into(),
                                    RhoValue::Map(oslf),
                                )])),
                            });
                            crate::canonical::presentation_to_value("Options", &p).map_err(
                                |error| Diag::new(DiagKind::Value, error.to_string(), span),
                            )?;
                        }
                        Ok(p)
                    },

                    Builder::Data(value) => {
                        if let Some(core) = crate::core_value::decode_language_core_data_fragment(
                            value,
                        )
                        .map_err(|error| Diag::new(DiagKind::Value, error.to_string(), span))?
                        {
                            if !p.is_initial_open() {
                                return Err(Diag::new(
                                    DiagKind::Value,
                                    "an exact LanguageCore Data fragment may be applied only to Empty",
                                    span,
                                ));
                            }
                            p.opaque_categories.extend(
                                core.grammar
                                    .categories
                                    .iter()
                                    .map(|category| category.name.clone()),
                            );
                            p.opaque_labels.extend(
                                core.grammar
                                    .productions
                                    .iter()
                                    .map(|production| production.label.clone()),
                            );
                            p.completed_core = Some(core);
                            Ok(p)
                        } else {
                            let mut fragment = crate::canonical::partial_value_to_presentation(
                                value,
                            )
                            .map_err(|error| Diag::new(DiagKind::Value, error.to_string(), span))?;
                            let fragment_id = self.fresh();
                            let mut builders = Vec::new();
                            if !fragment.types.is_empty() {
                                builders.push(Builder::Types(
                                    std::mem::take(&mut fragment.types)
                                        .into_iter()
                                        .map(|entry| CatDecl {
                                            cat: entry.cat,
                                            admits_variables: entry.admits_variables,
                                            carrier: entry.carrier,
                                            span,
                                        })
                                        .collect(),
                                ));
                            }
                            if !fragment.exports.is_empty() {
                                builders.push(Builder::Exports(
                                    std::mem::take(&mut fragment.exports)
                                        .into_iter()
                                        .map(|(cat, exported)| Export {
                                            as_name: (cat != exported).then_some(exported),
                                            cat,
                                            span,
                                        })
                                        .collect(),
                                ));
                            }
                            if !fragment.terms.is_empty() {
                                builders.push(Builder::Terms(
                                    std::mem::take(&mut fragment.terms)
                                        .into_iter()
                                        .map(|entry| TermDecl::Rule(entry.rule))
                                        .collect(),
                                ));
                            }
                            if !fragment.equations.is_empty() {
                                builders.push(Builder::Equations(
                                    std::mem::take(&mut fragment.equations)
                                        .into_iter()
                                        .map(|entry| entry.eq)
                                        .collect(),
                                ));
                            }
                            if !fragment.rewrites.is_empty() {
                                builders.push(Builder::Rewrites(
                                    std::mem::take(&mut fragment.rewrites)
                                        .into_iter()
                                        .map(|entry| RewriteEntry::Ordinary(entry.rw))
                                        .collect(),
                                ));
                            }
                            jobs.push(Job::FinishData {
                                fragment,
                                fragment_id,
                                value: value.clone(),
                            });
                            for builder in builders.into_iter().rev() {
                                jobs.push(Job::Apply(builder));
                            }
                            Ok(p)
                        }
                    },
                }?;
            }
            Ok(p)
        })();
        result.map_err(|d: Diag| {
            if d.span.line == 0 {
                Diag::new(d.kind, d.msg, span)
            } else {
                d
            }
        })
    }

    /// The ordered builder chain (plan §3.2): a label must already exist.
    fn check_known(
        &self,
        p: &Presentation,
        labels: &[Label],
        block: &str,
        span: crate::lex::Span,
    ) -> Result<(), Diag> {
        for l in labels {
            if !p.has_label(l) {
                return Err(Diag::new(
                    DiagKind::ForwardReference,
                    format!(
                        "`{block}` mentions label `{l}`, which no preceding `Terms` block \
                         introduces; the builder chain is ordered, so move the `Terms` \
                         block ahead of this one"
                    ),
                    span,
                ));
            }
            if p.term(l).is_some_and(|entry| entry.rule.grouping) {
                return Err(Diag::new(
                    DiagKind::ArgumentUse,
                    format!(
                        "`{block}` mentions `{l}`, a grouping production, which builds no term"
                    ),
                    span,
                ));
            }
        }
        Ok(())
    }

    /// G1, G2 and G6 well-formedness for a single term rule.
    fn check_rule(&mut self, p: &Presentation, r: &TermRule) -> Result<(), Diag> {
        // The result category is declared before the rule. Each base name of
        // an argument type is a category declared before the rule or a rewrite
        // graph of the theory: a graph header can follow the terms that carry
        // its values, so `require_type_name` defers such a name.
        if r.label.starts_with(mettail_grammar_core::RESERVED_PREFIX) {
            return Err(Diag::new(
                DiagKind::RepeatLabel,
                format!("constructor `{}` has a reserved name", r.label),
                r.span,
            ));
        }
        if !p.has_cat(&r.result) {
            return Err(Diag::new(
                DiagKind::UndeclaredCategory,
                format!(
                    "term `{}` produces category `{}`, which no `Types` or `Exports` \
                     block declares",
                    r.label, r.result
                ),
                r.span,
            ));
        }
        if r.grouping {
            let own_sort = matches!(
                r.context.as_slice(),
                [Binding::Plain { sort: Sort::Cat(sort), .. }] if *sort == r.result
            );
            let tokens = r
                .syntax
                .iter()
                .filter(|item| matches!(item, Item::Terminal(_)))
                .count();
            let between = matches!(r.syntax.first(), Some(Item::Terminal(_)))
                && matches!(r.syntax.last(), Some(Item::Terminal(_)));
            if !own_sort || !between || tokens + 1 != r.syntax.len() {
                return Err(Diag::new(
                    DiagKind::ArgumentUse,
                    format!(
                        "term `{}` is marked grouping; a grouping production takes one argument \
                         of its own sort `{}` and writes it once, between tokens",
                        r.label, r.result
                    ),
                    r.span,
                ));
            }
        }
        for bnd in &r.context {
            let names: Vec<&str> = match bnd {
                Binding::Plain { sort, .. } => vec![sort.base_cat()],
                Binding::Binder { from, to, .. } => vec![from.as_str(), to.as_str()],
                Binding::Typed { ty, .. } | Binding::TypedBinder { ty, .. } => ty.base_names(),
            };
            for name in names {
                self.require_type_name(p, name, || format!("term `{}`", r.label), bnd.span());
            }
        }

        // G6: every argument referenced exactly once in the concrete syntax.
        let mut names: Vec<&str> = Vec::new();
        for b in &r.context {
            names.extend(b.names());
        }
        let mut used: Vec<&str> = Vec::new();
        for item in &r.syntax {
            match item {
                Item::Terminal(_) => {},
                Item::ArgRef(a) => used.push(a),
                Item::Projection { arg, .. } => used.push(arg),
            }
        }
        for u in &used {
            if !names.contains(u) {
                return Err(Diag::new(
                    DiagKind::ArgumentUse,
                    format!(
                        "term `{}` refers to `{u}` in its concrete syntax, but `{u}` is \
                         not in its context",
                        r.label
                    ),
                    r.span,
                ));
            }
        }
        for n in &names {
            let count = used.iter().filter(|u| *u == n).count();
            if count != 1 {
                return Err(Diag::new(
                    DiagKind::ArgumentUse,
                    format!(
                        "term `{}` binds `{n}` but references it {count} times in its \
                         concrete syntax; each argument must appear exactly once",
                        r.label
                    ),
                    r.span,
                ));
            }
        }

        // G2: a projection is meaningful only over a collection sort.
        for item in &r.syntax {
            if let Item::Projection { arg, .. } = item {
                let path_map = r.context.iter().any(|b| match b {
                    Binding::Typed { name, ty, .. } => name == arg && ty.is_path_map(),
                    _ => false,
                });
                if path_map {
                    return Err(Diag::new(
                        DiagKind::ArgumentUse,
                        format!(
                            "term `{}` applies a separator projection to `{arg}`, a path map, \
                             which has no table form yet",
                            r.label
                        ),
                        r.span,
                    ));
                }
                let is_coll = r.context.iter().any(|b| match b {
                    Binding::Plain { name, sort, .. } => {
                        name == arg && matches!(sort, Sort::Coll { .. })
                    },
                    Binding::Typed { name, ty, .. } => name == arg && ty.is_map(),
                    _ => false,
                });
                if !is_coll {
                    return Err(Diag::new(
                        DiagKind::ArgumentUse,
                        format!(
                            "term `{}` applies a separator projection to `{arg}`, which is \
                             not of a collection sort",
                            r.label
                        ),
                        r.span,
                    ));
                }
            }
        }
        Ok(())
    }

    /// The name of a typed equation is unique among the equations of its
    /// theory. Each base name of its context is a category declared before it
    /// or a rewrite graph of the theory.
    fn check_equation_header(
        &mut self,
        p: &Presentation,
        header: &EquationHeader,
        span: crate::lex::Span,
    ) -> Result<(), Diag> {
        if p.equations
            .iter()
            .any(|entry| matches!(&entry.eq.header, Some(existing) if existing.name == header.name))
        {
            return Err(Diag::new(
                DiagKind::RepeatLabel,
                format!("equation `{}` is declared twice in this theory", header.name),
                span,
            ));
        }
        for binding in &header.context {
            for name in binding.ty.base_names() {
                self.require_type_name(p, name, || format!("equation `{}`", header.name), span);
            }
        }
        Ok(())
    }

    /// Admit one base name of a term field or an equation context. A category
    /// is declared before its first use. A rewrite graph can be declared after
    /// the rules that carry its values, so a name that is neither waits for
    /// the end of the theory call (see [`Self::check_pending_graph_names`]).
    fn require_type_name(
        &mut self,
        p: &Presentation,
        name: &str,
        subject: impl FnOnce() -> String,
        span: crate::lex::Span,
    ) {
        if !p.knows_cat(name) && !p.rewrite_graphs.iter().any(|graph| graph.name == name) {
            self.pending_graph_names.push(PendingGraphName {
                name: name.to_owned(),
                subject: subject(),
                span,
            });
        }
    }

    /// Each base name recorded since `start` names a rewrite graph of
    /// `presentation`, the value of the theory call or of the expression that
    /// recorded it. The checked names leave the pending list.
    fn check_pending_graph_names(
        &mut self,
        presentation: &Presentation,
        start: usize,
    ) -> Result<(), Diag> {
        for pending in self.pending_graph_names.drain(start..) {
            if !presentation
                .rewrite_graphs
                .iter()
                .any(|graph| graph.name == pending.name)
            {
                return Err(Diag::new(
                    DiagKind::UndeclaredCategory,
                    format!(
                        "{} mentions `{}`, which is neither a category declared before it nor \
                         a rewrite graph of this theory",
                        pending.subject, pending.name
                    ),
                    pending.span,
                ));
            }
        }
        Ok(())
    }
}

/// The context bindings of `rule` whose declared type is a named rewrite graph
/// of `p`. Only such a binding may stand under an endpoint projection.
fn graph_family_bindings<'a>(p: &Presentation, rule: &'a RewriteDecl) -> Vec<&'a str> {
    let mut families = Vec::with_capacity(rule.context.len());
    for binding in &rule.context {
        if ends_in_rewrite_family_type(p, binding.sort()) {
            families.push(binding.name.as_str());
        }
    }
    families
}

/// Whether a rule-context type is a family type: a rewrite graph of the
/// theory or the marker `Rewrite(P)`, possibly as the final codomain of a
/// function type: `R`, `Rewrite(Proc)`, `[Name -> R]`,
/// `[Name -> Rewrite(Proc)]` or `[P -> [Name -> R]]`. The function forms are
/// the `Body` and `Scope` families (`f:[P -> R]`, `f:[N -> R]`). The composed
/// schema later resolves `Rewrite(P)` to its graph or keeps it a legacy family.
fn ends_in_rewrite_family_type(p: &Presentation, mut sort: &RhoValue) -> bool {
    loop {
        match sort {
            RhoValue::String(name) => {
                return p.rewrite_graphs.iter().any(|graph| graph.name == *name)
            },
            RhoValue::List(parts) => match parts.as_slice() {
                [RhoValue::String(tag), _] if tag == "rewrite" => return true,
                [RhoValue::String(tag), .., codomain] if tag == "arrow" => sort = codomain,
                _ => return false,
            },
            _ => return false,
        }
    }
}

/// The constructor labels of one rule side. The endpoint projections `(s r)`
/// and `(t r)` of a graph family binding `r`, and `(s (f x))` and `(t (f x))`
/// of a family `f` with domains, are not constructor applications, so `s`,
/// `t` and `f` are not labels there. The arguments of `f` and every other
/// node are read as [`Ast::labels`] reads them.
fn rule_side_labels(side: &Ast, families: &[&str], out: &mut Vec<Label>) {
    let mut work = vec![side];
    while let Some(ast) = work.pop() {
        match ast {
            Ast::SExp(label, arguments, _) => match (label.as_str(), arguments.as_slice()) {
                ("s" | "t", [Ast::Var(family, _)]) if families.contains(&family.as_str()) => {},
                ("s" | "t", [Ast::SExp(family, family_arguments, _)])
                    if families.contains(&family.as_str()) =>
                {
                    work.extend(family_arguments.iter().rev());
                },
                _ => {
                    out.push(label.clone());
                    work.extend(arguments.iter().rev());
                },
            },
            Ast::Subst(abstraction, argument, _) => {
                work.push(argument);
                work.push(abstraction);
            },
            Ast::Abs(_, body, _) => work.push(body),
            Ast::Coll(elements, _) => work.extend(elements.iter().rev()),
            Ast::TypedColl { elements, .. } => work.extend(elements.iter().rev()),
            Ast::Var(..) | Ast::Literal(..) | Ast::Remainder(..) => {},
        }
    }
}

fn rename_cat(p: &mut Presentation, from: &str, to: &str) {
    for c in p.types.iter_mut() {
        if c.cat == from {
            c.cat = to.to_string();
        }
    }
    for graph in p.rewrite_graphs.iter_mut() {
        if graph.endpoint == from {
            graph.endpoint = to.to_string();
        }
    }
    for t in p.terms.iter_mut() {
        if t.rule.result == from {
            t.rule.result = to.to_string();
        }
        for b in t.rule.context.iter_mut() {
            match b {
                Binding::Plain { sort, .. } => match sort {
                    Sort::Cat(c) if c == from => *c = to.to_string(),
                    Sort::Coll { of, .. } if of == from => *of = to.to_string(),
                    _ => {},
                },
                Binding::Binder { from: f, to: t2, .. } => {
                    if f == from {
                        *f = to.to_string();
                    }
                    if t2 == from {
                        *t2 = to.to_string();
                    }
                },
                Binding::Typed { ty, .. } | Binding::TypedBinder { ty, .. } => {
                    ty.rename_base(from, to);
                },
            }
        }
    }
    for equation in p.equations.iter_mut() {
        if let Some(header) = &mut equation.eq.header {
            for binding in header.context.iter_mut() {
                binding.ty.rename_base(from, to);
            }
        }
    }
    for (int, ext) in p.exports.iter_mut() {
        if int == from {
            *int = to.to_string();
        }
        if ext == from {
            *ext = to.to_string();
        }
    }
}

/// After a replacement, occurrences of the old label in equations and rewrites
/// follow the new name.
fn relabel(p: &mut Presentation, from: &str, to: &str) {
    if from == to {
        return;
    }
    for e in p.equations.iter_mut() {
        relabel_ast(&mut e.eq.lhs, from, to);
        relabel_ast(&mut e.eq.rhs, from, to);
    }
    for r in p.rewrites.iter_mut() {
        relabel_ast(&mut r.rw.lhs, from, to);
        relabel_ast(&mut r.rw.rhs, from, to);
    }
}

fn relabel_ast(a: &mut Ast, from: &str, to: &str) {
    let mut work = vec![a];
    while let Some(ast) = work.pop() {
        match ast {
            Ast::SExp(label, arguments, _) => {
                if label == from {
                    *label = to.to_string();
                }
                work.extend(arguments.iter_mut().rev());
            },
            Ast::Subst(abstraction, argument, _) => {
                work.push(argument);
                work.push(abstraction);
            },
            Ast::Abs(_, body, _) => work.push(body),
            Ast::Coll(elements, _) => work.extend(elements.iter_mut().rev()),
            Ast::TypedColl { elements, .. } => work.extend(elements.iter_mut().rev()),
            Ast::Var(..) | Ast::Literal(..) | Ast::Remainder(..) => {},
        }
    }
}
