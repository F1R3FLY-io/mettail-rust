use mettail_grammar_core::rewrite_family::*;
use proptest::prelude::*;

#[derive(Clone)]
enum Kind {
    Var(String),
    App(String),
    Bind(Vec<String>),
    Collection,
    Computation(Vec<String>),
}

#[derive(Clone)]
struct Node {
    kind: Kind,
    children: Vec<usize>,
}

enum Sort {
    Base,
    Arrow { domain: usize, body: usize },
    Collection(usize),
}

struct Constructor {
    name: String,
    domains: Vec<usize>,
    result: usize,
}

struct Fixture {
    nodes: Vec<Node>,
    sorts: Vec<Sort>,
    constructors: Vec<Constructor>,
    unknown_edges: std::collections::BTreeSet<(usize, usize)>,
}

impl Fixture {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            unknown_edges: std::collections::BTreeSet::new(),
            sorts: vec![
                Sort::Base,
                Sort::Arrow { domain: 0, body: 0 },
                Sort::Collection(0),
                Sort::Base,
            ],
            constructors: vec![
                Constructor {
                    name: "Lam".into(),
                    domains: vec![1],
                    result: 0,
                },
                Constructor {
                    name: "Pair".into(),
                    domains: vec![0, 0],
                    result: 0,
                },
                Constructor {
                    name: "Pack".into(),
                    domains: vec![2],
                    result: 0,
                },
            ],
        }
    }

    fn node(&mut self, kind: Kind, children: Vec<usize>) -> usize {
        let index = self.nodes.len();
        self.nodes.push(Node { kind, children });
        index
    }

    fn var(&mut self, name: &str) -> usize {
        self.node(Kind::Var(name.into()), vec![])
    }

    fn app(&mut self, name: &str, children: Vec<usize>) -> usize {
        self.node(Kind::App(name.into()), children)
    }

    fn projection(&mut self, selector: &str, family: &str, args: &[&str]) -> usize {
        let args = args.iter().map(|name| self.var(name)).collect();
        let call = self.app(family, args);
        self.app(selector, vec![call])
    }

    fn lambda(&mut self, binder: &str, body: usize) -> usize {
        let binding = self.node(Kind::Bind(vec![binder.into()]), vec![body]);
        self.app("Lam", vec![binding])
    }

    fn render_plan<G>(
        &self,
        root: usize,
        side: RewriteSide,
        plan: &RewriteFamilyPlan<G>,
    ) -> String {
        fn walk<G>(
            f: &Fixture,
            id: usize,
            side: RewriteSide,
            plan: &RewriteFamilyPlan<G>,
            next: &mut usize,
        ) -> String {
            let occurrence = *next;
            *next += 1;
            let children: Vec<_> = f.nodes[id]
                .children
                .iter()
                .map(|&child| walk(f, child, side, plan, next))
                .collect();
            if let Some(edit) = plan
                .replacements
                .iter()
                .find(|edit| edit.side == side && edit.occurrence == occurrence)
            {
                assert_eq!(edit.subtree_end, *next);
                let family = &plan.families[edit.family];
                return match side {
                    RewriteSide::Left => family.source.clone(),
                    RewriteSide::Right => family.target.clone(),
                };
            }
            match &f.nodes[id].kind {
                Kind::Var(name) => name.clone(),
                Kind::App(name) => format!(
                    "({name}{})",
                    children.iter().map(|x| format!(" {x}")).collect::<String>()
                ),
                Kind::Bind(names) => {
                    let names = names
                        .iter()
                        .enumerate()
                        .map(|(index, name)| {
                            plan.binder_renames
                                .iter()
                                .find(|edit| {
                                    edit.binder_index == index
                                        && match side {
                                            RewriteSide::Left => edit.left_occurrence,
                                            RewriteSide::Right => edit.right_occurrence,
                                        } == occurrence
                                })
                                .map(|edit| edit.name.as_str())
                                .unwrap_or(name)
                        })
                        .collect::<Vec<_>>();
                    format!("^[{}].{}", names.join(","), children[0])
                },
                Kind::Collection => format!("{{{}}}", children.join(",")),
                Kind::Computation(names) => {
                    format!("compute[{}]({})", names.join(","), children.join(","))
                },
            }
        }
        walk(self, root, side, plan, &mut 0)
    }
}

struct Reader<'a>(&'a Fixture);

impl<'a> RewriteFamilyReader for Reader<'a> {
    type Node = usize;
    type Name = &'a str;
    type Sort = usize;
    type Error = &'static str;

    fn kind(&self, node: usize) -> Result<RewritePatternKind<&'a str>, Self::Error> {
        Ok(match &self.0.nodes[node].kind {
            Kind::Var(name) => RewritePatternKind::Variable(name),
            Kind::App(name) => RewritePatternKind::Application(name),
            Kind::Bind(names) => RewritePatternKind::Abstraction { binders: names.len() },
            Kind::Collection => RewritePatternKind::Context,
            Kind::Computation(_) => RewritePatternKind::Computation,
        })
    }
    fn child_count(&self, node: usize) -> usize {
        self.0.nodes[node].children.len()
    }
    fn child_at(&self, node: usize, index: usize) -> Option<usize> {
        self.0.nodes[node].children.get(index).copied()
    }
    fn binder_at(&self, node: usize, index: usize) -> Option<&'a str> {
        match &self.0.nodes[node].kind {
            Kind::Bind(names) => names.get(index).map(String::as_str),
            _ => None,
        }
    }
    fn variable_count(&self, node: usize) -> usize {
        match &self.0.nodes[node].kind {
            Kind::Computation(names) => names.len(),
            _ => 0,
        }
    }
    fn variable_at(&self, node: usize, index: usize) -> Option<&'a str> {
        match &self.0.nodes[node].kind {
            Kind::Computation(names) => names.get(index).map(String::as_str),
            _ => None,
        }
    }
    fn same_header(&self, left: usize, right: usize) -> Result<bool, Self::Error> {
        Ok(match (&self.0.nodes[left].kind, &self.0.nodes[right].kind) {
            (Kind::Var(l), Kind::Var(r)) | (Kind::App(l), Kind::App(r)) => l == r,
            (Kind::Bind(l), Kind::Bind(r)) => l == r,
            (Kind::Collection, Kind::Collection) => true,
            (Kind::Computation(l), Kind::Computation(r)) => l == r,
            _ => false,
        })
    }
    fn same_name(&self, left: &'a str, right: &'a str) -> bool {
        left == right
    }
    fn name_is(&self, name: &'a str, spelling: &str) -> bool {
        name == spelling
    }
    fn same_sort(&self, left: usize, right: usize) -> bool {
        left == right
    }
    fn valid_sort(&self, sort: usize) -> Result<bool, Self::Error> {
        Ok(sort < self.0.sorts.len())
    }
    fn node_sort(
        &self,
        node: usize,
        expected: Option<usize>,
    ) -> Result<Option<usize>, Self::Error> {
        if let Kind::App(name) = &self.0.nodes[node].kind {
            let ctor = self
                .0
                .constructors
                .iter()
                .find(|ctor| ctor.name == *name)
                .ok_or("unknown constructor")?;
            if expected.is_some_and(|sort| sort != ctor.result)
                || self.child_count(node) != ctor.domains.len()
            {
                return Err("constructor signature mismatch");
            }
            Ok(Some(ctor.result))
        } else {
            Ok(expected)
        }
    }
    fn child_sort(
        &self,
        node: usize,
        expected: Option<usize>,
        index: usize,
    ) -> Result<Option<usize>, Self::Error> {
        if self.0.unknown_edges.contains(&(node, index)) {
            return Ok(None);
        }
        match &self.0.nodes[node].kind {
            Kind::App(name) => Ok(self
                .0
                .constructors
                .iter()
                .find(|ctor| ctor.name == *name)
                .ok_or("unknown constructor")?
                .domains
                .get(index)
                .copied()),
            Kind::Bind(_) => match expected.map(|sort| &self.0.sorts[sort]) {
                Some(Sort::Arrow { body, .. }) => Ok(Some(*body)),
                _ => Err("expected arrow"),
            },
            Kind::Collection => match expected.map(|sort| &self.0.sorts[sort]) {
                Some(Sort::Collection(element)) => Ok(Some(*element)),
                _ => Err("expected collection"),
            },
            _ => Err("no child sort"),
        }
    }
    fn abstraction_sorts(&self, expected: usize, _: usize) -> Result<(usize, usize), Self::Error> {
        match self.0.sorts[expected] {
            Sort::Arrow { domain, body } => Ok((domain, body)),
            _ => Err("expected arrow"),
        }
    }
}

fn family(
    name: &str,
    context_index: usize,
    domains: Vec<usize>,
) -> RewriteFamilyDeclaration<&str, usize> {
    RewriteFamilyDeclaration {
        context_index,
        name,
        domains,
        result: 0,
        graph: None,
    }
}

fn problem(error: RewriteFamilyError<&str>) -> RewriteFamilyProblem {
    match error {
        RewriteFamilyError::Invalid { problem, .. } => problem,
        other => panic!("unexpected error: {other:?}"),
    }
}

proptest! {
    #[test]
    fn nested_contexts_preserve_each_binder_and_endpoint(depth in 0usize..20, seed in any::<u16>()) {
        let mut f = Fixture::new();
        let names: Vec<_> = (0..depth).map(|index| format!("v{seed}_{index}")).collect();
        let refs: Vec<_> = names.iter().map(String::as_str).collect();
        let mut left = f.projection("s", "step", &refs);
        let mut right = f.projection("t", "step", &refs);
        for name in names.iter().rev() {
            left = f.lambda(name, left);
            right = f.lambda(name, right);
        }
        let plan = plan_rewrite_families(&Reader(&f), left, right, &[family("step", 7, vec![0; depth])], &[], &[], &[]).unwrap();
        prop_assert!(plan.binder_renames.is_empty());
        prop_assert_eq!(plan.families[0].context_index, 7);
        let mut expected_left = plan.families[0].source.clone();
        let mut expected_right = plan.families[0].target.clone();
        for name in names.iter().rev() {
            expected_left = format!("(Lam ^[{name}].{expected_left})");
            expected_right = format!("(Lam ^[{name}].{expected_right})");
        }
        prop_assert_eq!(f.render_plan(left, RewriteSide::Left, &plan), expected_left);
        prop_assert_eq!(f.render_plan(right, RewriteSide::Right, &plan), expected_right);
    }

    #[test]
    fn declaration_order_is_independent_of_occurrence_order(reverse in any::<bool>(), count in 1usize..14) {
        let mut f = Fixture::new();
        let names: Vec<_> = (0..count).map(|index| format!("f{index}")).collect();
        let mut declarations: Vec<_> = names.iter().enumerate().map(|(index, name)| family(name, index + 3, vec![])).collect();
        if reverse { declarations.reverse(); }
        let left_children = names.iter().map(|name| f.projection("s", name, &[])).collect();
        let right_children = names.iter().map(|name| f.projection("t", name, &[])).collect();
        let lc = f.node(Kind::Collection, left_children);
        let rc = f.node(Kind::Collection, right_children);
        let left = f.app("Pack", vec![lc]);
        let right = f.app("Pack", vec![rc]);
        let plan = plan_rewrite_families(&Reader(&f), left, right, &declarations, &[], &[], &[]).unwrap();
        prop_assert_eq!(plan.families.iter().map(|x| x.context_index).collect::<Vec<_>>(), declarations.iter().map(|x| x.context_index).collect::<Vec<_>>());
        for side in [RewriteSide::Left, RewriteSide::Right] {
            let expected: Vec<_> = (0..count).map(|index| {
                let family = plan.families.iter().find(|x| x.context_index == index + 3).unwrap();
                match side { RewriteSide::Left => family.source.as_str(), RewriteSide::Right => family.target.as_str() }
            }).collect();
            let root = if side == RewriteSide::Left { left } else { right };
            prop_assert_eq!(f.render_plan(root, side, &plan), format!("(Pack {{{}}})", expected.join(",")));
        }
    }

    #[test]
    fn generated_names_avoid_all_reserved_sources(collisions in prop::collection::vec(0usize..80, 0..60)) {
        let mut f = Fixture::new();
        let l = f.projection("s", "step", &[]);
        let r = f.projection("t", "step", &[]);
        let names: Vec<_> = collisions.iter().map(|index| format!("__mettail_rewrite_{index}")).collect();
        let names: Vec<_> = names.iter().map(String::as_str).collect();
        let plan = plan_rewrite_families(&Reader(&f), l, r, &[family("step", 0, vec![])], &[], &names, &names).unwrap();
        prop_assert!(!names.contains(&plan.families[0].source.as_str()));
        prop_assert!(!names.contains(&plan.families[0].target.as_str()));
        prop_assert_ne!(&plan.families[0].source, &plan.families[0].target);
    }

    #[test]
    fn arbitrary_constructor_labels_and_categories_preserve_types(seed in any::<u16>(), padding in 0usize..20) {
        let mut f = Fixture::new();
        for _ in 0..padding { f.sorts.push(Sort::Base); }
        let result = f.sorts.len() - 1;
        let label = format!("Ctor_{seed}");
        f.constructors.push(Constructor { name: label.clone(), domains: vec![result], result });
        let left_hole = f.projection("s", "family", &[]);
        let right_hole = f.projection("t", "family", &[]);
        let left = f.app(&label, vec![left_hole]);
        let right = f.app(&label, vec![right_hole]);
        let declaration = RewriteFamilyDeclaration { name: "family", context_index: 0, domains: vec![], result, graph: None::<()> };
        let plan = plan_rewrite_families(&Reader(&f), left, right, &[declaration], &[], &[], &[]).unwrap();
        prop_assert_eq!(f.render_plan(left, RewriteSide::Left, &plan), format!("({label} {})", plan.families[0].source));
    }
}

#[test]
fn legacy_rules_do_not_read_or_change_their_patterns() {
    let f = Fixture::new();
    let plan: RewriteFamilyPlan =
        plan_rewrite_families(&Reader(&f), usize::MAX, usize::MAX, &[], &[], &[], &[]).unwrap();
    assert_eq!(plan, RewriteFamilyPlan::default());
}

#[test]
fn sibling_binders_receive_distinct_names_without_renaming_unique_binders() {
    let mut f = Fixture::new();
    let mut sides = Vec::new();
    for selector in ["s", "t"] {
        let a = f.projection(selector, "a", &["x"]);
        let a = f.lambda("x", a);
        let b = f.projection(selector, "b", &["x"]);
        let b = f.lambda("x", b);
        sides.push(f.app("Pair", vec![a, b]));
    }
    let declarations = [family("a", 0, vec![0]), family("b", 1, vec![0])];
    let plan = plan_rewrite_families(&Reader(&f), sides[0], sides[1], &declarations, &[], &[], &[])
        .unwrap();
    assert_eq!(plan.binder_renames.len(), 2);
    assert_ne!(plan.binder_renames[0].name, plan.binder_renames[1].name);
    let generated: Vec<_> = plan
        .binder_renames
        .iter()
        .map(|x| x.name.as_str())
        .chain(
            plan.families
                .iter()
                .flat_map(|x| [x.source.as_str(), x.target.as_str()]),
        )
        .collect();
    let unique: std::collections::BTreeSet<_> = generated.iter().collect();
    assert_eq!(unique.len(), generated.len());
    for external in [&["x"][..], &[][..]] {
        let ambient = if external.is_empty() {
            vec![RewriteFamilyInput { name: "x", sort: 0, context_index: 8 }]
        } else {
            vec![]
        };
        let error = plan_rewrite_families(
            &Reader(&f),
            sides[0],
            sides[1],
            &declarations,
            &ambient,
            external,
            &[],
        )
        .unwrap_err();
        assert_eq!(
            problem(error),
            RewriteFamilyProblem::AmbiguousBinderReference { binder_index: 0 }
        );
    }
}

#[test]
fn unique_binder_keeps_context_and_premise_aliases() {
    let mut f = Fixture::new();
    let l = f.projection("s", "a", &["x"]);
    let r = f.projection("t", "a", &["x"]);
    let l = f.lambda("x", l);
    let r = f.lambda("x", r);
    let ambient = [RewriteFamilyInput { name: "x", sort: 0, context_index: 1 }];
    let plan =
        plan_rewrite_families(&Reader(&f), l, r, &[family("a", 0, vec![0])], &ambient, &["x"], &[])
            .unwrap();
    assert!(plan.binder_renames.is_empty());
}

#[test]
fn lexical_scope_restores_after_sibling_exit() {
    let mut f = Fixture::new();
    let mut sides = Vec::new();
    for selector in ["s", "t"] {
        let inner = f.projection(selector, "inside", &["x"]);
        let inner = f.lambda("x", inner);
        let outer = f.projection(selector, "outside", &["x"]);
        sides.push(f.app("Pair", vec![inner, outer]));
    }
    let declarations = [family("inside", 0, vec![0]), family("outside", 1, vec![3])];
    let ambient = [RewriteFamilyInput { name: "x", sort: 3, context_index: 2 }];
    let plan =
        plan_rewrite_families(&Reader(&f), sides[0], sides[1], &declarations, &ambient, &[], &[])
            .unwrap();
    assert_eq!(plan.families.len(), 2);
}

#[test]
fn scope_and_order_refusals_are_exact() {
    for (args, domains, expected) in [
        (vec![], vec![], RewriteFamilyProblem::MissingDependency),
        (vec!["escaped"], vec![0], RewriteFamilyProblem::EscapedArgument),
        (vec!["x"], vec![3], RewriteFamilyProblem::ArgumentSort),
        (vec!["x", "x"], vec![0, 0], RewriteFamilyProblem::RepeatedArgument),
        (vec!["x"], vec![], RewriteFamilyProblem::ArgumentArity),
    ] {
        let mut f = Fixture::new();
        let l = f.projection("s", "a", &args);
        let r = f.projection("t", "a", &args);
        let l = f.lambda("x", l);
        let r = f.lambda("x", r);
        let error =
            plan_rewrite_families(&Reader(&f), l, r, &[family("a", 0, domains)], &[], &[], &[])
                .unwrap_err();
        assert_eq!(problem(error), expected);
    }
    let mut f = Fixture::new();
    let l = f.projection("s", "a", &["x", "y"]);
    let r = f.projection("t", "a", &["y", "x"]);
    let inputs = [
        RewriteFamilyInput { name: "x", sort: 0, context_index: 1 },
        RewriteFamilyInput { name: "y", sort: 0, context_index: 2 },
    ];
    assert_eq!(
        problem(
            plan_rewrite_families(
                &Reader(&f),
                l,
                r,
                &[family("a", 0, vec![0, 0])],
                &inputs,
                &[],
                &[]
            )
            .unwrap_err()
        ),
        RewriteFamilyProblem::ProjectionMismatch
    );
}

#[test]
fn nearest_shadow_cannot_omit_an_outer_dependency() {
    let mut f = Fixture::new();
    let l = f.projection("s", "a", &["x"]);
    let r = f.projection("t", "a", &["x"]);
    let l = f.lambda("x", l);
    let r = f.lambda("x", r);
    let l = f.lambda("x", l);
    let r = f.lambda("x", r);
    assert_eq!(
        problem(
            plan_rewrite_families(&Reader(&f), l, r, &[family("a", 0, vec![0])], &[], &[], &[])
                .unwrap_err()
        ),
        RewriteFamilyProblem::MissingDependency
    );
}

#[test]
fn computational_contexts_expose_forbidden_holes_and_hidden_names() {
    let mut f = Fixture::new();
    let l = f.projection("s", "a", &[]);
    let r = f.projection("t", "a", &[]);
    let l = f.node(Kind::Computation(vec!["bound".into()]), vec![l]);
    let r = f.node(Kind::Computation(vec!["bound".into()]), vec![r]);
    let error = plan_rewrite_families(&Reader(&f), l, r, &[family("a", 0, vec![])], &[], &[], &[])
        .unwrap_err();
    assert!(
        matches!(error, RewriteFamilyError::Invalid { problem: RewriteFamilyProblem::ProjectionOutsideTypedContext, location: RewriteFamilyLocation::Pattern { path, .. }, .. } if path == vec![0])
    );

    let mut sides = Vec::new();
    for selector in ["s", "t"] {
        let hole = f.projection(selector, "a", &[]);
        let payload = f.var("ordinary");
        let payload = f.node(Kind::Computation(vec!["__mettail_rewrite_0".into()]), vec![payload]);
        sides.push(f.app("Pair", vec![hole, payload]));
    }
    let plan = plan_rewrite_families(
        &Reader(&f),
        sides[0],
        sides[1],
        &[family("a", 0, vec![])],
        &[],
        &[],
        &[],
    )
    .unwrap();
    assert_ne!(plan.families[0].source, "__mettail_rewrite_0");
    assert!(f
        .render_plan(sides[1], RewriteSide::Right, &plan)
        .contains("compute[__mettail_rewrite_0](ordinary)"));
}

#[test]
fn late_failure_does_not_publish_earlier_edits() {
    let mut f = Fixture::new();
    let mut sides = Vec::new();
    for selector in ["s", "t"] {
        let first = f.projection(selector, "a", &[]);
        let second = f.var(if selector == "s" { "before" } else { "after" });
        sides.push(f.app("Pair", vec![first, second]));
    }
    let before = f.render_plan(sides[0], RewriteSide::Left, &RewriteFamilyPlan::<()>::default());
    assert_eq!(
        problem(
            plan_rewrite_families(
                &Reader(&f),
                sides[0],
                sides[1],
                &[family("a", 0, vec![])],
                &[],
                &[],
                &[]
            )
            .unwrap_err()
        ),
        RewriteFamilyProblem::ContextMismatch
    );
    assert_eq!(
        f.render_plan(sides[0], RewriteSide::Left, &RewriteFamilyPlan::<()>::default()),
        before
    );
}

#[test]
fn roster_and_projection_polarity_are_checked() {
    let mut f = Fixture::new();
    let l = f.projection("s", "a", &[]);
    let r = f.projection("t", "a", &[]);
    let repeated_l = f.app("Pair", vec![l, l]);
    let repeated_r = f.app("Pair", vec![r, r]);
    assert_eq!(
        problem(
            plan_rewrite_families(
                &Reader(&f),
                repeated_l,
                repeated_r,
                &[family("a", 0, vec![])],
                &[],
                &[],
                &[]
            )
            .unwrap_err()
        ),
        RewriteFamilyProblem::RepeatedFamily
    );
    assert_eq!(
        problem(
            plan_rewrite_families(&Reader(&f), r, l, &[family("a", 0, vec![])], &[], &[], &[])
                .unwrap_err()
        ),
        RewriteFamilyProblem::ProjectionMismatch
    );
    assert_eq!(
        problem(
            plan_rewrite_families(
                &Reader(&f),
                l,
                r,
                &[family("a", 0, vec![]), family("b", 1, vec![])],
                &[],
                &[],
                &[]
            )
            .unwrap_err()
        ),
        RewriteFamilyProblem::MissingFamily
    );
    assert_eq!(
        problem(
            plan_rewrite_families(
                &Reader(&f),
                l,
                r,
                &[family("a", 0, vec![]), family("a", 1, vec![])],
                &[],
                &[],
                &[]
            )
            .unwrap_err()
        ),
        RewriteFamilyProblem::DuplicateDeclaration
    );
    assert_eq!(
        problem(
            plan_rewrite_families(&Reader(&f), l, r, &[family("a", 0, vec![99])], &[], &[], &[])
                .unwrap_err()
        ),
        RewriteFamilyProblem::UnknownSort
    );
    let raw = f.var("a");
    assert_eq!(
        problem(
            plan_rewrite_families(&Reader(&f), raw, raw, &[family("a", 0, vec![])], &[], &[], &[])
                .unwrap_err()
        ),
        RewriteFamilyProblem::FamilyAsValue
    );
}

proptest! {
    #[test]
    fn unknown_sort_edges_disable_every_descendant(above in 0usize..14, below in 0usize..14) {
        let mut f = Fixture::new();
        f.constructors.push(Constructor { name: "Nest".into(), domains: vec![0], result: 0 });
        let mut roots = Vec::new();
        for selector in ["s", "t"] {
            let mut node = f.projection(selector, "a", &[]);
            for _ in 0..below { node = f.app("Nest", vec![node]); }
            node = f.app("Nest", vec![node]);
            f.unknown_edges.insert((node, 0));
            for _ in 0..above { node = f.app("Nest", vec![node]); }
            roots.push(node);
        }
        let error = plan_rewrite_families(&Reader(&f), roots[0], roots[1], &[family("a", 0, vec![])], &[], &[], &[]).unwrap_err();
        match error {
            RewriteFamilyError::Invalid { problem: RewriteFamilyProblem::ProjectionOutsideTypedContext, location: RewriteFamilyLocation::Pattern { path, .. }, .. } => {
                prop_assert_eq!(path, vec![0; above + below + 1]);
            },
            other => prop_assert!(false, "unexpected error: {other:?}"),
        }
    }

    #[test]
    fn unknown_sibling_preserves_typed_holes_and_name_census(unknown_first in any::<bool>(), depth in 0usize..16) {
        let mut f = Fixture::new();
        f.constructors.push(Constructor { name: "Nest".into(), domains: vec![0], result: 0 });
        let mut roots = Vec::new();
        for selector in ["s", "t"] {
            let hole = f.projection(selector, "a", &[]);
            let mut unknown = f.var("__mettail_rewrite_0");
            for _ in 0..depth { unknown = f.app("Nest", vec![unknown]); }
            let children = if unknown_first { vec![unknown, hole] } else { vec![hole, unknown] };
            let root = f.app("Pair", children);
            f.unknown_edges.insert((root, if unknown_first { 0 } else { 1 }));
            roots.push(root);
        }
        let plan = plan_rewrite_families(&Reader(&f), roots[0], roots[1], &[family("a", 0, vec![])], &[], &[], &[]).unwrap();
        prop_assert_ne!(&plan.families[0].source, "__mettail_rewrite_0");
        prop_assert_ne!(&plan.families[0].target, "__mettail_rewrite_0");
        let mut unknown = "__mettail_rewrite_0".to_string();
        for _ in 0..depth { unknown = format!("(Nest {unknown})"); }
        let endpoint = &plan.families[0].target;
        let expected = if unknown_first { format!("(Pair {unknown} {endpoint})") } else { format!("(Pair {endpoint} {unknown})") };
        prop_assert_eq!(f.render_plan(roots[1], RewriteSide::Right, &plan), expected);
    }
}

#[test]
fn missing_and_present_child_sort_disagreement_is_refused() {
    let mut f = Fixture::new();
    let l = f.projection("s", "a", &[]);
    let r = f.projection("t", "a", &[]);
    let ordinary = f.var("v");
    let l = f.app("Pair", vec![l, ordinary]);
    let r = f.app("Pair", vec![r, ordinary]);
    f.unknown_edges.insert((l, 0));
    let error = plan_rewrite_families(&Reader(&f), l, r, &[family("a", 0, vec![])], &[], &[], &[])
        .unwrap_err();
    assert!(
        matches!(error, RewriteFamilyError::Invalid { problem: RewriteFamilyProblem::ContextMismatch, location: RewriteFamilyLocation::Pattern { path, .. }, .. } if path == vec![0])
    );
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct GraphToken(u32, u16);

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn named_families_preserve_four_context_shapes(
        graph in any::<u32>(), seed in any::<u16>(), context_index in 1usize..200,
    ) {
        for shape in 0..4 {
            let mut f = Fixture::new();
            let sibling = format!("sibling_{seed}");
            let binder = format!("bound_{seed}");
            let scope_sort = f.sorts.len();
            f.sorts.push(Sort::Arrow { domain: 3, body: 0 });
            let scope_name = format!("Scope_{seed}");
            f.constructors.push(Constructor { name: scope_name.clone(), domains: vec![scope_sort], result: 0 });
            let args = if shape < 2 { vec![] } else { vec![binder.as_str()] };
            let mut sides = Vec::new();
            for selector in ["s", "t"] {
                let hole = f.projection(selector, "family", &args);
                let root = match shape {
                    0 => { let other = f.var(&sibling); f.app("Pair", vec![hole, other]) },
                    1 => { let other = f.var(&sibling); f.app("Pair", vec![other, hole]) },
                    2 => f.lambda(&binder, hole),
                    _ => {
                        let bound = f.node(Kind::Bind(vec![binder.clone()]), vec![hole]);
                        f.app(&scope_name, vec![bound])
                    },
                };
                sides.push(root);
            }
            let declarations = [RewriteFamilyDeclaration {
                context_index, name: "family",
                domains: if shape < 2 { vec![] } else { vec![if shape == 2 { 0 } else { 3 }] },
                result: 0, graph: Some(GraphToken(graph, seed)),
            }];
            let ambient = [RewriteFamilyInput { context_index: context_index + 1, name: sibling.as_str(), sort: 0 }];
            let plan = plan_rewrite_families(&Reader(&f), sides[0], sides[1], &declarations, &ambient, &[], &[]).unwrap();
            let family = &plan.families[0];
            prop_assert_eq!(family.graph, Some(GraphToken(graph, seed)));
            prop_assert_eq!(family.context_index, context_index);
            let occurrence = if shape == 0 { 1 } else { 2 };
            let path = match shape { 0 => vec![0], 1 => vec![1], _ => vec![0, 0] };
            prop_assert_eq!(&family.source_location, &RewriteFamilyLocation::Pattern { side: RewriteSide::Left, occurrence, path: path.clone() });
            prop_assert_eq!(&family.target_location, &RewriteFamilyLocation::Pattern { side: RewriteSide::Right, occurrence, path });
            let introduced = BindingOrigin::Binder { left_occurrence: 1, right_occurrence: 1, binder_index: 0 };
            let mut scope = vec![BindingOrigin::Context { context_index: context_index + 1 }];
            let arguments = if shape < 2 { vec![] } else { scope.push(introduced); vec![introduced] };
            prop_assert_eq!(&family.scope, &scope);
            prop_assert_eq!(&family.arguments, &arguments);
            for (side, root, endpoint) in [(RewriteSide::Left, sides[0], &family.source), (RewriteSide::Right, sides[1], &family.target)] {
                let expected = match shape {
                    0 => format!("(Pair {endpoint} {sibling})"),
                    1 => format!("(Pair {sibling} {endpoint})"),
                    2 => format!("(Lam ^[{binder}].{endpoint})"),
                    _ => format!("({scope_name} ^[{binder}].{endpoint})"),
                };
                prop_assert_eq!(f.render_plan(root, side, &plan), expected);
            }
        }
    }

    #[test]
    fn named_family_arguments_preserve_order_and_shadowed_origins(
        depth in 1usize..12, reverse in any::<bool>(), graph in any::<u32>(),
    ) {
        let mut f = Fixture::new();
        let names: Vec<_> = (0..depth).map(|index| format!("bound_{index}")).collect();
        let mut args: Vec<_> = names.iter().map(String::as_str).collect();
        if reverse { args.reverse(); }
        let mut left = f.projection("s", "family", &args);
        let mut right = f.projection("t", "family", &args);
        for name in names.iter().rev() {
            left = f.lambda(name, left);
            right = f.lambda(name, right);
        }
        let declarations = [RewriteFamilyDeclaration {
            context_index: 17, name: "family", domains: vec![0; depth], result: 0,
            graph: Some(GraphToken(graph, 1)),
        }];
        let ambient = [RewriteFamilyInput { context_index: 91, name: names[depth - 1].as_str(), sort: 3 }];
        let plan = plan_rewrite_families(&Reader(&f), left, right, &declarations, &ambient, &[], &[]).unwrap();
        let binders: Vec<_> = (0..depth).map(|index| BindingOrigin::Binder {
            left_occurrence: 2 * index + 1, right_occurrence: 2 * index + 1, binder_index: 0,
        }).collect();
        let mut scope = vec![BindingOrigin::Context { context_index: 91 }];
        scope.extend_from_slice(&binders);
        let mut expected = binders;
        if reverse { expected.reverse(); }
        prop_assert_eq!(&plan.families[0].scope, &scope);
        prop_assert_eq!(&plan.families[0].arguments, &expected);
        prop_assert_eq!(&plan.families[0].source_location, &RewriteFamilyLocation::Pattern {
            side: RewriteSide::Left, occurrence: 2 * depth, path: vec![0; 2 * depth],
        });
        prop_assert!(plan.families[0].arguments.iter().all(|origin| matches!(origin, BindingOrigin::Binder { .. })), "all arguments must select local binders");
    }

    #[test]
    fn named_family_roster_preserves_graphs_and_source_order(
        count in 2usize..12, reverse in any::<bool>(), graph in any::<u32>(),
    ) {
        let mut f = Fixture::new();
        let names: Vec<_> = (0..count).map(|index| format!("family_{index}")).collect();
        let mut declarations: Vec<_> = names.iter().enumerate().map(|(index, name)| RewriteFamilyDeclaration {
            context_index: 3 * index + 1, name: name.as_str(), domains: vec![], result: 0,
            graph: if index == 0 { None } else { Some(GraphToken(graph, index as u16)) },
        }).collect();
        if reverse { declarations.reverse(); }
        let mut sides = Vec::new();
        for selector in ["s", "t"] {
            let children = names.iter().map(|name| f.projection(selector, name, &[])).collect();
            let collection = f.node(Kind::Collection, children);
            sides.push(f.app("Pack", vec![collection]));
        }
        let plan = plan_rewrite_families(&Reader(&f), sides[0], sides[1], &declarations, &[], &[], &[]).unwrap();
        for (family, declaration) in plan.families.iter().zip(&declarations) {
            let index = (declaration.context_index - 1) / 3;
            prop_assert_eq!(family.context_index, declaration.context_index);
            prop_assert_eq!(family.graph, declaration.graph);
            prop_assert!(family.scope.is_empty());
            prop_assert!(family.arguments.is_empty());
            prop_assert_eq!(&family.source_location, &RewriteFamilyLocation::Pattern {
                side: RewriteSide::Left, occurrence: 2 + 2 * index, path: vec![0, index],
            });
            prop_assert_eq!(&family.target_location, &RewriteFamilyLocation::Pattern {
                side: RewriteSide::Right, occurrence: 2 + 2 * index, path: vec![0, index],
            });
        }
    }

    #[test]
    fn repeated_binder_names_keep_distinct_source_coordinates(count in 2usize..10, graph in any::<u32>()) {
        let mut f = Fixture::new();
        let names: Vec<_> = (0..count).map(|index| format!("family_{index}")).collect();
        let declarations: Vec<_> = names.iter().enumerate().map(|(index, name)| RewriteFamilyDeclaration {
            context_index: index, name: name.as_str(), domains: vec![0], result: 0,
            graph: Some(GraphToken(graph, index as u16)),
        }).collect();
        let mut sides = Vec::new();
        for selector in ["s", "t"] {
            let children = names.iter().map(|name| {
                let hole = f.projection(selector, name, &["x"]);
                f.lambda("x", hole)
            }).collect();
            let collection = f.node(Kind::Collection, children);
            sides.push(f.app("Pack", vec![collection]));
        }
        let plan = plan_rewrite_families(&Reader(&f), sides[0], sides[1], &declarations, &[], &[], &[]).unwrap();
        prop_assert_eq!(plan.binder_renames.len(), count);
        for (index, family) in plan.families.iter().enumerate() {
            let origin = BindingOrigin::Binder { left_occurrence: 3 + 5 * index, right_occurrence: 3 + 5 * index, binder_index: 0 };
            prop_assert_eq!(&family.arguments, &[origin]);
            prop_assert_eq!(&family.scope, &[origin]);
            prop_assert_eq!(plan.binder_renames[index].left_occurrence, 3 + 5 * index);
        }
    }

    #[test]
    fn duplicate_context_positions_refuse_all_roster_collisions(context_index in 0usize..100) {
        for collision in 0..3 {
            let mut f = Fixture::new();
            let mut sides = Vec::new();
            for selector in ["s", "t"] {
                let a = f.projection(selector, "a", &[]);
                let b = f.projection(selector, "b", &[]);
                sides.push(f.app("Pair", vec![a, b]));
            }
            let declarations = [
                RewriteFamilyDeclaration { context_index, name: "a", domains: vec![], result: 0, graph: Some(GraphToken(10, 0)) },
                RewriteFamilyDeclaration { context_index: context_index + usize::from(collision != 0), name: "b", domains: vec![], result: 0, graph: Some(GraphToken(11, 0)) },
            ];
            let ambient = [
                RewriteFamilyInput { context_index: context_index + 2, name: "p", sort: 0 },
                RewriteFamilyInput { context_index: context_index + if collision == 1 { 2 } else if collision == 2 { 0 } else { 3 }, name: "q", sort: 0 },
            ];
            let error = plan_rewrite_families(&Reader(&f), sides[0], sides[1], &declarations, &ambient, &[], &[]).unwrap_err();
            prop_assert_eq!(problem(error), RewriteFamilyProblem::DuplicateDeclaration);
        }
    }

    #[test]
    fn named_family_refuses_wrong_child_and_escaped_dependencies(graph in any::<u32>(), seed in any::<u16>()) {
        for failure in 0..4 {
            let mut f = Fixture::new();
            let binder = format!("bound_{seed}");
            let domain = if failure == 2 || failure == 0 { vec![] } else { vec![0] };
            let args = if failure == 2 || failure == 0 { vec![] } else if failure == 1 { vec!["escaped"] } else { vec![binder.as_str()] };
            let left_hole = f.projection("s", "family", &args);
            let right_hole = f.projection("t", "family", if failure == 3 { &["escaped"] } else { &args });
            let (left, right) = if failure == 0 {
                let ls = f.var("sibling"); let rs = f.var("sibling");
                (f.app("Pair", vec![left_hole, ls]), f.app("Pair", vec![rs, right_hole]))
            } else {
                (f.lambda(&binder, left_hole), f.lambda(&binder, right_hole))
            };
            let declarations = [RewriteFamilyDeclaration { context_index: 9, name: "family", domains: domain, result: 0, graph: Some(GraphToken(graph, seed)) }];
            let error = plan_rewrite_families(&Reader(&f), left, right, &declarations, &[], &[], &[]).unwrap_err();
            let expected = match failure {
                0 => RewriteFamilyProblem::ProjectionMismatch,
                2 => RewriteFamilyProblem::MissingDependency,
                _ => RewriteFamilyProblem::EscapedArgument,
            };
            prop_assert_eq!(problem(error), expected);
        }
    }
}

impl binding_roles::RewriteBindingReader for Reader<'_> {
    fn child_binds(&self, node: usize, _: usize) -> Result<bool, Self::Error> {
        Ok(!matches!(&self.0.nodes[node].kind, Kind::Computation(_)))
    }

    fn child_binder_count(&self, node: usize, _: usize) -> usize {
        match &self.0.nodes[node].kind {
            Kind::Bind(names) => names.len(),
            _ => 0,
        }
    }

    fn child_binder_at(&self, node: usize, _: usize, binder: usize) -> Option<Self::Name> {
        self.binder_at(node, binder)
    }

    fn payload_role(&self, _: usize, _: usize) -> Result<binding_roles::PayloadRole, Self::Error> {
        Ok(binding_roles::PayloadRole::Reference)
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn classified_named_family_preserves_multiple_binder_positions(
        count in 1usize..12, reverse in any::<bool>(), graph in any::<u32>(), seed in any::<u16>(),
    ) {
        use binding_roles::{classify_rewrite_bindings, BindingDeclaration, BindingRole, BindingType};
        let mut f = Fixture::new();
        let names: Vec<_> = (0..count).map(|index| format!("bound_{seed}_{index}")).collect();
        let mut args: Vec<_> = names.iter().map(String::as_str).collect();
        if reverse { args.reverse(); }
        let mut sides = Vec::new();
        for selector in ["s", "t"] {
            let projection = f.projection(selector, "family", &args);
            let binding = f.node(Kind::Bind(names.clone()), vec![projection]);
            let lambda = f.app("Lam", vec![binding]);
            let sibling = f.var("sibling");
            sides.push(f.app("Pair", vec![lambda, sibling]));
        }
        let graph = GraphToken(graph, seed);
        let original = [
            BindingDeclaration { context_index: 41, name: "family", original_type: (count, Some(graph)), binding_type: BindingType::NamedGraph(graph) },
            BindingDeclaration { context_index: 7, name: "sibling", original_type: (0, None), binding_type: BindingType::Ordinary },
        ];
        let classified = classify_rewrite_bindings(&Reader(&f), sides[0], sides[1], &original, &[]).unwrap();
        prop_assert_eq!(classified[0].declaration, original[0]);
        prop_assert_eq!(classified[1].role, BindingRole::OrdinaryValue);
        let BindingRole::EndpointFamily { graph: selected } = classified[0].role else {
            return Err(TestCaseError::fail("expected endpoint family"));
        };
        let declarations = [RewriteFamilyDeclaration {
            context_index: classified[0].declaration.context_index,
            name: classified[0].declaration.name,
            domains: vec![0; count], result: 0, graph: selected,
        }];
        let ambient = [RewriteFamilyInput { context_index: 7, name: "sibling", sort: 0 }];
        let plan = plan_rewrite_families(&Reader(&f), sides[0], sides[1], &declarations, &ambient, &[], &[]).unwrap();
        let family = &plan.families[0];
        let binders: Vec<_> = (0..count).map(|binder_index| BindingOrigin::Binder {
            left_occurrence: 2, right_occurrence: 2, binder_index,
        }).collect();
        let mut expected_scope = vec![BindingOrigin::Context { context_index: 7 }];
        expected_scope.extend_from_slice(&binders);
        let mut arguments = binders;
        if reverse { arguments.reverse(); }
        prop_assert_eq!(family.graph, Some(graph));
        prop_assert_eq!(&family.scope, &expected_scope);
        prop_assert_eq!(&family.arguments, &arguments);
        prop_assert_eq!(family.context_index, original[0].context_index);
        prop_assert_eq!(&family.source_location, &RewriteFamilyLocation::Pattern {
            side: RewriteSide::Left, occurrence: 3, path: vec![0, 0, 0],
        });
    }
}
