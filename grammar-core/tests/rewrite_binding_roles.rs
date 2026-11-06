use mettail_grammar_core::rewrite_family::binding_roles::*;
use mettail_grammar_core::rewrite_family::*;
use proptest::prelude::*;

#[derive(Clone)]
enum Kind {
    Variable(String),
    Application(String),
    Context,
}

struct Edge {
    node: usize,
    matching: bool,
    binders: Vec<String>,
}

struct Node {
    kind: Kind,
    children: Vec<Edge>,
    payloads: Vec<(String, PayloadRole)>,
}

#[derive(Default)]
struct Fixture {
    nodes: Vec<Node>,
    failure: Option<usize>,
}

impl Fixture {
    fn node(&mut self, kind: Kind, children: Vec<usize>, matching: bool) -> usize {
        let index = self.nodes.len();
        self.nodes.push(Node {
            kind,
            children: children
                .into_iter()
                .map(|node| Edge { node, matching, binders: vec![] })
                .collect(),
            payloads: vec![],
        });
        index
    }

    fn variable(&mut self, name: &str) -> usize {
        self.node(Kind::Variable(name.into()), vec![], true)
    }

    fn context(&mut self, children: Vec<usize>) -> usize {
        self.node(Kind::Context, children, true)
    }

    fn application(&mut self, name: &str, children: Vec<usize>) -> usize {
        self.node(Kind::Application(name.into()), children, false)
    }

    fn projection(&mut self, selector: &str, name: &str, arguments: usize) -> usize {
        let args = (0..arguments).map(|_| self.context(vec![])).collect();
        let call = self.application(name, args);
        self.application(selector, vec![call])
    }
}

impl<'a> RewriteFamilyReader for &'a Fixture {
    type Node = usize;
    type Name = &'a str;
    type Sort = ();
    type Error = &'static str;

    fn kind(&self, node: usize) -> Result<RewritePatternKind<&'a str>, Self::Error> {
        if self.failure == Some(node) {
            return Err("reader failure");
        }
        Ok(match &self.nodes[node].kind {
            Kind::Variable(name) => RewritePatternKind::Variable(name),
            Kind::Application(name) => RewritePatternKind::Application(name),
            Kind::Context => RewritePatternKind::Context,
        })
    }
    fn child_count(&self, node: usize) -> usize {
        self.nodes[node].children.len()
    }
    fn child_at(&self, node: usize, index: usize) -> Option<usize> {
        self.nodes[node].children.get(index).map(|edge| edge.node)
    }
    fn binder_at(&self, _: usize, _: usize) -> Option<&'a str> {
        None
    }
    fn variable_count(&self, node: usize) -> usize {
        self.nodes[node].payloads.len()
    }
    fn variable_at(&self, node: usize, index: usize) -> Option<&'a str> {
        self.nodes[node]
            .payloads
            .get(index)
            .map(|(name, _)| name.as_str())
    }
    fn same_header(&self, left: usize, right: usize) -> Result<bool, Self::Error> {
        Ok(self.kind(left)? == self.kind(right)?)
    }
    fn same_name(&self, left: &'a str, right: &'a str) -> bool {
        left == right
    }
    fn name_is(&self, name: &'a str, spelling: &str) -> bool {
        name == spelling
    }
    fn same_sort(&self, _: (), _: ()) -> bool {
        true
    }
    fn valid_sort(&self, _: ()) -> Result<bool, Self::Error> {
        Ok(true)
    }
    fn node_sort(&self, _: usize, _: Option<()>) -> Result<Option<()>, Self::Error> {
        Ok(Some(()))
    }
    fn child_sort(&self, _: usize, _: Option<()>, _: usize) -> Result<Option<()>, Self::Error> {
        Ok(Some(()))
    }
    fn abstraction_sorts(&self, _: (), _: usize) -> Result<((), ()), Self::Error> {
        Ok(((), ()))
    }
}

impl RewriteBindingReader for &Fixture {
    fn child_binds(&self, node: usize, index: usize) -> Result<bool, Self::Error> {
        Ok(self.nodes[node].children[index].matching)
    }
    fn child_binder_count(&self, node: usize, index: usize) -> usize {
        self.nodes[node].children[index].binders.len()
    }
    fn child_binder_at(&self, node: usize, child: usize, binder: usize) -> Option<Self::Name> {
        self.nodes[node].children[child]
            .binders
            .get(binder)
            .map(String::as_str)
    }
    fn payload_role(&self, node: usize, index: usize) -> Result<PayloadRole, Self::Error> {
        Ok(self.nodes[node].payloads[index].1)
    }
}

fn declaration(name: &str, graph: u32) -> BindingDeclaration<&str, &str, u32> {
    BindingDeclaration {
        context_index: 17,
        name,
        original_type: "[Name -> R]",
        binding_type: BindingType::NamedGraph(graph),
    }
}

fn problem(error: RewriteFamilyError<&str>) -> RewriteFamilyProblem {
    let RewriteFamilyError::Invalid { problem, .. } = error else {
        panic!("expected role refusal");
    };
    problem
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn stored_values_preserve_arbitrary_uses_and_full_type(graph in any::<u32>(), count in 1usize..12, arity in 0usize..6) {
        let mut f = Fixture::default();
        let value = f.variable("r");
        let mut children = vec![value];
        for _ in 0..count { children.push(f.projection("s", "r", arity)); }
        let left = f.context(children);
        let mut children = Vec::new();
        for _ in 0..count { children.push(f.projection("t", "r", arity)); }
        children.push(f.application("r", vec![]));
        children.push(f.variable("r"));
        let right = f.context(children);
        let original = declaration("r", graph);
        let result = classify_rewrite_bindings(&&f, left, right, &[original], &["r"]).unwrap();
        prop_assert_eq!(result[0].declaration, original);
        prop_assert_eq!(result[0].role, BindingRole::OrdinaryValue);
        prop_assert_eq!(result[0].uses.len(), count * 2 + 4);
        prop_assert_eq!(result[0].uses[0].kind, BindingUseKind::Matched);
        prop_assert_eq!(result[0].uses.last().unwrap().location, BindingUseLocation::External(0));
        prop_assert_eq!(result[0].uses.iter().filter(|u| u.kind == BindingUseKind::SourceProjection).count(), count);
        prop_assert_eq!(result[0].uses.iter().filter(|u| u.kind == BindingUseKind::TargetProjection).count(), count);
    }

    #[test]
    fn endpoint_families_preserve_graph_and_duplicate_coordinates(graph in any::<u32>(), count in 1usize..12, arity in 0usize..6, legacy in any::<bool>()) {
        let mut f = Fixture::default();
        let children = (0..count).map(|_| f.projection("s", "r", arity)).collect();
        let left = f.context(children);
        let right = f.projection("t", "r", arity);
        let mut original = declaration("r", graph);
        if legacy { original.binding_type = BindingType::LegacyFamily; }
        let result = classify_rewrite_bindings(&&f, left, right, &[original], &[]).unwrap();
        prop_assert_eq!(result[0].declaration, original);
        prop_assert_eq!(result[0].role, BindingRole::EndpointFamily { graph: if legacy { None } else { Some(graph) } });
        prop_assert_eq!(result[0].uses.len(), count + 1);
        for index in 0..count {
            prop_assert_eq!(result[0].uses[index].location, BindingUseLocation::Pattern { side: RewriteSide::Left, occurrence: 2 + index * (arity + 2), payload: None });
        }
        prop_assert_eq!(result[0].uses[count].location, BindingUseLocation::Pattern { side: RewriteSide::Right, occurrence: 1, payload: None });
    }

    #[test]
    fn context_only_escape_never_falls_back(graph in any::<u32>(), escape in 0u8..3, legacy in any::<bool>()) {
        let mut f = Fixture::default();
        let left = f.projection("s", "r", 0);
        let target = f.projection("t", "r", 0);
        let mut children = vec![target];
        let external = if escape == 2 { vec!["r"] } else { vec![] };
        if escape == 0 { children.push(f.variable("r")); }
        if escape == 1 { children.push(f.application("r", vec![])); }
        let right = f.context(children);
        let mut original = declaration("r", graph);
        if legacy { original.binding_type = BindingType::LegacyFamily; }
        prop_assert_eq!(problem(classify_rewrite_bindings(&&f, left, right, &[original], &external).unwrap_err()), RewriteFamilyProblem::FamilyAsValue);
    }

    #[test]
    fn lexical_scope_is_limited_to_the_selected_child(salt in any::<u16>(), repetitions in 1usize..12) {
        let name = format!("v{salt}");
        let mut f = Fixture::default();
        let free = f.variable(&name);
        let children = (0..repetitions).map(|_| f.variable(&name)).collect();
        let body = f.context(children);
        let map = f.context(vec![free, body]);
        f.nodes[map].payloads.push((name.clone(), PayloadRole::Binder));
        f.nodes[map].children[1].binders.push(name.clone());
        let right = f.context(vec![]);
        let result = classify_rewrite_bindings(&&f, map, right, &[declaration(&name, 4)], &[]).unwrap();
        prop_assert_eq!(result[0].role, BindingRole::OrdinaryValue);
        prop_assert_eq!(&result[0].uses, &vec![BindingUse { kind: BindingUseKind::Matched, location: BindingUseLocation::Pattern { side: RewriteSide::Left, occurrence: 1, payload: None } }]);
    }

    #[test]
    fn payload_roles_distinguish_rest_bindings_and_references(graph in any::<u32>(), index in 0usize..8) {
        let mut f = Fixture::default();
        let left = f.context(vec![]);
        for _ in 0..index { f.nodes[left].payloads.push(("other".into(), PayloadRole::Reference)); }
        f.nodes[left].payloads.push(("r".into(), PayloadRole::Match));
        let right = f.variable("r");
        let result = classify_rewrite_bindings(&&f, left, right, &[declaration("r", graph)], &[]).unwrap();
        prop_assert_eq!(result[0].uses[0].location, BindingUseLocation::Pattern { side: RewriteSide::Left, occurrence: 0, payload: Some(index) });
        prop_assert_eq!(result[0].role, BindingRole::OrdinaryValue);
        f.nodes[left].payloads[index].1 = PayloadRole::Reference;
        prop_assert_eq!(problem(classify_rewrite_bindings(&&f, left, right, &[declaration("r", graph)], &[]).unwrap_err()), RewriteFamilyProblem::FamilyAsValue);
    }

    #[test]
    fn source_coordinates_count_unrelated_nodes(prefix in 0usize..64, suffix in 0usize..64) {
        let mut f = Fixture::default();
        let mut children = (0..prefix).map(|_| f.variable("unrelated")).collect::<Vec<_>>();
        children.push(f.variable("r"));
        children.extend((0..suffix).map(|_| f.variable("unrelated")));
        let left = f.context(children);
        let right = f.context(vec![]);
        let result = classify_rewrite_bindings(&&f, left, right, &[declaration("r", 7)], &[]).unwrap();
        prop_assert_eq!(result[0].uses[0].location, BindingUseLocation::Pattern { side: RewriteSide::Left, occurrence: prefix + 1, payload: None });
        prop_assert_eq!(result[0].uses.len(), 1);
    }
}

#[test]
fn computed_heads_and_arguments_do_not_create_binding_origins() {
    let mut f = Fixture::default();
    let argument = f.variable("r");
    let left = f.application("function", vec![argument]);
    let right = f.variable("r");
    assert_eq!(
        problem(
            classify_rewrite_bindings(&&f, left, right, &[declaration("r", 4)], &[]).unwrap_err()
        ),
        RewriteFamilyProblem::FamilyAsValue
    );
    f.nodes[left].children[0].matching = true;
    assert_eq!(
        classify_rewrite_bindings(&&f, left, right, &[declaration("r", 4)], &[]).unwrap()[0].role,
        BindingRole::OrdinaryValue
    );
    let left = f.application("r", vec![]);
    assert_eq!(
        problem(
            classify_rewrite_bindings(&&f, left, right, &[declaration("r", 4)], &[]).unwrap_err()
        ),
        RewriteFamilyProblem::FamilyAsValue
    );
}

#[test]
fn legacy_storage_missing_families_and_duplicate_declarations_are_refused() {
    let mut f = Fixture::default();
    let left = f.variable("r");
    let right = f.context(vec![]);
    let mut original = declaration("r", 4);
    original.binding_type = BindingType::LegacyFamily;
    assert_eq!(
        problem(classify_rewrite_bindings(&&f, left, right, &[original], &[]).unwrap_err()),
        RewriteFamilyProblem::FamilyAsValue
    );
    assert_eq!(
        problem(classify_rewrite_bindings(&&f, right, right, &[original], &[]).unwrap_err()),
        RewriteFamilyProblem::MissingFamily
    );
    for same_name in [false, true] {
        let mut duplicate = original;
        if same_name {
            duplicate.context_index += 1;
        } else {
            duplicate.name = "different";
        }
        assert_eq!(
            problem(
                classify_rewrite_bindings(&&f, left, right, &[original, duplicate], &[])
                    .unwrap_err()
            ),
            RewriteFamilyProblem::DuplicateDeclaration
        );
    }
}

#[test]
fn structural_graph_types_remain_ordinary_and_keep_their_raw_type() {
    let mut f = Fixture::default();
    let left = f.context(vec![]);
    let right = f.variable("r");
    for ty in ["Vec(R)", "[R -> Name]", "HashMap(Name, R)"] {
        let original = BindingDeclaration {
            context_index: 5,
            name: "r",
            original_type: ty,
            binding_type: BindingType::<u32>::Ordinary,
        };
        let result = classify_rewrite_bindings(&&f, left, right, &[original], &[]).unwrap();
        assert_eq!(result[0].declaration, original);
        assert_eq!(result[0].role, BindingRole::OrdinaryValue);
    }
}

#[test]
fn reader_errors_publish_no_partial_classification() {
    let mut f = Fixture::default();
    let left = f.variable("r");
    let right = f.variable("r");
    f.failure = Some(right);
    assert_eq!(
        classify_rewrite_bindings(&&f, left, right, &[declaration("r", 4)], &[]),
        Err(RewriteFamilyError::Reader("reader failure"))
    );
}

#[test]
fn deep_census_and_drop_use_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut f = Fixture::default();
            let mut left = f.variable("r");
            for _ in 0..20_000 {
                left = f.context(vec![left]);
            }
            let right = f.context(vec![]);
            let result =
                classify_rewrite_bindings(&&f, left, right, &[declaration("r", 4)], &[]).unwrap();
            assert_eq!(
                result[0].uses[0].location,
                BindingUseLocation::Pattern {
                    side: RewriteSide::Left,
                    occurrence: 20_000,
                    payload: None
                }
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
