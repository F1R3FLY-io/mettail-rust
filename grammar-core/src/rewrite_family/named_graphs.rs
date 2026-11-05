use crate::CanonicalValue;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RewriteGraphDeclaration<'a> {
    pub name: &'a str,
    pub endpoint: &'a str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResolvedRewriteGraph<'a> {
    pub declaration: RewriteGraphDeclaration<'a>,
    pub root: &'a str,
    pub level: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RewriteGraphError {
    DuplicateOrdinary { first: usize, second: usize },
    DuplicateGraph { first: usize, second: usize },
    NamespaceCollision { ordinary: usize, graph: usize },
    MissingParent { graph: usize },
    Cycle { graph: usize },
    ConflictingRoots { graph: usize },
    UnknownType,
    MissingAlias,
    AmbiguousAlias,
    StructuralAliasOperand,
    InvalidType,
    Allocation,
    CounterOverflow,
}

#[derive(Debug)]
pub struct RewriteGraphRegistry<'a> {
    ordinary: &'a [&'a str],
    graphs: Vec<ResolvedRewriteGraph<'a>>,
}

impl<'a> RewriteGraphRegistry<'a> {
    pub fn admit(
        ordinary: &'a [&'a str],
        declarations: &[RewriteGraphDeclaration<'a>],
    ) -> Result<Self, RewriteGraphError> {
        for (second, name) in ordinary.iter().enumerate() {
            if let Some(first) = ordinary[..second].iter().position(|other| other == name) {
                return Err(RewriteGraphError::DuplicateOrdinary { first, second });
            }
        }
        for (second, declaration) in declarations.iter().enumerate() {
            if let Some(first) = declarations[..second]
                .iter()
                .position(|other| other.name == declaration.name)
            {
                return Err(RewriteGraphError::DuplicateGraph { first, second });
            }
            if let Some(ordinary) = ordinary.iter().position(|name| *name == declaration.name) {
                return Err(RewriteGraphError::NamespaceCollision { ordinary, graph: second });
            }
        }
        let bound = declarations
            .len()
            .checked_add(1)
            .ok_or(RewriteGraphError::CounterOverflow)?;
        let mut graphs = Vec::new();
        graphs
            .try_reserve_exact(declarations.len())
            .map_err(|_| RewriteGraphError::Allocation)?;
        let mut common_root = None;
        for (graph, declaration) in declarations.iter().enumerate() {
            let mut name = declaration.name;
            let mut level = 0usize;
            let mut resolved = None;
            for _ in 0..bound {
                if ordinary.contains(&name) {
                    resolved = Some((name, level));
                    break;
                }
                let parent = declarations
                    .iter()
                    .find(|item| item.name == name)
                    .ok_or(RewriteGraphError::MissingParent { graph })?;
                name = parent.endpoint;
                level = level
                    .checked_add(1)
                    .ok_or(RewriteGraphError::CounterOverflow)?;
            }
            let (root, level) = resolved.ok_or(RewriteGraphError::Cycle { graph })?;
            if common_root.is_some_and(|expected| expected != root) {
                return Err(RewriteGraphError::ConflictingRoots { graph });
            }
            common_root = Some(root);
            graphs.push(ResolvedRewriteGraph { declaration: *declaration, root, level });
        }
        Ok(Self { ordinary, graphs })
    }

    pub fn graphs(&self) -> &[ResolvedRewriteGraph<'a>] {
        &self.graphs
    }

    pub fn root(&self) -> Option<&'a str> {
        self.graphs.first().map(|graph| graph.root)
    }

    pub fn graph(&self, name: &str) -> Option<ResolvedRewriteGraph<'a>> {
        self.graphs
            .iter()
            .find(|graph| graph.declaration.name == name)
            .copied()
    }

    pub fn resolve_alias(&self, endpoint: &str) -> Result<&'a str, RewriteGraphError> {
        let mut selected = None;
        for graph in &self.graphs {
            if graph.declaration.endpoint == endpoint {
                if selected.is_some() {
                    return Err(RewriteGraphError::AmbiguousAlias);
                }
                selected = Some(graph.declaration.name);
            }
        }
        selected.ok_or(RewriteGraphError::MissingAlias)
    }

    pub fn normalize_type(
        &self,
        input: &CanonicalValue,
    ) -> Result<CanonicalValue, RewriteGraphError> {
        enum Task<'a> {
            Visit(&'a CanonicalValue),
            Structure(&'a str, usize),
            Alias,
        }

        let mut count = 0usize;
        let mut pending = Vec::new();
        push(&mut pending, input)?;
        while let Some(value) = pending.pop() {
            count = count
                .checked_add(1)
                .ok_or(RewriteGraphError::CounterOverflow)?;
            if !matches!(value, CanonicalValue::String(_)) {
                let (_, children) = type_children(value)?;
                count = count
                    .checked_add(1)
                    .ok_or(RewriteGraphError::CounterOverflow)?;
                for child in children.iter().rev() {
                    push(&mut pending, child)?;
                }
            }
        }

        let mut output = TypeOutput { values: Vec::new() };
        output
            .values
            .try_reserve_exact(count)
            .map_err(|_| RewriteGraphError::Allocation)?;
        let mut tasks = Vec::new();
        push(&mut tasks, Task::Visit(input))?;
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit(CanonicalValue::String(name)) => {
                    if !self.ordinary.contains(&name.as_str()) && self.graph(name).is_none() {
                        return Err(RewriteGraphError::UnknownType);
                    }
                    output.values.push(CanonicalValue::String(copy_text(name)?));
                },
                Task::Visit(value) => {
                    let (tag, children) = type_children(value)?;
                    push(
                        &mut tasks,
                        if tag == "rewrite" {
                            Task::Alias
                        } else {
                            Task::Structure(tag, children.len())
                        },
                    )?;
                    for child in children.iter().rev() {
                        push(&mut tasks, Task::Visit(child))?;
                    }
                },
                Task::Alias => {
                    let Some(CanonicalValue::String(endpoint)) = output.values.last() else {
                        return Err(RewriteGraphError::StructuralAliasOperand);
                    };
                    let name = copy_text(self.resolve_alias(endpoint)?)?;
                    output.values.pop();
                    output.values.push(CanonicalValue::String(name));
                },
                Task::Structure(tag, arity) => {
                    let mut children = Vec::new();
                    children
                        .try_reserve_exact(arity + 1)
                        .map_err(|_| RewriteGraphError::Allocation)?;
                    children.push(CanonicalValue::String(copy_text(tag)?));
                    let start = output
                        .values
                        .len()
                        .checked_sub(arity)
                        .ok_or(RewriteGraphError::InvalidType)?;
                    children.extend(output.values.drain(start..));
                    output.values.push(CanonicalValue::List(children));
                },
            }
        }
        if output.values.len() != 1 {
            return Err(RewriteGraphError::InvalidType);
        }
        output.values.pop().ok_or(RewriteGraphError::InvalidType)
    }
}

fn type_children(value: &CanonicalValue) -> Result<(&str, &[CanonicalValue]), RewriteGraphError> {
    let CanonicalValue::List(values) = value else {
        return Err(RewriteGraphError::InvalidType);
    };
    let Some(CanonicalValue::String(tag)) = values.first() else {
        return Err(RewriteGraphError::InvalidType);
    };
    let arity = match tag.as_str() {
        "arrow" | "map" | "pathmap" => 2,
        "multi" | "vec" | "bag" | "set" | "rewrite" => 1,
        _ => return Err(RewriteGraphError::InvalidType),
    };
    if values.len() != arity + 1 {
        return Err(RewriteGraphError::InvalidType);
    }
    Ok((tag, &values[1..]))
}

fn push<T>(values: &mut Vec<T>, value: T) -> Result<(), RewriteGraphError> {
    values
        .try_reserve(1)
        .map_err(|_| RewriteGraphError::Allocation)?;
    values.push(value);
    Ok(())
}

fn copy_text(value: &str) -> Result<String, RewriteGraphError> {
    let mut result = String::new();
    result
        .try_reserve_exact(value.len())
        .map_err(|_| RewriteGraphError::Allocation)?;
    result.push_str(value);
    Ok(result)
}

struct TypeOutput {
    values: Vec<CanonicalValue>,
}

impl Drop for TypeOutput {
    fn drop(&mut self) {
        while let Some(value) = self.values.pop() {
            if let CanonicalValue::List(mut children) = value {
                self.values.append(&mut children);
            }
        }
    }
}
