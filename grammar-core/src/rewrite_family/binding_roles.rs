use super::{
    increment, push, RewriteFamilyError, RewriteFamilyLocation, RewriteFamilyProblem,
    RewriteFamilyReader, RewritePatternKind, RewriteSide,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindingType<G> {
    Ordinary,
    NamedGraph(G),
    LegacyFamily,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BindingDeclaration<N, T, G> {
    pub context_index: usize,
    pub name: N,
    pub original_type: T,
    pub binding_type: BindingType<G>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum BindingRole<G> {
    OrdinaryValue,
    EndpointFamily { graph: Option<G> },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindingUseKind {
    Matched,
    Value,
    Application,
    SourceProjection,
    TargetProjection,
}

impl BindingUseKind {
    fn endpoint(self) -> bool {
        matches!(self, Self::SourceProjection | Self::TargetProjection)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindingUseLocation {
    Pattern {
        side: RewriteSide,
        occurrence: usize,
        payload: Option<usize>,
    },
    External(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BindingUse {
    pub kind: BindingUseKind,
    pub location: BindingUseLocation,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PayloadRole {
    Match,
    Reference,
    Binder,
}

pub trait RewriteBindingReader: RewriteFamilyReader {
    fn child_binds(&self, node: Self::Node, index: usize) -> Result<bool, Self::Error>;
    fn child_binder_count(&self, node: Self::Node, index: usize) -> usize;
    fn child_binder_at(&self, node: Self::Node, child: usize, binder: usize) -> Option<Self::Name>;
    fn payload_role(&self, node: Self::Node, index: usize) -> Result<PayloadRole, Self::Error>;
}

#[derive(Debug, PartialEq, Eq)]
pub struct ClassifiedBinding<N, T, G> {
    pub declaration: BindingDeclaration<N, T, G>,
    pub role: BindingRole<G>,
    pub uses: Vec<BindingUse>,
}

enum Frame<N> {
    Visit {
        node: N,
        matching: bool,
        projection: Option<BindingUseKind>,
    },
    Children {
        node: N,
        matching: bool,
        projection: Option<BindingUseKind>,
        next: usize,
    },
    Leave(usize),
}

fn declaration_index<R: RewriteBindingReader, T, G>(
    reader: &R,
    declarations: &[BindingDeclaration<R::Name, T, G>],
    scope: &[R::Name],
    name: R::Name,
) -> Option<usize> {
    if scope
        .iter()
        .rev()
        .any(|&bound| reader.same_name(name, bound))
    {
        None
    } else {
        declarations
            .iter()
            .position(|item| reader.same_name(name, item.name))
    }
}

fn failure<E>(problem: RewriteFamilyProblem, context_index: usize) -> RewriteFamilyError<E> {
    RewriteFamilyError::Invalid {
        problem,
        family: None,
        location: RewriteFamilyLocation::Context(context_index),
        related: None,
    }
}

pub fn classify_rewrite_bindings<R: RewriteBindingReader, T: Copy, G: Copy>(
    reader: &R,
    left: R::Node,
    right: R::Node,
    declarations: &[BindingDeclaration<R::Name, T, G>],
    external_names: &[R::Name],
) -> Result<Vec<ClassifiedBinding<R::Name, T, G>>, RewriteFamilyError<R::Error>> {
    let mut uses = Vec::new();
    for (index, declaration) in declarations.iter().enumerate() {
        if declarations[..index].iter().any(|other| {
            other.context_index == declaration.context_index
                || reader.same_name(other.name, declaration.name)
        }) {
            return Err(failure(
                RewriteFamilyProblem::DuplicateDeclaration,
                declaration.context_index,
            ));
        }
        push(&mut uses, Vec::new())?;
    }
    for (side, root) in [(RewriteSide::Left, left), (RewriteSide::Right, right)] {
        let mut frames = Vec::new();
        let mut scope = Vec::new();
        let mut occurrence = 0;
        push(
            &mut frames,
            Frame::Visit {
                node: root,
                matching: true,
                projection: None,
            },
        )?;
        while let Some(frame) = frames.pop() {
            match frame {
                Frame::Leave(length) => scope.truncate(length),
                Frame::Children { node, matching, projection, next } => {
                    if next == reader.child_count(node) {
                        continue;
                    }
                    let child = reader
                        .child_at(node, next)
                        .ok_or(RewriteFamilyError::InvalidReader)?;
                    let child_matching = matching
                        && reader
                            .child_binds(node, next)
                            .map_err(RewriteFamilyError::Reader)?;
                    push(
                        &mut frames,
                        Frame::Children {
                            node,
                            matching,
                            projection,
                            next: increment(next, 1)?,
                        },
                    )?;
                    push(&mut frames, Frame::Leave(scope.len()))?;
                    for index in 0..reader.child_binder_count(node, next) {
                        let name = reader
                            .child_binder_at(node, next, index)
                            .ok_or(RewriteFamilyError::InvalidReader)?;
                        push(&mut scope, name)?;
                    }
                    push(
                        &mut frames,
                        Frame::Visit {
                            node: child,
                            matching: child_matching,
                            projection,
                        },
                    )?;
                },
                Frame::Visit { node, matching, projection } => {
                    let position = occurrence;
                    occurrence = increment(occurrence, 1)?;
                    let kind = reader.kind(node).map_err(RewriteFamilyError::Reader)?;
                    let name = match kind {
                        RewritePatternKind::Variable(name)
                        | RewritePatternKind::Application(name) => Some(name),
                        _ => None,
                    };
                    if let Some(index) =
                        name.and_then(|name| declaration_index(reader, declarations, &scope, name))
                    {
                        let kind = projection.unwrap_or(match kind {
                            RewritePatternKind::Variable(_)
                                if matching && side == RewriteSide::Left =>
                            {
                                BindingUseKind::Matched
                            },
                            RewritePatternKind::Variable(_) => BindingUseKind::Value,
                            _ => BindingUseKind::Application,
                        });
                        push(
                            &mut uses[index],
                            BindingUse {
                                kind,
                                location: BindingUseLocation::Pattern {
                                    side,
                                    occurrence: position,
                                    payload: None,
                                },
                            },
                        )?;
                    }
                    for index in 0..reader.variable_count(node) {
                        let name = reader
                            .variable_at(node, index)
                            .ok_or(RewriteFamilyError::InvalidReader)?;
                        let role = reader
                            .payload_role(node, index)
                            .map_err(RewriteFamilyError::Reader)?;
                        if role == PayloadRole::Binder {
                            continue;
                        }
                        if let Some(declaration) =
                            declaration_index(reader, declarations, &scope, name)
                        {
                            push(
                                &mut uses[declaration],
                                BindingUse {
                                    kind: if role == PayloadRole::Match
                                        && matching
                                        && side == RewriteSide::Left
                                    {
                                        BindingUseKind::Matched
                                    } else {
                                        BindingUseKind::Value
                                    },
                                    location: BindingUseLocation::Pattern {
                                        side,
                                        occurrence: position,
                                        payload: Some(index),
                                    },
                                },
                            )?;
                        }
                    }
                    let mut selector = None;
                    if let RewritePatternKind::Application(selector_name) = kind {
                        if (reader.name_is(selector_name, "s")
                            || reader.name_is(selector_name, "t"))
                            && reader.child_count(node) == 1
                        {
                            let call = reader
                                .child_at(node, 0)
                                .ok_or(RewriteFamilyError::InvalidReader)?;
                            if let RewritePatternKind::Variable(name)
                            | RewritePatternKind::Application(name) =
                                reader.kind(call).map_err(RewriteFamilyError::Reader)?
                            {
                                if let Some(index) =
                                    declaration_index(reader, declarations, &scope, name)
                                {
                                    if !matches!(
                                        declarations[index].binding_type,
                                        BindingType::Ordinary
                                    ) {
                                        selector = Some(if reader.name_is(selector_name, "s") {
                                            BindingUseKind::SourceProjection
                                        } else {
                                            BindingUseKind::TargetProjection
                                        });
                                    }
                                }
                            }
                        }
                    }
                    push(
                        &mut frames,
                        Frame::Children {
                            node,
                            matching: matching && projection.is_none() && selector.is_none(),
                            projection: selector,
                            next: 0,
                        },
                    )?;
                },
            }
        }
    }
    for (index, &name) in external_names.iter().enumerate() {
        if let Some(declaration) = declaration_index(reader, declarations, &[], name) {
            push(
                &mut uses[declaration],
                BindingUse {
                    kind: BindingUseKind::Value,
                    location: BindingUseLocation::External(index),
                },
            )?;
        }
    }
    let mut result = Vec::new();
    for (&declaration, uses) in declarations.iter().zip(uses) {
        let matched = uses.iter().any(|item| item.kind == BindingUseKind::Matched);
        let role = match declaration.binding_type {
            BindingType::Ordinary => BindingRole::OrdinaryValue,
            BindingType::NamedGraph(_) if matched => BindingRole::OrdinaryValue,
            binding_type => {
                if uses.iter().any(|item| !item.kind.endpoint()) {
                    return Err(failure(
                        RewriteFamilyProblem::FamilyAsValue,
                        declaration.context_index,
                    ));
                }
                if uses.is_empty() {
                    return Err(failure(
                        RewriteFamilyProblem::MissingFamily,
                        declaration.context_index,
                    ));
                }
                BindingRole::EndpointFamily {
                    graph: match binding_type {
                        BindingType::NamedGraph(graph) => Some(graph),
                        _ => None,
                    },
                }
            },
        };
        push(&mut result, ClassifiedBinding { declaration, role, uses })?;
    }
    Ok(result)
}
