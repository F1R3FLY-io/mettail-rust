use crate::{
    AuthoredRuleId, CategoryId, CollectionKind, ConstructorId, DynamicValue, ProductionId,
    SourceSpan,
};
use moniker::FreeVar;
use std::collections::HashSet;
use std::fmt;
use std::sync::Arc;

pub struct RuntimeSource(Option<Arc<RuntimeSourceNode>>);

mod view;
pub use view::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RuntimeSourceProjection {
    Syntax,
    Value,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RuntimeSourceHead {
    Constructor(ConstructorId),
    Apply { domain: CategoryId },
    MApply { domain: CategoryId },
    Lam { domain: CategoryId },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuntimeSourceOrigin {
    pub grammar_fingerprint: [u8; 32],
    pub category: CategoryId,
    pub engine_category: u16,
    pub engine_rule: Option<u16>,
    pub production: Option<ProductionId>,
    pub authored: Option<AuthoredRuleId>,
    pub span: SourceSpan,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RuntimeSourceField {
    Value {
        path: Vec<usize>,
    },
    Scope {
        binder: Vec<usize>,
        body: Vec<usize>,
        multiple: bool,
        optional: bool,
    },
    Text {
        capture: u16,
        value: String,
    },
    EmptySequence,
    Unit,
}

#[derive(Debug)]
pub struct RuntimeSourceArgument {
    pub path: Vec<usize>,
    pub payload: RuntimeSourcePayload,
}

#[derive(Debug)]
pub enum RuntimeSourcePayload {
    Term(RuntimeSource),
    Binder {
        names: Vec<String>,
        variables: Vec<FreeVar<String>>,
        depth: u16,
    },
    Text {
        text: String,
        identifier: bool,
        position: usize,
        occurrence: Option<u32>,
    },
    Optional {
        present: bool,
    },
}

#[derive(Debug)]
pub enum RuntimeSourceKind {
    Leaf {
        syntax: DynamicValue,
        value: DynamicValue,
    },
    Action {
        head: RuntimeSourceHead,
        arguments: Vec<RuntimeSourceArgument>,
        fields: Vec<RuntimeSourceField>,
        native_value: Option<DynamicValue>,
    },
    Collection {
        kind: CollectionKind,
        items: Vec<RuntimeSource>,
        syntax_order: Vec<usize>,
        value_order: Vec<usize>,
    },
}

#[derive(Debug)]
pub struct RuntimeSourceNode {
    pub origin: RuntimeSourceOrigin,
    pub kind: RuntimeSourceKind,
}

impl RuntimeSource {
    pub fn new(node: RuntimeSourceNode) -> Self {
        Self(Some(Arc::new(node)))
    }

    pub fn node(&self) -> &RuntimeSourceNode {
        self.0.as_deref().expect("live source handle")
    }

    pub fn argument(&self, path: &[usize]) -> Option<Option<&RuntimeSourcePayload>> {
        let RuntimeSourceKind::Action { arguments, .. } = &self.node().kind else {
            return None;
        };
        if let Some(argument) = arguments.iter().find(|argument| argument.path == path) {
            return Some(Some(&argument.payload));
        }
        for argument in arguments {
            if path.starts_with(&argument.path)
                && matches!(argument.payload, RuntimeSourcePayload::Optional { present: false })
            {
                return Some(None);
            }
        }
        None
    }

    pub fn retained_heap_weight(&self) -> usize {
        let mut weight = 0usize;
        let mut pending = vec![self];
        let mut visited = HashSet::new();
        while let Some(source) = pending.pop() {
            let root = source.0.as_ref().expect("live source handle");
            if !visited.insert(Arc::as_ptr(root)) {
                continue;
            }
            weight = weight
                .saturating_add(std::mem::size_of::<RuntimeSourceNode>())
                .saturating_add(2 * std::mem::size_of::<usize>());
            match &root.kind {
                RuntimeSourceKind::Leaf { syntax, value } => {
                    weight = weight
                        .saturating_add(syntax.retained_heap_weight())
                        .saturating_add(value.retained_heap_weight());
                },
                RuntimeSourceKind::Collection { items, syntax_order, value_order, .. } => {
                    weight = weight.saturating_add(
                        items
                            .capacity()
                            .saturating_mul(std::mem::size_of::<RuntimeSource>()),
                    );
                    weight = weight.saturating_add(
                        syntax_order
                            .capacity()
                            .saturating_add(value_order.capacity())
                            .saturating_mul(std::mem::size_of::<usize>()),
                    );
                    pending.extend(items);
                },
                RuntimeSourceKind::Action { arguments, fields, native_value, .. } => {
                    weight = weight
                        .saturating_add(
                            arguments
                                .capacity()
                                .saturating_mul(std::mem::size_of::<RuntimeSourceArgument>()),
                        )
                        .saturating_add(
                            fields
                                .capacity()
                                .saturating_mul(std::mem::size_of::<RuntimeSourceField>()),
                        );
                    if let Some(value) = native_value {
                        weight = weight.saturating_add(value.retained_heap_weight());
                    }
                    for field in fields {
                        let paths = match field {
                            RuntimeSourceField::Value { path } => path.capacity(),
                            RuntimeSourceField::Scope { binder, body, .. } => {
                                binder.capacity().saturating_add(body.capacity())
                            },
                            RuntimeSourceField::Text { value, .. } => {
                                weight = weight.saturating_add(value.capacity());
                                0
                            },
                            RuntimeSourceField::EmptySequence | RuntimeSourceField::Unit => 0,
                        };
                        weight = weight
                            .saturating_add(paths.saturating_mul(std::mem::size_of::<usize>()));
                    }
                    for argument in arguments {
                        weight = weight.saturating_add(
                            argument
                                .path
                                .capacity()
                                .saturating_mul(std::mem::size_of::<usize>()),
                        );
                        match &argument.payload {
                            RuntimeSourcePayload::Term(child) => pending.push(child),
                            RuntimeSourcePayload::Binder { names, variables, .. } => {
                                weight = weight
                                    .saturating_add(
                                        names
                                            .capacity()
                                            .saturating_mul(std::mem::size_of::<String>()),
                                    )
                                    .saturating_add(
                                        variables
                                            .capacity()
                                            .saturating_mul(std::mem::size_of::<FreeVar<String>>()),
                                    );
                                for name in names {
                                    weight = weight.saturating_add(name.capacity());
                                }
                                for variable in variables {
                                    if let Some(name) = &variable.pretty_name {
                                        weight = weight.saturating_add(name.capacity());
                                    }
                                }
                            },
                            RuntimeSourcePayload::Text { text, .. } => {
                                weight = weight.saturating_add(text.capacity());
                            },
                            RuntimeSourcePayload::Optional { .. } => {},
                        }
                    }
                },
            }
        }
        weight
    }
}

impl Clone for RuntimeSource {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl fmt::Debug for RuntimeSource {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("RuntimeSource")
            .field("origin", &self.node().origin)
            .finish_non_exhaustive()
    }
}

impl Drop for RuntimeSource {
    fn drop(&mut self) {
        let Some(root) = self.0.take() else {
            return;
        };
        let mut pending = vec![root];
        while let Some(root) = pending.pop() {
            let Some(mut node) = Arc::into_inner(root) else {
                continue;
            };
            match &mut node.kind {
                RuntimeSourceKind::Action { arguments, .. } => {
                    for argument in arguments {
                        if let RuntimeSourcePayload::Term(child) = &mut argument.payload {
                            pending.extend(child.0.take());
                        }
                    }
                },
                RuntimeSourceKind::Collection { items, .. } => {
                    for child in items {
                        pending.extend(child.0.take());
                    }
                },
                RuntimeSourceKind::Leaf { .. } => {},
            }
        }
    }
}

impl PartialEq for RuntimeSource {
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![(self, other)];
        let mut visited = HashSet::new();
        while let Some((left, right)) = pending.pop() {
            let left_root = left.0.as_ref().expect("live source handle");
            let right_root = right.0.as_ref().expect("live source handle");
            if Arc::ptr_eq(left_root, right_root)
                || !visited.insert((Arc::as_ptr(left_root), Arc::as_ptr(right_root)))
            {
                continue;
            }
            let left = left_root.as_ref();
            let right = right_root.as_ref();
            if left.origin != right.origin {
                return false;
            }
            match (&left.kind, &right.kind) {
                (
                    RuntimeSourceKind::Leaf { syntax: ls, value: lv },
                    RuntimeSourceKind::Leaf { syntax: rs, value: rv },
                ) if ls == rs && lv == rv => {},
                (
                    RuntimeSourceKind::Collection {
                        kind: lk,
                        items: li,
                        syntax_order: ls,
                        value_order: lv,
                    },
                    RuntimeSourceKind::Collection {
                        kind: rk,
                        items: ri,
                        syntax_order: rs,
                        value_order: rv,
                    },
                ) if lk == rk && ls == rs && lv == rv && li.len() == ri.len() => {
                    pending.extend(li.iter().zip(ri))
                },
                (
                    RuntimeSourceKind::Action {
                        head: lh,
                        arguments: la,
                        fields: lf,
                        native_value: ln,
                    },
                    RuntimeSourceKind::Action {
                        head: rh,
                        arguments: ra,
                        fields: rf,
                        native_value: rn,
                    },
                ) if lh == rh && lf == rf && ln == rn && la.len() == ra.len() => {
                    for (left, right) in la.iter().zip(ra) {
                        if left.path != right.path {
                            return false;
                        }
                        match (&left.payload, &right.payload) {
                            (RuntimeSourcePayload::Term(l), RuntimeSourcePayload::Term(r)) => {
                                pending.push((l, r));
                            },
                            (
                                RuntimeSourcePayload::Binder {
                                    names: ln,
                                    variables: lv,
                                    depth: ld,
                                },
                                RuntimeSourcePayload::Binder {
                                    names: rn,
                                    variables: rv,
                                    depth: rd,
                                },
                            ) if ln == rn && lv == rv && ld == rd => {},
                            (
                                RuntimeSourcePayload::Text {
                                    text: lt,
                                    identifier: li,
                                    position: lp,
                                    occurrence: lo,
                                },
                                RuntimeSourcePayload::Text {
                                    text: rt,
                                    identifier: ri,
                                    position: rp,
                                    occurrence: ro,
                                },
                            ) if lt == rt && li == ri && lp == rp && lo == ro => {},
                            (
                                RuntimeSourcePayload::Optional { present: l },
                                RuntimeSourcePayload::Optional { present: r },
                            ) if l == r => {},
                            _ => return false,
                        }
                    }
                },
                _ => return false,
            }
        }
        true
    }
}

impl Eq for RuntimeSource {}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn origin(owner: u8) -> RuntimeSourceOrigin {
        RuntimeSourceOrigin {
            grammar_fingerprint: [owner; 32],
            category: CategoryId(0),
            engine_category: 0,
            engine_rule: Some(1),
            production: Some(ProductionId(1)),
            authored: Some(AuthoredRuleId(1)),
            span: SourceSpan::default(),
        }
    }

    fn chain(depth: usize, owner: u8, value: i128) -> RuntimeSource {
        let mut source = RuntimeSource::new(RuntimeSourceNode {
            origin: origin(owner),
            kind: RuntimeSourceKind::Leaf {
                syntax: DynamicValue::Integer(value),
                value: DynamicValue::Integer(value),
            },
        });
        for _ in 0..depth {
            source = RuntimeSource::new(RuntimeSourceNode {
                origin: origin(owner),
                kind: RuntimeSourceKind::Action {
                    head: RuntimeSourceHead::Constructor(ConstructorId(0)),
                    arguments: vec![RuntimeSourceArgument {
                        path: vec![0],
                        payload: RuntimeSourcePayload::Term(source),
                    }],
                    fields: vec![RuntimeSourceField::Value { path: vec![0] }],
                    native_value: None,
                },
            });
        }
        source
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]
        #[test]
        fn generated_owned_source_owner_and_result_equality(depth in 0usize..80, value in any::<i64>(), owner in any::<u8>()) {
            let source = chain(depth, owner, i128::from(value));
            prop_assert_eq!(&source, &source.clone());
            prop_assert_eq!(&source, &chain(depth, owner, i128::from(value)));
            prop_assert_ne!(&source, &chain(depth, owner.wrapping_add(1), i128::from(value)));
            prop_assert_ne!(&source, &chain(depth, owner, i128::from(value) + 1));
        }
    }

    #[test]
    fn owned_source_optional_queries_preserve_exact_selected_paths() {
        for present in [false, true] {
            let mut arguments = vec![RuntimeSourceArgument {
                path: vec![0],
                payload: RuntimeSourcePayload::Optional { present },
            }];
            if present {
                arguments.push(RuntimeSourceArgument {
                    path: vec![0, 0],
                    payload: RuntimeSourcePayload::Binder {
                        names: vec!["x".into()],
                        variables: vec![crate::native_variable::get_or_create_var("x")],
                        depth: 3,
                    },
                });
                arguments.push(RuntimeSourceArgument {
                    path: vec![0, 1],
                    payload: RuntimeSourcePayload::Term(chain(0, 7, 42)),
                });
            }
            let source = RuntimeSource::new(RuntimeSourceNode {
                origin: origin(7),
                kind: RuntimeSourceKind::Action {
                    head: RuntimeSourceHead::Constructor(ConstructorId(0)),
                    arguments,
                    fields: vec![RuntimeSourceField::Scope {
                        binder: vec![0, 0],
                        body: vec![0, 1],
                        multiple: false,
                        optional: true,
                    }],
                    native_value: None,
                },
            });
            assert!(matches!(source.argument(&[0]),
                Some(Some(RuntimeSourcePayload::Optional { present: actual })) if *actual == present));
            assert_eq!(source.argument(&[0, 0]).unwrap().is_some(), present);
            assert_eq!(source.argument(&[0, 1]).unwrap().is_some(), present);
            assert!(source.argument(&[1]).is_none());
        }
    }

    #[test]
    fn owned_source_deep_chain_weight_is_linear() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                let leaf = chain(0, 7, 42).retained_heap_weight();
                let step = chain(1, 7, 42).retained_heap_weight() - leaf;
                for depth in [2, 32, 6000] {
                    let source = chain(depth, 7, 42);
                    assert_eq!(source.retained_heap_weight(), leaf + depth * step);
                    assert_eq!(source, chain(depth, 7, 42));
                    let shared = source.clone();
                    drop(source);
                    assert_eq!(shared.retained_heap_weight(), leaf + depth * step);
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
