//! Shallow existing-reader adapters over the retained authored-rule arena.
//!
//! No syntax is parsed, normalized, reconstructed, or recursively projected. The original
//! declaration/syntax algorithms remain in their existing shared modules.
//!
//! `AuthoredRuleStoreProjection.v` proves the storage/read boundary, not source
//! capture, classifier arithmetic admission, callback lawfulness, or runtime
//! image admission. Callers must satisfy those additional boundaries separately.
//! Every handle passed to a reader method must belong to this reader's store and
//! have its declared tag, as required by the existing reader traits.

use super::binder::optional::{
    BinderSyntaxObservation, BinderSyntaxReader, OptionalOperationObservation,
};
use super::binder::rule::{BinderRuleReader, BinderTypeObservation, MapZipObservation};
use super::binder::term_param::{TermParamObservation, TermParamReader};
use mettail_ast::grammar::DelimitedRegionKind;
use mettail_ast::types::CollectionType;
use mettail_grammar_core::{
    AuthoredDeclarations, AuthoredDelimitedRegionKind, AuthoredName, AuthoredNameId,
    AuthoredNamesId, AuthoredNode, AuthoredOperation, AuthoredOperationId, AuthoredParam,
    AuthoredParamId, AuthoredParamsId, AuthoredRule, AuthoredRuleId, AuthoredRuleStore,
    AuthoredStoreError, AuthoredSyntax, AuthoredSyntaxId, AuthoredType, AuthoredTypeId,
    CollectionKind,
};
use std::fmt;

/// Borrowed spelling and source equality class, not arena-occurrence equality.
#[derive(Clone, Copy, Debug)]
pub struct AuthoredNameRef<'store>(&'store AuthoredName);

impl<'store> AuthoredNameRef<'store> {
    pub(super) fn payload(self) -> &'store AuthoredName {
        self.0
    }
}

impl fmt::Display for AuthoredNameRef<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.0.spelling)
    }
}

/// Failure to expose an owned store through the original shallow observations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AuthoredReaderError {
    InvalidStore(AuthoredStoreError),
    MissingStore,
    KeyedPathMap { type_id: AuthoredTypeId },
}

impl fmt::Display for AuthoredReaderError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidStore(error) => write!(formatter, "invalid authored-rule store: {error}"),
            Self::MissingStore => formatter.write_str("authored rule store is unavailable"),
            Self::KeyedPathMap { type_id } => write!(
                formatter,
                "authored keyed PathMap type at index {} has no original type-reader observation",
                type_id.0,
            ),
        }
    }
}

impl std::error::Error for AuthoredReaderError {}

/// Immutable validated borrowing of one owned arena. This is not parser admission.
pub struct AuthoredRuleReader<'store> {
    store: &'store AuthoredRuleStore,
}

impl<'store> AuthoredRuleReader<'store> {
    pub fn new(store: &'store AuthoredRuleStore) -> Result<Self, AuthoredReaderError> {
        store
            .validate()
            .map_err(AuthoredReaderError::InvalidStore)?;
        Ok(Self { store })
    }

    pub fn new_admitted(
        admitted: mettail_grammar_core::AdmittedRuntimeGrammar<'store>,
    ) -> Result<Self, AuthoredReaderError> {
        let store = admitted
            .grammar()
            .authored
            .as_ref()
            .ok_or(AuthoredReaderError::MissingStore)?;
        Ok(Self { store })
    }

    pub(super) fn name(&self, id: AuthoredNameId) -> AuthoredNameRef<'store> {
        match self.store.get(id.0) {
            Some(AuthoredNode::Name(name)) => AuthoredNameRef(name),
            _ => panic!("authored name handle must belong to this validated reader"),
        }
    }

    /// The header belongs to the same already-validated immutable arena.
    pub(super) fn declarations(&self) -> Option<&'store AuthoredDeclarations> {
        self.store.declarations()
    }

    fn params(&self, id: AuthoredParamsId) -> &'store [AuthoredParamId] {
        match self.store.get(id.0) {
            Some(AuthoredNode::Params(params)) => params,
            _ => panic!("authored parameter-sequence handle must belong to this validated reader"),
        }
    }

    fn syntax(&self, id: AuthoredSyntaxId) -> &'store [AuthoredSyntax] {
        match self.store.get(id.0) {
            Some(AuthoredNode::Syntax(syntax)) => syntax,
            _ => panic!("authored syntax-sequence handle must belong to this validated reader"),
        }
    }

    fn op(&self, id: AuthoredOperationId) -> &'store AuthoredOperation {
        match self.store.get(id.0) {
            Some(AuthoredNode::Operation(operation)) => operation,
            _ => panic!("authored operation handle must belong to this validated reader"),
        }
    }

    pub(super) fn rule(&self, id: AuthoredRuleId) -> &'store AuthoredRule {
        match self.store.get(id.0) {
            Some(AuthoredNode::Rule(rule)) => rule,
            _ => panic!("authored rule handle must belong to this validated reader"),
        }
    }

    fn names(&self, id: AuthoredNamesId) -> &'store [AuthoredNameId] {
        match self.store.get(id.0) {
            Some(AuthoredNode::Names(names)) => names,
            _ => panic!("authored name-sequence handle must belong to this validated reader"),
        }
    }
}

/// Only a finite discriminator mapping; no type AST is constructed.
pub(super) fn collection_kind(kind: CollectionKind) -> &'static CollectionType {
    match kind {
        CollectionKind::Bag => &CollectionType::HashBag,
        CollectionKind::Set => &CollectionType::HashSet,
        CollectionKind::List => &CollectionType::Vec,
        CollectionKind::Map => &CollectionType::HashMap,
        CollectionKind::PathMap => &CollectionType::PathMap,
    }
}

impl<'store> TermParamReader<'store> for AuthoredRuleReader<'store> {
    type Parameters = AuthoredParamsId;
    type Param = AuthoredParamId;
    type Name = AuthoredNameRef<'store>;
    type Type = AuthoredTypeId;

    fn params_len(&self, params: Self::Parameters) -> usize {
        self.params(params).len()
    }

    fn param_at(&self, params: Self::Parameters, index: usize) -> Option<Self::Param> {
        self.params(params).get(index).copied()
    }

    fn param(
        &self,
        param: Self::Param,
    ) -> TermParamObservation<Self::Name, Self::Parameters, Self::Type> {
        let param = match self.store.get(param.0) {
            Some(AuthoredNode::Param(param)) => param,
            _ => panic!("authored parameter handle must belong to this validated reader"),
        };
        match *param {
            AuthoredParam::Simple { name, ty } => {
                TermParamObservation::Simple { name: self.name(name), ty }
            },
            AuthoredParam::GuardBody { name } => {
                TermParamObservation::GuardBody { name: self.name(name) }
            },
            AuthoredParam::Abstraction { binder, body, ty } => TermParamObservation::Abstraction {
                binder: self.name(binder),
                body: self.name(body),
                ty,
            },
            AuthoredParam::MultiAbstraction { binder, body, ty } => {
                TermParamObservation::MultiAbstraction {
                    binder: self.name(binder),
                    body: self.name(body),
                    ty,
                }
            },
            AuthoredParam::Optional { params } => TermParamObservation::Optional { params },
        }
    }
}

impl<'store> BinderSyntaxReader<'store> for AuthoredRuleReader<'store> {
    type Sequence = AuthoredSyntaxId;
    type Name = AuthoredNameRef<'store>;
    type Operation = AuthoredOperationId;

    fn sequence_len(&self, sequence: Self::Sequence) -> usize {
        self.syntax(sequence).len()
    }

    fn at(
        &self,
        sequence: Self::Sequence,
        index: usize,
    ) -> Option<BinderSyntaxObservation<'store, Self::Name, Self::Operation>> {
        Some(match self.syntax(sequence).get(index)? {
            AuthoredSyntax::Literal(text) => BinderSyntaxObservation::Literal(text),
            AuthoredSyntax::Param(name) => BinderSyntaxObservation::Param(self.name(*name)),
            AuthoredSyntax::TokenKind { name, bind } => BinderSyntaxObservation::TokenKind {
                name: self.name(*name),
                bind: bind.map(|name| self.name(name)),
            },
            AuthoredSyntax::GuestBody { open, close, bind, kind } => {
                BinderSyntaxObservation::GuestBody {
                    open: self.name(*open),
                    close: self.name(*close),
                    bind: self.name(*bind),
                    kind: match kind {
                        AuthoredDelimitedRegionKind::Flt => DelimitedRegionKind::Flt,
                    },
                }
            },
            AuthoredSyntax::Op(operation) => BinderSyntaxObservation::Op(*operation),
        })
    }

    fn operation(
        &self,
        operation: Self::Operation,
    ) -> OptionalOperationObservation<'store, Self::Name, Self::Sequence, Self::Operation> {
        match self.op(operation) {
            AuthoredOperation::Opt { inner } => OptionalOperationObservation::Opt { inner: *inner },
            AuthoredOperation::Sep { collection, separator, source } => {
                OptionalOperationObservation::Sep {
                    collection: self.name(*collection),
                    separator,
                    source: *source,
                }
            },
            _ => OptionalOperationObservation::Other(operation),
        }
    }
}

impl<'store> BinderRuleReader<'store> for AuthoredRuleReader<'store> {
    type Rule = AuthoredRuleId;
    type Names = AuthoredNamesId;
    type ParamKey = AuthoredParamId;

    fn param_key(&self, param: Self::Param) -> Self::ParamKey {
        param
    }
    fn name_matches_spelling(&self, name: AuthoredNameRef<'store>, spelling: &str) -> bool {
        name.payload().spelling == spelling
    }
    fn name_spelling(&self, name: AuthoredNameRef<'store>) -> std::borrow::Cow<'store, str> {
        std::borrow::Cow::Borrowed(&name.payload().spelling)
    }

    fn term_context(&self, rule: Self::Rule) -> Option<Self::Parameters> {
        self.rule(rule).term_context
    }

    fn syntax_pattern(&self, rule: Self::Rule) -> Option<Self::Sequence> {
        self.rule(rule).syntax_pattern
    }

    fn label(&self, rule: Self::Rule) -> AuthoredNameRef<'store> {
        self.name(self.rule(rule).label)
    }

    fn category(&self, rule: Self::Rule) -> AuthoredNameRef<'store> {
        self.name(self.rule(rule).category)
    }

    fn ty(
        &self,
        ty: Self::Type,
    ) -> BinderTypeObservation<'store, AuthoredNameRef<'store>, Self::Type> {
        match self.store.get(ty.0) {
            Some(AuthoredNode::Type(AuthoredType::Base(name))) => {
                BinderTypeObservation::Base(self.name(*name))
            },
            Some(AuthoredNode::Type(AuthoredType::Collection { kind, element })) => {
                BinderTypeObservation::Collection {
                    coll_type: collection_kind(*kind),
                    element: *element,
                }
            },
            Some(AuthoredNode::Type(AuthoredType::Map { key, value })) => {
                BinderTypeObservation::Map { key: *key, value: *value }
            },
            Some(AuthoredNode::Type(AuthoredType::Arrow { codomain, .. })) => {
                BinderTypeObservation::Arrow { codomain: *codomain }
            },
            Some(AuthoredNode::Type(
                AuthoredType::Unsupported { .. }
                | AuthoredType::MultiBinder { .. }
                | AuthoredType::Multi { .. }
                | AuthoredType::Refined { .. }
                | AuthoredType::KeyedPathMap { .. },
            )) => BinderTypeObservation::Other(ty),
            _ => panic!("authored type handle must belong to this validated reader"),
        }
    }

    fn value_type_root(&self, mut ty: Self::Type) -> Self::Type {
        while let Some(AuthoredNode::Type(AuthoredType::Refined { base, .. })) =
            self.store.get(ty.0)
        {
            ty = *base;
        }
        ty
    }

    fn value_category(&self, mut ty: Self::Type) -> Option<AuthoredNameRef<'store>> {
        loop {
            match BinderRuleReader::ty(self, self.value_type_root(ty)) {
                BinderTypeObservation::Base(name) => return Some(name),
                BinderTypeObservation::Arrow { codomain } => ty = codomain,
                _ => return None,
            }
        }
    }

    fn names_len(&self, names: Self::Names) -> usize {
        self.names(names).len()
    }

    fn name_at(&self, names: Self::Names, index: usize) -> Option<AuthoredNameRef<'store>> {
        self.names(names).get(index).map(|name| self.name(*name))
    }

    fn names_equal(&self, left: AuthoredNameRef<'store>, right: AuthoredNameRef<'store>) -> bool {
        left.0.equality_class == right.0.equality_class
    }

    fn map_zip_operation(
        &self,
        operation: Self::Operation,
    ) -> MapZipObservation<AuthoredNameRef<'store>, Self::Names, Self::Sequence, Self::Operation>
    {
        match *self.op(operation) {
            AuthoredOperation::Map { source, params, body } => {
                MapZipObservation::Map { source, params, body }
            },
            AuthoredOperation::Zip { left, right } => MapZipObservation::Zip {
                left: self.name(left),
                right: self.name(right),
            },
            _ => MapZipObservation::Other(operation),
        }
    }
}

impl<'store> mettail_ast::grammar_shapes::UnaryPrefixReader<'store> for AuthoredRuleReader<'store> {
    type Rule = AuthoredRuleId;
    type Syntax = AuthoredSyntaxId;

    fn context(&self, rule: Self::Rule) -> Option<Self::Parameters> {
        BinderRuleReader::term_context(self, rule)
    }

    fn syntax(&self, rule: Self::Rule) -> Option<Self::Syntax> {
        BinderRuleReader::syntax_pattern(self, rule)
    }

    fn syntax_len(&self, syntax: Self::Syntax) -> usize {
        BinderSyntaxReader::sequence_len(self, syntax)
    }

    fn base_name(&self, ty: Self::Type) -> Option<Self::Name> {
        match BinderRuleReader::ty(self, ty) {
            BinderTypeObservation::Base(name) => Some(name),
            _ => None,
        }
    }

    fn category_matches(&self, rule: Self::Rule, spelling: &str) -> bool {
        BinderRuleReader::category(self, rule).payload().spelling == spelling
    }

    fn literal_at(&self, syntax: Self::Syntax, index: usize) -> Option<&'store str> {
        match BinderSyntaxReader::at(self, syntax, index) {
            Some(BinderSyntaxObservation::Literal(text)) => Some(text),
            _ => None,
        }
    }

    fn param_matches(&self, syntax: Self::Syntax, index: usize, spelling: &str) -> bool {
        matches!(BinderSyntaxReader::at(self, syntax, index),
            Some(BinderSyntaxObservation::Param(name)) if name.payload().spelling == spelling)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wpda_rule_analysis::binder::term_param::TermParamLeaves;

    fn push(store: &mut AuthoredRuleStore, node: AuthoredNode) -> u32 {
        store
            .try_push(node)
            .expect("backward typed fixture reference")
    }

    fn name(store: &mut AuthoredRuleStore, spelling: &str, equality_class: u32) -> AuthoredNameId {
        AuthoredNameId(push(
            store,
            AuthoredNode::Name(AuthoredName {
                spelling: spelling.into(),
                equality_class,
            }),
        ))
    }

    #[test]
    fn unary_prefix_compares_spelling_instead_of_retained_name_identity() {
        for (category_text, parameter_text) in [("Int", "x"), ("r#type", "r#match")] {
            let mut store = AuthoredRuleStore::new();
            let label = name(&mut store, "Unary", 0);
            let category = name(&mut store, category_text, 1);
            let operand = name(&mut store, category_text, 2);
            let parameter = name(&mut store, parameter_text, 3);
            let reference = name(&mut store, parameter_text, 4);
            let wrong_reference = name(&mut store, "different", 3);
            let ty =
                AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Base(operand))));
            let param = AuthoredParamId(push(
                &mut store,
                AuthoredNode::Param(AuthoredParam::Simple { name: parameter, ty }),
            ));
            let params = AuthoredParamsId(push(&mut store, AuthoredNode::Params(vec![param])));
            let mut cases = Vec::new();
            for referent in [reference, wrong_reference] {
                let syntax = AuthoredSyntaxId(push(
                    &mut store,
                    AuthoredNode::Syntax(vec![
                        AuthoredSyntax::Literal("-".into()),
                        AuthoredSyntax::Param(referent),
                    ]),
                ));
                cases.push(AuthoredRuleId(push(
                    &mut store,
                    AuthoredNode::Rule(AuthoredRule {
                        source_body_present: mettail_grammar_core::SourceObservation::Unavailable,
                        explicit_fold: mettail_grammar_core::SourceObservation::Unavailable,
                        label,
                        category,
                        term_context: Some(params),
                        syntax_pattern: Some(syntax),
                        items: vec![],
                    }),
                )));
            }
            let reader = AuthoredRuleReader::new(&store).expect("valid retained names");
            assert!(!reader.names_equal(reader.name(category), reader.name(operand)));
            assert!(!reader.names_equal(reader.name(parameter), reader.name(reference)));
            assert!(reader.names_equal(reader.name(parameter), reader.name(wrong_reference)));
            let shape =
                mettail_ast::grammar_shapes::classify_unary_prefix_shape_in(&reader, cases[0])
                    .expect("equal spelling is the original unary predicate");
            assert_eq!(shape.trigger, "-");
            assert_eq!(shape.operand_category, category_text);
            assert!(
                mettail_ast::grammar_shapes::classify_unary_prefix_shape_in(&reader, cases[1],)
                    .is_none()
            );
        }
    }

    #[test]
    fn independent_context_and_syntax_presence_survive_empty_sequences() {
        let mut store = AuthoredRuleStore::new();
        let label = name(&mut store, "Rule", 0);
        let category = name(&mut store, "Expr", 1);
        let params = AuthoredParamsId(push(&mut store, AuthoredNode::Params(Vec::new())));
        let syntax = AuthoredSyntaxId(push(&mut store, AuthoredNode::Syntax(Vec::new())));
        let mut rules = Vec::new();
        for tc in [None, Some(params)] {
            for sp in [None, Some(syntax)] {
                let rule = AuthoredRuleId(push(
                    &mut store,
                    AuthoredNode::Rule(AuthoredRule {
                        source_body_present: mettail_grammar_core::SourceObservation::Unavailable,
                        explicit_fold: mettail_grammar_core::SourceObservation::Unavailable,
                        label,
                        category,
                        term_context: tc,
                        syntax_pattern: sp,
                        items: Vec::new(),
                    }),
                ));
                rules.push((rule, tc, sp));
            }
        }
        let reader = AuthoredRuleReader::new(&store).expect("representable store");
        for (rule, tc, sp) in rules {
            assert_eq!(reader.term_context(rule), tc);
            assert_eq!(reader.syntax_pattern(rule), sp);
            assert_eq!(reader.label(rule).to_string(), "Rule");
            assert_eq!(reader.category(rule).to_string(), "Expr");
        }
        assert_eq!(reader.params_len(params), 0);
        assert_eq!(reader.param_at(params, 0), None);
        assert_eq!(reader.sequence_len(syntax), 0);
        assert!(reader.at(syntax, 0).is_none());
    }

    #[test]
    fn name_equality_uses_source_class_not_occurrence_or_spelling() {
        let mut store = AuthoredRuleStore::new();
        let first = name(&mut store, "x", 7);
        let unequal = name(&mut store, "x", 8);
        let equal_occurrence = name(&mut store, "x", 7);
        let names = AuthoredNamesId(push(
            &mut store,
            AuthoredNode::Names(vec![first, unequal, equal_occurrence, first]),
        ));
        let reader = AuthoredRuleReader::new(&store).expect("representable names");
        let first_read = reader.name_at(names, 0).expect("first name");
        let unequal_read = reader.name_at(names, 1).expect("second name");
        let equal_read = reader.name_at(names, 2).expect("third name");
        assert_eq!(reader.names_len(names), 4);
        assert!(reader.name_at(names, 4).is_none());
        assert_eq!(first_read.to_string(), unequal_read.to_string());
        assert!(!reader.names_equal(first_read, unequal_read));
        assert!(reader.name_matches_spelling(first_read, "x"));
        assert!(reader.name_matches_spelling(unequal_read, "x"));
        assert!(!reader.name_matches_spelling(unequal_read, "different"));
        assert!(matches!(reader.name_spelling(first_read), std::borrow::Cow::Borrowed("x")));

        assert!(reader.names_equal(first_read, equal_read));
        assert!(!std::ptr::eq(first_read.0, equal_read.0));
        assert!(std::ptr::eq(
            first_read.0,
            reader.name_at(names, 3).expect("duplicate occurrence").0
        ));
    }

    #[test]
    fn parameter_variants_and_existing_leaf_worklist_preserve_order_and_duplicates() {
        let mut store = AuthoredRuleStore::new();
        let x = name(&mut store, "x", 0);
        let body = name(&mut store, "body", 1);
        let cat = name(&mut store, "Expr", 2);
        let ty = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Base(cat))));
        let simple = AuthoredParamId(push(
            &mut store,
            AuthoredNode::Param(AuthoredParam::Simple { name: x, ty }),
        ));
        let guard = AuthoredParamId(push(
            &mut store,
            AuthoredNode::Param(AuthoredParam::GuardBody { name: body }),
        ));
        let abstraction = AuthoredParamId(push(
            &mut store,
            AuthoredNode::Param(AuthoredParam::Abstraction { binder: x, body, ty }),
        ));
        let multi = AuthoredParamId(push(
            &mut store,
            AuthoredNode::Param(AuthoredParam::MultiAbstraction { binder: x, body, ty }),
        ));
        let children =
            AuthoredParamsId(push(&mut store, AuthoredNode::Params(vec![simple, simple])));
        let optional = AuthoredParamId(push(
            &mut store,
            AuthoredNode::Param(AuthoredParam::Optional { params: children }),
        ));
        let params = AuthoredParamsId(push(
            &mut store,
            AuthoredNode::Params(vec![guard, optional, abstraction, multi, simple]),
        ));
        let reader = AuthoredRuleReader::new(&store).expect("representable parameters");
        assert_eq!(reader.params_len(params), 5);
        assert_eq!(reader.param_at(params, 1), Some(optional));
        assert_eq!(reader.param_at(params, 5), None);
        assert!(
            matches!(reader.param(simple), TermParamObservation::Simple { name, ty: actual } if name.to_string() == "x" && actual == ty)
        );
        assert!(
            matches!(reader.param(guard), TermParamObservation::GuardBody { name } if name.to_string() == "body")
        );
        assert!(
            matches!(reader.param(abstraction), TermParamObservation::Abstraction { binder, body, ty: actual } if binder.to_string() == "x" && body.to_string() == "body" && actual == ty)
        );
        assert!(
            matches!(reader.param(multi), TermParamObservation::MultiAbstraction { binder, body, ty: actual } if binder.to_string() == "x" && body.to_string() == "body" && actual == ty)
        );
        assert!(
            matches!(reader.param(optional), TermParamObservation::Optional { params: actual } if actual == children)
        );
        let leaves: Vec<_> = TermParamLeaves::new(&reader, params, false)
            .map(|leaf| (leaf.kind.param(), leaf.is_optional))
            .collect();
        assert_eq!(
            leaves,
            vec![
                (guard, false),
                (simple, true),
                (simple, true),
                (abstraction, false),
                (multi, false),
                (simple, false)
            ]
        );
    }

    #[test]
    fn syntax_fields_are_borrowed_with_guest_closer_and_operation_identity() {
        let mut store = AuthoredRuleStore::new();
        let open = name(&mut store, "Open", 0);
        let close = name(&mut store, "Close", 1);
        let bind = name(&mut store, "payload", 2);
        let op = AuthoredOperationId(push(
            &mut store,
            AuthoredNode::Operation(AuthoredOperation::Unsupported { tag: 73 }),
        ));
        let syntax = AuthoredSyntaxId(push(
            &mut store,
            AuthoredNode::Syntax(vec![
                AuthoredSyntax::Literal("literal".into()),
                AuthoredSyntax::Param(bind),
                AuthoredSyntax::TokenKind { name: open, bind: None },
                AuthoredSyntax::TokenKind { name: open, bind: Some(bind) },
                AuthoredSyntax::GuestBody {
                    open,
                    close,
                    bind,
                    kind: AuthoredDelimitedRegionKind::Flt,
                },
                AuthoredSyntax::Op(op),
            ]),
        ));
        let reader = AuthoredRuleReader::new(&store).expect("representable syntax");
        assert_eq!(reader.sequence_len(syntax), 6);
        assert!(reader.at(syntax, 6).is_none());
        let BinderSyntaxObservation::Literal(text) = reader.at(syntax, 0).expect("literal") else {
            panic!("literal shape")
        };
        let AuthoredSyntax::Literal(stored) = &reader.syntax(syntax)[0] else {
            panic!("stored literal")
        };
        assert_eq!(text.as_ptr(), stored.as_ptr());
        assert!(
            matches!(reader.at(syntax, 1), Some(BinderSyntaxObservation::Param(name)) if name.to_string() == "payload")
        );
        assert!(
            matches!(reader.at(syntax, 2), Some(BinderSyntaxObservation::TokenKind { name, bind: None }) if name.to_string() == "Open")
        );
        assert!(
            matches!(reader.at(syntax, 3), Some(BinderSyntaxObservation::TokenKind { name, bind: Some(bind) }) if name.to_string() == "Open" && bind.to_string() == "payload")
        );
        assert!(
            matches!(reader.at(syntax, 4), Some(BinderSyntaxObservation::GuestBody { open, close, bind, kind: DelimitedRegionKind::Flt }) if open.to_string() == "Open" && close.to_string() == "Close" && bind.to_string() == "payload")
        );
        assert!(
            matches!(reader.at(syntax, 5), Some(BinderSyntaxObservation::Op(actual)) if actual == op)
        );
    }

    #[test]
    fn operation_views_preserve_source_aliases_and_opaque_handles() {
        let mut store = AuthoredRuleStore::new();
        let left = name(&mut store, "left", 0);
        let right = name(&mut store, "right", 1);
        let aliases =
            AuthoredNamesId(push(&mut store, AuthoredNode::Names(vec![right, left, right])));
        let body = AuthoredSyntaxId(push(&mut store, AuthoredNode::Syntax(Vec::new())));
        let zip = AuthoredOperationId(push(
            &mut store,
            AuthoredNode::Operation(AuthoredOperation::Zip { left, right }),
        ));
        let map = AuthoredOperationId(push(
            &mut store,
            AuthoredNode::Operation(AuthoredOperation::Map { source: zip, params: aliases, body }),
        ));
        let sep = AuthoredOperationId(push(
            &mut store,
            AuthoredNode::Operation(AuthoredOperation::Sep {
                collection: left,
                separator: ",".into(),
                source: Some(map),
            }),
        ));
        let plain = AuthoredOperationId(push(
            &mut store,
            AuthoredNode::Operation(AuthoredOperation::Sep {
                collection: right,
                separator: ";".into(),
                source: None,
            }),
        ));
        let opt = AuthoredOperationId(push(
            &mut store,
            AuthoredNode::Operation(AuthoredOperation::Opt { inner: body }),
        ));
        let unsupported = AuthoredOperationId(push(
            &mut store,
            AuthoredNode::Operation(AuthoredOperation::Unsupported { tag: 42 }),
        ));
        let reader = AuthoredRuleReader::new(&store).expect("representable operations");
        assert!(
            matches!(reader.operation(opt), OptionalOperationObservation::Opt { inner } if inner == body)
        );
        assert!(
            matches!(reader.operation(sep), OptionalOperationObservation::Sep { collection, separator: ",", source: Some(source) } if collection.to_string() == "left" && source == map)
        );
        assert!(
            matches!(reader.operation(plain), OptionalOperationObservation::Sep { collection, separator: ";", source: None } if collection.to_string() == "right")
        );
        for original in [map, zip, unsupported] {
            assert!(
                matches!(reader.operation(original), OptionalOperationObservation::Other(actual) if actual == original)
            );
        }
        assert!(
            matches!(reader.map_zip_operation(map), MapZipObservation::Map { source, params, body: actual } if source == zip && params == aliases && actual == body)
        );
        assert!(
            matches!(reader.map_zip_operation(zip), MapZipObservation::Zip { left, right } if left.to_string() == "left" && right.to_string() == "right")
        );
        for original in [opt, sep, plain, unsupported] {
            assert!(
                matches!(reader.map_zip_operation(original), MapZipObservation::Other(actual) if actual == original)
            );
        }
        assert_eq!(
            (0..reader.names_len(aliases))
                .map(|i| reader.name_at(aliases, i).expect("alias").to_string())
                .collect::<Vec<_>>(),
            vec!["right", "left", "right"]
        );
    }

    #[test]
    fn type_constructors_remain_distinct_and_keyed_pathmap_retains_identity() {
        let mut store = AuthoredRuleStore::new();
        let cat = name(&mut store, "Expr", 0);
        let base = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Base(cat))));
        let arrow = AuthoredTypeId(push(
            &mut store,
            AuthoredNode::Type(AuthoredType::Arrow { domain: base, codomain: base }),
        ));
        let map = AuthoredTypeId(push(
            &mut store,
            AuthoredNode::Type(AuthoredType::Map { key: base, value: arrow }),
        ));
        let unsupported = AuthoredTypeId(push(
            &mut store,
            AuthoredNode::Type(AuthoredType::Unsupported { tag: 67 }),
        ));
        let multi = AuthoredTypeId(push(
            &mut store,
            AuthoredNode::Type(AuthoredType::MultiBinder { inner: arrow }),
        ));
        let mut collections = Vec::new();
        for kind in [
            CollectionKind::Bag,
            CollectionKind::Set,
            CollectionKind::List,
            CollectionKind::Map,
            CollectionKind::PathMap,
        ] {
            let id = AuthoredTypeId(push(
                &mut store,
                AuthoredNode::Type(AuthoredType::Collection { kind, element: base }),
            ));
            collections.push((id, kind));
        }
        {
            let reader = AuthoredRuleReader::new(&store).expect("original type observations");
            assert!(
                matches!(reader.ty(base), BinderTypeObservation::Base(name) if name.to_string() == "Expr")
            );
            assert!(
                matches!(reader.ty(arrow), BinderTypeObservation::Arrow { codomain } if codomain == base)
            );
            assert!(
                matches!(reader.ty(map), BinderTypeObservation::Map { key, value } if key == base && value == arrow)
            );
            assert!(
                matches!(reader.ty(unsupported), BinderTypeObservation::Other(original) if original == unsupported)
            );
            assert!(
                matches!(reader.ty(multi), BinderTypeObservation::Other(original) if original == multi)
            );
            for (id, kind) in collections {
                assert!(
                    matches!(reader.ty(id), BinderTypeObservation::Collection { coll_type, element } if coll_type == collection_kind(kind) && element == base)
                );
            }
        }
        let keyed = AuthoredTypeId(push(
            &mut store,
            AuthoredNode::Type(AuthoredType::KeyedPathMap { key: base, value: arrow }),
        ));
        let reader = AuthoredRuleReader::new(&store).expect("validated keyed type");
        assert!(
            matches!(reader.ty(keyed), BinderTypeObservation::Other(original) if original == keyed)
        );
    }

    proptest::proptest! {
        #![proptest_config(proptest::test_runner::Config::with_cases(64))]
        #[test]
        fn generated_multi_raw_observations_preserve_original_handles(prefix in 0usize..24) {
            let mut store = AuthoredRuleStore::new();
            let category = name(&mut store, "Element", 0);
            let mut child = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Base(category))));
            for _ in 0..prefix {
                child = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Collection { kind: CollectionKind::List, element: child })));
            }
            let canonical = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Multi { inner: child })));
            let marker = AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::MultiBinder { inner: child })));
            let reader = AuthoredRuleReader::new(&store).unwrap();
            for ty in [canonical, marker] {
                proptest::prop_assert!(matches!(reader.ty(ty), BinderTypeObservation::Other(original) if original == ty), "raw Other retains the exact handle");
            }
            proptest::prop_assert_ne!(canonical, marker);
            proptest::prop_assert_ne!(store.get(canonical.0), store.get(marker.0));
        }
    }
    fn check_shared_parameter_completion(
        choices: &[usize],
        prefix_optional: bool,
        has_pattern: bool,
        multiple: bool,
    ) -> Vec<(bool, bool, Option<usize>)> {
        use crate::wpda_rule_analysis::field_layout::{
            argument_ordinal_in, field_layout_in, FieldSlotSource,
        };

        let mut store = AuthoredRuleStore::new();
        let category = name(&mut store, "Expr", 1);
        let binder = name(&mut store, "x", 2);
        let body = name(&mut store, "body", 3);
        let value = name(&mut store, "value", 4);
        let base =
            AuthoredTypeId(push(&mut store, AuthoredNode::Type(AuthoredType::Base(category))));
        let arrow = AuthoredTypeId(push(
            &mut store,
            AuthoredNode::Type(AuthoredType::Arrow { domain: base, codomain: base }),
        ));
        let scope = AuthoredParamId(push(
            &mut store,
            AuthoredNode::Param(if multiple {
                AuthoredParam::MultiAbstraction { binder, body, ty: arrow }
            } else {
                AuthoredParam::Abstraction { binder, body, ty: arrow }
            }),
        ));
        let simple = AuthoredParamId(push(
            &mut store,
            AuthoredNode::Param(AuthoredParam::Simple { name: value, ty: base }),
        ));
        let children =
            AuthoredParamsId(push(&mut store, AuthoredNode::Params(vec![scope, simple])));
        let optional = AuthoredParamId(push(
            &mut store,
            AuthoredNode::Param(AuthoredParam::Optional { params: children }),
        ));
        let mut roster = if prefix_optional {
            vec![optional, scope]
        } else {
            vec![scope]
        };
        roster.extend(
            choices
                .iter()
                .map(|index| [scope, optional, simple][*index]),
        );
        let declarations: Vec<_> = roster
            .iter()
            .flat_map(|param| {
                if *param == optional {
                    vec![(scope, true), (simple, true)]
                } else {
                    vec![(*param, false)]
                }
            })
            .collect();
        let params = AuthoredParamsId(push(&mut store, AuthoredNode::Params(roster)));
        let syntax = AuthoredSyntaxId(push(&mut store, AuthoredNode::Syntax(Vec::new())));
        let reader = AuthoredRuleReader::new(&store).expect("shared handles remain valid");
        let layout = field_layout_in(&reader, params, has_pattern.then_some(syntax));
        let expected = if has_pattern {
            let mut values: Vec<_> = declarations
                .iter()
                .copied()
                .filter(|(param, _)| *param != scope)
                .collect();
            values.push(
                *declarations
                    .iter()
                    .rev()
                    .find(|(param, _)| *param == scope)
                    .unwrap(),
            );
            values
        } else {
            declarations.clone()
        };
        assert_eq!(layout.slots.len(), expected.len());
        let mut result = Vec::new();
        for (slot, &(param, is_optional)) in layout.slots.iter().zip(&expected) {
            assert!(matches!(slot.source, FieldSlotSource::Param(actual) if actual == param));
            assert_eq!(slot.optional, is_optional);
            assert_eq!(slot.name, if param == scope { "body" } else { "value" });
            let ordinal = declarations
                .iter()
                .position(|(candidate, _)| *candidate == param)
                .filter(|index| declarations[*index].1 == is_optional);
            assert_eq!(argument_ordinal_in(&reader, params, slot), ordinal);
            result.push((param == scope, is_optional, ordinal));
        }
        let consistent = declarations.iter().all(|(param, flag)| {
            declarations
                .iter()
                .all(|(other, other_flag)| param != other || flag == other_flag)
        });
        if has_pattern && consistent {
            assert_eq!(
                result
                    .last()
                    .map(|(scope, optional, _)| (*scope, *optional)),
                Some((true, false))
            );
        }
        result
    }

    proptest::proptest! {
        #![proptest_config(proptest::test_runner::Config::with_cases(64))]

        #[test]
        fn shared_parameter_completion_preserves_last_scope_and_source_ordinal(
            choices in proptest::collection::vec(0usize..3, 0..20),
            prefix_optional in proptest::bool::ANY,
            has_pattern in proptest::bool::ANY,
            multiple in proptest::bool::ANY,
        ) {
            check_shared_parameter_completion(&choices, prefix_optional, has_pattern, multiple);
        }
    }

    #[test]
    fn mixed_optional_shared_scope_keeps_last_flag_and_refuses_later_ordinal() {
        assert_eq!(
            check_shared_parameter_completion(&[1], false, true, false),
            vec![(false, true, Some(2)), (true, true, None)],
        );
    }
}
