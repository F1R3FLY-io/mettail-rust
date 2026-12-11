use super::actions::OwnedTerm;
use super::semantic_roster::{
    self, OwnedSemanticRoster, SemanticField, SemanticFieldKind, SourceSemanticField,
    SourceSemanticFieldKind,
};
use super::source::OwnedTokenSource;
use crate::wpda_rule_analysis::authored_descriptors::OwnedWpdaDescriptors;
use crate::wpda_rule_analysis::authored_synthesis::AuthoredRuleOrigin;
use crate::wpda_rule_analysis::synthetic::SyntheticRole;
use mettail_grammar_core::{
    AuthoredRuleId, CategoryId, CollectionKind, DynamicValue, NativeKind, ProductionId,
    RuntimeSourceHead, RuntimeSourceProjection, RuntimeSourceView, RuntimeSourceViewEvent,
    RuntimeSourceViewValue,
};
use mettail_semantic_key::collection_semantic_hash_pda::{
    CollectionSemanticHashItem, CollectionSemanticHashPda, CollectionSemanticHashStep,
};
use mettail_semantic_key::visitor::{self, ComposingSemanticSink, SemanticSink};
use mettail_semantic_key::{
    ContentKey, ContentKeyCache, ContentKeyCacheError, ContentKeyNodeIdentity, SemanticKeyBuilder,
};
use std::any::Any;
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

pub struct OwnedSemanticKeys {
    roster: OwnedSemanticRoster,
    fingerprint: Option<[u8; 32]>,
    authority: BTreeMap<(u16, u16), SourceAuthority>,
}

struct SourceAuthority {
    head: Option<RuntimeSourceHead>,
    production: Option<ProductionId>,
    authored: Option<AuthoredRuleId>,
    collection_categories: Option<(CategoryId, CategoryId)>,
}

enum Task<'value> {
    Node {
        value: &'value DynamicValue,
        category: CategoryId,
    },
    Length(usize),
    Finish {
        identity: ContentKeyNodeIdentity,
        cacheable: bool,
    },
}

impl OwnedSemanticKeys {
    pub fn new<P>(
        source: &OwnedTokenSource<'_, '_, '_, '_>,
        descriptors: &OwnedWpdaDescriptors<P>,
    ) -> Option<Self> {
        // Availability, not a failed-key fallback. The source already owns this
        // finite node roster; no text assembly or extra lexing is performed.
        if source
            .session()
            .nodes()
            .any(|(position, _)| source.session().hole_at(position.offset).is_some())
        {
            return None;
        }
        let roster = semantic_roster::derive(source.session().grammar(), descriptors)?;
        if roster.source_rules.values().any(|row| {
            row.fields.iter().any(|field| {
                matches!(
                    field.kind,
                    SourceSemanticFieldKind::Collection { kind: CollectionKind::PathMap, .. }
                )
            })
        }) {
            return None;
        }
        let mut authority = BTreeMap::new();
        for (category, rows) in descriptors.synthesis.per_category.iter().enumerate() {
            for (rule, payload) in rows.iter().enumerate() {
                let coordinate = (u16::try_from(category).ok()?, u16::try_from(rule).ok()?);
                let row = roster.source_rules.get(&coordinate)?;
                let entry = match payload.origin {
                    AuthoredRuleOrigin::User { production_index, .. } => {
                        let production = source
                            .session()
                            .grammar()
                            .productions
                            .get(production_index)?;
                        SourceAuthority {
                            head: Some(RuntimeSourceHead::Constructor(production.constructor)),
                            production: Some(production.id),
                            authored: production.authored,
                            collection_categories: None,
                        }
                    },
                    AuthoredRuleOrigin::Synthetic => {
                        let mut collection_categories = None;
                        let head = match payload.synthetic_role? {
                            SyntheticRole::Collection => {
                                let home = roster.categories.get(category)?.category;
                                let grammar = source.session().grammar();
                                let declaration = grammar
                                    .categories
                                    .get(home.0 as usize)
                                    .filter(|entry| entry.id == home)?;
                                let mettail_grammar_core::Carrier::Collection(carrier) =
                                    &declaration.carrier
                                else {
                                    return None;
                                };
                                let [field] = row.fields.as_slice() else {
                                    return None;
                                };
                                if field.optional
                                    || !matches!(field.kind, SourceSemanticFieldKind::Collection { kind, .. } if kind == carrier.kind)
                                {
                                    return None;
                                }
                                if carrier.kind == CollectionKind::Map {
                                    collection_categories = Some((
                                        grammar
                                            .categories
                                            .iter()
                                            .find(|entry| entry.name == carrier.key)?
                                            .id,
                                        grammar
                                            .categories
                                            .iter()
                                            .find(|entry| {
                                                Some(entry.name.as_str())
                                                    == carrier.value.as_deref()
                                            })?
                                            .id,
                                    ));
                                }
                                Some(RuntimeSourceHead::Collection { kind: carrier.kind })
                            },
                            SyntheticRole::Apply => {
                                let SourceSemanticFieldKind::Term(domain) = row.fields.get(1)?.kind
                                else {
                                    return None;
                                };
                                Some(RuntimeSourceHead::Apply { domain })
                            },
                            SyntheticRole::MApply => {
                                let SourceSemanticFieldKind::Collection {
                                    category: domain,
                                    kind: CollectionKind::List,
                                } = row.fields.get(1)?.kind
                                else {
                                    return None;
                                };
                                Some(RuntimeSourceHead::MApply { domain })
                            },
                            SyntheticRole::Lam | SyntheticRole::MLam => {
                                let SourceSemanticFieldKind::Scope { domain, .. } =
                                    row.fields.first()?.kind
                                else {
                                    return None;
                                };
                                Some(if payload.synthetic_role == Some(SyntheticRole::MLam) {
                                    RuntimeSourceHead::MLam { domain }
                                } else {
                                    RuntimeSourceHead::Lam { domain }
                                })
                            },
                            _ => None,
                        };
                        SourceAuthority {
                            head,
                            production: None,
                            authored: None,
                            collection_categories,
                        }
                    },
                };
                authority.insert(coordinate, entry);
            }
        }
        Some(Self {
            roster,
            fingerprint: Some(source.session().grammar().fingerprint().ok()?),
            authority,
        })
    }

    pub fn content_key(
        &self,
        term: &Arc<dyn Any + Send + Sync>,
        cache: &mut ContentKeyCache,
    ) -> Result<Option<ContentKey>, ContentKeyCacheError> {
        let Ok(owner) = term.clone().downcast::<OwnedTerm>() else {
            return Ok(None);
        };
        let category = self
            .roster
            .categories
            .get(usize::from(owner.category))
            .ok_or(ContentKeyCacheError::ConstructionInvariant)?
            .category;
        let limit = cache.max_key_bytes();
        let mut transaction = cache.transaction_for_root(owner.clone());
        let term_key = if let Some(source) = &owner.source {
            if let Some(key) = transaction.get(&owner) {
                key
            } else {
                let key =
                    self.closed_key(source.view(RuntimeSourceProjection::Syntax), category, limit)?;
                transaction.stage(owner.clone(), key)?
            }
        } else if contains_source(&owner.syntax) {
            if let Some(key) = transaction.get_borrowed(&owner.syntax) {
                key
            } else {
                let key = self.closed_key(owner.syntax.view(), category, limit)?;
                unsafe { transaction.stage_borrowed(&owner.syntax, key)? }
            }
        } else {
            let mut sink = unsafe { ComposingSemanticSink::new(&mut transaction) };
            self.walk(&owner.syntax, category, &mut sink)?;
            sink.into_result()?
        };
        let mut builder = SemanticKeyBuilder::with_max_bytes(limit);
        builder.write_u16(owner.category);
        builder.push_key(term_key);
        let key = builder.into_key()?;
        transaction.commit();
        Ok(Some(key))
    }

    fn walk<H: SemanticSink>(
        &self,
        value: &DynamicValue,
        category: CategoryId,
        state: &mut H,
    ) -> Result<(), ContentKeyCacheError> {
        let mut stack = vec![Task::Node { value, category }];
        let mut result = Ok(());
        visitor::drain(&mut stack, state, |task, stack, state| {
            if result.is_err() {
                return;
            }
            match task {
                Task::Node { value, category } => {
                    visitor::visit_node(
                        stack,
                        state,
                        true,
                        || ContentKeyNodeIdentity::of_ref(value),
                        |identity, cacheable| Task::Finish { identity, cacheable },
                        |stack, state| result = self.visit(value, category, stack, state),
                    );
                },
                Task::Length(length) => Hash::hash(&length, state),
                Task::Finish { identity, cacheable } => state.finish_node(identity, cacheable),
            }
        });
        result
    }

    #[inline(never)]
    fn visit<'value, H: SemanticSink>(
        &self,
        value: &'value DynamicValue,
        category: CategoryId,
        stack: &mut Vec<Task<'value>>,
        state: &mut H,
    ) -> Result<(), ContentKeyCacheError> {
        let invalid = ContentKeyCacheError::ConstructionInvariant;
        let declaration = self
            .roster
            .categories
            .iter()
            .find(|declaration| declaration.category == category)
            .ok_or_else(|| invalid.clone())?;
        match value {
            DynamicValue::Term(term) => {
                if term.category != category {
                    return Err(invalid);
                }
                let constructor = self
                    .roster
                    .constructors
                    .get(&(category, term.constructor))
                    .ok_or_else(|| invalid.clone())?;
                if constructor.fields.len() != term.fields.len() {
                    return Err(invalid);
                }
                if constructor.transparent {
                    let ([field], [value]) =
                        (constructor.fields.as_slice(), term.fields.as_slice())
                    else {
                        return Err(invalid);
                    };
                    if !matches!(field.kind, SemanticFieldKind::Term) {
                        return Err(invalid);
                    }
                    visitor::transparent(stack, || Task::Node { value, category: field.category });
                } else {
                    visitor::tagged(stack, state, constructor.local_tag, |stack, _| {
                        for (field, value) in constructor.fields.iter().zip(&term.fields).rev() {
                            match field.kind {
                                SemanticFieldKind::Term => {
                                    stack.push(Task::Node { value, category: field.category });
                                },
                                SemanticFieldKind::OrderedList => {
                                    let DynamicValue::Collection {
                                        kind: CollectionKind::List,
                                        entries,
                                    } = value
                                    else {
                                        return Err(invalid.clone());
                                    };
                                    visitor::ordered(
                                        stack,
                                        entries.iter(),
                                        |value| Task::Node { value, category: field.category },
                                        || entries.len(),
                                        Task::Length,
                                    );
                                },
                            }
                        }
                        Ok(())
                    })?;
                }
            },
            DynamicValue::NativeVariable { category: actual, variable }
                if *actual == category && declaration.variable =>
            {
                visitor::variable(state, |state| {
                    visitor::free_variable(state, || variable.pretty_name.as_deref())
                });
            },
            DynamicValue::Text(value) if declaration.native == Some(NativeKind::Str) => {
                visitor::literal(state, declaration.literal_tag.ok_or(invalid)?, value);
            },
            DynamicValue::Boolean(value) if declaration.native == Some(NativeKind::Bool) => {
                visitor::literal(state, declaration.literal_tag.ok_or(invalid)?, value);
            },
            DynamicValue::Integer(value)
                if declaration.native.is_some_and(NativeKind::is_integer)
                    && declaration.literal_tag.is_some() =>
            {
                visitor::numeric(state, 0xFE, || {
                    num_bigint::BigInt::from(*value).to_signed_bytes_le()
                });
            },
            _ => return Err(invalid),
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum ClosedExpectation {
    Category(CategoryId),
    Field(SourceSemanticField),
    Pair(CategoryId, CategoryId),
    NativeCollection(SourceSemanticField, CategoryId),
}

enum ClosedFields<'a> {
    Source {
        fields: &'a [SourceSemanticField],
        collection_categories: Option<(CategoryId, CategoryId)>,
    },
    Flat(&'a [SemanticField]),
}

impl ClosedFields<'_> {
    fn len(&self) -> usize {
        match self {
            Self::Source { fields, .. } => fields.len(),
            Self::Flat(fields) => fields.len(),
        }
    }

    fn get(&self, index: usize) -> Option<ClosedExpectation> {
        match self {
            Self::Source { fields, collection_categories } => {
                // A native collection row has only collection fields. A field of another
                // kind expects nothing, which `closed_key` reports as
                // `ContentKeyCacheError::ConstructionInvariant`.
                fields.get(index).copied().and_then(|mut field| {
                    if let Some((key, value)) = collection_categories {
                        let SourceSemanticFieldKind::Collection { kind, .. } = field.kind else {
                            return None;
                        };
                        field.kind = SourceSemanticFieldKind::Collection { category: *key, kind };
                        Some(ClosedExpectation::NativeCollection(field, *value))
                    } else {
                        Some(ClosedExpectation::Field(field))
                    }
                })
            },
            Self::Flat(fields) => fields.get(index).map(|field| {
                ClosedExpectation::Field(SourceSemanticField {
                    optional: false,
                    kind: match field.kind {
                        SemanticFieldKind::Term => SourceSemanticFieldKind::Term(field.category),
                        SemanticFieldKind::OrderedList => SourceSemanticFieldKind::Collection {
                            category: field.category,
                            kind: CollectionKind::List,
                        },
                    },
                })
            }),
        }
    }
}

enum ClosedKey {
    Value(ContentKey),
    Pair(ContentKey, ContentKey),
}

enum ClosedFrameKind<'a> {
    Fields {
        fields: ClosedFields<'a>,
        next: usize,
    },
    Children {
        expected: ClosedExpectation,
        remaining: usize,
    },
    Collection {
        category: CategoryId,
        value_category: CategoryId,
        kind: CollectionKind,
        remaining: usize,
        entries: Vec<ClosedKey>,
    },
    Pair {
        category: CategoryId,
        value_category: CategoryId,
        remaining: usize,
        keys: Vec<ContentKey>,
    },
    Leaf,
}

struct ClosedFrame<'a> {
    kind: ClosedFrameKind<'a>,
    key: SemanticKeyBuilder,
}

impl ClosedFrame<'_> {
    fn expected(&self) -> Option<ClosedExpectation> {
        match &self.kind {
            ClosedFrameKind::Fields { fields, next } => fields.get(*next),
            ClosedFrameKind::Children { expected, remaining } if *remaining > 0 => Some(*expected),
            ClosedFrameKind::Collection {
                category,
                value_category,
                kind,
                remaining,
                ..
            } if *remaining > 0 => Some(if *kind == CollectionKind::Map {
                ClosedExpectation::Pair(*category, *value_category)
            } else {
                ClosedExpectation::Category(*category)
            }),
            ClosedFrameKind::Pair { category, value_category, remaining, .. } if *remaining > 0 => {
                Some(ClosedExpectation::Category(if *remaining == 2 {
                    *category
                } else {
                    *value_category
                }))
            },
            _ => None,
        }
    }

    fn accept(&mut self, key: ClosedKey) -> Result<(), ContentKeyCacheError> {
        let invalid = ContentKeyCacheError::ConstructionInvariant;
        match &mut self.kind {
            ClosedFrameKind::Fields { fields, next } if *next < fields.len() => {
                let ClosedKey::Value(key) = key else {
                    return Err(invalid);
                };
                self.key.push_key(key);
                *next += 1;
            },
            ClosedFrameKind::Children { remaining, .. } if *remaining > 0 => {
                let ClosedKey::Value(key) = key else {
                    return Err(invalid);
                };
                self.key.push_key(key);
                *remaining -= 1;
            },
            ClosedFrameKind::Collection { entries, remaining, .. } if *remaining > 0 => {
                entries.push(key);
                *remaining -= 1;
            },
            ClosedFrameKind::Pair { keys, remaining, .. } if *remaining > 0 => {
                let ClosedKey::Value(key) = key else {
                    return Err(invalid);
                };
                keys.push(key);
                *remaining -= 1;
            },
            _ => return Err(invalid),
        }
        Ok(())
    }

    fn finish(mut self) -> Result<ClosedKey, ContentKeyCacheError> {
        let invalid = ContentKeyCacheError::ConstructionInvariant;
        match self.kind {
            ClosedFrameKind::Fields { fields, next } if fields.len() != next => {
                return Err(invalid)
            },
            ClosedFrameKind::Children { remaining, .. } if remaining != 0 => return Err(invalid),
            ClosedFrameKind::Pair { remaining, mut keys, .. } => {
                if remaining != 0 || keys.len() != 2 {
                    return Err(invalid);
                }
                let value = keys.pop().ok_or_else(|| invalid.clone())?;
                let key = keys.pop().ok_or(invalid)?;
                return Ok(ClosedKey::Pair(key, value));
            },
            ClosedFrameKind::Collection { kind, remaining, entries, .. } => {
                if remaining != 0 {
                    return Err(invalid);
                }
                let items = entries
                    .iter()
                    .map(|entry| match (kind, entry) {
                        (CollectionKind::Map, ClosedKey::Pair(key, value)) => {
                            Ok(CollectionSemanticHashItem::pair(key, value))
                        },
                        (CollectionKind::Bag, ClosedKey::Value(key)) => {
                            Ok(CollectionSemanticHashItem::repeated(key, 1))
                        },
                        (CollectionKind::Set, ClosedKey::Value(key)) => {
                            Ok(CollectionSemanticHashItem::unary(key))
                        },
                        _ => Err(invalid.clone()),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let limit = self.key.max_key_bytes();
                let mut worker = match kind {
                    CollectionKind::Bag => {
                        CollectionSemanticHashPda::bag_with_max_bytes(entries.len(), items, limit)
                    },
                    CollectionKind::Set => {
                        CollectionSemanticHashPda::set_with_max_bytes(items, limit)
                    },
                    CollectionKind::Map => {
                        CollectionSemanticHashPda::map_with_max_bytes(items, limit)
                    },
                    _ => return Err(invalid),
                };
                loop {
                    match worker.resume() {
                        CollectionSemanticHashStep::Hash { value, state, .. } => unsafe {
                            (*state).push_key((&*value.cast::<ContentKey>()).clone());
                        },
                        CollectionSemanticHashStep::WriteU8(value) => self.key.write_u8(value),
                        CollectionSemanticHashStep::WriteUsize(value) => {
                            Hash::hash(&value, &mut self.key)
                        },
                        CollectionSemanticHashStep::WriteKey(key) => self.key.push_framed_key(key),
                        CollectionSemanticHashStep::Error(error) => return Err(error),
                        CollectionSemanticHashStep::Done => break,
                    }
                }
            },
            _ => {},
        }
        self.key.into_key().map(ClosedKey::Value)
    }
}

fn contains_source(value: &DynamicValue) -> bool {
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        match value {
            DynamicValue::Source { .. } => return true,
            DynamicValue::Term(term) => pending.extend(&term.fields),
            DynamicValue::Sequence(values) | DynamicValue::Collection { entries: values, .. } => {
                pending.extend(values);
            },
            _ => {},
        }
    }
    false
}

impl OwnedSemanticKeys {
    fn closed_key(
        &self,
        view: RuntimeSourceView<'_>,
        category: CategoryId,
        limit: usize,
    ) -> Result<ContentKey, ContentKeyCacheError> {
        let invalid = ContentKeyCacheError::ConstructionInvariant;
        let mut frames: Vec<ClosedFrame<'_>> = Vec::new();
        let mut result = None;
        for event in view {
            match event.map_err(|_| invalid.clone())? {
                RuntimeSourceViewEvent::Value(value) => {
                    if result.is_some() {
                        return Err(invalid);
                    }
                    let expected = match frames.last() {
                        Some(frame) => frame.expected().ok_or_else(|| invalid.clone())?,
                        None => ClosedExpectation::Category(category),
                    };
                    frames.push(self.closed_frame(value, expected, limit)?);
                },
                RuntimeSourceViewEvent::End => {
                    let key = frames.pop().ok_or_else(|| invalid.clone())?.finish()?;
                    if let Some(parent) = frames.last_mut() {
                        parent.accept(key)?;
                    } else {
                        let ClosedKey::Value(key) = key else {
                            return Err(invalid);
                        };
                        if result.replace(key).is_some() {
                            return Err(invalid);
                        }
                    }
                },
            }
        }
        if !frames.is_empty() {
            return Err(invalid);
        }
        result.ok_or(invalid)
    }

    fn closed_frame(
        &self,
        value: RuntimeSourceViewValue<'_>,
        expected: ClosedExpectation,
        limit: usize,
    ) -> Result<ClosedFrame<'_>, ContentKeyCacheError> {
        let invalid = ContentKeyCacheError::ConstructionInvariant;
        let mut key = SemanticKeyBuilder::with_max_bytes(limit);
        let (expected, collection_value) = match expected {
            ClosedExpectation::NativeCollection(field, value_category) => {
                (ClosedExpectation::Field(field), Some(value_category))
            },
            expected => (expected, None),
        };
        let category = match expected {
            // The match above has already read a native collection as its field.
            ClosedExpectation::NativeCollection(..) => return Err(invalid),
            ClosedExpectation::Pair(category, value_category) => {
                if !matches!(value, RuntimeSourceViewValue::Sequence(2)) {
                    return Err(invalid);
                }
                return Ok(ClosedFrame {
                    kind: ClosedFrameKind::Pair {
                        category,
                        value_category,
                        remaining: 2,
                        keys: Vec::new(),
                    },
                    key,
                });
            },
            ClosedExpectation::Field(mut field) if field.optional => {
                let RuntimeSourceViewValue::Optional(present) = value else {
                    return Err(invalid);
                };
                key.write_u8(u8::from(present));
                field.optional = false;
                return Ok(ClosedFrame {
                    kind: ClosedFrameKind::Children {
                        expected: ClosedExpectation::Field(field),
                        remaining: usize::from(present),
                    },
                    key,
                });
            },
            ClosedExpectation::Field(field) => match field.kind {
                SourceSemanticFieldKind::Term(category) => category,
                SourceSemanticFieldKind::GuestBody => {
                    let RuntimeSourceViewValue::GuestBody { capture, selector, bounds } = value
                    else {
                        return Err(invalid);
                    };
                    mettail_grammar_core::hash_flt_structural(
                        capture,
                        &selector.as_var(),
                        bounds,
                        capture.position,
                        &mut key,
                    );
                    return Ok(ClosedFrame { kind: ClosedFrameKind::Leaf, key });
                },
                SourceSemanticFieldKind::Predicate => {
                    let RuntimeSourceViewValue::Predicate(predicate) = value else {
                        return Err(invalid);
                    };
                    Hash::hash(predicate, &mut key);
                    return Ok(ClosedFrame { kind: ClosedFrameKind::Leaf, key });
                },
                SourceSemanticFieldKind::Text => {
                    let RuntimeSourceViewValue::Text(text) = value else {
                        return Err(invalid);
                    };
                    Hash::hash(text, &mut key);
                    return Ok(ClosedFrame { kind: ClosedFrameKind::Leaf, key });
                },
                SourceSemanticFieldKind::Scope { body, multiple, .. } => {
                    let RuntimeSourceViewValue::Scope { variables, multiple: actual } = value
                    else {
                        return Err(invalid);
                    };
                    if actual != multiple || (!multiple && variables.len() != 1) {
                        return Err(invalid);
                    }
                    Hash::hash(&variables.len(), &mut key);
                    return Ok(ClosedFrame {
                        kind: ClosedFrameKind::Children {
                            expected: ClosedExpectation::Category(body),
                            remaining: 1,
                        },
                        key,
                    });
                },
                SourceSemanticFieldKind::Collection { category, kind } => {
                    let length = match value {
                        RuntimeSourceViewValue::Collection { kind: actual, length }
                            if actual == kind =>
                        {
                            length
                        },
                        RuntimeSourceViewValue::Sequence(0) if kind == CollectionKind::List => 0,
                        _ => return Err(invalid),
                    };
                    let frame = if kind == CollectionKind::List {
                        Hash::hash(&length, &mut key);
                        ClosedFrameKind::Children {
                            expected: ClosedExpectation::Category(category),
                            remaining: length,
                        }
                    } else if matches!(
                        kind,
                        CollectionKind::Bag | CollectionKind::Set | CollectionKind::Map
                    ) {
                        ClosedFrameKind::Collection {
                            category,
                            value_category: collection_value.unwrap_or(category),
                            kind,
                            remaining: length,
                            entries: Vec::new(),
                        }
                    } else {
                        return Err(invalid);
                    };
                    return Ok(ClosedFrame { kind: frame, key });
                },
                _ => return Err(invalid),
            },
            ClosedExpectation::Category(category) => category,
        };
        let declaration = self
            .roster
            .categories
            .iter()
            .find(|entry| entry.category == category)
            .ok_or_else(|| invalid.clone())?;
        let kind = match value {
            RuntimeSourceViewValue::Term {
                origin, category: actual, head, fields, ..
            } => {
                if actual != category {
                    return Err(invalid);
                }
                let (observed, tag, transparent) = if let Some(origin) = origin {
                    if self.fingerprint != Some(origin.grammar_fingerprint)
                        || origin.category != category
                        || self
                            .roster
                            .categories
                            .get(usize::from(origin.engine_category))
                            .is_none_or(|entry| entry.category != category)
                    {
                        return Err(invalid);
                    }
                    let coordinate = (
                        origin.engine_category,
                        origin.engine_rule.ok_or_else(|| invalid.clone())?,
                    );
                    let authority = self
                        .authority
                        .get(&coordinate)
                        .ok_or_else(|| invalid.clone())?;
                    if authority.head != Some(head)
                        || authority.production != origin.production
                        || authority.authored != origin.authored
                    {
                        return Err(invalid);
                    }
                    let row = self
                        .roster
                        .source_rules
                        .get(&coordinate)
                        .ok_or_else(|| invalid.clone())?;
                    (
                        ClosedFields::Source {
                            fields: &row.fields,
                            collection_categories: authority.collection_categories,
                        },
                        row.local_tag,
                        row.transparent,
                    )
                } else {
                    let RuntimeSourceHead::Constructor(constructor) = head else {
                        return Err(invalid);
                    };
                    let row = self
                        .roster
                        .constructors
                        .get(&(category, constructor))
                        .ok_or_else(|| invalid.clone())?;
                    (ClosedFields::Flat(&row.fields), row.local_tag, row.transparent)
                };
                if observed.len() != fields {
                    return Err(invalid);
                }
                if transparent {
                    if fields != 1
                        || !matches!(
                            observed.get(0),
                            Some(ClosedExpectation::Field(SourceSemanticField {
                                optional: false,
                                kind: SourceSemanticFieldKind::Term(_),
                            }))
                        )
                    {
                        return Err(invalid);
                    }
                } else {
                    key.write_u8(tag);
                }
                ClosedFrameKind::Fields { fields: observed, next: 0 }
            },
            RuntimeSourceViewValue::FreeVariable { category: actual, variable }
                if actual == category && declaration.variable =>
            {
                visitor::variable(&mut key, |key| {
                    visitor::free_variable(key, || variable.pretty_name.as_deref())
                });
                ClosedFrameKind::Leaf
            },
            RuntimeSourceViewValue::BoundVariable { category: actual, variable }
                if actual == category && declaration.variable =>
            {
                visitor::variable(&mut key, |key| {
                    visitor::bound_variable(
                        key,
                        |key| Hash::hash(&variable.scope, key),
                        |key| Hash::hash(&variable.binder, key),
                    )
                });
                ClosedFrameKind::Leaf
            },
            RuntimeSourceViewValue::Text(text) if declaration.native == Some(NativeKind::Str) => {
                visitor::literal(&mut key, declaration.literal_tag.ok_or(invalid)?, text);
                ClosedFrameKind::Leaf
            },
            RuntimeSourceViewValue::Scalar(value) => {
                let mut pending = Vec::new();
                self.visit(value, category, &mut pending, &mut key)?;
                if !pending.is_empty() {
                    return Err(invalid);
                }
                ClosedFrameKind::Leaf
            },
            _ => return Err(invalid),
        };
        Ok(ClosedFrame { kind, key })
    }
}

#[cfg(test)]
mod tests {
    use super::super::semantic_roster::{SemanticCategory, SemanticConstructor, SemanticField};
    use super::*;
    use mettail_grammar_core::{ConstructorId, DynamicTerm, SourceSpan};
    use mettail_semantic_key::FramedSemanticKeyHasher;

    #[test]
    fn borrowed_variable_projection_uses_original_bytes_and_keeps_category_frame() {
        let keys = OwnedSemanticKeys {
            fingerprint: None,
            authority: BTreeMap::new(),
            roster: OwnedSemanticRoster {
                source_rules: std::collections::BTreeMap::new(),
                variants: Vec::new(),
                categories: vec![
                    SemanticCategory {
                        category: CategoryId(0),
                        native: None,
                        literal_tag: None,
                        variable: true,
                    },
                    SemanticCategory {
                        category: CategoryId(1),
                        native: Some(NativeKind::Str),
                        literal_tag: Some(1),
                        variable: true,
                    },
                ],
                constructors: [(
                    (CategoryId(0), ConstructorId(0)),
                    SemanticConstructor {
                        local_tag: 0,
                        transparent: true,
                        fields: vec![SemanticField {
                            category: CategoryId(1),
                            kind: SemanticFieldKind::Term,
                        }],
                    },
                )]
                .into_iter()
                .collect(),
            },
        };
        let variable = mettail_grammar_core::native_variable::get_or_create_var("a");
        let leaf = |category| DynamicValue::NativeVariable { category, variable: variable.clone() };
        let carrier = |category, syntax: DynamicValue| -> Arc<dyn Any + Send + Sync> {
            Arc::new(OwnedTerm {
                source: None,
                category,
                production: None,
                value: syntax.clone(),
                syntax,
                span: SourceSpan { start: 0, end: 1 },
            })
        };
        let direct = carrier(0, leaf(CategoryId(0)));
        let projected = carrier(
            0,
            DynamicValue::Term(Box::new(DynamicTerm {
                category: CategoryId(0),
                constructor: ConstructorId(0),
                fields: vec![leaf(CategoryId(1))],
                span: SourceSpan { start: 0, end: 1 },
            })),
        );
        let scalar = carrier(1, leaf(CategoryId(1)));
        let mut cache = ContentKeyCache::default();
        let direct_key = keys
            .content_key(&direct, &mut cache)
            .expect("bounded direct key")
            .expect("admitted direct variable");
        assert_eq!(
            direct_key,
            keys.content_key(&projected, &mut cache)
                .expect("bounded projected key")
                .expect("admitted transparent projection")
        );
        assert_ne!(
            direct_key,
            keys.content_key(&scalar, &mut cache)
                .expect("bounded scalar key")
                .expect("admitted scalar variable")
        );

        // The original generated free-variable write body, with its root frame.
        let mut flat = FramedSemanticKeyHasher::default();
        flat.write_u16(0);
        flat.write_u8(0xFB);
        flat.write_u8(0);
        flat.write_u8(1);
        Hash::hash("a", &mut flat);
        assert_eq!(direct_key.as_bytes(), flat.into_key());

        let mut no_entries = ContentKeyCache::with_max_entries(0);
        assert_eq!(keys.content_key(&direct, &mut no_entries), Ok(Some(direct_key)));
        assert!(no_entries.is_empty());
        let mut no_bytes = ContentKeyCache::with_limits(64, 0);
        assert!(matches!(
            keys.content_key(&direct, &mut no_bytes),
            Err(ContentKeyCacheError::KeyBytesExhausted { limit: 0, .. })
        ));
    }
}
