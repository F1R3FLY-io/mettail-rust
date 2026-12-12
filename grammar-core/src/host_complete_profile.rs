//! Versioned, data-only profile of a complete host codec (profile ABI 3).
//!
//! A V3 record routes every category and every semantic operator of one
//! language version. A host codec of the record can carry every value of the
//! language, not only selected roots (V2) or ground scalars (V1). The host
//! signature is a function δ of the routes ([`derive_theory_signature_v3`]):
//! the record stores the result, and validation derives it again. The record
//! also names the grammar, the semantic signature, the machine image and the
//! codec that it was derived with. An installer compares each of them with an
//! independently compiled provider before it binds the record.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

use crate::{
    projection_core::{host_commitment, validate_host_signature_roster},
    CategoryId, CollectionKind, ProjectionHostProfileDigestsV1, ProjectionHostProfileErrorV1,
    ProjectionHostSignatureV1, SemanticAtomSchemaV1, SemanticBuiltinAtomV1, SemanticFieldSchemaV1,
    SemanticOperatorDeclV1, SemanticOperatorId, SemanticOperatorOriginV1, SemanticWithheldShapeV2,
    TheoryConstructorV1, TheoryLiteralCarrierV1, TheorySortKindV1, TheorySortV1,
    PARSER_IMAGE_ABI_V1, SEMANTIC_MACHINE_IMAGE_ABI_V1, SEMANTIC_MACHINE_IMAGE_ABI_V2,
    SEMANTIC_SIGNATURE_ABI_V1, SEMANTIC_SIGNATURE_ABI_V2,
};

pub const PROJECTION_HOST_COMPLETE_PROFILE_ABI_V3: u16 = 3;

const PROFILE_DOMAIN_V3: &[u8] = b"mettail-projection-host-complete-profile/3\0";
const SIGNATURE_DOMAIN_V3: &[u8] = b"mettail-projection-host-complete-profile/signature/3\0";
const CODEC_DOMAIN_V3: &[u8] = b"mettail-projection-host-complete-profile/codec/3\0";

/// How a category appears in the host signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum HostCategoryRoleV3 {
    /// A syntax sort whose operators are host constructors.
    Object,
    /// A syntax sort of a closed data category: every operator has the inert
    /// origin.
    ClosedData,
    /// A literal sort: the category has one operator, which carries `atom` as
    /// its payload and has only `Unit` fields. Its values are host literals,
    /// so the operator has no host constructor.
    Literal { atom: u32 },
}

/// The route of one category. The roles are not a choice: validation derives
/// the role of each category from its operators and compares it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HostCategoryRouteV3 {
    pub category: CategoryId,
    /// The grammar name of the category, which is also its host sort name.
    pub name: String,
    pub role: HostCategoryRoleV3,
}

/// The route of one semantic operator.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HostOperatorRouteV3 {
    /// The declaration of the semantic signature at the same index. An
    /// installer requires it to equal the provider declaration.
    pub declaration: SemanticOperatorDeclV1,
    /// The `Bytes` fields that carry an exact FLT template, in ascending order.
    pub flt_template_fields: Vec<u32>,
    /// The host constructor: the declaration label, which has the form
    /// `{language}::{category}::{name}`. `None` for the operator of a literal
    /// category.
    pub theory_constructor: Option<String>,
}

/// An auxiliary host sort that δ adds to the category sorts. `{L}` is the
/// language name, and a category stands for its name. The derived set is
/// ordered by this type, so the sort roster is canonical.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum HostAuxiliarySortV3 {
    /// `{L}::Sequence::{E}`: a List collection of `E`.
    Sequence { element: CategoryId },
    /// `{L}::Option::{C}`, with the constructors `None` and `Some(C)`.
    Option { category: CategoryId },
    /// `{L}::OptionalSequence::{E}`, with `None` and
    /// `Some({L}::Sequence::{E})`.
    OptionalSequence { element: CategoryId },
    /// `{L}::{kind}::{V}`, or `{L}::{kind}::{K}::{V}` for a keyed kind whose
    /// element is the pair sort `{L}::Pair::{K}::{V}`.
    Collection {
        kind: CollectionKind,
        key: Option<CategoryId>,
        value: CategoryId,
    },
    /// `{L}::Pair::{K}::{V}`: the product of `K` and `V`, one keyed entry.
    Pair { key: CategoryId, value: CategoryId },
    /// `{L}::Scope::{D}::{B}`: the product of `{L}::Arity` and `B`.
    Scope { domain: CategoryId, body: CategoryId },
    /// `{L}::OptionalScope::{D}::{B}`, with `None` and
    /// `Some({L}::Scope::{D}::{B})`.
    OptionalScope { domain: CategoryId, body: CategoryId },
    /// `{L}::Index`: a Bytes literal that holds the machine payload of a
    /// variable.
    Index,
    /// `{L}::Arity`: an Integer literal, the arity of a scope.
    Arity,
    /// `{L}::Token`: a String literal.
    Token,
    /// `{L}::OptionalToken`, with `None` and `Some({L}::Token)`.
    OptionalToken,
    /// `{L}::Literal::{atom}`: the literal sort of one atom schema.
    Literal { atom: u32 },
    /// `{L}::Bytes`: a Bytes literal.
    Bytes,
    /// `{L}::Unit`: a Unit literal.
    Unit,
    /// `{L}::FltTemplate`: a Bytes literal that holds an exact FLT template.
    FltTemplate,
    /// `{L}::Inert::{C}`: a Bytes literal that carries an inert value of the
    /// object category `C`, in the inert codec of the record.
    Inert { category: CategoryId },
}

/// The identity of the executable host codec.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct HostCompleteCodecIdentityV3 {
    /// The provider codec ABI, which is also the name of its structural-codec
    /// capability.
    pub provider_abi: String,
    /// The provider epoch that the record was compiled for.
    pub provider_epoch: u64,
    /// The semantic key ABI of the values that cross the boundary.
    pub semantic_key_abi: u16,
    /// The ABI of the codec of inert values.
    pub inert_par_codec_abi: String,
    /// The commitment to the executable codec. It equals the code commitment
    /// of the capability manifest.
    pub executable_commitment: [u8; 32],
}

/// Raw, versioned profile of a complete host codec. It is never a trust root.
/// Vector order is significant: category and operator routes are positional.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProjectionHostCompleteProfilePayloadV3 {
    pub abi: u16,
    pub language: String,
    pub version: String,
    pub grammar_fingerprint: [u8; 32],
    pub parser_abi: u16,
    pub semantic_signature_abi: u16,
    pub semantic_signature_fingerprint: [u8; 32],
    pub machine_abi: u16,
    pub machine_fingerprint: [u8; 32],
    pub atom_schemas: Vec<SemanticAtomSchemaV1>,
    pub categories: Vec<HostCategoryRouteV3>,
    pub operators: Vec<HostOperatorRouteV3>,
    pub auxiliaries: Vec<HostAuxiliarySortV3>,
    /// The derived host signature with its signature and codec fingerprints.
    pub signature: ProjectionHostSignatureV1,
    pub codec: HostCompleteCodecIdentityV3,
}

/// Portable data record with claims that admission computes again.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProjectionHostCompleteProfileRecordV3 {
    pub payload: ProjectionHostCompleteProfilePayloadV3,
    pub claimed_digests: ProjectionHostProfileDigestsV1,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProjectionHostCompleteProfileErrorV3 {
    UnsupportedProfileAbi(u16),
    InvalidHeader(&'static str),
    /// A category route is not dense, or its name is empty, repeated or
    /// qualified.
    InvalidCategory(CategoryId),
    /// An operator route is not dense or names an unknown category.
    InvalidOperator(SemanticOperatorId),
    /// The declared role of a category is not the role of its operators.
    InvalidRole(CategoryId),
    /// The host constructor of an operator is not its qualified label, or a
    /// literal operator has one.
    InvalidConstructorName(SemanticOperatorId),
    /// A template field is not an ascending index of a `Bytes` field.
    InvalidTemplateField {
        operator: SemanticOperatorId,
        field: u32,
    },
    /// An opaque field: a V3 codec is built-in only.
    UnsupportedField {
        operator: SemanticOperatorId,
        field: u32,
    },
    /// An external or unknown atom schema: a V3 codec is built-in only.
    UnsupportedAtom(u32),
    /// The stored host signature is not the derived one.
    DerivedSignatureMismatch,
    InvalidSignature(ProjectionHostProfileErrorV1),
    /// The embedded signature or codec fingerprint is not the computed one.
    SignatureFingerprintMismatch,
    Encoding(String),
    Decoding(String),
    NoncanonicalEncoding,
    ClaimedDigestMismatch,
}

/// The host signature that δ derives from the routes of a language.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostCompleteSignatureV3 {
    pub auxiliaries: Vec<HostAuxiliarySortV3>,
    pub sorts: Vec<TheorySortV1>,
    pub constructors: Vec<TheoryConstructorV1>,
}

/// δ: the host signature of the routes of `language`.
///
/// The sorts are the categories in route order, then the auxiliary sorts in
/// [`HostAuxiliarySortV3`] order. The constructors are those of the operators
/// of non-literal categories in route order, then the `None` and `Some`
/// constructors of the optional auxiliary sorts in auxiliary order. An
/// operator constructor is named by its label; its domain is the payload sort,
/// if any, then one sort for each field:
///
/// | Field schema | Host sort |
/// |---|---|
/// | `Child{c}`, `Withheld{c, Single}` | `c` |
/// | `Optional{c}`, `Withheld{c, Optional}` | `{L}::Option::{c}` |
/// | `Sequence{e}`, `Withheld{e, Sequence}` | `{L}::Sequence::{e}` |
/// | `OptionalSequence{e}`, `Withheld{e, OptionalSequence}` | `{L}::OptionalSequence::{e}` |
/// | `Collection{k, None, v}` | `{L}::{k}::{v}` |
/// | `Collection{k, Some(c), v}`, `PathMap{c, v}` | `{L}::{k}::{c}::{v}` |
/// | `Scope{d, b}` | `{L}::Scope::{d}::{b}` |
/// | `OptionalScope{d, b}` | `{L}::OptionalScope::{d}::{b}` |
/// | `Variable` | `{L}::Index` |
/// | `Atom{s}`, a payload of schema `s` | `{L}::Literal::{s}` |
/// | `TokenText` | `{L}::Token` |
/// | `OptionalTokenText` | `{L}::OptionalToken` |
/// | `Unit` | `{L}::Unit` |
/// | `Bytes` | `{L}::Bytes`, or `{L}::FltTemplate` for a template field |
///
/// Each object category `c` also gets `{L}::Inert::{c}`. An opaque field and
/// an external atom are refused. δ can map two guest forms to one host sort
/// (a withheld receiver and a child are both `c`), so an inverse codec is
/// directed by the expected guest field schema.
pub fn derive_theory_signature_v3(
    language: &str,
    atom_schemas: &[SemanticAtomSchemaV1],
    categories: &[HostCategoryRouteV3],
    operators: &[HostOperatorRouteV3],
) -> Result<HostCompleteSignatureV3, ProjectionHostCompleteProfileErrorV3> {
    use HostAuxiliarySortV3 as Auxiliary;
    let mut auxiliaries = BTreeSet::new();
    for route in categories {
        if let HostCategoryRoleV3::Object = route.role {
            auxiliaries.insert(Auxiliary::Inert { category: route.category });
        }
    }
    let mut operator_constructors = 0usize;
    for route in operators {
        let declaration = &route.declaration;
        if let HostCategoryRoleV3::Literal { .. } =
            category_route(categories, declaration.category)?.role
        {
            continue;
        }
        operator_constructors += 1;
        if let Some(atom) = declaration.payload {
            insert_with_dependencies(&mut auxiliaries, Auxiliary::Literal { atom });
        }
        for (index, schema) in declaration.fields.iter().enumerate() {
            if let HostSortRef::Auxiliary(auxiliary) = field_sort(route, index, schema)? {
                insert_with_dependencies(&mut auxiliaries, auxiliary);
            }
        }
    }

    let mut sorts = Vec::with_capacity(categories.len().saturating_add(auxiliaries.len()));
    for route in categories {
        let literal = match route.role {
            HostCategoryRoleV3::Object | HostCategoryRoleV3::ClosedData => None,
            HostCategoryRoleV3::Literal { atom } => Some(atom_carrier(atom_schemas, atom)?),
        };
        sorts.push(TheorySortV1 {
            name: route.name.clone(),
            kind: TheorySortKindV1::Syntax { literal },
        });
    }
    for auxiliary in &auxiliaries {
        sorts.push(auxiliary_sort(language, atom_schemas, categories, *auxiliary)?);
    }

    let optional_sorts = auxiliaries
        .iter()
        .filter(|auxiliary| optional_value_sort(**auxiliary).is_some())
        .count();
    let mut constructors =
        Vec::with_capacity(operator_constructors.saturating_add(optional_sorts.saturating_mul(2)));
    for route in operators {
        let declaration = &route.declaration;
        let category = category_route(categories, declaration.category)?;
        if let HostCategoryRoleV3::Literal { .. } = category.role {
            continue;
        }
        let payload_sorts = usize::from(declaration.payload.is_some());
        let mut domain = Vec::with_capacity(declaration.fields.len().saturating_add(payload_sorts));
        if let Some(atom) = declaration.payload {
            domain.push(auxiliary_name(language, categories, Auxiliary::Literal { atom })?);
        }
        for (index, schema) in declaration.fields.iter().enumerate() {
            domain.push(sort_name(language, categories, field_sort(route, index, schema)?)?);
        }
        constructors.push(TheoryConstructorV1 {
            name: declaration.label.clone(),
            domain,
            codomain: category.name.clone(),
        });
    }
    for auxiliary in &auxiliaries {
        let Some(value) = optional_value_sort(*auxiliary) else {
            continue;
        };
        let name = auxiliary_name(language, categories, *auxiliary)?;
        let value = sort_name(language, categories, value)?;
        constructors.push(TheoryConstructorV1 {
            name: format!("{name}::None"),
            domain: Vec::new(),
            codomain: name.clone(),
        });
        constructors.push(TheoryConstructorV1 {
            name: format!("{name}::Some"),
            domain: vec![value],
            codomain: name,
        });
    }
    Ok(HostCompleteSignatureV3 {
        auxiliaries: auxiliaries.into_iter().collect(),
        sorts,
        constructors,
    })
}

/// The host sort of a field or a payload.
#[derive(Clone, Copy)]
enum HostSortRef {
    Category(CategoryId),
    Auxiliary(HostAuxiliarySortV3),
}

/// δ of field `index` of `route`.
fn field_sort(
    route: &HostOperatorRouteV3,
    index: usize,
    schema: &SemanticFieldSchemaV1,
) -> Result<HostSortRef, ProjectionHostCompleteProfileErrorV3> {
    use HostAuxiliarySortV3 as Auxiliary;
    use ProjectionHostCompleteProfileErrorV3 as Error;
    use SemanticFieldSchemaV1 as Field;
    use SemanticWithheldShapeV2 as Shape;
    let operator = route.declaration.id;
    let field =
        u32::try_from(index).map_err(|_| Error::UnsupportedField { operator, field: u32::MAX })?;
    let template = route.flt_template_fields.contains(&field);
    let auxiliary = match (schema, template) {
        (Field::Bytes, true) => Auxiliary::FltTemplate,
        (_, true) => return Err(Error::InvalidTemplateField { operator, field }),
        (Field::Child { category } | Field::Withheld { category, shape: Shape::Single }, false) => {
            return Ok(HostSortRef::Category(*category));
        },
        (
            Field::Optional { category } | Field::Withheld { category, shape: Shape::Optional },
            false,
        ) => Auxiliary::Option { category: *category },
        (
            Field::Sequence { element }
            | Field::Withheld {
                category: element,
                shape: Shape::Sequence,
            },
            false,
        ) => Auxiliary::Sequence { element: *element },
        (
            Field::OptionalSequence { element }
            | Field::Withheld {
                category: element,
                shape: Shape::OptionalSequence,
            },
            false,
        ) => Auxiliary::OptionalSequence { element: *element },
        (
            Field::Collection {
                kind: kind @ (CollectionKind::Bag | CollectionKind::Set | CollectionKind::List),
                key: None,
                value,
            },
            false,
        ) => Auxiliary::Collection { kind: *kind, key: None, value: *value },
        (
            Field::Collection {
                kind: kind @ (CollectionKind::Map | CollectionKind::PathMap),
                key: Some(key),
                value,
            },
            false,
        ) => Auxiliary::Collection {
            kind: *kind,
            key: Some(*key),
            value: *value,
        },
        (Field::PathMap { key, value }, false) => Auxiliary::Collection {
            kind: CollectionKind::PathMap,
            key: Some(*key),
            value: *value,
        },
        (Field::Scope { domain, body, .. }, false) => {
            Auxiliary::Scope { domain: *domain, body: *body }
        },
        (Field::OptionalScope { domain, body, .. }, false) => {
            Auxiliary::OptionalScope { domain: *domain, body: *body }
        },
        (Field::Variable { .. }, false) => Auxiliary::Index,
        (Field::Atom { schema }, false) => Auxiliary::Literal { atom: *schema },
        (Field::TokenText, false) => Auxiliary::Token,
        (Field::OptionalTokenText, false) => Auxiliary::OptionalToken,
        (Field::Unit, false) => Auxiliary::Unit,
        (Field::Bytes, false) => Auxiliary::Bytes,
        (Field::Collection { .. } | Field::Opaque { .. }, false) => {
            return Err(Error::UnsupportedField { operator, field });
        },
    };
    Ok(HostSortRef::Auxiliary(auxiliary))
}

/// The auxiliary sort that the sort of `auxiliary` names, if any.
fn auxiliary_dependency(auxiliary: HostAuxiliarySortV3) -> Option<HostAuxiliarySortV3> {
    use HostAuxiliarySortV3 as Auxiliary;
    match auxiliary {
        Auxiliary::OptionalSequence { element } => Some(Auxiliary::Sequence { element }),
        Auxiliary::Collection { key: Some(key), value, .. } => Some(Auxiliary::Pair { key, value }),
        Auxiliary::Scope { .. } => Some(Auxiliary::Arity),
        Auxiliary::OptionalScope { domain, body } => Some(Auxiliary::Scope { domain, body }),
        Auxiliary::OptionalToken => Some(Auxiliary::Token),
        Auxiliary::Sequence { .. }
        | Auxiliary::Option { .. }
        | Auxiliary::Collection { key: None, .. }
        | Auxiliary::Pair { .. }
        | Auxiliary::Index
        | Auxiliary::Arity
        | Auxiliary::Token
        | Auxiliary::Literal { .. }
        | Auxiliary::Bytes
        | Auxiliary::Unit
        | Auxiliary::FltTemplate
        | Auxiliary::Inert { .. } => None,
    }
}

/// Insert `auxiliary` and the sorts that it names. A sort in the set already
/// has its dependencies, so the set stays closed.
fn insert_with_dependencies(
    auxiliaries: &mut BTreeSet<HostAuxiliarySortV3>,
    auxiliary: HostAuxiliarySortV3,
) {
    let mut pending = Some(auxiliary);
    while let Some(current) = pending {
        pending = match auxiliaries.insert(current) {
            true => auxiliary_dependency(current),
            false => None,
        };
    }
}

/// The value sort of the `Some` constructor of an optional auxiliary sort.
fn optional_value_sort(auxiliary: HostAuxiliarySortV3) -> Option<HostSortRef> {
    use HostAuxiliarySortV3 as Auxiliary;
    match auxiliary {
        Auxiliary::Option { category } => Some(HostSortRef::Category(category)),
        Auxiliary::OptionalSequence { element } => {
            Some(HostSortRef::Auxiliary(Auxiliary::Sequence { element }))
        },
        Auxiliary::OptionalScope { domain, body } => {
            Some(HostSortRef::Auxiliary(Auxiliary::Scope { domain, body }))
        },
        Auxiliary::OptionalToken => Some(HostSortRef::Auxiliary(Auxiliary::Token)),
        Auxiliary::Sequence { .. }
        | Auxiliary::Collection { .. }
        | Auxiliary::Pair { .. }
        | Auxiliary::Scope { .. }
        | Auxiliary::Index
        | Auxiliary::Arity
        | Auxiliary::Token
        | Auxiliary::Literal { .. }
        | Auxiliary::Bytes
        | Auxiliary::Unit
        | Auxiliary::FltTemplate
        | Auxiliary::Inert { .. } => None,
    }
}

impl HostAuxiliarySortV3 {
    /// True for the optional sorts. Each has a `None` and a `Some`
    /// constructor, after the operator constructors, in auxiliary order.
    pub fn is_optional(self) -> bool {
        optional_value_sort(self).is_some()
    }
}

fn category_route(
    categories: &[HostCategoryRouteV3],
    category: CategoryId,
) -> Result<&HostCategoryRouteV3, ProjectionHostCompleteProfileErrorV3> {
    categories
        .get(category.0 as usize)
        .filter(|route| route.category == category)
        .ok_or(ProjectionHostCompleteProfileErrorV3::InvalidCategory(category))
}

fn category_name(
    categories: &[HostCategoryRouteV3],
    category: CategoryId,
) -> Result<&str, ProjectionHostCompleteProfileErrorV3> {
    category_route(categories, category).map(|route| route.name.as_str())
}

fn collection_kind_name(kind: CollectionKind) -> &'static str {
    match kind {
        CollectionKind::Bag => "Bag",
        CollectionKind::Set => "Set",
        CollectionKind::List => "List",
        CollectionKind::Map => "Map",
        CollectionKind::PathMap => "PathMap",
    }
}

fn auxiliary_name(
    language: &str,
    categories: &[HostCategoryRouteV3],
    auxiliary: HostAuxiliarySortV3,
) -> Result<String, ProjectionHostCompleteProfileErrorV3> {
    use HostAuxiliarySortV3 as Auxiliary;
    let name = |category| category_name(categories, category);
    Ok(match auxiliary {
        Auxiliary::Sequence { element } => format!("{language}::Sequence::{}", name(element)?),
        Auxiliary::Option { category } => format!("{language}::Option::{}", name(category)?),
        Auxiliary::OptionalSequence { element } => {
            format!("{language}::OptionalSequence::{}", name(element)?)
        },
        Auxiliary::Collection { kind, key: None, value } => {
            format!("{language}::{}::{}", collection_kind_name(kind), name(value)?)
        },
        Auxiliary::Collection { kind, key: Some(key), value } => {
            format!("{language}::{}::{}::{}", collection_kind_name(kind), name(key)?, name(value)?)
        },
        Auxiliary::Pair { key, value } => {
            format!("{language}::Pair::{}::{}", name(key)?, name(value)?)
        },
        Auxiliary::Scope { domain, body } => {
            format!("{language}::Scope::{}::{}", name(domain)?, name(body)?)
        },
        Auxiliary::OptionalScope { domain, body } => {
            format!("{language}::OptionalScope::{}::{}", name(domain)?, name(body)?)
        },
        Auxiliary::Index => format!("{language}::Index"),
        Auxiliary::Arity => format!("{language}::Arity"),
        Auxiliary::Token => format!("{language}::Token"),
        Auxiliary::OptionalToken => format!("{language}::OptionalToken"),
        Auxiliary::Literal { atom } => format!("{language}::Literal::{atom}"),
        Auxiliary::Bytes => format!("{language}::Bytes"),
        Auxiliary::Unit => format!("{language}::Unit"),
        Auxiliary::FltTemplate => format!("{language}::FltTemplate"),
        Auxiliary::Inert { category } => format!("{language}::Inert::{}", name(category)?),
    })
}

fn sort_name(
    language: &str,
    categories: &[HostCategoryRouteV3],
    sort: HostSortRef,
) -> Result<String, ProjectionHostCompleteProfileErrorV3> {
    match sort {
        HostSortRef::Category(category) => Ok(category_name(categories, category)?.to_owned()),
        HostSortRef::Auxiliary(auxiliary) => auxiliary_name(language, categories, auxiliary),
    }
}

/// The literal carrier of a built-in atom schema.
fn atom_carrier(
    atom_schemas: &[SemanticAtomSchemaV1],
    atom: u32,
) -> Result<TheoryLiteralCarrierV1, ProjectionHostCompleteProfileErrorV3> {
    let Some(SemanticAtomSchemaV1::Builtin(builtin)) = atom_schemas.get(atom as usize) else {
        return Err(ProjectionHostCompleteProfileErrorV3::UnsupportedAtom(atom));
    };
    Ok(match builtin {
        SemanticBuiltinAtomV1::Boolean => TheoryLiteralCarrierV1::Boolean,
        SemanticBuiltinAtomV1::SignedInteger { .. }
        | SemanticBuiltinAtomV1::UnsignedInteger { .. } => TheoryLiteralCarrierV1::Integer,
        SemanticBuiltinAtomV1::Float { .. } => TheoryLiteralCarrierV1::Float,
        SemanticBuiltinAtomV1::Utf8 => TheoryLiteralCarrierV1::String,
        SemanticBuiltinAtomV1::Bytes => TheoryLiteralCarrierV1::Bytes,
        SemanticBuiltinAtomV1::Unit => TheoryLiteralCarrierV1::Unit,
        SemanticBuiltinAtomV1::Rational => TheoryLiteralCarrierV1::Rational,
        SemanticBuiltinAtomV1::FixedPoint => TheoryLiteralCarrierV1::FixedPoint,
    })
}

fn auxiliary_sort(
    language: &str,
    atom_schemas: &[SemanticAtomSchemaV1],
    categories: &[HostCategoryRouteV3],
    auxiliary: HostAuxiliarySortV3,
) -> Result<TheorySortV1, ProjectionHostCompleteProfileErrorV3> {
    use HostAuxiliarySortV3 as Auxiliary;
    let literal = |carrier| TheorySortKindV1::Syntax { literal: Some(carrier) };
    let kind = match auxiliary {
        Auxiliary::Sequence { element } => TheorySortKindV1::Collection {
            kind: CollectionKind::List,
            key: None,
            element: category_name(categories, element)?.to_owned(),
        },
        Auxiliary::Collection { kind, key: None, value } => TheorySortKindV1::Collection {
            kind,
            key: None,
            element: category_name(categories, value)?.to_owned(),
        },
        Auxiliary::Collection { kind, key: Some(key), value } => TheorySortKindV1::Collection {
            kind,
            key: Some(category_name(categories, key)?.to_owned()),
            element: auxiliary_name(language, categories, Auxiliary::Pair { key, value })?,
        },
        Auxiliary::Pair { key, value } => TheorySortKindV1::Product {
            factors: vec![
                category_name(categories, key)?.to_owned(),
                category_name(categories, value)?.to_owned(),
            ],
        },
        Auxiliary::Scope { body, .. } => TheorySortKindV1::Product {
            factors: vec![
                auxiliary_name(language, categories, Auxiliary::Arity)?,
                category_name(categories, body)?.to_owned(),
            ],
        },
        Auxiliary::Option { .. }
        | Auxiliary::OptionalSequence { .. }
        | Auxiliary::OptionalScope { .. }
        | Auxiliary::OptionalToken => TheorySortKindV1::Syntax { literal: None },
        Auxiliary::Index | Auxiliary::Bytes | Auxiliary::FltTemplate | Auxiliary::Inert { .. } => {
            literal(TheoryLiteralCarrierV1::Bytes)
        },
        Auxiliary::Arity => literal(TheoryLiteralCarrierV1::Integer),
        Auxiliary::Token => literal(TheoryLiteralCarrierV1::String),
        Auxiliary::Unit => literal(TheoryLiteralCarrierV1::Unit),
        Auxiliary::Literal { atom } => literal(atom_carrier(atom_schemas, atom)?),
    };
    Ok(TheorySortV1 {
        name: auxiliary_name(language, categories, auxiliary)?,
        kind,
    })
}

/// The payload atom of an operator whose fields are all `Unit`.
fn literal_payload(declaration: &SemanticOperatorDeclV1) -> Option<u32> {
    match declaration.payload {
        Some(atom)
            if declaration
                .fields
                .iter()
                .all(|field| matches!(field, SemanticFieldSchemaV1::Unit)) =>
        {
            Some(atom)
        },
        _ => None,
    }
}

/// True when `label` is `{language}::{category}::{name}` with a non-empty
/// `name` without `::`.
fn is_qualified_label(language: &str, category: &str, label: &str) -> bool {
    label
        .strip_prefix(language)
        .and_then(|rest| rest.strip_prefix("::"))
        .and_then(|rest| rest.strip_prefix(category))
        .and_then(|rest| rest.strip_prefix("::"))
        .is_some_and(|name| !name.is_empty() && !name.contains("::"))
}

impl ProjectionHostCompleteProfilePayloadV3 {
    /// Check, in order: the ABI and the header, the category routes, the
    /// operator routes, the roles, the derived host signature, the roster of
    /// the host signature, and its two embedded fingerprints.
    pub fn validate(&self) -> Result<(), ProjectionHostCompleteProfileErrorV3> {
        use ProjectionHostCompleteProfileErrorV3 as Error;
        if self.abi != PROJECTION_HOST_COMPLETE_PROFILE_ABI_V3 {
            return Err(Error::UnsupportedProfileAbi(self.abi));
        }
        self.validate_header()?;
        self.validate_categories()?;
        self.validate_operators()?;
        self.validate_roles()?;
        let derived = derive_theory_signature_v3(
            &self.language,
            &self.atom_schemas,
            &self.categories,
            &self.operators,
        )?;
        if derived.auxiliaries != self.auxiliaries
            || derived.sorts != self.signature.sorts
            || derived.constructors != self.signature.constructors
        {
            return Err(Error::DerivedSignatureMismatch);
        }
        validate_host_signature_roster(&self.signature.sorts, &self.signature.constructors)
            .map_err(Error::InvalidSignature)?;
        let (signature_fingerprint, codec_profile_fingerprint) = self.identity_fingerprints()?;
        if self.signature.signature_fingerprint != signature_fingerprint
            || self.signature.codec_profile_fingerprint != codec_profile_fingerprint
        {
            return Err(Error::SignatureFingerprintMismatch);
        }
        Ok(())
    }

    fn validate_header(&self) -> Result<(), ProjectionHostCompleteProfileErrorV3> {
        use ProjectionHostCompleteProfileErrorV3 as Error;
        if self.language.is_empty() || self.version.is_empty() {
            return Err(Error::InvalidHeader("language or version"));
        }
        if self.parser_abi != PARSER_IMAGE_ABI_V1 {
            return Err(Error::InvalidHeader("parser ABI"));
        }
        match (self.semantic_signature_abi, self.machine_abi) {
            (
                SEMANTIC_SIGNATURE_ABI_V1 | SEMANTIC_SIGNATURE_ABI_V2,
                SEMANTIC_MACHINE_IMAGE_ABI_V1 | SEMANTIC_MACHINE_IMAGE_ABI_V2,
            ) => {},
            _ => return Err(Error::InvalidHeader("semantic signature or machine ABI")),
        }
        let codec = &self.codec;
        if codec.provider_abi.is_empty()
            || codec.inert_par_codec_abi.is_empty()
            || codec.semantic_key_abi == 0
            || codec.executable_commitment == [0; 32]
        {
            return Err(Error::InvalidHeader("codec identity"));
        }
        Ok(())
    }

    fn validate_categories(&self) -> Result<(), ProjectionHostCompleteProfileErrorV3> {
        let mut names = BTreeSet::new();
        for (index, route) in self.categories.iter().enumerate() {
            let dense = u32::try_from(index).is_ok_and(|index| index == route.category.0);
            if !dense
                || route.name.is_empty()
                || route.name.contains("::")
                || !names.insert(route.name.as_str())
            {
                return Err(ProjectionHostCompleteProfileErrorV3::InvalidCategory(route.category));
            }
        }
        Ok(())
    }

    fn validate_operators(&self) -> Result<(), ProjectionHostCompleteProfileErrorV3> {
        use ProjectionHostCompleteProfileErrorV3 as Error;
        for (index, route) in self.operators.iter().enumerate() {
            let declaration = &route.declaration;
            let operator = declaration.id;
            let dense = u32::try_from(index).is_ok_and(|index| index == operator.0);
            let Some(category) = self
                .categories
                .get(declaration.category.0 as usize)
                .filter(|category| dense && category.category == declaration.category)
            else {
                return Err(Error::InvalidOperator(operator));
            };
            let mut previous: Option<u32> = None;
            for field in &route.flt_template_fields {
                match (previous, declaration.fields.get(*field as usize)) {
                    (Some(previous), _) if previous >= *field => {
                        return Err(Error::InvalidTemplateField { operator, field: *field });
                    },
                    (_, Some(SemanticFieldSchemaV1::Bytes)) => previous = Some(*field),
                    _ => return Err(Error::InvalidTemplateField { operator, field: *field }),
                }
            }
            let named = match (category.role, &route.theory_constructor) {
                (HostCategoryRoleV3::Literal { .. }, None) => true,
                (HostCategoryRoleV3::Object | HostCategoryRoleV3::ClosedData, Some(name)) => {
                    *name == declaration.label
                        && is_qualified_label(&self.language, &category.name, name)
                },
                _ => false,
            };
            if !named {
                return Err(Error::InvalidConstructorName(operator));
            }
        }
        Ok(())
    }

    /// The role of a category follows from its operators: closed data when
    /// every operator is inert, a literal when its one non-inert operator has
    /// a payload and only `Unit` fields, and an object otherwise. A category
    /// with inert and non-inert operators has no role.
    fn validate_roles(&self) -> Result<(), ProjectionHostCompleteProfileErrorV3> {
        use ProjectionHostCompleteProfileErrorV3 as Error;
        let mut census: Vec<(usize, usize, Option<&SemanticOperatorDeclV1>)> =
            vec![(0, 0, None); self.categories.len()];
        for route in &self.operators {
            let declaration = &route.declaration;
            let Some((operators, inert, last)) = census.get_mut(declaration.category.0 as usize)
            else {
                return Err(Error::InvalidOperator(declaration.id));
            };
            *operators += 1;
            if let SemanticOperatorOriginV1::InertGrammarProduction(_) = declaration.origin {
                *inert += 1;
            }
            *last = Some(declaration);
        }
        for (route, counts) in self.categories.iter().zip(census) {
            let derived = match counts {
                (1, 0, Some(only)) => match literal_payload(only) {
                    Some(atom) => HostCategoryRoleV3::Literal { atom },
                    None => HostCategoryRoleV3::Object,
                },
                (_, 0, _) => HostCategoryRoleV3::Object,
                (operators, inert, _) if operators == inert => HostCategoryRoleV3::ClosedData,
                _ => return Err(Error::InvalidRole(route.category)),
            };
            if derived != route.role {
                return Err(Error::InvalidRole(route.category));
            }
        }
        Ok(())
    }

    /// The signature fingerprint binds the identity header and the host
    /// signature. The codec fingerprint binds the signature fingerprint and
    /// the codec identity.
    fn identity_fingerprints(
        &self,
    ) -> Result<([u8; 32], [u8; 32]), ProjectionHostCompleteProfileErrorV3> {
        use ProjectionHostCompleteProfileErrorV3 as Error;
        let signature = postcard::to_allocvec(&(
            self.abi,
            &self.language,
            &self.version,
            &self.grammar_fingerprint,
            self.parser_abi,
            self.semantic_signature_abi,
            &self.semantic_signature_fingerprint,
            self.machine_abi,
            &self.machine_fingerprint,
            &self.signature.sorts,
            &self.signature.constructors,
        ))
        .map_err(|error| Error::Encoding(error.to_string()))?;
        let signature_fingerprint = host_commitment(SIGNATURE_DOMAIN_V3, &signature);
        let codec = postcard::to_allocvec(&(self.abi, &signature_fingerprint, &self.codec))
            .map_err(|error| Error::Encoding(error.to_string()))?;
        Ok((signature_fingerprint, host_commitment(CODEC_DOMAIN_V3, &codec)))
    }

    /// Fill `auxiliaries` and `signature` from the routes: the derived host
    /// signature and its two fingerprints.
    pub fn with_derived_signature(mut self) -> Result<Self, ProjectionHostCompleteProfileErrorV3> {
        let derived = derive_theory_signature_v3(
            &self.language,
            &self.atom_schemas,
            &self.categories,
            &self.operators,
        )?;
        self.auxiliaries = derived.auxiliaries;
        self.signature.sorts = derived.sorts;
        self.signature.constructors = derived.constructors;
        let (signature_fingerprint, codec_profile_fingerprint) = self.identity_fingerprints()?;
        self.signature.signature_fingerprint = signature_fingerprint;
        self.signature.codec_profile_fingerprint = codec_profile_fingerprint;
        Ok(self)
    }

    pub fn canonical_bytes(&self) -> Result<Vec<u8>, ProjectionHostCompleteProfileErrorV3> {
        self.validate()?;
        postcard::to_allocvec(self)
            .map_err(|error| ProjectionHostCompleteProfileErrorV3::Encoding(error.to_string()))
    }

    /// The profile fingerprint commits to every field of the payload.
    pub fn digests(
        &self,
    ) -> Result<ProjectionHostProfileDigestsV1, ProjectionHostCompleteProfileErrorV3> {
        let payload = self.canonical_bytes()?;
        Ok(ProjectionHostProfileDigestsV1 {
            signature_fingerprint: self.signature.signature_fingerprint,
            codec_profile_fingerprint: self.signature.codec_profile_fingerprint,
            profile_fingerprint: host_commitment(PROFILE_DOMAIN_V3, &payload),
        })
    }

    pub fn raw_signature(
        &self,
    ) -> Result<ProjectionHostSignatureV1, ProjectionHostCompleteProfileErrorV3> {
        self.validate()?;
        Ok(self.signature.clone())
    }
}

impl ProjectionHostCompleteProfileRecordV3 {
    pub fn new(
        payload: ProjectionHostCompleteProfilePayloadV3,
    ) -> Result<Self, ProjectionHostCompleteProfileErrorV3> {
        let claimed_digests = payload.digests()?;
        Ok(Self { payload, claimed_digests })
    }

    pub fn validate(&self) -> Result<(), ProjectionHostCompleteProfileErrorV3> {
        if self.claimed_digests != self.payload.digests()? {
            return Err(ProjectionHostCompleteProfileErrorV3::ClaimedDigestMismatch);
        }
        Ok(())
    }

    pub fn canonical_bytes(&self) -> Result<Vec<u8>, ProjectionHostCompleteProfileErrorV3> {
        self.validate()?;
        postcard::to_allocvec(self)
            .map_err(|error| ProjectionHostCompleteProfileErrorV3::Encoding(error.to_string()))
    }

    pub fn decode_canonical(bytes: &[u8]) -> Result<Self, ProjectionHostCompleteProfileErrorV3> {
        let record: Self = postcard::from_bytes(bytes)
            .map_err(|error| ProjectionHostCompleteProfileErrorV3::Decoding(error.to_string()))?;
        if record.canonical_bytes()? != bytes {
            return Err(ProjectionHostCompleteProfileErrorV3::NoncanonicalEncoding);
        }
        Ok(record)
    }

    pub fn raw_signature(
        &self,
    ) -> Result<ProjectionHostSignatureV1, ProjectionHostCompleteProfileErrorV3> {
        self.validate()?;
        Ok(self.payload.signature.clone())
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::semantic_term::withheld_tests::{BRANCH, DATA, LEAF, TERM};
    use crate::{
        ConstructorId, ProductionId, RuntimeCapabilityBindings, RuntimeCapabilityKey,
        SemanticMachineAdmissionLimits,
    };

    pub(crate) fn fixture_codec() -> HostCompleteCodecIdentityV3 {
        HostCompleteCodecIdentityV3 {
            provider_abi: "withheld-complete-codec/3".into(),
            provider_epoch: 4,
            semantic_key_abi: 2,
            inert_par_codec_abi: "withheld-inert-codec/1".into(),
            executable_commitment: [5; 32],
        }
    }

    /// The V3 payload of the inert-edge fixture, with its derived host
    /// signature.
    pub(crate) fn fixture_payload() -> ProjectionHostCompleteProfilePayloadV3 {
        let (grammar, signature, machine) = crate::semantic_machine::withheld_tests::fixture();
        let roles = [HostCategoryRoleV3::Object, HostCategoryRoleV3::ClosedData];
        let mut categories = Vec::with_capacity(grammar.categories.len());
        for (category, role) in grammar.categories.iter().zip(roles) {
            categories.push(HostCategoryRouteV3 {
                category: category.id,
                name: category.name.clone(),
                role,
            });
        }
        let mut operators = Vec::with_capacity(signature.operators.len());
        for declaration in &signature.operators {
            operators.push(HostOperatorRouteV3 {
                declaration: declaration.clone(),
                flt_template_fields: Vec::new(),
                theory_constructor: Some(declaration.label.clone()),
            });
        }
        ProjectionHostCompleteProfilePayloadV3 {
            abi: PROJECTION_HOST_COMPLETE_PROFILE_ABI_V3,
            language: grammar.name.clone(),
            version: "1.0.0".into(),
            grammar_fingerprint: grammar.fingerprint().expect("fixture grammar fingerprint"),
            parser_abi: PARSER_IMAGE_ABI_V1,
            semantic_signature_abi: signature.abi,
            semantic_signature_fingerprint: signature
                .fingerprint()
                .expect("fixture signature fingerprint"),
            machine_abi: machine.abi,
            machine_fingerprint: machine
                .fingerprint(
                    &signature,
                    &grammar,
                    &RuntimeCapabilityBindings::default(),
                    SemanticMachineAdmissionLimits::default(),
                )
                .expect("fixture machine fingerprint"),
            atom_schemas: signature.atom_schemas.clone(),
            categories,
            operators,
            auxiliaries: Vec::new(),
            signature: ProjectionHostSignatureV1 {
                signature_fingerprint: [0; 32],
                codec_profile_fingerprint: [0; 32],
                sorts: Vec::new(),
                constructors: Vec::new(),
            },
            codec: fixture_codec(),
        }
        .with_derived_signature()
        .expect("derived host signature")
    }

    fn sort_kind(payload: &ProjectionHostCompleteProfilePayloadV3, name: &str) -> TheorySortKindV1 {
        payload
            .signature
            .sorts
            .iter()
            .find(|sort| sort.name == name)
            .map(|sort| sort.kind.clone())
            .expect("a derived sort")
    }

    fn constructor(
        payload: &ProjectionHostCompleteProfilePayloadV3,
        name: &str,
    ) -> (Vec<String>, String) {
        payload
            .signature
            .constructors
            .iter()
            .find(|constructor| constructor.name == name)
            .map(|constructor| (constructor.domain.clone(), constructor.codomain.clone()))
            .expect("a derived constructor")
    }

    fn names(names: &[&str]) -> Vec<String> {
        names.iter().map(|name| (*name).to_owned()).collect()
    }

    #[test]
    fn delta_maps_every_field_to_its_host_sort_in_canonical_order() {
        use HostAuxiliarySortV3 as Auxiliary;
        let payload = fixture_payload();
        payload.validate().expect("the fixture payload validates");
        assert_eq!(
            payload.auxiliaries,
            [
                Auxiliary::Sequence { element: TERM },
                Auxiliary::Option { category: TERM },
                Auxiliary::OptionalSequence { element: TERM },
                Auxiliary::Scope { domain: TERM, body: TERM },
                Auxiliary::Index,
                Auxiliary::Arity,
                Auxiliary::Literal { atom: 0 },
                Auxiliary::Unit,
                Auxiliary::Inert { category: TERM },
            ]
        );
        let sort_names: Vec<&str> = payload
            .signature
            .sorts
            .iter()
            .map(|sort| sort.name.as_str())
            .collect();
        assert_eq!(
            sort_names,
            [
                "Term",
                "Data",
                "Withheld::Sequence::Term",
                "Withheld::Option::Term",
                "Withheld::OptionalSequence::Term",
                "Withheld::Scope::Term::Term",
                "Withheld::Index",
                "Withheld::Arity",
                "Withheld::Literal::0",
                "Withheld::Unit",
                "Withheld::Inert::Term",
            ]
        );
        assert_eq!(
            sort_kind(&payload, "Withheld::Sequence::Term"),
            TheorySortKindV1::Collection {
                kind: CollectionKind::List,
                key: None,
                element: "Term".into(),
            }
        );
        assert_eq!(
            sort_kind(&payload, "Withheld::Scope::Term::Term"),
            TheorySortKindV1::Product {
                factors: names(&["Withheld::Arity", "Term"])
            }
        );
        assert_eq!(
            sort_kind(&payload, "Withheld::Literal::0"),
            TheorySortKindV1::Syntax {
                literal: Some(TheoryLiteralCarrierV1::Integer)
            }
        );
        assert_eq!(
            sort_kind(&payload, "Withheld::Inert::Term"),
            TheorySortKindV1::Syntax {
                literal: Some(TheoryLiteralCarrierV1::Bytes)
            }
        );
        assert_eq!(
            constructor(&payload, "Withheld::Term::Leaf"),
            (names(&["Withheld::Literal::0", "Withheld::Unit"]), "Term".into())
        );
        assert_eq!(
            constructor(&payload, "Withheld::Term::Variable"),
            (names(&["Withheld::Index"]), "Term".into())
        );
        assert_eq!(
            constructor(&payload, "Withheld::Term::Lambda"),
            (names(&["Withheld::Scope::Term::Term"]), "Term".into())
        );
        // A withheld receiver has the sort of its category, as in the typed
        // lane.
        assert_eq!(
            constructor(&payload, "Withheld::Term::Call"),
            (names(&["Term", "Withheld::Sequence::Term"]), "Term".into())
        );
        assert_eq!(
            constructor(&payload, "Withheld::Term::Hold"),
            (
                names(&[
                    "Withheld::Option::Term",
                    "Withheld::Sequence::Term",
                    "Withheld::OptionalSequence::Term",
                    "Data",
                ]),
                "Term".into()
            )
        );
        assert_eq!(
            constructor(&payload, "Withheld::Data::Record"),
            (names(&["Withheld::Option::Term"]), "Data".into())
        );
        assert_eq!(
            constructor(&payload, "Withheld::Option::Term::Some"),
            (names(&["Term"]), "Withheld::Option::Term".into())
        );
        assert_eq!(
            constructor(&payload, "Withheld::OptionalSequence::Term::Some"),
            (names(&["Withheld::Sequence::Term"]), "Withheld::OptionalSequence::Term".into())
        );
        assert_eq!(
            constructor(&payload, "Withheld::OptionalSequence::Term::None"),
            (Vec::new(), "Withheld::OptionalSequence::Term".into())
        );
        assert_eq!(payload.signature.constructors.len(), 7 + 2 * 2);
    }

    /// The literal category of [`fixture_payload_with_text`].
    pub(crate) const TEXT: CategoryId = CategoryId(2);

    /// The fixture payload with a third category `Text`: one operator whose
    /// payload is a UTF-8 atom, so the category is a literal sort. The V3
    /// payload is checked without a grammar, so the category needs no
    /// production.
    pub(crate) fn fixture_payload_with_text() -> ProjectionHostCompleteProfilePayloadV3 {
        let mut payload = fixture_payload();
        payload
            .atom_schemas
            .push(SemanticAtomSchemaV1::Builtin(SemanticBuiltinAtomV1::Utf8));
        payload.categories.push(HostCategoryRouteV3 {
            category: TEXT,
            name: "Text".into(),
            role: HostCategoryRoleV3::Literal { atom: 1 },
        });
        payload.operators.push(HostOperatorRouteV3 {
            declaration: SemanticOperatorDeclV1 {
                id: SemanticOperatorId(7),
                category: TEXT,
                constructor: ConstructorId(7),
                stable_discriminant: 31,
                label: "Withheld::Text::Literal".into(),
                origin: SemanticOperatorOriginV1::GrammarProduction(ProductionId(7)),
                payload: Some(1),
                fields: Vec::new(),
            },
            flt_template_fields: Vec::new(),
            theory_constructor: None,
        });
        payload
            .with_derived_signature()
            .expect("derived host signature")
    }

    #[test]
    fn a_literal_category_is_a_literal_sort_without_a_constructor() {
        let text = TEXT;
        let payload = fixture_payload_with_text();
        payload.validate().expect("a literal category validates");
        assert_eq!(
            sort_kind(&payload, "Text"),
            TheorySortKindV1::Syntax {
                literal: Some(TheoryLiteralCarrierV1::String)
            }
        );
        assert!(payload
            .signature
            .constructors
            .iter()
            .all(|constructor| constructor.codomain != "Text"));
        assert!(!payload
            .auxiliaries
            .contains(&HostAuxiliarySortV3::Inert { category: text }));

        // The role is not a choice: the category is not an object category.
        let mut object = payload.clone();
        object.categories[2].role = HostCategoryRoleV3::Object;
        object.operators[7].theory_constructor = Some("Withheld::Text::Literal".into());
        assert_eq!(object.validate(), Err(ProjectionHostCompleteProfileErrorV3::InvalidRole(text)));
    }

    #[test]
    fn the_record_is_deterministic_and_binds_every_identity_field() {
        let payload = fixture_payload();
        let record = ProjectionHostCompleteProfileRecordV3::new(payload.clone()).expect("record");
        let bytes = record.canonical_bytes().expect("canonical record bytes");
        let again = ProjectionHostCompleteProfileRecordV3::new(fixture_payload())
            .expect("record again")
            .canonical_bytes()
            .expect("canonical record bytes again");
        assert_eq!(again, bytes);
        assert_eq!(
            ProjectionHostCompleteProfileRecordV3::decode_canonical(&bytes),
            Ok(record.clone())
        );
        let mut trailing = bytes;
        trailing.push(0);
        assert_eq!(
            ProjectionHostCompleteProfileRecordV3::decode_canonical(&trailing),
            Err(ProjectionHostCompleteProfileErrorV3::NoncanonicalEncoding)
        );
        let mut claimed = record.clone();
        claimed.claimed_digests.profile_fingerprint[0] ^= 1;
        assert_eq!(
            claimed.validate(),
            Err(ProjectionHostCompleteProfileErrorV3::ClaimedDigestMismatch)
        );

        let digests = record.claimed_digests;
        let rederived = |mutate: fn(&mut ProjectionHostCompleteProfilePayloadV3)| {
            let mut changed = payload.clone();
            mutate(&mut changed);
            ProjectionHostCompleteProfileRecordV3::new(
                changed
                    .with_derived_signature()
                    .expect("derived host signature"),
            )
            .expect("changed record")
            .claimed_digests
        };
        let header: [fn(&mut ProjectionHostCompleteProfilePayloadV3); 6] = [
            |payload| payload.version.push_str("-next"),
            |payload| payload.grammar_fingerprint[0] ^= 1,
            |payload| payload.semantic_signature_abi = SEMANTIC_SIGNATURE_ABI_V1,
            |payload| payload.semantic_signature_fingerprint[0] ^= 1,
            |payload| payload.machine_abi = SEMANTIC_MACHINE_IMAGE_ABI_V1,
            |payload| payload.machine_fingerprint[0] ^= 1,
        ];
        for mutate in header {
            let changed = rederived(mutate);
            assert_ne!(changed.signature_fingerprint, digests.signature_fingerprint);
            assert_ne!(changed.codec_profile_fingerprint, digests.codec_profile_fingerprint);
            assert_ne!(changed.profile_fingerprint, digests.profile_fingerprint);
        }
        let codec: [fn(&mut ProjectionHostCompleteProfilePayloadV3); 5] = [
            |payload| payload.codec.provider_abi.push('!'),
            |payload| payload.codec.provider_epoch += 1,
            |payload| payload.codec.semantic_key_abi += 1,
            |payload| payload.codec.inert_par_codec_abi.push('!'),
            |payload| payload.codec.executable_commitment[0] ^= 1,
        ];
        for mutate in codec {
            let changed = rederived(mutate);
            assert_eq!(changed.signature_fingerprint, digests.signature_fingerprint);
            assert_ne!(changed.codec_profile_fingerprint, digests.codec_profile_fingerprint);
            assert_ne!(changed.profile_fingerprint, digests.profile_fingerprint);
        }
        // Without a new derivation the embedded fingerprints are stale.
        let mut stale = payload;
        stale.version.push_str("-next");
        assert_eq!(
            stale.validate(),
            Err(ProjectionHostCompleteProfileErrorV3::SignatureFingerprintMismatch)
        );
    }

    #[test]
    fn validation_refuses_inconsistent_routes() {
        use ProjectionHostCompleteProfileErrorV3 as Error;
        let payload = fixture_payload();
        let validate = |mutate: fn(&mut ProjectionHostCompleteProfilePayloadV3)| {
            let mut changed = payload.clone();
            mutate(&mut changed);
            changed.validate()
        };
        assert_eq!(validate(|payload| payload.abi = 2), Err(Error::UnsupportedProfileAbi(2)));
        assert_eq!(
            validate(|payload| payload.parser_abi = 9),
            Err(Error::InvalidHeader("parser ABI"))
        );
        assert_eq!(
            validate(|payload| payload.machine_abi = 3),
            Err(Error::InvalidHeader("semantic signature or machine ABI"))
        );
        assert_eq!(
            validate(|payload| payload.codec.executable_commitment = [0; 32]),
            Err(Error::InvalidHeader("codec identity"))
        );

        // Duplicate and unknown references.
        assert_eq!(
            validate(|payload| payload.categories[1].name = "Term".into()),
            Err(Error::InvalidCategory(DATA))
        );
        assert_eq!(
            validate(|payload| payload.categories.swap(0, 1)),
            Err(Error::InvalidCategory(DATA))
        );
        assert_eq!(
            validate(|payload| payload.categories[0].name = "Withheld::Term".into()),
            Err(Error::InvalidCategory(TERM))
        );
        assert_eq!(
            validate(|payload| payload.operators.swap(0, 1)),
            Err(Error::InvalidOperator(BRANCH))
        );
        assert_eq!(
            validate(|payload| payload.operators[0].declaration.category = CategoryId(7)),
            Err(Error::InvalidOperator(LEAF))
        );
        assert_eq!(
            validate(|payload| {
                payload.operators[BRANCH.0 as usize].declaration.fields[0] =
                    SemanticFieldSchemaV1::Child { category: CategoryId(7) };
            }),
            Err(Error::InvalidCategory(CategoryId(7)))
        );

        // Roles and host constructor names.
        assert_eq!(
            validate(|payload| payload.categories[1].role = HostCategoryRoleV3::Object),
            Err(Error::InvalidRole(DATA))
        );
        assert_eq!(
            validate(|payload| payload.categories[0].role = HostCategoryRoleV3::ClosedData),
            Err(Error::InvalidRole(TERM))
        );
        assert_eq!(
            validate(|payload| payload.operators[BRANCH.0 as usize].theory_constructor = None),
            Err(Error::InvalidConstructorName(BRANCH))
        );
        assert_eq!(
            validate(|payload| {
                let route = &mut payload.operators[BRANCH.0 as usize];
                route.declaration.label = "Branch".into();
                route.theory_constructor = Some("Branch".into());
            }),
            Err(Error::InvalidConstructorName(BRANCH))
        );

        // A template field is a `Bytes` field.
        assert_eq!(
            validate(|payload| payload.operators[BRANCH.0 as usize].flt_template_fields = vec![0]),
            Err(Error::InvalidTemplateField { operator: BRANCH, field: 0 })
        );

        // A V3 codec is built-in only.
        assert_eq!(
            validate(|payload| {
                payload.operators[BRANCH.0 as usize].declaration.fields[0] =
                    SemanticFieldSchemaV1::Opaque { schema: 0 };
            }),
            Err(Error::UnsupportedField { operator: BRANCH, field: 0 })
        );
        assert_eq!(
            validate(|payload| {
                payload.atom_schemas[0] = SemanticAtomSchemaV1::External {
                    codec: RuntimeCapabilityKey::structural_codec([1; 32], "external/1"),
                };
            }),
            Err(Error::UnsupportedAtom(0))
        );

        // The stored host signature is the derived one, with its fingerprints.
        assert_eq!(
            validate(|payload| {
                payload.signature.constructors.pop();
            }),
            Err(Error::DerivedSignatureMismatch)
        );
        assert_eq!(
            validate(|payload| {
                payload.auxiliaries.pop();
            }),
            Err(Error::DerivedSignatureMismatch)
        );
        assert_eq!(
            validate(|payload| payload.signature.signature_fingerprint = [0; 32]),
            Err(Error::SignatureFingerprintMismatch)
        );
    }
}
