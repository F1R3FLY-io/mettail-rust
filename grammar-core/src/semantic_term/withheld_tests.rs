//! Tests of the inert edge in the neutral signature and term image: signature
//! ABI 2, inert categories, `Withheld` field values, canonical subterm bytes and
//! their decoder, and the `Rational` and `FixedPoint` atoms.
//!
//! The fixture is shared with the machine-image and host-profile tests.

use super::*;
use crate::{
    Carrier, Category, FieldSource, Precedence, Production, ProductionClass, ReductionPlan,
    SyntaxItem,
};
use proptest::prelude::*;

/// The object category of the fixture.
pub(crate) const TERM: CategoryId = CategoryId(0);
/// The closed data category of the fixture.
pub(crate) const DATA: CategoryId = CategoryId(1);
/// `Term::Leaf(i128)`.
pub(crate) const LEAF: SemanticOperatorId = SemanticOperatorId(0);
/// `Term::Branch(Term)`.
pub(crate) const BRANCH: SemanticOperatorId = SemanticOperatorId(1);
/// `Term::Variable`.
pub(crate) const VARIABLE: SemanticOperatorId = SemanticOperatorId(2);
/// `Term::Lambda(scope)`.
pub(crate) const LAMBDA: SemanticOperatorId = SemanticOperatorId(3);
/// `Term::Call(withheld receiver, arguments)`.
pub(crate) const CALL: SemanticOperatorId = SemanticOperatorId(4);
/// `Term::Hold`: one withheld field of each shape.
pub(crate) const HOLD: SemanticOperatorId = SemanticOperatorId(5);
/// `Data::Record(Option<Term>)`, the inert operator.
pub(crate) const RECORD: SemanticOperatorId = SemanticOperatorId(6);

fn add_production(
    grammar: &mut GrammarCoreV1,
    result: CategoryId,
    label: &str,
    syntax: Vec<SyntaxItem>,
    input_arity: u16,
    fields: Vec<FieldSource>,
) {
    let production = u32::try_from(grammar.productions.len()).expect("test production ID");
    let reduction = u32::try_from(grammar.reductions.len()).expect("test reduction ID");
    grammar.reductions.push(ReductionPlan {
        output_category: result,
        constructor: ConstructorId(production),
        input_arity,
        fields,
        evaluation: None,
        evaluation_mode: None,
        tier: None,
    });
    grammar.productions.push(Production {
        authored: None,
        id: ProductionId(production),
        constructor: ConstructorId(production),
        label: label.into(),
        result,
        syntax,
        precedence: Precedence::default(),
        classification: ProductionClass::default(),
        reduction,
        provenance: None,
    });
}

/// A declaration whose constructor and production have the operator index. The
/// operators of `DATA` have the inert origin.
fn declaration(
    id: SemanticOperatorId,
    category: CategoryId,
    stable_discriminant: u32,
    label: &str,
    payload: Option<u32>,
    fields: Vec<SemanticFieldSchemaV1>,
) -> SemanticOperatorDeclV1 {
    let origin = match category {
        DATA => SemanticOperatorOriginV1::InertGrammarProduction(ProductionId(id.0)),
        _ => SemanticOperatorOriginV1::GrammarProduction(ProductionId(id.0)),
    };
    SemanticOperatorDeclV1 {
        id,
        category,
        constructor: ConstructorId(id.0),
        stable_discriminant,
        label: label.into(),
        origin,
        payload,
        fields,
    }
}

/// The grammar and the ABI 2 signature of the inert-edge fixture. The labels
/// have the `{language}::{category}::{label}` form of generated signatures.
pub(crate) fn fixture() -> (GrammarCoreV1, SemanticSignatureV1) {
    use SemanticWithheldShapeV2 as Shape;
    let mut grammar = GrammarCoreV1::new("Withheld");
    grammar.categories.push(Category {
        id: TERM,
        name: "Term".into(),
        carrier: Carrier::Dynamic,
        primary: true,
        admits_variables: true,
        scalar: None,
    });
    grammar.categories.push(Category {
        id: DATA,
        name: "Data".into(),
        carrier: Carrier::Dynamic,
        primary: false,
        admits_variables: false,
        scalar: None,
    });
    add_production(&mut grammar, TERM, "Leaf", Vec::new(), 0, vec![FieldSource::Unit]);
    add_production(
        &mut grammar,
        TERM,
        "Branch",
        vec![SyntaxItem::Category { category: TERM, slot: "child".into() }],
        1,
        vec![FieldSource::Input(0)],
    );
    add_production(&mut grammar, TERM, "Variable", Vec::new(), 0, vec![FieldSource::Unit]);
    add_production(&mut grammar, TERM, "Lambda", Vec::new(), 0, vec![FieldSource::Unit]);
    add_production(&mut grammar, TERM, "Call", Vec::new(), 0, vec![FieldSource::Unit; 2]);
    add_production(&mut grammar, TERM, "Hold", Vec::new(), 0, vec![FieldSource::Unit; 4]);
    add_production(&mut grammar, DATA, "Record", Vec::new(), 0, vec![FieldSource::Unit]);
    grammar.validate().expect("valid inert-edge grammar");
    let withheld =
        |category: CategoryId, shape: Shape| SemanticFieldSchemaV1::Withheld { category, shape };
    let signature = SemanticSignatureV1 {
        abi: SEMANTIC_SIGNATURE_ABI_V2,
        grammar_fingerprint: grammar.fingerprint().expect("fixture grammar fingerprint"),
        category_count: 2,
        constructor_count: 7,
        atom_schemas: vec![SemanticAtomSchemaV1::Builtin(SemanticBuiltinAtomV1::SignedInteger {
            bits: Some(128),
        })],
        operators: vec![
            declaration(
                LEAF,
                TERM,
                7,
                "Withheld::Term::Leaf",
                Some(0),
                vec![SemanticFieldSchemaV1::Unit],
            ),
            declaration(
                BRANCH,
                TERM,
                11,
                "Withheld::Term::Branch",
                None,
                vec![SemanticFieldSchemaV1::Child { category: TERM }],
            ),
            declaration(
                VARIABLE,
                TERM,
                13,
                "Withheld::Term::Variable",
                None,
                vec![SemanticFieldSchemaV1::Variable { category: TERM }],
            ),
            declaration(
                LAMBDA,
                TERM,
                17,
                "Withheld::Term::Lambda",
                None,
                vec![SemanticFieldSchemaV1::Scope {
                    domain: TERM,
                    body: TERM,
                    minimum_arity: 1,
                    maximum_arity: Some(8),
                }],
            ),
            declaration(
                CALL,
                TERM,
                19,
                "Withheld::Term::Call",
                None,
                vec![
                    withheld(TERM, Shape::Single),
                    SemanticFieldSchemaV1::Sequence { element: TERM },
                ],
            ),
            declaration(
                HOLD,
                TERM,
                23,
                "Withheld::Term::Hold",
                None,
                vec![
                    withheld(TERM, Shape::Optional),
                    withheld(TERM, Shape::Sequence),
                    withheld(TERM, Shape::OptionalSequence),
                    withheld(DATA, Shape::Single),
                ],
            ),
            declaration(
                RECORD,
                DATA,
                29,
                "Withheld::Data::Record",
                None,
                vec![SemanticFieldSchemaV1::Optional { category: TERM }],
            ),
        ],
    };
    signature
        .validate(&grammar, &RuntimeCapabilityBindings::default())
        .expect("valid inert-edge signature");
    (grammar, signature)
}

/// `Term::Leaf(value)`.
pub(crate) fn leaf(value: i128) -> SemanticNodeV1 {
    SemanticNodeV1 {
        operator: LEAF,
        payload: Some(SemanticAtomV1 {
            schema: 0,
            bytes: value.to_le_bytes().to_vec(),
        }),
        fields: vec![SemanticFieldV1::Unit],
    }
}

/// A node without payload.
pub(crate) fn node(operator: SemanticOperatorId, fields: Vec<SemanticFieldV1>) -> SemanticNodeV1 {
    SemanticNodeV1 { operator, payload: None, fields }
}

/// The canonical image of a forest of the fixture signature.
pub(crate) fn canonical_image(
    grammar: &GrammarCoreV1,
    signature: &SemanticSignatureV1,
    nodes: Vec<SemanticNodeV1>,
    roots: Vec<u32>,
) -> Result<SemanticTermImageV1, SemanticTermImageError> {
    SemanticTermImageV1 {
        abi: SEMANTIC_TERM_IMAGE_ABI_V1,
        signature_fingerprint: signature
            .fingerprint()
            .expect("fixture signature fingerprint"),
        nodes,
        roots,
    }
    .canonicalize(
        signature,
        grammar,
        &RuntimeCapabilityBindings::default(),
        SemanticTermAdmissionLimits::default(),
    )
}

/// The target of the child field `field` of node `node`.
pub(crate) fn child(image: &SemanticTermImageV1, node: u32, field: usize) -> u32 {
    match &image.nodes[node as usize].fields[field] {
        SemanticFieldV1::Child(target) => *target,
        other => panic!("field {field} of node {node} is not a child: {other:?}"),
    }
}

fn budget() -> SemanticSubtermBudgetV2 {
    SemanticSubtermBudgetV2 {
        remaining_nodes: 1_000_000,
        remaining_bytes: 64 * 1024 * 1024,
    }
}

fn subterm_bytes(image: &SemanticTermImageV1, root: u32) -> Arc<[u8]> {
    image
        .subterm_canonical_bytes(root, &mut SemanticSubtermMemoV2::new(), &mut budget())
        .expect("subterm bytes")
}

#[test]
fn signature_abi_is_two_exactly_when_a_v2_form_occurs() {
    let bindings = RuntimeCapabilityBindings::default();
    let (grammar, signature) = fixture();
    assert!(signature.requires_abi_v2());
    assert_eq!(signature.required_abi(), SEMANTIC_SIGNATURE_ABI_V2);
    for (abi, expected) in [
        (SEMANTIC_SIGNATURE_ABI_V1, SemanticSignatureError::RequiresAbiV2),
        (3, SemanticSignatureError::UnsupportedAbi(3)),
    ] {
        let changed = SemanticSignatureV1 { abi, ..signature.clone() };
        assert_eq!(changed.validate(&grammar, &bindings), Err(expected));
    }

    let (v1_grammar, v1_signature) = super::tests::fixture();
    assert!(!v1_signature.requires_abi_v2());
    assert_eq!(v1_signature.required_abi(), SEMANTIC_SIGNATURE_ABI_V1);
    let unnecessary = SemanticSignatureV1 {
        abi: SEMANTIC_SIGNATURE_ABI_V2,
        ..v1_signature.clone()
    };
    assert_eq!(
        unnecessary.validate(&v1_grammar, &bindings),
        Err(SemanticSignatureError::UnnecessaryAbiV2)
    );
    // An exact rational atom alone needs ABI 2.
    let mut rational = v1_signature;
    rational
        .atom_schemas
        .push(SemanticAtomSchemaV1::Builtin(SemanticBuiltinAtomV1::Rational));
    assert_eq!(
        rational.validate(&v1_grammar, &bindings),
        Err(SemanticSignatureError::RequiresAbiV2)
    );
    rational.abi = SEMANTIC_SIGNATURE_ABI_V2;
    assert_eq!(rational.validate(&v1_grammar, &bindings), Ok(()));
}

#[test]
fn inert_categories_are_closed_and_reached_only_through_withheld_fields() {
    let bindings = RuntimeCapabilityBindings::default();
    let (grammar, signature) = fixture();

    let mut mixed = signature.clone();
    mixed.operators[LEAF.0 as usize].origin =
        SemanticOperatorOriginV1::InertGrammarProduction(ProductionId(LEAF.0));
    assert_eq!(
        mixed.validate(&grammar, &bindings),
        Err(SemanticSignatureError::MixedInertCategory(TERM))
    );

    for exposed_field in [
        SemanticFieldSchemaV1::Child { category: DATA },
        SemanticFieldSchemaV1::Optional { category: DATA },
        SemanticFieldSchemaV1::Sequence { element: DATA },
        SemanticFieldSchemaV1::OptionalSequence { element: DATA },
        SemanticFieldSchemaV1::Collection {
            kind: CollectionKind::List,
            key: None,
            value: DATA,
        },
    ] {
        let mut exposed = signature.clone();
        exposed.operators[HOLD.0 as usize].fields[3] = exposed_field;
        assert_eq!(
            exposed.validate(&grammar, &bindings),
            Err(SemanticSignatureError::InertCategoryNotWithheld { operator: HOLD, field: 3 })
        );
    }

    // An inert origin is checked against its production like any other.
    let mut misattributed = signature;
    misattributed.operators[RECORD.0 as usize].origin =
        SemanticOperatorOriginV1::InertGrammarProduction(ProductionId(HOLD.0));
    assert_eq!(
        misattributed.validate(&grammar, &bindings),
        Err(SemanticSignatureError::ProductionMismatch(ProductionId(HOLD.0)))
    );
}

#[test]
fn withheld_fields_take_the_value_form_of_their_shape() {
    let (grammar, signature) = fixture();
    // 0 Leaf(1), 1 Leaf(2), 2 Record(Some(0)), 3 Hold.
    let forest = |fields: Vec<SemanticFieldV1>| {
        vec![
            leaf(1),
            leaf(2),
            node(RECORD, vec![SemanticFieldV1::Optional(Some(0))]),
            node(HOLD, fields),
        ]
    };
    let valid = vec![
        SemanticFieldV1::Optional(Some(0)),
        SemanticFieldV1::Sequence(vec![0, 1]),
        SemanticFieldV1::OptionalSequence(None),
        SemanticFieldV1::Child(2),
    ];
    let image = canonical_image(&grammar, &signature, forest(valid.clone()), vec![3])
        .expect("valid withheld fields");
    image
        .verify(
            &signature,
            &grammar,
            &RuntimeCapabilityBindings::default(),
            SemanticTermAdmissionLimits::default(),
        )
        .expect("the canonical image verifies");

    let mut wrong_shape = valid.clone();
    wrong_shape[0] = SemanticFieldV1::Child(0);
    assert_eq!(
        canonical_image(&grammar, &signature, forest(wrong_shape), vec![3]),
        Err(SemanticTermImageError::WithheldShapeMismatch { node: 3, field: 0 })
    );

    let mut wrong_category = valid;
    wrong_category[3] = SemanticFieldV1::Child(0);
    assert_eq!(
        canonical_image(&grammar, &signature, forest(wrong_category), vec![3]),
        Err(SemanticTermImageError::WithheldCategoryMismatch {
            node: 3,
            field: 3,
            expected: DATA,
            actual: TERM,
        })
    );

    // A closed data value is not a receiver either.
    assert_eq!(
        canonical_image(
            &grammar,
            &signature,
            vec![
                node(RECORD, vec![SemanticFieldV1::Optional(None)]),
                node(CALL, vec![SemanticFieldV1::Child(0), SemanticFieldV1::Sequence(Vec::new())]),
            ],
            vec![1],
        ),
        Err(SemanticTermImageError::WithheldCategoryMismatch {
            node: 1,
            field: 0,
            expected: TERM,
            actual: DATA,
        })
    );
}

#[test]
fn only_nodes_outside_withheld_fields_are_context_reachable() {
    let (grammar, signature) = fixture();
    // Call(withheld: Branch(Leaf 1), [Leaf 2]).
    let image = canonical_image(
        &grammar,
        &signature,
        vec![
            leaf(1),
            node(BRANCH, vec![SemanticFieldV1::Child(0)]),
            leaf(2),
            node(CALL, vec![SemanticFieldV1::Child(1), SemanticFieldV1::Sequence(vec![2])]),
        ],
        vec![3],
    )
    .expect("canonical call");
    let root = image.roots[0];
    let receiver = child(&image, root, 0);
    let receiver_leaf = child(&image, receiver, 0);
    let reachable = image
        .context_reachable_nodes(&signature)
        .expect("context reachability");
    for (index, reached) in reachable.iter().enumerate() {
        let index = u32::try_from(index).expect("small arena");
        assert_eq!(*reached, index != receiver && index != receiver_leaf, "node {index}");
    }
}

#[test]
fn subterm_bytes_depend_only_on_the_subterm_and_keep_order() {
    let (grammar, signature) = fixture();
    // The same subterm Branch(Leaf 5) as a withheld receiver and as a child.
    let as_receiver = canonical_image(
        &grammar,
        &signature,
        vec![
            leaf(5),
            node(BRANCH, vec![SemanticFieldV1::Child(0)]),
            leaf(9),
            node(CALL, vec![SemanticFieldV1::Child(1), SemanticFieldV1::Sequence(vec![2])]),
        ],
        vec![3],
    )
    .expect("receiver context");
    let as_child = canonical_image(
        &grammar,
        &signature,
        vec![
            leaf(5),
            node(BRANCH, vec![SemanticFieldV1::Child(0)]),
            node(BRANCH, vec![SemanticFieldV1::Child(1)]),
        ],
        vec![2],
    )
    .expect("child context");
    let receiver = child(&as_receiver, as_receiver.roots[0], 0);
    let inner = child(&as_child, as_child.roots[0], 0);
    assert_eq!(subterm_bytes(&as_receiver, receiver), subterm_bytes(&as_child, inner));

    // Argument order is part of the subterm.
    let call = |first: i128, second: i128| {
        canonical_image(
            &grammar,
            &signature,
            vec![
                leaf(first),
                leaf(second),
                node(CALL, vec![SemanticFieldV1::Child(0), SemanticFieldV1::Sequence(vec![0, 1])]),
            ],
            vec![2],
        )
        .expect("canonical call")
    };
    let forward = call(2, 3);
    let backward = call(3, 2);
    assert_ne!(
        subterm_bytes(&forward, forward.roots[0]),
        subterm_bytes(&backward, backward.roots[0])
    );
}

#[test]
fn subterm_memo_returns_the_same_bytes_without_charge() {
    let (grammar, signature) = fixture();
    let image = canonical_image(
        &grammar,
        &signature,
        vec![leaf(1), node(BRANCH, vec![SemanticFieldV1::Child(0)])],
        vec![1],
    )
    .expect("canonical branch");
    let root = image.roots[0];
    let mut memo = SemanticSubtermMemoV2::new();
    let mut budget = budget();
    let first = image
        .subterm_canonical_bytes(root, &mut memo, &mut budget)
        .expect("first subterm bytes");
    let charged = budget;
    let second = image
        .subterm_canonical_bytes(root, &mut memo, &mut budget)
        .expect("memoized subterm bytes");
    assert!(Arc::ptr_eq(&first, &second));
    assert_eq!(budget, charged);
    assert_eq!(memo.len(), 1);
    assert_eq!(charged.remaining_nodes, 1_000_000 - 2);
    assert_eq!(charged.remaining_bytes, 64 * 1024 * 1024 - first.len());

    let mut no_nodes = SemanticSubtermBudgetV2 { remaining_nodes: 1, ..budget };
    assert_eq!(
        image.subterm_canonical_bytes(root, &mut SemanticSubtermMemoV2::new(), &mut no_nodes),
        Err(SemanticTermImageError::LimitExceeded("subterm nodes"))
    );
    let mut no_bytes = SemanticSubtermBudgetV2 {
        remaining_bytes: first.len() - 1,
        ..budget
    };
    assert_eq!(
        image.subterm_canonical_bytes(root, &mut SemanticSubtermMemoV2::new(), &mut no_bytes),
        Err(SemanticTermImageError::LimitExceeded("subterm bytes"))
    );
}

#[test]
fn subterm_bytes_of_a_deep_receiver_chain_are_stack_safe_and_within_budget() {
    const RECEIVERS: usize = 100_000;
    let (grammar, signature) = fixture();
    let mut nodes = Vec::with_capacity(RECEIVERS + 1);
    nodes.push(leaf(0));
    for receiver in 0..RECEIVERS {
        nodes.push(node(
            CALL,
            vec![
                SemanticFieldV1::Child(u32::try_from(receiver).expect("chain index")),
                SemanticFieldV1::Sequence(Vec::new()),
            ],
        ));
    }
    let root = u32::try_from(RECEIVERS).expect("chain root");
    let image = canonical_image(&grammar, &signature, nodes, vec![root]).expect("receiver chain");
    let receiver = child(&image, image.roots[0], 0);
    // The receiver subterm holds the leaf and every call but the root.
    let mut exact = SemanticSubtermBudgetV2 {
        remaining_nodes: RECEIVERS,
        remaining_bytes: 64 * 1024 * 1024,
    };
    let bytes = image
        .subterm_canonical_bytes(receiver, &mut SemanticSubtermMemoV2::new(), &mut exact)
        .expect("deep subterm bytes");
    assert_eq!(exact.remaining_nodes, 0);
    let mut short = SemanticSubtermBudgetV2 {
        remaining_nodes: RECEIVERS - 1,
        remaining_bytes: 64 * 1024 * 1024,
    };
    assert_eq!(
        image.subterm_canonical_bytes(receiver, &mut SemanticSubtermMemoV2::new(), &mut short),
        Err(SemanticTermImageError::LimitExceeded("subterm nodes"))
    );
    let decoded = decode_subterm(
        &bytes,
        TERM,
        &signature,
        &grammar,
        &RuntimeCapabilityBindings::default(),
        SemanticTermAdmissionLimits::default(),
    )
    .expect("deep subterm decodes");
    assert_eq!(decoded.nodes.len(), RECEIVERS);
    assert_eq!(decoded.root as usize, RECEIVERS - 1);
}

#[test]
fn decode_subterm_refuses_malformed_bytes() {
    let (grammar, signature) = fixture();
    let bindings = RuntimeCapabilityBindings::default();
    let limits = SemanticTermAdmissionLimits::default();
    let decode = |bytes: &[u8], category: CategoryId| {
        decode_subterm(bytes, category, &signature, &grammar, &bindings, limits)
    };
    let image = canonical_image(
        &grammar,
        &signature,
        vec![
            leaf(1),
            leaf(2),
            node(CALL, vec![SemanticFieldV1::Child(0), SemanticFieldV1::Sequence(vec![1])]),
        ],
        vec![2],
    )
    .expect("canonical call");
    let bytes = subterm_bytes(&image, image.roots[0]);
    let decoded = decode(&bytes, TERM).expect("call bytes decode");
    assert_eq!(decoded.root, 2);
    assert_eq!(decoded.nodes, image.nodes);

    assert_eq!(
        decode(&bytes, DATA),
        Err(SemanticTermImageError::SubtermCategory { expected: DATA, actual: TERM })
    );
    assert_eq!(decode(&[0, 0, 0, 0], TERM), Err(SemanticTermImageError::EmptySubterm));
    assert_eq!(
        decode(&[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], TERM),
        Err(SemanticTermImageError::Truncated)
    );
    let mut trailing = bytes.to_vec();
    trailing.push(0);
    assert_eq!(decode(&trailing, TERM), Err(SemanticTermImageError::TrailingBytes));

    let encode = |nodes: &[SemanticNodeV1]| {
        let mut output = Vec::new();
        write_u32(&mut output, u32::try_from(nodes.len()).expect("small arena"));
        for node in nodes {
            encode_node(node, &mut output).expect("encode node");
        }
        output
    };
    // The two leaves in the other order.
    let swapped = encode(&[
        leaf(2),
        leaf(1),
        node(CALL, vec![SemanticFieldV1::Child(1), SemanticFieldV1::Sequence(vec![0])]),
    ]);
    assert_eq!(decode(&swapped, TERM), Err(SemanticTermImageError::NonCanonicalArena));
    // The same leaf twice: the arena is not interned.
    let duplicated = encode(&[
        leaf(1),
        leaf(1),
        node(CALL, vec![SemanticFieldV1::Child(0), SemanticFieldV1::Sequence(vec![1])]),
    ]);
    assert_eq!(decode(&duplicated, TERM), Err(SemanticTermImageError::NonCanonicalArena));
    // The last node does not reach the first one.
    assert_eq!(
        decode(&encode(&[leaf(1), leaf(2)]), TERM),
        Err(SemanticTermImageError::UnreachableNode(0))
    );
    // A node that refers to itself.
    assert_eq!(
        decode(&encode(&[node(BRANCH, vec![SemanticFieldV1::Child(0)])]), TERM),
        Err(SemanticTermImageError::Reference { node: 0, field: 0, target: 0 })
    );
}

#[test]
fn a_withheld_subterm_keeps_the_binders_of_the_enclosing_term() {
    let (grammar, signature) = fixture();
    let bindings = RuntimeCapabilityBindings::default();
    let limits = SemanticTermAdmissionLimits::default();
    // Lambda(x. Call(withheld: x, [])).
    let variable = node(
        VARIABLE,
        vec![SemanticFieldV1::Variable(SemanticVariableV1::Bound { scope_depth: 0, slot: 0 })],
    );
    let image = canonical_image(
        &grammar,
        &signature,
        vec![
            variable.clone(),
            node(CALL, vec![SemanticFieldV1::Child(0), SemanticFieldV1::Sequence(Vec::new())]),
            node(LAMBDA, vec![SemanticFieldV1::Scope { domain: TERM, arity: 1, body: 1 }]),
        ],
        vec![2],
    )
    .expect("closed lambda");
    let body = match &image.nodes[image.roots[0] as usize].fields[0] {
        SemanticFieldV1::Scope { body, .. } => *body,
        other => panic!("the lambda field is not a scope: {other:?}"),
    };
    let receiver = child(&image, body, 0);
    let decoded = decode_subterm(
        &subterm_bytes(&image, receiver),
        TERM,
        &signature,
        &grammar,
        &bindings,
        limits,
    )
    .expect("an open withheld subterm decodes");
    assert_eq!(decoded.nodes, vec![variable]);
    // As a whole image, the same node has an unbound variable.
    let alone = SemanticTermImageV1 {
        abi: SEMANTIC_TERM_IMAGE_ABI_V1,
        signature_fingerprint: signature.fingerprint().expect("signature fingerprint"),
        nodes: decoded.nodes,
        roots: vec![decoded.root],
    };
    assert_eq!(
        alone.verify(&signature, &grammar, &bindings, limits),
        Err(SemanticTermImageError::UnboundVariable { node: 0, field: 0 })
    );
}

/// Write `u64 LE length ‖ bytes`.
fn framed(bytes: &[u8]) -> Vec<u8> {
    let mut output = Vec::with_capacity(8 + bytes.len());
    output.extend_from_slice(
        &u64::try_from(bytes.len())
            .expect("small atom")
            .to_le_bytes(),
    );
    output.extend_from_slice(bytes);
    output
}

#[test]
fn rational_and_fixed_point_atoms_have_one_canonical_form() {
    let rational =
        |numerator: &[u8], denominator: &[u8]| [framed(numerator), framed(denominator)].concat();
    let fixed =
        |unscaled: &[u8], scale: u32| [framed(unscaled), scale.to_le_bytes().to_vec()].concat();
    for (bytes, canonical) in [
        (rational(&[1], &[2]), true),
        (rational(&[0xff], &[3]), true),
        (rational(&[0], &[1]), true),
        (rational(&[2], &[4]), false),
        (rational(&[0], &[2]), false),
        (rational(&[1], &[0xfe]), false),
        (rational(&[1], &[0]), false),
        (rational(&[0, 1], &[2]), false),
        ([rational(&[1], &[2]), vec![0]].concat(), false),
        (framed(&[1]), false),
    ] {
        assert_eq!(
            validate_builtin_atom(&SemanticBuiltinAtomV1::Rational, &bytes),
            canonical,
            "rational {bytes:?}"
        );
    }
    for (bytes, canonical) in [
        (fixed(&[0x7f], 2), true),
        (fixed(&[0x80], 0), true),
        (fixed(&[0, 1], 2), false),
        (fixed(&[0xff, 0x80], 2), false),
        (fixed(&[], 2), false),
        (framed(&[1]), false),
        ([fixed(&[1], 2), vec![0]].concat(), false),
    ] {
        assert_eq!(
            validate_builtin_atom(&SemanticBuiltinAtomV1::FixedPoint, &bytes),
            canonical,
            "fixed point {bytes:?}"
        );
    }
}

/// A random fixture term: leaves, branches and calls.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Shape {
    Leaf(i128),
    Branch(Box<Shape>),
    Call(Box<Shape>, Vec<Shape>),
}

fn shape() -> impl Strategy<Value = Shape> {
    // A small leaf domain makes equal subterms frequent.
    (0i128..3)
        .prop_map(Shape::Leaf)
        .prop_recursive(4, 24, 3, |inner| {
            prop_oneof![
                inner
                    .clone()
                    .prop_map(|child| Shape::Branch(Box::new(child))),
                (inner.clone(), prop::collection::vec(inner, 0..3))
                    .prop_map(|(receiver, arguments)| Shape::Call(Box::new(receiver), arguments)),
            ]
        })
}

/// Append `shape` to a post-order arena and return its node.
fn push_shape(shape: &Shape, nodes: &mut Vec<SemanticNodeV1>) -> u32 {
    let pushed = match shape {
        Shape::Leaf(value) => leaf(*value),
        Shape::Branch(inner) => {
            let inner = push_shape(inner, nodes);
            node(BRANCH, vec![SemanticFieldV1::Child(inner)])
        },
        Shape::Call(receiver, arguments) => {
            let receiver = push_shape(receiver, nodes);
            let mut targets = Vec::with_capacity(arguments.len());
            for argument in arguments {
                targets.push(push_shape(argument, nodes));
            }
            node(CALL, vec![SemanticFieldV1::Child(receiver), SemanticFieldV1::Sequence(targets)])
        },
    };
    nodes.push(pushed);
    u32::try_from(nodes.len() - 1).expect("small arena")
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// Equal bytes exactly for equal subterms, whatever the context: the
    /// first subterm is a withheld receiver, the second one a branch child.
    #[test]
    fn subterm_bytes_are_injective_and_context_free(
        first in shape(),
        other in shape(),
        same in any::<bool>(),
    ) {
        let (grammar, signature) = fixture();
        let second = if same { first.clone() } else { other };

        let mut nodes = Vec::new();
        let receiver = push_shape(&first, &mut nodes);
        nodes.push(node(CALL, vec![SemanticFieldV1::Child(receiver), SemanticFieldV1::Sequence(Vec::new())]));
        let root = u32::try_from(nodes.len() - 1).expect("small arena");
        let in_call = canonical_image(&grammar, &signature, nodes, vec![root]).expect("call context");
        let first_bytes = subterm_bytes(&in_call, child(&in_call, in_call.roots[0], 0));

        let mut nodes = Vec::new();
        let inner = push_shape(&second, &mut nodes);
        nodes.push(node(BRANCH, vec![SemanticFieldV1::Child(inner)]));
        let root = u32::try_from(nodes.len() - 1).expect("small arena");
        let in_branch = canonical_image(&grammar, &signature, nodes, vec![root]).expect("branch context");
        let second_bytes = subterm_bytes(&in_branch, child(&in_branch, in_branch.roots[0], 0));

        prop_assert_eq!(first_bytes == second_bytes, first == second);

        // The decoder returns the canonical subterm, and its bytes are the
        // same again.
        let decoded = decode_subterm(
            &first_bytes,
            TERM,
            &signature,
            &grammar,
            &RuntimeCapabilityBindings::default(),
            SemanticTermAdmissionLimits::default(),
        )
        .expect("subterm bytes decode");
        let again = SemanticTermImageV1 {
            abi: SEMANTIC_TERM_IMAGE_ABI_V1,
            signature_fingerprint: signature.fingerprint().expect("signature fingerprint"),
            nodes: decoded.nodes,
            roots: vec![decoded.root],
        };
        prop_assert_eq!(subterm_bytes(&again, decoded.root), first_bytes);
    }
}
