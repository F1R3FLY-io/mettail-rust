use mettail_languages::rholang::{CostSig, CostStack, CostStackChain, Name, Proc};
use mettail_runtime::{OrdVar, Var};
use proptest::prelude::*;

#[derive(Clone, Debug, PartialEq, Eq)]
enum SignatureShape {
    Principal(String),
    HashNil,
    Compound(Box<Self>, Box<Self>),
    Transfer(Box<Self>, Box<Self>),
}

fn principal(name: &str) -> SignatureShape {
    SignatureShape::Principal(name.to_owned())
}

fn compound(lhs: SignatureShape, rhs: SignatureShape) -> SignatureShape {
    SignatureShape::Compound(Box::new(lhs), Box::new(rhs))
}

fn transfer(lhs: SignatureShape, rhs: SignatureShape) -> SignatureShape {
    SignatureShape::Transfer(Box::new(lhs), Box::new(rhs))
}

fn signature_shape(signature: &CostSig) -> SignatureShape {
    match signature {
        CostSig::CostSigGround(name) => {
            let mut name = name.as_ref();
            while let Name::NParen(inner) = name {
                name = inner.as_ref();
            }
            let Name::NVar(OrdVar(Var::Free(variable))) = name else {
                panic!("generated principal has an unexpected Name shape: {name:?}");
            };
            principal(
                variable
                    .pretty_name
                    .as_deref()
                    .expect("authored principal name"),
            )
        },
        CostSig::CostSigHash(body) => {
            assert!(
                matches!(body.as_ref(), Proc::PZero),
                "hash absorbed another operand: {body:?}"
            );
            SignatureShape::HashNil
        },
        CostSig::CostSigCompound(lhs, rhs) => compound(signature_shape(lhs), signature_shape(rhs)),
        CostSig::CostSigTransfer(lhs, rhs) => transfer(signature_shape(lhs), signature_shape(rhs)),
        CostSig::CostSigGroup(inner) => signature_shape(inner),
        other => panic!("unexpected generated cost signature reading: {other:?}"),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum StackShape {
    Empty,
    Cons(SignatureShape, Box<Self>),
    Parallel(Box<Self>, Box<Self>),
}

fn stack_shape(stack: &CostStack) -> StackShape {
    match stack {
        CostStack::CostStackLift(chain) => chain_shape(chain),
        CostStack::CostStackPar(lhs, rhs) => {
            StackShape::Parallel(Box::new(stack_shape(lhs)), Box::new(chain_shape(rhs)))
        },
        other => panic!("unexpected generated cost stack reading: {other:?}"),
    }
}

fn chain_shape(chain: &CostStackChain) -> StackShape {
    match chain {
        CostStackChain::CostStackChainEmpty => StackShape::Empty,
        CostStackChain::CostStackChainCons(head, tail) => {
            StackShape::Cons(signature_shape(head), Box::new(chain_shape(tail)))
        },
        CostStackChain::CostStackChainGroup(inner) => stack_shape(inner),
        other => panic!("unexpected generated cost chain reading: {other:?}"),
    }
}

fn prepend(names: &[String], tail: StackShape) -> StackShape {
    names
        .iter()
        .rev()
        .fold(tail, |tail, name| StackShape::Cons(principal(name), Box::new(tail)))
}

fn chain_source(names: &[String], tail: &str) -> String {
    names
        .iter()
        .rev()
        .fold(tail.to_owned(), |tail, name| format!("{name} :: {tail}"))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    #[test]
    fn generated_signature_readings_have_one_precedence_shape(ids in prop::array::uniform4(0u8..16)) {
        let [a, b, c, d] = ids.map(|value| format!("principal{value}"));
        let cases = [
            (format!("{a} -o {b} -o {c}"), transfer(principal(&a), transfer(principal(&b), principal(&c)))),
            (format!("{a} (*) {b} (*) {c}"), compound(compound(principal(&a), principal(&b)), principal(&c))),
            (format!("{a} (*) {b} -o {c} (*) {d}"), transfer(compound(principal(&a), principal(&b)), compound(principal(&c), principal(&d)))),
            (format!("{a} -o {b} (*) {c}"), transfer(principal(&a), compound(principal(&b), principal(&c)))),
            (format!("({a} -o {b}) (*) {c}"), compound(transfer(principal(&a), principal(&b)), principal(&c))),
            (format!("{a} (*) ({b} -o {c})"), compound(principal(&a), transfer(principal(&b), principal(&c)))),
            (format!("#(Nil) (*) {a} -o {b}"), transfer(compound(SignatureShape::HashNil, principal(&a)), principal(&b))),
        ];
        for (source, expected) in cases {
            let readings = CostSig::parse_via_wpda_all(&source).expect("generated signature parses");
            prop_assert!(!readings.is_empty(), "no readings for {source}");
            for reading in &readings {
                prop_assert_eq!(signature_shape(reading), expected.clone(), "source: {}", source);
            }
        }
    }

    #[test]
    fn generated_stack_readings_preserve_grouped_prefixes(
        prefix in prop::collection::vec(0u8..8, 1..=3),
        lhs in prop::collection::vec(0u8..8, 0..=2),
        rhs in prop::collection::vec(0u8..8, 0..=2),
    ) {
        let names = |values: Vec<u8>| values.into_iter().map(|value| format!("principal{value}")).collect::<Vec<_>>();
        let prefix = names(prefix);
        let lhs = names(lhs);
        let rhs = names(rhs);
        let lhs_source = chain_source(&lhs, "()");
        let rhs_source = chain_source(&rhs, "()");
        let shared = chain_source(&prefix, &format!("({lhs_source} | {rhs_source})"));
        let independent = format!("{} | {rhs_source}", chain_source(&prefix, &lhs_source));
        let cases = [
            (shared, prepend(&prefix, StackShape::Parallel(
                Box::new(prepend(&lhs, StackShape::Empty)), Box::new(prepend(&rhs, StackShape::Empty))))),
            (independent, StackShape::Parallel(
                Box::new(prepend(&prefix, prepend(&lhs, StackShape::Empty))),
                Box::new(prepend(&rhs, StackShape::Empty)))),
        ];
        for (source, expected) in cases {
            let readings = CostStack::parse_via_wpda_all(&source).expect("generated stack parses");
            prop_assert!(!readings.is_empty(), "no readings for {source}");
            for reading in &readings {
                prop_assert_eq!(stack_shape(reading), expected.clone(), "source: {}", source);
            }
        }
    }
}
