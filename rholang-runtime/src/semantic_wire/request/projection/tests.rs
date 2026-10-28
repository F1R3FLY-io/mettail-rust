use super::*;
use crate::language_install::{exact_list, wire_list};
use crate::semantic_wire::{
    encode_limits_v1, OwnedDisplayRequest, OwnedRelationRequest, OwnedSemanticRequest,
};
use models::rust::utils::{new_gint_par, new_gstring_par};
use proptest::prelude::*;

fn integer(value: i64) -> Par {
    new_gint_par(value, Vec::new(), false)
}

fn request(
    name: &str,
    reverse: bool,
    unique: bool,
    input: Par,
    reply: Par,
    limits: SemanticServiceLimits,
    defaults: bool,
) -> Par {
    let mut work = 0;
    let mut cancel = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 1000, 1000, &mut cancel);
    wire_list(vec![
        integer(3),
        integer(7),
        new_gstring_par(name.into(), Vec::new(), false),
        integer(i64::from(reverse)),
        input,
        integer(i64::from(unique)),
        if defaults {
            wire_list(vec![])
        } else {
            encode_limits_v1(limits, &mut budget).unwrap()
        },
        reply,
    ])
}

fn decode(payload: Vec<Par>) -> Result<OwnedProjectionRequest, SemanticWireError> {
    let mut work = 0;
    let mut cancel = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 10000, 0, &mut cancel);
    OwnedProjectionRequest::decode(payload, &mut budget)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn generated_projection_request_preserves_every_field_by_move(
        name in "[a-zA-Zλ]{1,32}", reverse in any::<bool>(), unique in any::<bool>(),
        words in any::<[u64; 11]>(), defaults in any::<bool>(), term in any::<i64>(),
    ) {
        let mut limits = SemanticServiceLimits::default();
        limits.execution.work = words[0];
        limits.execution.normalization_steps = words[1] as usize;
        limits.execution.outputs = words[2] as usize;
        limits.execution.frontier = words[3] as usize;
        limits.execution.proofs = words[4] as usize;
        limits.execution.proof_nodes = words[5] as usize;
        limits.execution.term_nodes = words[6] as usize;
        limits.execution.term_bytes = words[7] as usize;
        limits.execution.output_nodes = words[8] as usize;
        limits.execution.output_bytes = words[9] as usize;
        limits.boundary_payload_bytes = words[10] as usize;
        let input = wire_list(vec![integer(term)]);
        let reply = wire_list(vec![integer(term.wrapping_add(1))]);
        let input_pointer = exact_list(&input).unwrap().as_ptr();
        let reply_pointer = exact_list(&reply).unwrap().as_ptr();
        let decoded = decode(vec![request(&name, reverse, unique, input, reply, limits, defaults)]).unwrap();
        prop_assert_eq!(decoded.handle(), &integer(7));
        prop_assert_eq!(decoded.projection(), name.as_str());
        prop_assert_eq!(decoded.direction, if reverse { ProjectionDirectionV1::HostToGuest } else { ProjectionDirectionV1::GuestToHost });
        prop_assert_eq!(decoded.result_policy, if unique { ProjectionResultPolicy::UniqueValue } else { ProjectionResultPolicy::Relation });
        prop_assert_eq!(decoded.limits, if defaults { SemanticServiceLimits::default() } else { limits });
        prop_assert_eq!(exact_list(decoded.input()).unwrap().as_ptr(), input_pointer);
        prop_assert_eq!(exact_list(&decoded.into_reply()).unwrap().as_ptr(), reply_pointer);
    }
}

#[test]
fn projection_request_rejects_malformed_and_legacy_messages() {
    let base = request(
        "ImportFlag",
        true,
        true,
        integer(4),
        integer(5),
        SemanticServiceLimits::default(),
        false,
    );
    for index in 0..12 {
        let mut value = base.clone();
        let Some(ExprInstance::EListBody(fields)) = value.exprs[0].expr_instance.as_mut() else {
            panic!("list")
        };
        match index {
            0 => fields.ps[0] = integer(1),
            1 => fields.ps[0] = integer(2),
            2 => fields.ps[0] = integer(4),
            3 => {
                fields.ps.pop();
            },
            4 => fields.ps.push(integer(0)),
            5 => fields.ps[2] = new_gstring_par(String::new(), Vec::new(), false),
            6 => fields.ps[2] = integer(1),
            7 => fields.ps[2].connective_used = true,
            8 => fields.ps[3] = integer(2),
            9 => fields.ps[5] = integer(2),
            10 => fields.ps[3] = integer(-1),
            _ => fields.ps[6] = wire_list(vec![integer(1)]),
        }
        assert!(decode(vec![value]).is_err(), "mutation {index}");
    }
    assert!(decode(vec![]).is_err());
    assert!(decode(vec![base.clone(), base.clone()]).is_err());
    let mut work = 0;
    let mut cancel = || false;
    let mut budget = ReflectedCodecBudget::new(&mut work, 10000, 0, &mut cancel);
    assert!(OwnedSemanticRequest::decode(vec![base.clone()], &mut budget).is_err());
    assert!(OwnedRelationRequest::decode(vec![base.clone()], &mut budget).is_err());
    assert!(OwnedDisplayRequest::decode(vec![base], &mut budget).is_err());
}
