use super::*;
use crate::language_install::tests::selected_projection::{family_source, fixture_source};
use mettail_grammar_core::TheoryRuleProgramId;
use proptest::prelude::*;

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    #[test]
    fn generated_projection_candidate_checks_every_retained_coordinate(value in any::<bool>()) {
        let (runtime, token, installed) = fixture_source(&family_source(&[value, !value]));
        let handle = runtime.resolve(&token, LanguageRight::Match).unwrap();
        let image = installed.projected_image().unwrap();
        let host = runtime.service().table().authorize_host_profile(
            installed.projected_host_profile().unwrap(), &[LanguageRight::Bridge]).unwrap();
        let limits = SemanticTransitionLimits::from(installed.language_core().theory.limits);
        let input_limits = SemanticInputLimits {
            work: limits.work, nodes: limits.term_nodes, bytes: limits.term_bytes,
        };
        let mut work = 0;
        let mut cancelled = || false;
        let mut budget = ReflectedCodecBudget::new(&mut work, limits.work, limits.output_bytes, &mut cancelled);
        let selected = select_projection(&installed, &host, "Choice",
            ProjectionDirectionV1::HostToGuest, &mut budget).unwrap();
        let source = RholangHostProfileProvider::bool_to_host(false).unwrap();
        let input = admit_host_input(selected.scalar, selected.relation.input_sort,
            &source, input_limits, &mut budget).unwrap();
        let expected = input.exact_key().as_bytes().to_vec();
        let matcher = SemanticTransitionMatcher::restore_projected_verified(
            installed.verified_projected_image().unwrap()).unwrap();
        let (decision, _) = matcher.execute_rule_projection_accounted(
            SemanticProjectionExecutionRequest {
                image, projection: selected.relation.projection,
                direction: selected.relation.direction, granted_rights: handle.rights(),
                input, limits,
            }, || false);
        let SemanticProjectionDecision::Proven(mut proven) = decision else {
            return Err(TestCaseError::fail("complete source projection"));
        };
        prop_assert_eq!(proven.values.len(), 2);

        let output = runtime.execute_projection(ProjectionServiceRequest {
            handle: &token, projection: "Choice", direction: ProjectionDirectionV1::HostToGuest,
            input: &source, result_policy: ProjectionResultPolicy::Relation,
            limits: SemanticServiceLimits::default(),
        }, || false).outcome.unwrap();
        let ProjectionServiceOutput::Selected { results, selected_index } = output else {
            return Err(TestCaseError::fail("complete service relation"));
        };
        prop_assert_eq!(selected_index, None);
        let kernel_rows = proven.values.iter().map(|value|
            (value.receipt.rule, value.receipt.source_occurrence, value.receipt.output.as_slice()))
            .collect::<Vec<_>>();
        let service_rows = results.iter().map(|value|
            (value.receipt.rule, value.receipt.source_occurrence, value.receipt.output.as_slice()))
            .collect::<Vec<_>>();
        prop_assert_eq!(service_rows, kernel_rows);
        let check = |proven: &ProvenSemanticProjections, index| {
            let mut work = 0;
            let mut cancelled = || false;
            let mut budget = ReflectedCodecBudget::new(
                &mut work, limits.work, limits.output_bytes, &mut cancelled);
            check_candidate(&installed, &selected, proven, index, &expected, input_limits, &mut budget)
        };
        for index in 0..2 {
            let original = proven.values[index].clone();
            let sibling = proven.values[1 - index].clone();
            prop_assert!(check(&proven, index).is_ok());
            for field in 0..19 {
                let original_work = proven.work;
                let candidate = &mut proven.values[index];
                match field {
                    0 => candidate.receipt.projected_language_fingerprint[0] ^= 1,
                    1 => candidate.receipt.base_image_fingerprint[0] ^= 1,
                    2 => candidate.receipt.image_fingerprint[0] ^= 1,
                    3 => candidate.receipt.host_signature_fingerprint[0] ^= 1,
                    4 => candidate.receipt.host_codec_profile_fingerprint[0] ^= 1,
                    5 => candidate.receipt.projection = u32::MAX,
                    6 => candidate.receipt.direction = ProjectionDirectionV1::GuestToHost,
                    7 => candidate.receipt.input_sort = TheorySortId(u32::MAX),
                    8 => candidate.receipt.output_sort = TheorySortId(u32::MAX),
                    9 => candidate.receipt.source_occurrence = u32::MAX,
                    10 => candidate.receipt.rule = TheoryRuleProgramId(u32::MAX),
                    11 => candidate.receipt.input.push(0),
                    12 => candidate.receipt.output = sibling.receipt.output.clone(),
                    13 => candidate.receipt.work ^= 1,
                    14 => candidate.output_sort = TheorySortId(u32::MAX),
                    15 => candidate.output = sibling.output,
                    16 => proven.work ^= 1,
                    17 => candidate.receipt.rule = sibling.receipt.rule,
                    18 => candidate.receipt.source_occurrence = sibling.receipt.source_occurrence,
                    _ => unreachable!(),
                }
                prop_assert!(check(&proven, index).is_err(), "index={index}, field={field}");
                proven.work = original_work;
                prop_assert!(check(&proven, 1 - index).is_ok(), "unmodified sibling field={field}");
                proven.values[index] = original.clone();
                prop_assert!(check(&proven, index).is_ok(), "restored index={index}, field={field}");
            }
        }
    }
}
