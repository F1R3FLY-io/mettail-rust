use mettail_grammar_core as core;

pub(super) struct FixtureHost(pub(super) [u8; 32]);
impl core::RuntimeHost for FixtureHost {
    fn capability_manifest(
        &self,
        key: &core::RuntimeCapabilityKey,
    ) -> Option<core::RuntimeCapabilityManifest> {
        (key.language_fingerprint == self.0).then(|| core::RuntimeCapabilityManifest {
            key: key.clone(),
            code_commitment: [1; 32],
            abi: "owned-keyword-parity-test/1".into(),
            effects: [core::RuntimeEffect::Reduce].into_iter().collect(),
            cost: core::RuntimeLogicalCost {
                base: 1,
                per_input_byte: 1,
                per_value: 1,
                maximum: 1024,
            },
        })
    }
    fn decode_token(&self, _: &str, _: &str) -> Result<core::DynamicValue, String> {
        panic!("keyword/term-only fixture must not invoke a capability decoder")
    }
    fn evaluate(
        &self,
        _: &core::NativeEvaluation,
        _: &[core::DynamicValue],
        _: core::SourceSpan,
    ) -> Result<core::DynamicValue, String> {
        panic!("constructor-only fixture must not invoke native evaluation")
    }
}
