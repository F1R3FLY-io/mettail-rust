from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
source = root / 'RewriteEvidenceSupport.v'
text = source.read_text()
pattern = r'^\s*(Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:\s*(.*?)\.\s*Proof\.'
matches = list(re.finditer(pattern, text, re.M | re.S))
assert len(matches) == len(re.findall(r'^\s*(?:Lemma|Theorem|Corollary|Example)\s+', text, re.M))

groups = {
    'context': 'Generate all six witness forms and their actual source programs. Project child contexts from the same root. Preserve saved outer environments, private element environments, Horn clause identities, and actual activations. Reject a replacement path or context.',
    'coordinate': 'Compare every retained index with its exact witness path, field, and entry. Preserve complete ordering and multiplicity. Include duplicate slots, repeated equal values, nested Horn arguments, and shared physical nodes. Reject reuse of one logical occurrence at another index.',
    'physical': 'Read each value through the existing canonical witness decoder. Check direct, sequence, optional, and environment-entry fields. Preserve the encoded binding index and exact LogicAt root. Keep quoted roots separate from canonical object roots.',
    'source': 'Capture one actual retained runtime value at the selected source call. Project its complete symbolic value and raw object coordinates from that same handle. Reuse the checked source readback and adoption paths. Preserve owner, sort, object frames, graph, class, and binder roster. Reject an unrelated readback, changed term sort, or substituted source tables. Preserve foreign RHS origins and formal-to-runtime environment index correspondence.',
    'support': 'Collect dependencies from every observed value and reached guard. Compare membership with an independent complete traversal. Reject an omitted occurrence, missing call, or unknown value or guard support. Preserve guards with equal bytes under different private environments. Include no-guard and one-guard compositions.'
}

def classify(name):
    if any(word in name for word in ['source_readback', 'joint_readback', 'joint_observation', 'local_operation', 'argument_call', 'unrelated', 'selected_object']):
        return 'source'
    if any(word in name for word in ['physical', 'logic_readback', 'final_readback']):
        return 'physical'
    if any(word in name for word in ['complete_support', 'support_covers', 'unknown_guard', 'unknown_support', 'guard_contribution', 'unobserved', 'support_composition']):
        return 'support'
    if any(word in name for word in ['coordinate', 'slice', 'retained_index', 'another_occurrence', 'environment_entry']):
        return 'coordinate'
    return 'context'

def mapped(row, group):
    return {**row, 'property_group': group, 'owner_alias': 'D02', 'owner_task_id': 12351,
            'origin_task_id': 13680, 'behavior_contract': groups[group],
            'planned_property_locations': ['dovetail-runtime/src/semantic_transition_kernel.rs',
                                           'mettail-elab/src/theory_compile.rs', 'languages/tests'],
            'implementation_property_status': 'planned', 'test_functions': []}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

rows = [mapped(dict(kind=m[1], name=m[2], statement=m[3], line=text[:m.start()].count('\n') + 1),
               classify(m[2])) for m in matches]
reuse = [
    ('RewriteEvidence', 'forall_witness_retains_element_order_and_multiplicity', 'context'),
    ('RewriteEvidence', 'a_guard_receipt_requires_truth_in_its_exact_environment', 'context'),
    ('RewriteEvidenceRepresentation', 'complete_witness_readback_is_unique', 'physical'),
    ('RewriteEvidenceRepresentation', 'complete_rule_witness_round_trip_uses_the_existing_adapter', 'physical'),
    ('RewriteProjectionEmission', 'ordered_related_rosters_have_equal_lengths', 'coordinate'),
    ('RewriteProjectionEmission', 'bounded_positions_select_existing_nodes', 'coordinate'),
    ('RewriteProjectionArena', 'ordered_related_rosters_retain_both_lookups', 'coordinate'),
    ('RewriteRecursiveSourceTyping', 'recursive_source_observations_derive_registered_typing', 'source'),
    ('RewriteRecursiveSourceTyping', 'an_exact_matched_occurrence_derives_its_source_type_and_dependency_contract', 'source'),
    ('RewriteInstalledValueAdoption', 'adoption_composes_source_machine_and_class_coordinates', 'source'),
    ('RewriteNativeLiteralTyping', 'admitted_primitive_literals_have_closed_lexical_support', 'support'),
    ('RewriteNativeLiteralTyping', 'missing_operators_do_not_acquire_closed_support', 'support'),
    ('RewriteNativeLiteralTyping', 'nonliteral_operators_do_not_acquire_primitive_literal_support', 'support'),
    ('TypedRewriteContext', 'collection_observation_is_complete', 'support'),
    ('TypedRewriteContext', 'collected_dependencies_have_exact_membership', 'support')
]
reused = []
for module, name, group in reuse:
    path = repo / 'formal/rocq/rewrite_extension/theories' / (module + '.v')
    assert re.search(r'^(?:Lemma|Theorem)\s+' + re.escape(name) + r'\s*:', path.read_text(), re.M)
    reused.append(mapped(dict(module='IntegratedRewrite.' + module, name=name,
                             source='theories/' + module + '.v', source_sha256=digest(path)), group))

runtime = repo / 'dovetail-runtime/src/semantic_transition_kernel.rs'
contract = dict(alias='P11E2', task_id=13680, module='IntegratedRewrite.RewriteEvidenceSupport',
                source='theories/RewriteEvidenceSupport.v', source_sha256=digest(source),
                declaration_count=len(rows), invariants=rows, reused_invariants=reused,
                source_observations=[dict(path=str(runtime.relative_to(repo)), sha256=digest(runtime),
                    lines='See docs/P11E2.md and pgmcp plans26568,26582,26585.',
                    observation='Actual source operations and retained RHS origins supply the joint extraction. HornTermRef retains its own sort and source context. Environment entry indices require the actual formal-to-runtime order correspondence.')],
                source_refinement_limits=[
                    'The fixed source projections must inspect the same retained runtime value and call snapshot. The model does not prove concrete Rust extraction merely by declaring those observations.',
                    'Object lexical frames are not Horn renaming scopes. Foreign RHS values and residual variables do not necessarily have declarations in the current source arena.',
                    'Raw object coordinates contain no lexical value, typing conclusion, or support conclusion. Existing SourceValueAt and StructuralAdoptionAt supply those checked connections.',
                    'SourceValueAt is an observation predicate. Its current source fragment is not a runtime acceptance filter for arbitrary admitted language values.',
                    'Unknown value readback and opaque guard support cannot establish complete support. They must not be converted into empty dependencies.',
                    'G01 and all four frontend correspondences remain required before extension Rust.'
                ], implementation_property_status='planned', integrated_gate_passed=False,
                extension_rust_changed=False,
                proof_source=dict(module='IntegratedRewrite.RewriteEvidenceSupport',
                    stage_path='proof/RewriteEvidenceSupport.v', sha256=digest(source),
                    role='component', storage='package', path='theories/RewriteEvidenceSupport.v'))
(root / 'RewriteEvidenceSupport.json').write_text(json.dumps(contract, indent=2) + '\n')
print(json.dumps({'declarations': len(rows), 'reused_invariants': len(reused),
                  'source_sha256': digest(source)}))
