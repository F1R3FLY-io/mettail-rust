from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
source = root / 'RewriteGraphLevelClosure.v'
text = source.read_text()
matches = list(re.finditer(r'^\s*(Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:\s*(.*?)\.\s*Proof\.', text, re.M | re.S))
assert len(matches) == len(re.findall(r'^\s*(?:Lemma|Theorem|Corollary|Example)\s+', text, re.M))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

groups = {
    'graph': (12367, 'Generate finite named graph registries with ordinary roots and shared endpoint sorts. Preserve exact graph membership, unique existing rank, finite resolver bounds, source-rule origins, and constructor registration. Reject cycles, ambiguous aliases, wrong levels, and transfer between graphs with equal endpoint sorts. Keep dense image program IDs distinct from authored source-rule indices.'),
    'endpoint': (12351, 'Generate complete admitted evidence operands and actual source/target operations. Retain the exact selected endpoint handles, symbolic values, witness arenas and roots, typed endpoints, and complete support. Reject replaced handles and missing lower evidence. Reuse the canonical codec and same-retained-value projections.'),
    'execution': (12368, 'Generate valid evidence at each finite declared graph level. Execute directed edges between exact lower derivations, including parallel and nonparallel process endpoints. Preserve both lower operands and their exact registered source execution. Select the actual named graph roster rather than all rules with the same source sort.'),
    'equation': (12353, 'Exercise an actual declared equation between distinct lower evidence constructors with parallel process endpoints. Retain both orientations, exact completed source frame, selected handles, endpoint comparison requests and accepted results. Do not identify distinct witnesses solely from equal endpoints. Distinct source sides satisfy one existing validator requirement, not complete image admission.')
}

def classify(name):
    if any(word in name for word in ['equation', 'comparison', 'distinct_constructor_sides']):
        return 'equation'
    if any(word in name for word in ['handle', 'operand', 'codec', 'encoded']):
        return 'endpoint'
    if any(word in name for word in ['rank', 'resolver', 'graph', 'registry', 'alias', 'cycle', 'reclassified']):
        return 'graph'
    return 'execution'

def mapped(row, group):
    owner, behavior = groups[group]
    locations = {
        'graph': ['grammar-core/src/theory_rule.rs', 'grammar-core/src/theory_image.rs', 'mettail-elab/src/theory_compile.rs'],
        'endpoint': ['dovetail-runtime/src/semantic_transition_kernel.rs', 'languages/tests'],
        'execution': ['dovetail-runtime/src/semantic_transition_kernel.rs', 'languages/tests'],
        'equation': ['dovetail-runtime/src/semantic_transition_kernel.rs', 'mettail-elab/src/theory_compile.rs', 'languages/tests']
    }
    return {**row, 'property_group': group, 'owner_task_id': owner, 'origin_task_id': 12332,
            'behavior_contract': behavior, 'planned_property_locations': locations[group],
            'implementation_property_status': 'planned', 'test_functions': []}

rows = [mapped(dict(kind=m[1], name=m[2], statement=m[3], line=text[:m.start()].count('\n') + 1),
               classify(m[2])) for m in matches]
reuse = [
    ('NamedRewriteGraphs', 'registry_admission_is_exact', 'graph'),
    ('NamedRewriteGraphs', 'rooted_result_is_unique', 'graph'),
    ('NamedRewriteGraphs', 'bounded_resolution_is_exact', 'graph'),
    ('NamedRewriteGraphs', 'closed_cycle_refuses_registry_admission', 'graph'),
    ('NamedRewriteGraphs', 'alias_requires_exactly_one_occurrence', 'graph'),
    ('RewriteEvidence', 'registered_evidence_requires_the_exact_registered_source_rule', 'execution'),
    ('RewriteEvidence', 'registered_evidence_retains_its_exact_authored_graph_assignment', 'graph'),
    ('RewriteEvidence', 'a_rule_cannot_move_to_another_graph_with_the_same_endpoint', 'graph'),
    ('RewriteEvidenceTyping', 'one_checked_root_preserves_registration_readback_and_typed_endpoints', 'endpoint'),
    ('RewriteEvidenceRepresentation', 'complete_rule_witness_round_trip_uses_the_existing_adapter', 'endpoint'),
    ('RewriteEvidenceSupport', 'complete_support_covers_every_value_and_guard_observation', 'endpoint')
]
reused = []
for module, name, group in reuse:
    path = repo / 'formal/rocq/rewrite_extension/theories' / (module + '.v')
    assert re.search(r'^(?:Lemma|Theorem|Example)\s+' + re.escape(name) + r'\s*:', path.read_text(), re.M), name
    reused.append(mapped(dict(module='IntegratedRewrite.' + module, name=name,
        source_storage='package', source='theories/' + module + '.v', source_sha256=digest(path)), group))
observations = [
    ('grammar-core/src/theory_rule.rs', 'The existing image program retains an authored rule origin. Task12367 must additionally preserve exact named graph membership without identifying dense IDs with source indices.'),
    ('grammar-core/src/theory_image.rs', 'Existing source-rule and rule-side validation remains applicable. Structurally identical sides are rejected. The distinct-side fixture establishes only this local compatibility condition.'),
    ('dovetail-runtime/src/semantic_transition_kernel.rs', 'The current rewrite-relation selection uses the source sort. Task12368 must select the actual graph roster and exact retained endpoint operations.'),
    ('mettail-elab/src/theory_compile.rs', 'Task12367 must preserve the authored graph assignment through existing compilation. No new compiler or graph evaluator is introduced.')
]
contract = dict(alias='P13', task_id=12332, module='IntegratedRewrite.RewriteGraphLevelClosure',
    source='theories/RewriteGraphLevelClosure.v', source_sha256=digest(source),
    declaration_count=len(rows), invariants=rows, reused_invariants=reused,
    source_observations=[dict(path=path, sha256=digest(repo / path), observation=observation)
                         for path, observation in observations],
    source_refinement_limits=[
        'LevelEvidenceAt is a finite admission certificate over existing E3 operands. It is not a new execution or validation algorithm.',
        'The endpoint handle observation must select the actual source and target operations of the same retained parent. Symbolic equality does not select an occurrence.',
        'Every operand retains its own complete E2 support at the caller. This component does not copy or equate support lists.',
        'The finite source theory constructs actual ValidRule witnesses and canonical readback. It does not prove complete Rust image admission or source extraction.',
        'Directed higher edges can connect lower witnesses with different process endpoints. E3 endpoint equality is required only for the separate declared evidence equation.',
        'The graph-level relation applies to resolved complete evidence. It does not redefine open hypotheses, family arguments, or ordinary values.',
        'Implementation properties remain assigned to12351,12352,12353,12367,12368. G01 and four frontend correspondences precede extension Rust.'
    ],
    implementation_property_status='planned', integrated_gate_passed=False, extension_rust_changed=False,
    proof_source=dict(module='IntegratedRewrite.RewriteGraphLevelClosure', stage_path='proof/RewriteGraphLevelClosure.v',
                      sha256=digest(source), role='component', storage='package',
                      path='theories/RewriteGraphLevelClosure.v'))
(root / 'RewriteGraphLevelClosure.json').write_text(json.dumps(contract, indent=2) + '\n')
print(json.dumps({'declarations': len(rows), 'reused_invariants': len(reused), 'source_sha256': digest(source)}))
