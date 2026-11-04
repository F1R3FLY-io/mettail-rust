from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
source = root / 'RewriteEvidenceEquationUse.v'
text = source.read_text()
pattern = r'^\s*(Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:\s*(.*?)\.\s*Proof\.'
matches = list(re.finditer(pattern, text, re.M | re.S))
assert len(matches) == len(re.findall(r'^\s*(?:Lemma|Theorem|Corollary|Example)\s+', text, re.M))

groups = {
    'selection': 'Generate complete retained witnesses and actual equation invocations. Bind the completed frame and both handles to the same invocation. Read symbolic values and evidence roots from the same handles. Reject a swapped handle, replaced root, unrelated frame, or missing call. Retain each operand support proof on its exact original root and witness.',
    'operand': 'Generate independently admitted complete witnesses, graph sorts, owner-bound operator tables, and registered constructors. Vary operator and constructor IDs independently. Preserve all symbolic arguments, registration, canonical readback, and endpoint types. Reject wrong constructors, process values in the evidence graph sort, ordinary constructors, or omitted repeated premises.',
    'equation': 'Generate declared equations, both orientations, and exact completed source frames. Derive the existing source step with no directed rewrite grade. Reject absent equations, rewrite references, changed indices, or changed orientations. Equal endpoint pairs must not identify distinct witnesses or authorize an undeclared equation.',
    'comparison': 'Generate actual accepted and refused process-equality requests under the fixed theory and endpoint sort. Bind source and target requests separately to the exact endpoints of the selected witnesses. Reject replaced inputs or refused results. Exercise the actual language equality interface. Identity is a finite control, not the general equality implementation.'
}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def classify(name):
    if any(word in name for word in ['comparison', 'endpoint_request']):
        return 'comparison'
    if any(word in name for word in ['selected', 'swapped', 'unrelated_root', 'exact_frame', 'encoded_witness']):
        return 'selection'
    if any(word in name for word in ['operand', 'constructor', 'sort', 'registered', 'typed_endpoints']):
        return 'operand'
    return 'equation'

def mapped(row, group):
    return {**row, 'property_group': group, 'owner_alias': 'D04', 'owner_task_id': 12353,
            'origin_task_id': 13681, 'behavior_contract': groups[group],
            'planned_property_locations': ['dovetail-runtime/src/semantic_transition_kernel.rs',
                                           'mettail-elab/src/theory_compile.rs', 'languages/tests'],
            'implementation_property_status': 'planned', 'test_functions': []}

rows = [mapped(dict(kind=m[1], name=m[2], statement=m[3], line=text[:m.start()].count('\n') + 1),
               classify(m[2])) for m in matches]
reuse = [
    ('RuntimeGrammar', 'AuthoredSourcePublication', 'completed_frame_establishes_source_derivation', 'equation'),
    ('RuntimeGrammar', 'AuthoredSourceExecution', 'equation_derivation_is_cost_free', 'equation'),
    ('IntegratedRewrite', 'RewriteEvidenceTyping', 'one_checked_root_preserves_registration_readback_and_typed_endpoints', 'operand'),
    ('IntegratedRewrite', 'RewriteEvidenceTyping', 'an_ordinary_constructor_cannot_pass_the_evidence_boundary', 'operand'),
    ('IntegratedRewrite', 'RewriteEvidenceTyping', 'omitting_a_repeated_premise_does_not_supply_valid_evidence', 'operand'),
    ('IntegratedRewrite', 'RewriteEvidenceTyping', 'equal_endpoints_do_not_identify_the_two_valid_rule_witnesses', 'equation'),
    ('IntegratedRewrite', 'RewriteEvidenceTyping', 'both_registered_witnesses_inhabit_the_complete_endpoint_boundary', 'operand'),
    ('IntegratedRewrite', 'RewriteEvidenceSupport', 'complete_support_covers_every_value_and_guard_observation', 'selection'),
    ('IntegratedRewrite', 'RewriteEvidenceSupport', 'a_value_row_cannot_replace_another_occurrence_of_the_same_value', 'selection')
]
reused = []
for namespace, module, name, group in reuse:
    path = repo / 'formal/rocq' / ('runtime_grammar' if namespace == 'RuntimeGrammar' else 'rewrite_extension') / 'theories' / (module + '.v')
    assert re.search(r'^(?:Lemma|Theorem|Example)\s+' + re.escape(name) + r'\s*:', path.read_text(), re.M)
    reused.append(mapped(dict(module=namespace + '.' + module, name=name,
        source_storage='repository' if namespace == 'RuntimeGrammar' else 'package',
        source=str(path.relative_to(repo)) if namespace == 'RuntimeGrammar' else 'theories/' + module + '.v',
        source_sha256=digest(path)), group))

runtime = repo / 'dovetail-runtime/src/semantic_transition_kernel.rs'
contract = dict(alias='P11E3', task_id=13681, module='IntegratedRewrite.RewriteEvidenceEquationUse',
    source='theories/RewriteEvidenceEquationUse.v', source_sha256=digest(source),
    declaration_count=len(rows), invariants=rows, reused_invariants=reused,
    source_observations=[dict(path=str(runtime.relative_to(repo)), sha256=digest(runtime),
        lines='10750-10782; see docs/P11E3.md and pgmcp plans26603/26606.',
        observation='ExactTermEq compares exact intrinsic keys. General admitted process equality requires the actual language equality observation. The new equation-call and retained-operand joins remain explicit extraction obligations on12353.')],
    source_refinement_limits=[
        'The exact selected invocation must provide its completed frame and both retained operand handles. Two equal symbolic values cannot authorize an unrelated frame or witness root.',
        'The fixed symbolic and evidence projections must inspect the same retained value. The model does not prove Rust extraction by declaring these projections.',
        'Resolved evidence introduction uses the fixed owner-bound operator table. Operator IDs, registered constructor IDs, and witness layout discriminants are distinct coordinates.',
        'The resolved head condition is not a filter on raw Slot or Apply expressions or open hypotheses. Existing resolution observations must preserve the actual frame input and output.',
        'Each operand retains its own P11E1 and complete P11E2 admission. This operation theorem alone is not complete evidence admission and does not imply equal support lists.',
        'Accepted endpoint requests refine the fixed admitted process equality. The finite identity control is not an implementation of general language equality.',
        'G01 and all four frontend correspondences remain required before extension Rust.'
    ], implementation_property_status='planned', integrated_gate_passed=False,
    extension_rust_changed=False,
    proof_source=dict(module='IntegratedRewrite.RewriteEvidenceEquationUse',
        stage_path='proof/RewriteEvidenceEquationUse.v', sha256=digest(source),
        role='component', storage='package', path='theories/RewriteEvidenceEquationUse.v'))
(root / 'RewriteEvidenceEquationUse.json').write_text(json.dumps(contract, indent=2) + '\n')
print(json.dumps({'declarations': len(rows), 'reused_invariants': len(reused), 'source_sha256': digest(source)}))
