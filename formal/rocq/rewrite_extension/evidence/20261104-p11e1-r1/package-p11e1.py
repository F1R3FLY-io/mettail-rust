from pathlib import Path
import hashlib
import json
import re
import shutil

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
original = repo / 'formal/rocq/rewrite_extension'
package = root / 'm1-p11e1-package'
assert not package.exists()
shutil.copytree(original, package, ignore=shutil.ignore_patterns('evidence', '__pycache__', '*.vo', '*.vos', '*.vok', '*.glob', '.*.aux'))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def declarations(path):
    text = path.read_text()
    matches = list(re.finditer(r'^\s*(Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:\s*(.*?)\.\s*Proof\.', text, re.M | re.S))
    assert len(matches) == len(re.findall(r'^\s*(?:Lemma|Theorem|Corollary|Example)\s+', text, re.M))
    return [dict(kind=m[1], name=m[2], statement=m[3], line=text[:m.start()].count('\n') + 1) for m in matches]


name = 'RewriteEvidenceTyping'
source = package / 'theories' / (name + '.v')
shutil.copyfile(root / (name + '.v'), source)
shutil.copyfile(root / 'P11E1.md', package / 'docs/P11E1.md')
carrier_relative = 'formal/rocq/runtime_grammar/theories/SourceEquationCarrierDomain.v'
carrier = root / 'SourceEquationCarrierDomain.v'
source_paths = [
    ('grammar-core/src/theory_rule.rs', 'Exact rule, variable, and source-node declarations supply registration and endpoint observations.'),
    ('grammar-core/src/theory_image.rs', 'Checked image rows must preserve the same source rule and endpoint sorts.'),
    ('mettail-elab/src/theory_compile.rs', 'Existing source lowering must retain graph registration and declared endpoint types.'),
    ('dovetail-runtime/src/semantic_transition_kernel.rs', 'Existing matching and construction supply the actual input and output observations.'),
    (carrier_relative, 'The existing typing rules now accept general shape and variable tables. The certified equation APIs remain specializations.')]
observations = [dict(path=p, sha256=digest(carrier if p == carrier_relative else repo / p),
                     lines='See docs/P11E1.md.', observation=description) for p, description in source_paths]
groups = {
    'registration': (12350, 'D01', 'Generate owner-bound source rules, graph assignments, constructor identities, and endpoint declarations. Retain the exact source row and full witness. Refuse foreign owners, changed source rules, wrong graph assignments, and ordinary constructors.'),
    'endpoint': (12352, 'D03', 'Generate admitted source shape/variable tables and actual endpoint values. Derive types independently from the source. Vary all numeric identities and both endpoints. Preserve every existing carrier rule without requiring unrelated fixed equation operators. Reject wrong endpoint types.'),
    'representation': (12351, 'D02', 'Generate complete registered witnesses with ordered and repeated premises. Run the existing exact canonical adapter/readback. Preserve the same witness, owner, rule identity, and actual endpoints. Refuse omitted premises, malformed layouts, invalid arenas, or replacement readbacks. Equal endpoints alone do not identify witnesses.')}


def mapped(row, group):
    task, alias, behavior = groups[group]
    return {**row, 'property_group': group, 'owner_alias': alias, 'owner_task_id': task,
            'origin_task_id': 13679, 'behavior_contract': behavior,
            'planned_property_locations': ['grammar-core/src/theory_rule.rs', 'dovetail-runtime/src/semantic_transition_kernel.rs', 'languages/tests'],
            'implementation_property_status': 'planned', 'test_functions': []}


def classify(name):
    if any(word in name for word in ['readback', 'witnesses', 'premise', 'layout', 'ordinal']):
        return 'representation'
    if any(word in name for word in ['registration', 'registered', 'constructor']):
        return 'registration'
    return 'endpoint'


rows = declarations(source)
contract = dict(alias='P11E1', task_id=13679, module='IntegratedRewrite.' + name,
                source='theories/' + name + '.v', source_sha256=digest(source), declaration_count=len(rows),
                invariants=[mapped(row, classify(row['name'])) for row in rows], source_observations=observations,
                source_refinement_limits=[
                    'The actual source shape and scoped-variable observations must belong to the same admitted language and context as registration. The new conjunction does not authenticate supplied tables.',
                    'Source-node sorts alone do not prove actual endpoint typing. Both value judgments are independent inputs joined to the exact source program.',
                    'Source constructor identities and canonical layout discriminants are distinct coordinates.',
                    'The inhabited controls use a formal PrimitiveMeaning and the existing abstract fixture codec. They do not prove concrete Rust extraction or byte-format conformance.',
                    'The existing certified equation signature and normalization theorems retain their original supported roster.',
                    'This component does not prove complete dependency support or declared evidence equality. Components13680 and13681 retain those requirements.',
                    'G01 and all four frontend correspondences remain required before extension Rust.'],
                implementation_property_status='planned', integrated_gate_passed=False, extension_rust_changed=False,
                proof_source=dict(module='IntegratedRewrite.' + name, stage_path='proof/' + name + '.v',
                                  sha256=digest(source), role='component', storage='package', path='theories/' + name + '.v'))
reuse = [
    ('RewriteEvidence', 'registered_evidence_requires_the_exact_registered_source_rule', 'registration'),
    ('RewriteEvidence', 'registered_graph_preserves_both_declared_endpoint_sorts', 'endpoint'),
    ('RewriteEvidence', 'a_rule_cannot_move_to_another_graph_with_the_same_endpoint', 'registration'),
    ('RewriteEvidence', 'registered_constructor_is_separate_from_ordinary_constructors', 'registration'),
    ('RewriteEvidence', 'ordered_witness_retains_premise_order_and_multiplicity', 'representation'),
    ('RewriteEvidence', 'distinct_source_rules_remain_distinct_evidence', 'representation'),
    ('RewriteEvidenceRepresentation', 'complete_witness_readback_is_unique', 'representation'),
    ('RewriteEvidenceRepresentation', 'complete_rule_witness_round_trip_uses_the_existing_adapter', 'representation')]
contract['reused_invariants'] = []
for module, law, group in reuse:
    path = package / 'theories' / (module + '.v')
    assert re.search(r'^(?:Lemma|Theorem)\s+' + re.escape(law) + r'\s*:', path.read_text(), re.M)
    contract['reused_invariants'].append(mapped(dict(module='IntegratedRewrite.' + module, name=law,
        source='theories/' + module + '.v', source_sha256=digest(path)), group))
contract['reused_carrier_invariants'] = [mapped({**row, 'module': 'RuntimeGrammar.SourceEquationCarrierDomain',
    'source': carrier_relative, 'source_sha256': digest(carrier), 'status': 'existing_proof_retained'}, 'endpoint') for row in declarations(carrier)]
write(package / 'contracts' / (name + '.json'), contract)
sources = json.loads((package / 'sources.json').read_text())
old = json.loads((root / 'p10-closure-20261104-r1/checked-sources.json').read_text())
known = {row['module'] for row in old}
draft = json.loads((root / 'p11-draft-r20/checked-sources.json').read_text())
for row in draft:
    module = row['module']
    if module in known or module == contract['module']:
        continue
    path = Path(row['source'])
    relative = carrier_relative if module == 'RuntimeGrammar.SourceEquationCarrierDomain' else str(path.relative_to(repo))
    sources.append(dict(module=module, stage_path=str(Path(row['compiled_source']).relative_to(root / 'p09-source-work')),
                        sha256=row['sha256'], storage='repository', path=relative, role='existing_exact_source'))
write(package / 'sources.json', sources)
p = package / 'README.md'
p.write_text(p.read_text() + '\n## Evidence endpoint typing\n\n[P11E1](docs/P11E1.md) joins exact registered witnesses, canonical readback, and general endpoint typing.\nIt retains the existing carrier rules and certified equation APIs.\nComplete occurrence support and declared evidence equality remain separate required components.\n')
print(json.dumps({'package': str(package), 'new_declarations': len(rows),
                  'retained_carrier_declarations': len(contract['reused_carrier_invariants']),
                  'source_modules': len(sources) + len(list((package / 'contracts').glob('*.json')))}))
