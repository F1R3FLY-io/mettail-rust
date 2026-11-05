from pathlib import Path
from collections import Counter
import hashlib
import json
import re

root = Path(__file__).resolve().parent
source = root / 'RewriteIntegratedExtension.v'
package = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust/formal/rocq/rewrite_extension')
text = source.read_text()
locations = {
    'composition': ['rholang-runtime/src/language_install/tests', 'languages/tests'],
    'installed_values': ['rholang-runtime/src/installed_flt.rs', 'dovetail-runtime/src/semantic_machine_projection.rs', 'dovetail-runtime/src/semantic_transition_kernel.rs'],
    'evidence': ['dovetail-runtime/tests', 'rholang-runtime/src/language_install/tests'],
    'stored_functions': ['rholang-runtime/src/language_install/tests', 'dovetail-runtime/tests', 'macros/tests'],
    'families': ['dovetail-runtime/tests/rewrite_families.rs', 'rholang-runtime/src/language_install/tests'],
    'frontends': ['ast/tests', 'macros/tests', 'mettail-elab/tests', 'dovetail-runtime/tests'],
    'ddl': ['rholang-runtime/src/language_install/tests', 'languages/tests', 'rholang-runtime/src/ddl_ast/context_tests.rs'],
}
contracts = {
    'composition': (12369, [12341,12350,12351,12353,12367,12368], 'Generate one shared signature and execute its identity, Fst, Scope, freshness, and higher-graph sequence. Check exact one-step endpoints, source program indices, graph levels, constructor identities, and evidence handles. Generate renamed categories and declarations. Keep the ordinary process, name, and function controls. Compare independently expected results. Reject capture, hidden premises, changed guards, wrong graph levels, unresolved or ambiguous aliases, and family/value confusion.'),
    'installed_values': (12364, [12342,12363,12369], 'Reuse the existing producer, field, projection, and source-typing property groups. For the combined fixture, retain exact constructor/category ownership, original parameter occurrences, ordered children, binder positions, function domains, and source-to-installed coordinates. Compare the original source objects with the installed objects. Mutate a source coordinate, owner, field position, or scope domain and require refusal. Do not add a universal value converter.'),
    'evidence': (12351, [12352,12359,12366,12369], 'Reuse the complete evidence support and retained-occurrence properties. Check every retained value, environment, transition premise, grade, guard, and dependency against the same source witness. Preserve all ordered occurrences and selected child paths. Reject missing or changed premise support, foreign owners, captured names, and mismatched endpoint roots.'),
    'stored_functions': (12366, [12363,12365,12369], 'Store and extract the exact R-to-R function through MakeXForm. Apply it through the existing scope execution path. Identity must return the same admitted evidence. Revalidate returned evidence with the actual complete environment and support. Mutate captures, guards, or returned witness ownership and require refusal. Constructing MakeXForm must not apply its function.'),
    'families': (12357, [12354,12355,12356,12369], 'Generate ordinary and name-dependent family uses in the existing Fst and Scope rules. Compare exact one-step results with independently authored ordinary context rules. Preserve sibling values, lexical frames, selected transition paths, child endpoints, generated slots, and complete child evidence. Reject unrelated transitions and capture. Reuse the existing family normalization and scoped execution properties.'),
    'frontends': (12370, [12343,12344,12345,12349,12369], 'Author the same complete signature through macro, canonical, module, and primary DDL inputs. Compare the actual admitted theory, named graphs, source-ordered registrations, original parameter type occurrences, ten source contexts, role-call origins, and exact execution evidence. Preserve canonical omission and version rules. Reject reordered, omitted, or substituted source records and invalid graph or family roles. Reuse component properties already assigned in the frontend contracts.'),
    'ddl': (12369, [12346,12347,12370], 'Observe the existing generated DDL plan and its actual operation positions. Check the original binding, graph, equation, type, and enclosing build calls. Retain exact child handles, ordered stacks, and the final mettail-ddl-ast/2 publication. Feed that returned value through the original decoder, elaborator, and canonical encoder. Compare the same candidate and semantic witnesses. Preserve the old four-string binder branch and ordinary function fields. Reject substituted children, failed publication, incomplete slots, and mismatched final roots.'),
}
stack = []
rows = []
events = list(re.finditer(r'^(?:(Module|Section)\s+(\w+)\.|End\s+(\w+)\.|(Theorem|Lemma|Corollary|Example)\s+(\w+)\s*:)', text, re.M))
for event in events:
    start, name, end, kind, law = event.groups()
    if start:
        stack.append((start,name))
        continue
    if end:
        assert stack and stack[-1][1] == end, (end,stack)
        stack.pop()
        continue
    modules = [name for tag,name in stack if tag == 'Module']
    if 'DdlSource' in modules:
        group = 'ddl'
    elif 'CommonFrontend' in modules:
        group = 'frontends'
    elif 'IntegratedFamilies' in modules:
        group = 'families'
    elif 'IntegratedSupport' in modules:
        group = 'stored_functions'
    elif 'CompleteEvidenceConnection' in modules:
        group = 'evidence'
    elif 'PhysicalSource' in modules or 'SourceConnection' in [name for _,name in stack]:
        group = 'installed_values'
    else:
        group = 'composition'
    owner, related, behavior = contracts[group]
    finish = text.index('\nProof.', event.end())
    statement = text[event.end():finish].strip().removesuffix('.')
    rows.append(dict(kind=kind,name=law,qualified_name='IntegratedRewrite.RewriteIntegratedExtension.'+'.'.join(modules+[law]),
        statement=statement,line=text.count('\n',0,event.start())+1,property_group=group,owner_task_id=owner,
        related_owner_task_ids=related,origin_task_id=12340,behavior_contract=behavior,
        planned_property_locations=locations[group],implementation_property_status='planned',test_functions=[]))
assert not stack,stack
assert len({r['qualified_name'] for r in rows})==len(rows)
reused=[]
observations={}
for p in sorted((package/'contracts').glob('*.json')):
    d=json.loads(p.read_text())
    proof=package/d['source']
    assert hashlib.sha256(proof.read_bytes()).hexdigest()==d['source_sha256'],p
    reused.append(dict(alias=d['alias'],task_id=d['task_id'],contract=str(p.relative_to(package)),
        contract_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),module=d['module'],source=d['source'],source_sha256=d['source_sha256'],
        invariant_count=d['declaration_count'],mapping_policy='Reuse the existing exact invariant, owner, behavior, and property-status rows. Do not repeat their foundation proofs.'))
    for observation in d.get('source_observations',[]):
        observed=package.parents[2]/observation['path']
        assert hashlib.sha256(observed.read_bytes()).hexdigest()==observation['sha256'],observed
        observations[(observation['path'],observation['sha256'])]=observation
controls=[]
for purpose,module,name in [
    ('capture','RewriteRuleContextBoundary','a_captured_function_dependency_is_not_hidden_by_its_binder'),
    ('hidden-premise value','RewriteRuleContextBoundary','endpoint_only_support_cannot_replace_a_retained_private_value'),
    ('changed guard','RewriteStoredFunctionSafety','unchanged_guard_context_keeps_its_receipt_but_a_false_changed_context_refuses'),
    ('wrong graph level','RewriteGraphLevelClosure','a_level_three_witness_cannot_be_reclassified_at_level_two'),
    ('ambiguous alias','RewriteCanonicalExtensionTransport','same_endpoint_graphs_do_not_make_an_alias_unambiguous'),
    ('family and value context roles','RewriteCanonicalExtensionTransport','equation_contexts_cannot_use_the_family_transport_path'),
]:
    proof=package/'theories'/(module+'.v')
    assert re.search(r'^(?:Theorem|Lemma|Example)\s+'+re.escape(name)+r'\s*:',proof.read_text(),re.M)
    controls.append(dict(purpose=purpose,qualified_name='IntegratedRewrite.'+module+'.'+module+'.'+name,
        source=str(proof.relative_to(package)),source_sha256=hashlib.sha256(proof.read_bytes()).hexdigest(),
        reuse='Check the original proved control. Do not re-prove its foundation.'))
result=dict(alias='G01',task_id=12340,module='IntegratedRewrite.RewriteIntegratedExtension',
    source='theories/RewriteIntegratedExtension.v',source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
    declaration_count=len(rows),invariants=rows,reused_contracts=reused,
    source_observations=list(observations.values()),required_negative_controls=controls,
    source_refinement_limits=[
        'The model specifies extension behavior before implementation. A compiled conditional theorem does not prove that current Rust admits the extension.',
        'Original decoder, compiler, elaborator, producer, role-classifier, and publication observations remain explicit source contracts.',
        'Finite receipt fixtures establish consistent model observations. They do not execute the Rust call sites.',
        'All implementation property groups remain planned until their owning implementation tasks supply actual test evidence.',
        'Program indices, constructor identifiers, and retained evidence handles are distinct. Source order follows actual graph-block allocation.',
        'Structural DDL values and canonical language values remain distinct and connect through the original decode, elaborate, and encode calls.'
    ],integrated_gate_passed=False,implementation_properties_run=False)
output=root/'RewriteIntegratedExtension.contract.json'
output.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(dict(path=str(output),invariants=len(rows),groups=dict(Counter(r['property_group'] for r in rows)),reused_contracts=len(reused))))
