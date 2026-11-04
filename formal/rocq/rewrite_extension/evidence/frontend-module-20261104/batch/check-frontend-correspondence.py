from pathlib import Path
import hashlib
import json
import os
import re
import resource
import shutil
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
package = root / 'm1-frontend-correspondence-package'
stage = root / 'p09-source-work'
prior = root / 'ddl-lowering-closure-r1/checked-sources.json'
draft = root / 'frontend-drafts-r17/checked-sources.json'
output = root / sys.argv[1]
output.mkdir(exist_ok=False)
env = os.environ.copy()
env['TMPDIR'] = str(root / 'tmp')
env['OCAMLRUNPARAM'] = 'o=50'
namespaces = ['IntegratedRewrite', 'Dovetail', 'RuntimeGrammar', 'RhoBridge', 'PrattailWpdaRuntime', 'Trampoline']
flags = ['-R', str(stage / 'proof'), 'IntegratedRewrite']
for namespace in namespaces[1:]:
    flags += ['-Q', str(stage / 'deps' / namespace), namespace]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def cap():
    resource.setrlimit(resource.RLIMIT_AS, (1610612736, 1610612736))


operations = []


def run(label, command):
    log = output / (label + '.log')
    start = time.monotonic()
    with log.open('w') as stream:
        result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT,
                                env=env, preexec_fn=cap, timeout=600)
    row = dict(operation=label, command=command, exit_code=result.returncode, log=log.name,
               seconds=round(time.monotonic() - start, 3),
               peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    operations.append(row)
    write(output / 'operations.json', operations)
    print(json.dumps(row), flush=True)
    if result.returncode:
        print(log.read_text()[-2500:], flush=True)
        raise SystemExit(result.returncode)
    return log


contracts = [json.loads(p.read_text()) for p in sorted((package / 'contracts').glob('*.json'))]
sources = json.loads((package / 'sources.json').read_text()) + [c['proof_source'] for c in contracts]
known = {row['module']: row for row in sources}
assert len(known) == len(sources)
old = {r['module']: r for r in json.loads(prior.read_text())}
old.update({r['module']: r for r in json.loads(draft.read_text())})
dependencies = {}
dirty = set()
for module, row in known.items():
    source = (package if row['storage'] == 'package' else repo) / row['path']
    assert digest(source) == row['sha256'], source
    target = stage / row['stage_path']
    if not target.exists() or digest(target) != row['sha256']:
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
    before = old.get(module)
    if not before or before['sha256'] != row['sha256'] or not target.with_suffix('.vo').exists() or digest(target.with_suffix('.vo')) != before['vo_sha256']:
        dirty.add(module)
    dependencies[module] = []
    for namespace, names in re.findall(r'From\s+([\w.]+)\s+Require\s+Import\s+([^.]*)\.', source.read_text()):
        for name in names.split():
            imported = namespace + '.' + name
            if namespace.split('.')[0] in namespaces:
                assert imported in known, (module, imported)
                dependencies[module].append(imported)
    for names in re.findall(r'^Require\s+(?:Import|Export)\s+([^.]*)\.', source.read_text(), re.M):
        for name in names.split():
            imported = 'IntegratedRewrite.' + name
            if imported in known:
                dependencies[module].append(imported)

order = []
active = set()
done = set()


def visit(module):
    if module in done:
        return
    assert module not in active, module
    active.add(module)
    for dependency in dependencies[module]:
        visit(dependency)
    active.remove(module)
    done.add(module)
    order.append(module)


for module in known:
    visit(module)
for module in order:
    if any(dependency in dirty for dependency in dependencies[module]):
        dirty.add(module)
pending = [module for module in order if module in dirty]
write(output / 'affected-modules.json', pending)
for module in pending:
    run(module + '.compile', ['coqc', *flags, str(stage / known[module]['stage_path'])])

component_results = []
for name, doc in [('RewriteMacroExtensionTransport','MacroElaboration.md'),('RewriteModuleExtensionTransport','ModuleComposition.md')]:
    contract = json.loads((package / 'contracts' / (name + '.json')).read_text())
    source = package / contract['source']
    text = source.read_text()
    declarations = re.findall(r'^\s*(?:Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:', text, re.M)
    assert not re.search(r'^\s*(Admitted|Axioms?|Parameters?|Abort|Check|Show)\b', text, re.M)
    assert set(declarations) == {r['name'] for r in contract['invariants']}
    assert len(declarations) == len(set(declarations)) == contract['declaration_count']
    assert digest(source) == contract['source_sha256']
    for row in contract['invariants'] + contract['reused_invariants']:
        assert row['owner_task_id'] in {12343,12345,12362,12363} and row['implementation_property_status'] == 'planned'
        assert row['behavior_contract'] and row['planned_property_locations']
    for row in contract['source_observations']:
        assert digest(repo / row['path']) == row['sha256']
    for row in contract['reused_invariants']:
        assert digest((repo if row.get('source_storage') == 'repository' else package) / row['source']) == row['source_sha256']
    for doc in [package / 'README.md', package / 'docs' / doc]:
        for link in re.findall(r'\]\(([^)]+)\)', doc.read_text()):
            if '://' in link or link.startswith('#'):
                continue
            relative = link.split('#')[0]
            existing = repo / 'formal/rocq/rewrite_extension' / doc.relative_to(package).parent / relative
            assert (doc.parent / relative).resolve().exists() or existing.resolve().exists(), (doc, link)

    assumptions = output / (name + 'Assumptions.v')
    assumptions.write_text('From IntegratedRewrite Require Import ' + name + '.\n' + ''.join(
        'Print Assumptions IntegratedRewrite.' + name + '.' + name + '.' + declaration + '.\n'
        for declaration in declarations))
    log = run(name + '.assumptions', ['coqc', *flags, str(assumptions)])
    assert log.read_text().splitlines().count('Closed under the global context') == len(declarations)
    run(name + '.kernel', ['coqchk', '-silent', *flags, 'IntegratedRewrite.' + name])

    component_results.append(dict(name=name, closed_declarations=len(declarations), mapped_reused_invariants=len(contract['reused_invariants']), source_sha256=digest(source)))

checked = []
for module, row in known.items():
    target = stage / row['stage_path']
    assert digest(target) == row['sha256']
    checked.append({**row, 'compiled_source': str(target), 'vo_sha256': digest(target.with_suffix('.vo')),
                    'unchanged_object_reused': module not in dirty})
write(output / 'checked-sources.json', checked)
write(output / 'result.json', dict(status='passed', source_modules=len(checked),
    component_dependency_modules=len(json.loads(draft.read_text())), affected_modules=pending,
    closed_declarations=sum(x['closed_declarations'] for x in component_results),
    mapped_reused_invariants=sum(x['mapped_reused_invariants'] for x in component_results),
    components=component_results,
    unchanged_objects_reused=len(checked) - len(pending), kernel_check_mode='independent_full_dependency_closure',
    address_space_limit_bytes=1610612736, ocamlrunparam=env['OCAMLRUNPARAM'],
    peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    prior_receipt_sha256=digest(prior), draft_receipt_sha256=digest(draft),
    source_sha256={x['name']: x['source_sha256'] for x in component_results}, script_sha256=digest(Path(__file__)),
    compiler_version=subprocess.check_output(['coqc', '--version'], text=True).strip(),
    integrated_gate_passed=False, extension_rust_changed=False, implementation_properties_run=False))
print(json.dumps({'status': 'passed', 'source_modules': len(checked), 'closed_declarations': sum(x['closed_declarations'] for x in component_results)}), flush=True)
