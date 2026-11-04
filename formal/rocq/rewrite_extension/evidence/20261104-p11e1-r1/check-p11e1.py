from pathlib import Path
import hashlib
import json
import os
import re
import resource
import shutil
import subprocess
import time

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
package = root / 'm1-p11e1-package'
stage = root / 'p09-source-work'
prior = root / 'p10-closure-20261104-r1/checked-sources.json'
output = root / 'p11e1-closure-20261104-r1'
output.mkdir(exist_ok=False)
env = os.environ.copy()
env['TMPDIR'] = str(root / 'tmp')
env['OCAMLRUNPARAM'] = 'o=50'
flags = ['-Q', str(stage / 'proof'), 'IntegratedRewrite']
for namespace in ['Dovetail', 'RuntimeGrammar', 'RhoBridge', 'PrattailWpdaRuntime']:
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
        print(log.read_text()[-4000:], flush=True)
        raise SystemExit(result.returncode)
    return log


contracts = [json.loads(p.read_text()) for p in sorted((package / 'contracts').glob('*.json'))]
sources = json.loads((package / 'sources.json').read_text()) + [c['proof_source'] for c in contracts]
known = {r['module']: r for r in sources}
old = {r['module']: r for r in json.loads(prior.read_text())}
draft_receipt = root / 'p11-draft-r20/checked-sources.json'
old.update({r['module']: r for r in json.loads(draft_receipt.read_text())})
assert len(known) == len(sources) == 117
deps = {}
dirty = set()
for module, row in known.items():
    path = (package if row['storage'] == 'package' else repo) / row['path']
    if module == 'RuntimeGrammar.SourceEquationCarrierDomain':
        path = root / 'SourceEquationCarrierDomain.v'
    assert digest(path) == row['sha256'], path
    target = stage / row['stage_path']
    if not target.exists() or digest(target) != row['sha256']:
        shutil.copyfile(path, target)
    before = old.get(module)
    if not before or before['sha256'] != row['sha256'] or not target.with_suffix('.vo').exists() or digest(target.with_suffix('.vo')) != before['vo_sha256']:
        dirty.add(module)
    found = []
    for namespace, names in re.findall(r'From\s+([\w.]+)\s+Require\s+Import\s+([^.]*)\.', path.read_text()):
        for name in names.split():
            imported = namespace + '.' + name
            if namespace.split('.')[0] in ['IntegratedRewrite', 'Dovetail', 'RuntimeGrammar', 'RhoBridge', 'PrattailWpdaRuntime']:
                assert imported in known, (module, imported)
                found.append(imported)
    deps[module] = found

order = []
done = set()
active = set()


def visit(module):
    if module in done:
        return
    assert module not in active, module
    active.add(module)
    for dep in deps[module]:
        visit(dep)
    active.remove(module)
    done.add(module)
    order.append(module)


for module in known:
    visit(module)
for module in order:
    if any(dep in dirty for dep in deps[module]):
        dirty.add(module)
pending = [m for m in order if m in dirty]
write(output / 'affected-modules.json', pending)
print(json.dumps({'affected_modules': pending}), flush=True)
for module in pending:
    run(module + '.compile', ['coqc', *flags, str(stage / known[module]['stage_path'])])

for contract in contracts:
    path = package / contract['source']
    names = re.findall(r'^(?:Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:', path.read_text(), re.M)
    assert set(names) == {r['name'] for r in contract['invariants']}
    assert len(names) == len(set(names)) == contract['declaration_count']
    assert digest(path) == contract['source_sha256']
    for row in contract['source_observations']:
        relative = Path(row['path'])
        prefix = Path('formal/rocq/rewrite_extension')
        observed = package / relative.relative_to(prefix) if relative.is_relative_to(prefix) else repo / relative
        if row['path'] == 'formal/rocq/runtime_grammar/theories/SourceEquationCarrierDomain.v':
            observed = root / 'SourceEquationCarrierDomain.v'
        assert digest(observed) == row['sha256'], observed

queries = 0
for namespace, name in [('IntegratedRewrite', 'RewriteEvidenceTyping'), ('RuntimeGrammar', 'SourceEquationCarrierDomain')]:
    module = namespace + '.' + name
    path = stage / known[module]['stage_path']
    assert not re.search(r'^\s*(Admitted|Axioms?|Parameters?|Abort)\b', path.read_text(), re.M)
    names = re.findall(r'^\s*(?:Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:', path.read_text(), re.M)
    assumptions = stage / 'proof' / (name + 'Assumptions.v')
    assumptions.write_text('From ' + namespace + ' Require Import ' + name + '.\n' + ''.join(
        'Print Assumptions ' + module + '.' + name + '.' + n + '.\n' for n in names))
    log = run(name + '.assumptions', ['coqc', *flags, str(assumptions)])
    assert log.read_text().splitlines().count('Closed under the global context') == len(names)
    queries += len(names)

run('RewriteEvidenceTyping.kernel', ['coqchk', '-silent', *flags, 'IntegratedRewrite.RewriteEvidenceTyping'])
checked = []
for module, row in known.items():
    path = stage / row['stage_path']
    assert digest(path) == row['sha256']
    checked.append({**row, 'compiled_source': str(path), 'vo_sha256': digest(path.with_suffix('.vo')),
                    'unchanged_object_reused': module not in dirty})
write(output / 'checked-sources.json', checked)
write(output / 'result.json', dict(status='passed', source_modules=len(checked),
    affected_modules=pending, new_declarations=15, closed_declarations=queries,
    unchanged_objects_reused=len(checked)-len(pending),
    kernel_check_mode='independent_full_dependency_closure',
    address_space_limit_bytes=1610612736, ocamlrunparam=env['OCAMLRUNPARAM'],
    peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    prior_receipt_sha256=digest(prior), draft_receipt_sha256=digest(draft_receipt), script_sha256=digest(Path(__file__)),
    compiler_version=subprocess.check_output(['coqc', '--version'], text=True).strip(),
    integrated_gate_passed=False, extension_rust_changed=False, implementation_properties_run=False))
print(json.dumps({'status': 'passed', 'source_modules': len(checked), 'affected': len(pending),
                  'closed_declarations': queries}), flush=True)
