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
package = root / 'm1-p09-package'
stage = root / 'p09-source-work'
prior = root / 'p08b3-closure-20261103-r1'
output = root / 'p09-closure-20261103-r1'
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
output.mkdir(exist_ok=False)
env = os.environ.copy()
env['TMPDIR'] = str(root / 'tmp')
env['OCAMLRUNPARAM'] = 'o=50'
flags = ['-Q', str(stage / 'proof'), 'IntegratedRewrite']
for namespace in ['Dovetail', 'RuntimeGrammar', 'RhoBridge', 'PrattailWpdaRuntime']:
    flags += ['-Q', str(stage / 'deps' / namespace), namespace]
changed = ['RewriteExpectedScopeTyping', 'RewriteExpectedSourceTyping', 'RewriteFunctionFieldControls',
           'RewriteConstructorArguments', 'RewriteRecursiveSourceTyping', 'RewriteUnkeyedFieldCorrespondence',
           'RewriteKeyedFieldCorrespondence', 'RewriteAggregateAdoption']

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def write(name, value):
    (output / name).write_text(json.dumps(value, indent=2) + '\n')

def cap():
    resource.setrlimit(resource.RLIMIT_AS, (1610612736, 1610612736))

operations = []

def run(label, command):
    log = output / (label + '.log')
    start = time.monotonic()
    with log.open('w') as stream:
        result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, env=env, preexec_fn=cap, timeout=600)
    row = dict(operation=label, command=command, exit_code=result.returncode, log=log.name,
               seconds=round(time.monotonic()-start, 3), peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    operations.append(row)
    write('operations.json', operations)
    print(json.dumps(row), flush=True)
    if result.returncode:
        print(log.read_text()[-3000:], flush=True)
        raise SystemExit(result.returncode)
    return log

sources = json.loads((package / 'sources.json').read_text())
contracts = [json.loads(path.read_text()) for path in sorted((package / 'contracts').glob('*.json'))]
sources += [c['proof_source'] for c in contracts]
assert len(sources) == len({r['module'] for r in sources}) == 110
old = {r['module']: r for r in json.loads((prior / 'checked-sources.json').read_text())}
checked = []
for row in sources:
    input_path = (package if row['storage'] == 'package' else repo) / row['path']
    source = stage / row['stage_path']
    assert digest(input_path) == digest(source) == row['sha256'], row['module']
    before = old.get(row['module'])
    checked.append({**row, 'compiled_source': str(source), 'vo_sha256': digest(source.with_suffix('.vo')),
                    'prior_source_sha256': before['sha256'] if before else None,
                    'unchanged_object_reused': bool(before and before['sha256'] == row['sha256'] and before['vo_sha256'] == digest(source.with_suffix('.vo')))})

for contract in contracts:
    source = package / contract['source']
    declarations = re.findall(r'^(?:Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:', source.read_text(), re.M)
    assert set(declarations) == {r['name'] for r in contract['invariants']}
    assert len(declarations) == len(set(declarations)) == contract['declaration_count']
    for row in contract['source_observations']:
        rel = Path(row['path'])
        file = package / rel.relative_to('formal/rocq/rewrite_extension') if rel.is_relative_to('formal/rocq/rewrite_extension') else repo / rel
        assert digest(file) == row['sha256'], row['path']

query_count = 0
for name in changed:
    source = stage / 'proof' / (name + '.v')
    assert not re.search(r'^\s*(Admitted|Axioms?|Parameters?|Abort)\b', source.read_text(), re.M)
    declarations = re.findall(r'^(?:Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:', source.read_text(), re.M)
    assumptions = stage / 'proof' / (name + 'Assumptions.v')
    assumptions.write_text('From IntegratedRewrite Require Import ' + name + '.\n' + ''.join(
        'Print Assumptions IntegratedRewrite.' + name + '.' + name + '.' + d + '.\n' for d in declarations))
    log = run(name + '.assumptions', ['coqc', *flags, str(assumptions)])
    assert log.read_text().splitlines().count('Closed under the global context') == len(declarations)
    query_count += len(declarations)

for name in ['RewriteFunctionFieldControls', 'RewriteAggregateAdoption']:
    run(name + '.kernel', ['coqchk', '-silent', *flags, 'IntegratedRewrite.' + name])

for row in checked:
    source = Path(row['compiled_source'])
    assert digest(source) == row['sha256'] and digest(source.with_suffix('.vo')) == row['vo_sha256']
write('checked-sources.json', checked)
for name in changed:
    shutil.copyfile(root / (name + '.compile.log'), output / (name + '.compile.log'))
new = [c for c in contracts if c['task_id'] == 12328]
write('result.json', dict(status='passed', source_modules=len(checked), new_declarations=35,
      new_argument_sort_laws=2, changed_modules=changed, closed_declarations=query_count,
      unchanged_objects_reused=sum(r['unchanged_object_reused'] for r in checked),
      kernel_check_mode='two_processes_with_full_dependency_closures',
      address_space_limit_bytes=1610612736, ocamlrunparam=env['OCAMLRUNPARAM'],
      peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
      compiler_version=subprocess.check_output(['coqc', '--version'], text=True).strip(),
      prior_receipt_sha256=digest(prior / 'checked-sources.json'), script_sha256=digest(Path(__file__)),
      contracts={c['alias']: digest(package / 'contracts' / (c['module'].split('.')[-1] + '.json')) for c in new},
      integrated_gate_passed=False, extension_rust_changed=False, implementation_properties_run=False,
      task_completion_audits_run=False))
print(json.dumps({'status': 'passed', 'closed_declarations': query_count}), flush=True)
