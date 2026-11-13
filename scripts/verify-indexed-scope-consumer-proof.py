from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import time
import sys

consumer = sys.argv[1] if len(sys.argv) > 1 else 'identity'
assert consumer in ('identity', 'observations', 'matching', 'generation')
model = 'RewriteFieldSamplingDispatch' if consumer == 'generation' else 'RewriteIndexedScope' + consumer.title()
namespace = 'FieldSampling' if consumer == 'generation' else 'IndexedScope'

root = Path(__file__).resolve().parents[1]
date = '20261112' if consumer in ('matching', 'generation') else '20261111'
out = root / f'formal/rocq/rewrite_extension/evidence/{date}-indexed-scope-{consumer}-r1'
build = root / f'target/rewrite-indexed-scope-{consumer}'
source = root / 'formal/rocq/rewrite_extension/theories' / (model + '.v')
for path in (out, build, root / 'target/tmp'):
    path.mkdir(parents=True, exist_ok=True)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

flags = []
for directory, dependency_namespace in [('rho_bridge', 'RhoBridge'), ('advanced_automata', 'AdvancedAutomata'), ('prattail_wpda_runtime', 'PrattailWpdaRuntime'), ('trampoline', 'Trampoline'), ('runtime_grammar', 'RuntimeGrammar')]:
    if consumer != 'generation':
        flags += ['-Q', str(root / 'formal/rocq' / directory / 'theories'), dependency_namespace]
flags += ['-Q', str(build), namespace]
if consumer == 'generation':
    flags += ['-Q', str(root / 'target/rewrite-scope-action-association'), 'IndexedScope']
    prior = json.loads((root / 'formal/rocq/rewrite_extension/evidence/20261111-scope-action-association-r1/proof-before-rust.json').read_text())
    assert prior['result'] == 'pass'
    assert digest(root / prior['source']) == prior['source_sha256']
    assert digest(root / 'target/rewrite-scope-action-association/RewriteScopeActionAssociation.vo') == prior['object_sha256']
    capture_source = root / 'formal/rocq/rho_bridge/theories/CaptureTokenSamplingAdapter.v'
    capture_build = root / 'target/rewrite-capture-sampling-reuse'
    capture_build.mkdir(exist_ok=True)
    capture_staged = capture_build / capture_source.name
    capture_staged.write_bytes(capture_source.read_bytes())
    assert digest(capture_staged) == digest(capture_source)
    flags += ['-Q', str(capture_build), 'RhoBridge']
env = dict(os.environ, TMPDIR=str(root / 'target/tmp'))
attempt = 1
while (out / f'proof-attempt{attempt}.log').exists():
    attempt += 1

def run(name, command):
    log = out / f'{name}-attempt{attempt}.log'
    start = time.monotonic()
    with log.open('w') as stream:
        result = subprocess.run(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT)
    content = '\n'.join(line.rstrip() for line in log.read_text().splitlines()).rstrip()
    log.write_text(content + '\n' if content else '')
    report = dict(command=command, exit_code=result.returncode, seconds=round(time.monotonic()-start, 3), log=log.name, log_sha256=digest(log), source_sha256=digest(source))
    log.with_suffix('.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report), flush=True)
    if result.returncode:
        print(content[-4000:], flush=True)
        raise SystemExit(result.returncode)

if consumer == 'generation':
    run('capture-proof', ['coqc', *flags, '-o', str(capture_staged.with_suffix('.vo')), str(capture_staged)])
run('proof', ['coqc', *flags, '-o', str(build / (model + '.vo')), str(source)])
kernel_flags = [] if consumer == 'generation' else ['-norec']
run('kernel', ['coqchk', *flags, '-silent', '-o', *kernel_flags, f'{namespace}.{model}'])
names = re.findall(r'^Theorem ([A-Za-z_][A-Za-z_0-9]*)', source.read_text(), re.M)
assumptions = out / (model + 'Assumptions.v')
assumptions_text = f'From {namespace} Require Import {model}.\n' + ''.join(f'Print Assumptions {model}.{model}.{name}.\n' for name in names)
assumption_count = len(names)
if consumer == 'generation':
    capture_names = re.findall(r'^Theorem ([A-Za-z_][A-Za-z_0-9]*)', capture_source.read_text(), re.M)
    assumptions_text += 'From RhoBridge Require Import CaptureTokenSamplingAdapter.\n' + ''.join(f'Print Assumptions CaptureTokenSamplingAdapter.CaptureTokenSamplingAdapter.{name}.\n' for name in capture_names)
    assumption_count += len(capture_names)
assumptions.write_text(assumptions_text)
run('assumptions', ['coqc', *flags, '-o', str(build / (model + 'Assumptions.vo')), str(assumptions)])
assert (out / f'assumptions-attempt{attempt}.log').read_text().count('Closed under the global context') == assumption_count
reused = []
reuse = [] if consumer == 'generation' else ['AdmittedGeneratedHashScheduling'] if consumer == 'matching' else ['AdmittedGeneratedHashScheduling', 'GeneratedHashHandlerControl', 'AdmittedGeneratedComparisonScheduling', 'GeneratedComparisonFieldResults']
for name in reuse:
    path = root / 'formal/rocq/rho_bridge/theories' / (name+'.v')
    assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--', str(path)], cwd=root).returncode == 0
    reused.append(dict(source=str(path.relative_to(root)), source_sha256=digest(path), object_sha256=digest(path.with_suffix('.vo'))))
if consumer == 'generation':
    reused.append(dict(source=prior['source'], source_sha256=prior['source_sha256'], object_sha256=prior['object_sha256']))
    reused.append(dict(source=str(capture_source.relative_to(root)), source_sha256=digest(capture_source), compiled_source=str(capture_staged), object_sha256=digest(capture_staged.with_suffix('.vo')), declarations=capture_names))
report = dict(result='pass', checked_at=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()), source=str(source.relative_to(root)), source_sha256=digest(source), object_sha256=digest(build / (model + '.vo')), declarations=names, reused=reused)
name = 'proof-recheck.json' if (out / 'proof-before-rust.json').exists() else 'proof-before-rust.json'
(out / name).write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(dict(result='pass',declarations=len(names))), flush=True)
