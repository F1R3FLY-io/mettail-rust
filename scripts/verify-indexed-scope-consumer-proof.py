from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import time
import sys

consumer = sys.argv[1] if len(sys.argv) > 1 else 'identity'
assert consumer in ('identity', 'observations')
model = 'RewriteIndexedScope' + consumer.title()

root = Path(__file__).resolve().parents[1]
out = root / f'formal/rocq/rewrite_extension/evidence/20261111-indexed-scope-{consumer}-r1'
build = root / f'target/rewrite-indexed-scope-{consumer}'
source = root / 'formal/rocq/rewrite_extension/theories' / (model + '.v')
for path in (out, build, root / 'target/tmp'):
    path.mkdir(parents=True, exist_ok=True)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

flags = []
for directory, namespace in [('rho_bridge', 'RhoBridge'), ('advanced_automata', 'AdvancedAutomata'), ('prattail_wpda_runtime', 'PrattailWpdaRuntime'), ('trampoline', 'Trampoline'), ('runtime_grammar', 'RuntimeGrammar')]:
    flags += ['-Q', str(root / 'formal/rocq' / directory / 'theories'), namespace]
flags += ['-Q', str(build), 'IndexedScope']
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

run('proof', ['coqc', *flags, '-o', str(build / (model + '.vo')), str(source)])
run('kernel', ['coqchk', *flags, '-silent', '-o', '-norec', f'IndexedScope.{model}'])
names = re.findall(r'^Theorem ([A-Za-z_][A-Za-z_0-9]*)', source.read_text(), re.M)
assumptions = out / (model + 'Assumptions.v')
assumptions.write_text(f'From IndexedScope Require Import {model}.\n' + ''.join(f'Print Assumptions {model}.{model}.{name}.\n' for name in names))
run('assumptions', ['coqc', *flags, '-o', str(build / (model + 'Assumptions.vo')), str(assumptions)])
assert (out / f'assumptions-attempt{attempt}.log').read_text().count('Closed under the global context') == len(names)
reused = []
for name in ['AdmittedGeneratedHashScheduling', 'GeneratedHashHandlerControl', 'AdmittedGeneratedComparisonScheduling', 'GeneratedComparisonFieldResults']:
    path = root / 'formal/rocq/rho_bridge/theories' / (name+'.v')
    assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--', str(path)], cwd=root).returncode == 0
    reused.append(dict(source=str(path.relative_to(root)), source_sha256=digest(path), object_sha256=digest(path.with_suffix('.vo'))))
report = dict(result='pass', checked_at=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()), source=str(source.relative_to(root)), source_sha256=digest(source), object_sha256=digest(build / (model + '.vo')), declarations=names, reused=reused)
name = 'proof-recheck.json' if (out / 'proof-before-rust.json').exists() else 'proof-before-rust.json'
(out / name).write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(dict(result='pass',declarations=len(names))), flush=True)
