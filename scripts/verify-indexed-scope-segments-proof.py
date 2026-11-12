from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parents[1]
out = root / 'formal/rocq/rewrite_extension/evidence/20261111-indexed-scope-segments-r1'
build = root / 'target/rewrite-indexed-scope-segments'
source = root / 'formal/rocq/rewrite_extension/theories/RewriteIndexedScopeSegments.v'
for path in (out, build / 'RuntimeGrammar', build / 'IndexedScope', root / 'target/tmp'):
    path.mkdir(parents=True, exist_ok=True)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

cgroup = next(line.split(':', 2)[2] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
cgroup_path = Path('/sys/fs/cgroup') / cgroup.lstrip('/')
policy = {name: (cgroup_path / name).read_text().strip() for name in ('memory.max', 'memory.swap.max')}
assert policy == {'memory.max': str(6 * 1024**3), 'memory.swap.max': '0'}, policy
policy['cgroup'] = cgroup
policy['tmpdir'] = str(root / 'target/tmp')
assert subprocess.check_output(['stat', '-f', '-c', '%T', policy['tmpdir']], text=True).strip() != 'tmpfs'
(out / 'resource-policy.json').write_text(json.dumps(policy, indent=2) + '\n')
flags = ['-Q', str(build / 'RuntimeGrammar'), 'RuntimeGrammar', '-Q', str(build / 'IndexedScope'), 'IndexedScope']
env = dict(os.environ, TMPDIR=policy['tmpdir'])
attempt = 1
while (out / f'proof-attempt{attempt}.log').exists():
    attempt += 1
operations = []

def run(name, command):
    log = out / f'{name}-attempt{attempt}.log'
    started = time.monotonic()
    with log.open('w') as stream:
        result = subprocess.run(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT)
    report = dict(command=command, exit_code=result.returncode, seconds=round(time.monotonic()-started, 3),
                  source_sha256=digest(source), log=log.name, log_sha256=digest(log))
    log.with_suffix('.json').write_text(json.dumps(report, indent=2) + '\n')
    operations.append(report)
    print(json.dumps(report), flush=True)
    if result.returncode:
        print(log.read_text()[-4000:], flush=True)
        raise SystemExit(result.returncode)

reused = []
for directory, namespace, name in (
    ('runtime_grammar', 'RuntimeGrammar', 'TaggedReconstructionMachine'),
    ('runtime_grammar', 'RuntimeGrammar', 'TaggedNormalizationMachine'),
    ('rewrite_extension', 'IndexedScope', 'RewriteOptionalScopeCodec'),
):
    path = root / 'formal/rocq' / directory / 'theories' / (name + '.v')
    assert subprocess.run(['git', '-c', 'core.fsmonitor=false', 'diff', '--quiet', 'HEAD', '--', str(path)], cwd=root).returncode == 0
    compiled = build / namespace / (name + '.vo')
    pinned = build / namespace / (name + '.source-sha256')
    if not compiled.exists() or not pinned.exists() or pinned.read_text().strip() != digest(path):
        run('dependency-' + name, ['coqc', *flags, '-o', str(compiled), str(path)])
        pinned.write_text(digest(path) + '\n')
    reused.append(dict(source=str(path.relative_to(root)), source_sha256=digest(path), object_sha256=digest(compiled)))

compiled = build / 'IndexedScope/RewriteIndexedScopeSegments.vo'
run('proof', ['coqc', *flags, '-o', str(compiled), str(source)])
names = re.findall(r'^(?:Theorem|Lemma) ([A-Za-z_][A-Za-z_0-9]*)', source.read_text(), re.M)
assumptions = out / 'IndexedScopeSegmentsAssumptions.v'
assumptions.write_text('From IndexedScope Require Import RewriteIndexedScopeSegments.\n' + ''.join(
    f'Print Assumptions RewriteIndexedScopeSegments.RewriteIndexedScopeSegments.{name}.\n' for name in names))
run('assumptions', ['coqc', *flags, '-o', str(build / 'IndexedScope/IndexedScopeSegmentsAssumptions.vo'), str(assumptions)])
assert (out / f'assumptions-attempt{attempt}.log').read_text().count('Closed under the global context') == len(names)
run('kernel', ['coqchk', *flags, '-silent', '-o', 'IndexedScope.RewriteIndexedScopeSegments'])
report = dict(result='pass', checked_at=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
              source=str(source.relative_to(root)), source_sha256=digest(source),
              object_sha256=digest(compiled), declarations=names, reused=reused, operations=operations,
              resource_policy=policy, kernel_dependency_check='recursive',
              baseline=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip())
name = 'proof-recheck.json' if (out / 'proof-before-rust.json').exists() else 'proof-before-rust.json'
(out / name).write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(dict(result='pass', declarations=len(names), receipt=str(out / name))), flush=True)
