from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parents[1]
out = root / 'formal/rocq/rewrite_extension/evidence/20261106-function-carrier-r1'
build = root / 'target/rewrite-function-carrier'
stage = Path('/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang/target/scratch/campaign-253006b4/p09-source-work')
source = root / 'formal/rocq/rewrite_extension/theories/RewriteFunctionCarrierSelection.v'
out.mkdir(parents=True, exist_ok=True)
build.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env['TMPDIR'] = str(root / 'target/tmp')
env['OCAMLRUNPARAM'] = 'o=50'
flags = ['-R', str(stage / 'proof'), 'IntegratedRewrite']
for namespace in ['Dovetail', 'RuntimeGrammar', 'RhoBridge', 'PrattailWpdaRuntime']:
    flags += ['-Q', str(stage / 'deps' / namespace), namespace]
flags += ['-Q', str(build), 'FunctionCarrier']


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def record(name, value):
    (out / name).write_text(json.dumps(value, indent=2) + '\n')


def run(name, command):
    path = out / (name + '.log')
    assert not path.exists(), path
    start = time.monotonic()
    with path.open('w') as log:
        result = subprocess.run(command, cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT)
    content = '\n'.join(line.rstrip() for line in path.read_text().splitlines()).rstrip()
    path.write_text(content + '\n' if content else '')
    row = dict(command=command, exit_code=result.returncode, seconds=round(time.monotonic() - start, 3),
               source_sha256=digest(source), log=path.name, log_sha256=digest(path))
    record(name + '.json', row)
    print(json.dumps(row), flush=True)
    if result.returncode:
        print(content[-3000:], flush=True)
        raise SystemExit(result.returncode)


manifest = root / 'formal/rocq/rewrite_extension/evidence/20261105-canonical-graph-membership-r1/proof-source-manifest.json'
receipt = root / 'formal/rocq/rewrite_extension/evidence/20261105-graph-storage-r1/reused-closure.json'
originals = {row['module']: root / row['source'] for row in json.loads(manifest.read_text())}
pairs = json.loads(receipt.read_text())['pairs']
for pair in pairs:
    compiled = Path(pair['compiled_source'])
    assert digest(originals[pair['module']]) == pair['sha256']
    assert digest(compiled) == pair['sha256']
    assert digest(compiled.with_suffix('.vo')) == pair['vo_sha256']

attempt = 1
while (out / f'proof-attempt{attempt}.log').exists():
    attempt += 1
run(f'proof-attempt{attempt}', ['coqc', *flags, '-o', str(build / 'RewriteFunctionCarrierSelection.vo'), str(source)])
run(f'kernel-attempt{attempt}', ['coqchk', *flags, '-silent', '-o', '-norec', 'FunctionCarrier.RewriteFunctionCarrierSelection'])
names = re.findall(r'^(?:Theorem|Lemma) ([A-Za-z_][A-Za-z_0-9]*)', source.read_text(), re.M)
assumptions = out / 'CarrierSelectionAssumptions.v'
assumptions.write_text('From FunctionCarrier Require Import RewriteFunctionCarrierSelection.\n' + ''.join(
    f'Print Assumptions RewriteFunctionCarrierSelection.RewriteFunctionCarrierSelection.{name}.\n' for name in names))
run(f'assumptions-attempt{attempt}', ['coqc', *flags, '-o', str(build / 'CarrierSelectionAssumptions.vo'), str(assumptions)])
assert (out / f'assumptions-attempt{attempt}.log').read_text().count('Closed under the global context') == len(names)
record('closed-laws.json', dict(source_sha256=digest(source), declarations=names, count=len(names)))
name = 'proof-recheck.json' if (out / 'proof-before-rust.json').exists() else 'proof-before-rust.json'
record(name, dict(source=str(source.relative_to(root)), source_sha256=digest(source),
                 object_sha256=digest(build / 'RewriteFunctionCarrierSelection.vo'),
                 reused_source_object_pairs=len(pairs), reused_receipt=str(receipt.relative_to(root)),
                 reused_receipt_sha256=digest(receipt), checked_at=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
                 baseline=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip(),
                 kernel_mode='New module checked; unchanged dependencies reused from checked G01 receipt', result='pass'))
