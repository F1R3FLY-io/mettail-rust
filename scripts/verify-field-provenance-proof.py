from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parents[1]
out = root / 'formal/rocq/rewrite_extension/evidence/20261110-field-provenance-r1'
build = root / 'target/rewrite-field-provenance'
stage = Path('/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang/target/scratch/campaign-253006b4/p09-source-work')
parser = argparse.ArgumentParser()
parser.add_argument('--module', choices=['RewriteFieldProvenance', 'RewriteSequenceCensus'], default='RewriteFieldProvenance')
module = parser.parse_args().module
prefix = 'sequence-census-' if module == 'RewriteSequenceCensus' else ''
source = root / f'formal/rocq/rewrite_extension/theories/{module}.v'
for directory in [out, build, root / 'target/tmp']:
    directory.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, TMPDIR=str(root / 'target/tmp'), OCAMLRUNPARAM='o=50')
flags = ['-R', str(stage / 'proof'), 'IntegratedRewrite']
for namespace in ['Dovetail', 'RuntimeGrammar', 'RhoBridge', 'PrattailWpdaRuntime']:
    flags += ['-Q', str(stage / 'deps' / namespace), namespace]
flags += ['-Q', str(build), 'FieldProvenance']

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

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
while (out / f'{prefix}proof-attempt{attempt}.log').exists():
    attempt += 1

def run(name, command):
    log = out / f'{prefix}{name}-attempt{attempt}.log'
    start = time.monotonic()
    with log.open('w') as stream:
        result = subprocess.run(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT)
    text = '\n'.join(line.rstrip() for line in log.read_text().splitlines()).rstrip()
    log.write_text(text + '\n' if text else '')
    row = dict(command=command, exit_code=result.returncode, seconds=round(time.monotonic()-start, 3),
               source_sha256=digest(source), log=log.name, log_sha256=digest(log))
    log.with_suffix('.json').write_text(json.dumps(row, indent=2) + '\n')
    print(json.dumps(row), flush=True)
    if result.returncode:
        print(text[-3000:], flush=True)
        raise SystemExit(result.returncode)

run('proof', ['coqc', *flags, '-o', str(build / f'{module}.vo'), str(source)])
run('kernel', ['coqchk', *flags, '-silent', '-o', '-norec', f'FieldProvenance.{module}'])
names = re.findall(r'^(?:Theorem|Lemma) ([A-Za-z_][A-Za-z_0-9]*)', source.read_text(), re.M)
assumptions = out / f'{module}Assumptions.v'
assumptions.write_text(f'From FieldProvenance Require Import {module}.\n' + ''.join(
    f'Print Assumptions {module}.{module}.{name}.\n' for name in names))
run('assumptions', ['coqc', *flags, '-o', str(build / f'{module}Assumptions.vo'), str(assumptions)])
assert (out / f'{prefix}assumptions-attempt{attempt}.log').read_text().count('Closed under the global context') == len(names)
name = f'{prefix}proof-recheck.json' if (out / f'{prefix}proof-before-rust.json').exists() else f'{prefix}proof-before-rust.json'
(out / name).write_text(json.dumps(dict(source=str(source.relative_to(root)), source_sha256=digest(source),
    object_sha256=digest(build / f'{module}.vo'), reused_source_object_pairs=len(pairs),
    reused_receipt=str(receipt.relative_to(root)), reused_receipt_sha256=digest(receipt), declarations=names,
    checked_at=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
    baseline=subprocess.check_output(['git', '-c', 'core.fsmonitor=false', 'rev-parse', 'HEAD'], text=True).strip(),
    result='pass'), indent=2) + '\n')
