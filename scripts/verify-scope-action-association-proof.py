from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument('--occurrences', action='store_true')
args = parser.parse_args()
model = 'RewriteActionOccurrenceSelection' if args.occurrences else 'RewriteScopeActionAssociation'
namespace = 'ActionOccurrence' if args.occurrences else 'IndexedScope'
out = root / ('formal/rocq/rewrite_extension/evidence/20261112-action-occurrence-r1' if args.occurrences else 'formal/rocq/rewrite_extension/evidence/20261111-scope-action-association-r1')
build = root / ('target/rewrite-action-occurrence' if args.occurrences else 'target/rewrite-scope-action-association')
source = root / 'formal/rocq/rewrite_extension/theories' / (model + '.v')
for directory in [out, build, root / 'target/tmp']:
    directory.mkdir(parents=True, exist_ok=True)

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
flags = ['-Q', str(build), namespace]
if args.occurrences:
    prior_path = root / 'formal/rocq/rewrite_extension/evidence/20261111-scope-action-association-r1/proof-before-rust.json'
    prior = json.loads(prior_path.read_text())
    assert prior['result'] == 'pass'
    assert digest(root / prior['source']) == prior['source_sha256']
    assert digest(root / 'target/rewrite-scope-action-association/RewriteScopeActionAssociation.vo') == prior['object_sha256']
    flags += ['-Q', str(root / 'target/rewrite-scope-action-association'), 'IndexedScope']
env = dict(os.environ, TMPDIR=str(root / 'target/tmp'))
attempt = 1
while (out / f'proof-attempt{attempt}.log').exists():
    attempt += 1

def run(name, command):
    log = out / f'{name}-attempt{attempt}.log'
    started = time.monotonic()
    with log.open('w') as stream:
        result = subprocess.run(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT)
    content = '\n'.join(line.rstrip() for line in log.read_text().splitlines()).rstrip()
    log.write_text(content + '\n' if content else '')
    report = dict(command=command, exit_code=result.returncode, seconds=round(time.monotonic()-started, 3),
                  source_sha256=digest(source), log=log.name, log_sha256=digest(log))
    log.with_suffix('.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report), flush=True)
    if result.returncode:
        print(content[-4000:], flush=True)
        raise SystemExit(result.returncode)

run('proof', ['coqc', *flags, '-o', str(build / (model + '.vo')), str(source)])
run('kernel', ['coqchk', *flags, '-silent', '-o', '-norec', f'{namespace}.{model}'])
names = re.findall(r'^Theorem ([A-Za-z_][A-Za-z_0-9]*)', source.read_text(), re.M)
assumptions = out / 'ScopeActionAssumptions.v'
assumptions.write_text(f'From {namespace} Require Import {model}.\n' + ''.join(
    f'Print Assumptions {model}.{model}.{name}.\n' for name in names))
run('assumptions', ['coqc', *flags, '-o', str(build / 'ScopeActionAssumptions.vo'), str(assumptions)])
assert (out / f'assumptions-attempt{attempt}.log').read_text().count('Closed under the global context') == len(names)
report = dict(result='pass',checked_at=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),
              source=str(source.relative_to(root)),source_sha256=digest(source),
              object_sha256=digest(build / (model + '.vo')),declarations=names,
              reused_source_object_pairs=len(pairs),reused_receipt=str(receipt.relative_to(root)),
              reused_receipt_sha256=digest(receipt),baseline=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip())
name = 'proof-recheck.json' if (out / 'proof-before-rust.json').exists() else 'proof-before-rust.json'
(out / name).write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({'result':'pass','declarations':len(names),'reused':len(pairs)}))
