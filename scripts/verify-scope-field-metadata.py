from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parents[1]
out = root / 'formal/rocq/rewrite_extension/evidence/20261111-scope-field-metadata-r1'
parser = argparse.ArgumentParser()
parser.add_argument('--stage', choices=['macro', 'readback'], required=True)
args = parser.parse_args()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

proof = json.loads((out / 'proof-before-rust.json').read_text())
assert proof['result'] == 'pass'
manifest = root / proof['source_manifest']
receipt = root / proof['reused_receipt']
assert digest(manifest) == proof['source_manifest_sha256']
assert digest(receipt) == proof['reused_receipt_sha256']
originals = {r['module']: root / r['source'] for r in json.loads(manifest.read_text())}
for pair in json.loads(receipt.read_text())['pairs']:
    assert digest(originals[pair['module']]) == pair['sha256']
source_receipt = root / proof['source_association_receipt']
assert digest(source_receipt) == proof['source_association_receipt_sha256']
source = json.loads(source_receipt.read_text())
assert digest(root / source['source']) == source['source_sha256']
carrier = json.loads((out / 'carrier-proof-reuse.json').read_text())
assert carrier['result'] == 'pass'
assert digest(root / carrier['receipt']) == carrier['receipt_sha256']
assert digest(root / carrier['source']) == carrier['source_sha256']
commands = {
    'macro': {
        name: ['cargo', 'test', '--locked', '-p', 'macros', '--lib', selector, '--', '--test-threads=1']
        for name, selector in [
            ('scope-metadata', 'scope_field_metadata'),
            ('source-association', 'field_provenance'),
            ('function-carrier', 'function_carrier::'),
            ('semantic-layout', 'semantic_adapter::tests'),
            ('capture-layout', 'gen::capture::'),
        ]
    },
    'readback': {
        name: ['cargo', 'test', '--locked', '-p', 'languages', '--no-default-features', '--features', 'dovetail-codegen', '--test', name, '--', '--test-threads=1']
        for name in ['function_field_readback', 'cross_category_binder_inverse']
    },
}[args.stage]
env = dict(os.environ, CARGO_BUILD_JOBS='1', TMPDIR=str(root / 'target/tmp'))
(root / 'target/tmp').mkdir(parents=True, exist_ok=True)
for name, command in commands.items():
    attempt = 1
    while (out / f'{name}-attempt{attempt}.log').exists():
        attempt += 1
    log = out / f'{name}-attempt{attempt}.log'
    start = time.monotonic()
    with log.open('w') as stream:
        result = subprocess.run(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT)
    content = '\n'.join(line.rstrip() for line in log.read_text().splitlines()).rstrip()
    log.write_text(content + '\n' if content else '')
    passed = sum(int(n) for n in re.findall(r'^test result: ok\. (\d+) passed; 0 failed;', content, re.M))
    report = dict(command=command, exit_code=result.returncode, seconds=round(time.monotonic()-start, 3),
                  passed=passed, summaries=re.findall(r'^test result: .*$', content, re.M),
                  log=log.name, log_sha256=digest(log))
    log.with_suffix('.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report), flush=True)
    if result.returncode or not passed:
        print(content[-6000:], flush=True)
        raise SystemExit(result.returncode or 1)
