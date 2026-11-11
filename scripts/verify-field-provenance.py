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
parser = argparse.ArgumentParser()
parser.add_argument('--stage', choices=['macro', 'readback', 'regressions'], required=True)
args = parser.parse_args()
env = dict(os.environ, CARGO_BUILD_JOBS='1', TMPDIR=str(root / 'target/tmp'))
proof = json.loads((out / 'proof-before-rust.json').read_text())
assert hashlib.sha256((root / proof['source']).read_bytes()).hexdigest() == proof['source_sha256']
assert proof['result'] == 'pass'
census = json.loads((out / 'sequence-census-proof-before-rust.json').read_text())
assert hashlib.sha256((root / census['source']).read_bytes()).hexdigest() == census['source_sha256']
assert census['result'] == 'pass'
commands = {
 'macro': {
  'source-properties': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'field_provenance', '--', '--test-threads=1'],
  'semantic-layout': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'semantic_adapter::tests', '--', '--test-threads=1'],
 },
 'readback': {
  'generated-readback': ['cargo', 'test', '--locked', '-p', 'languages', '--no-default-features', '--features', 'dovetail-codegen', '--test', 'function_field_readback', '--', '--test-threads=1'],
 },
 'regressions': {
  'capture-layout': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'gen::capture::', '--', '--test-threads=1'],
  'inverse-codegen': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'reconstruct::', '--', '--test-threads=1'],
  'cross-category-scope': ['cargo', 'test', '--locked', '-p', 'languages', '--no-default-features', '--features', 'dovetail-codegen', '--test', 'cross_category_binder_inverse', '--', '--test-threads=1'],
 },
}[args.stage]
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
    summaries = re.findall(r'^test result: .*$', content, re.M)
    passed = sum(int(n) for n in re.findall(r'^test result: ok\. (\d+) passed; 0 failed;', content, re.M))
    receipt = dict(command=command, exit_code=result.returncode, seconds=round(time.monotonic()-start, 3),
        summaries=summaries, passed=passed, log=log.name, log_sha256=hashlib.sha256(log.read_bytes()).hexdigest())
    log.with_suffix('.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt), flush=True)
    if result.returncode or not passed:
        print(content[-5000:], flush=True)
        raise SystemExit(result.returncode or 1)
