from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parents[1]
out = root / 'formal/rocq/rewrite_extension/evidence/20261110-function-parameter-r1'
parser = argparse.ArgumentParser()
parser.add_argument('--stage', choices=['macro', 'canonical', 'parser', 'regressions'], required=True)
args = parser.parse_args()
env = os.environ.copy()
env['CARGO_BUILD_JOBS'] = '1'
env['TMPDIR'] = str(root / 'target/tmp')
Path(env['TMPDIR']).mkdir(parents=True, exist_ok=True)
receipt = out / 'proof-recheck.json'
if not receipt.exists():
    receipt = out / 'proof-before-rust.json'
proof = json.loads(receipt.read_text())
source = root / proof['source']
assert hashlib.sha256(source.read_bytes()).hexdigest() == proof['source_sha256']
assert proof['result'] == 'pass'
commands = {
    'macro': {
        'function-parameter-macro': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'function_parameter', '--', '--test-threads=1'],
    },
    'canonical': {
        'function-parameter-canonical': ['cargo', 'test', '--locked', '-p', 'mettail-elab', '--lib', 'function_parameter', '--', '--test-threads=1'],
        'authored-capture': ['cargo', 'test', '--locked', '-p', 'mettail-elab', '--lib', 'schema::authored_capture', '--', '--test-threads=1'],
    },
    'parser': {
        'function-parameter-parser': ['cargo', 'test', '--locked', '-p', 'languages', '--no-default-features', '--test', 'function_parameter_production', '--', '--test-threads=1'],
    },
    'regressions': {
        'refined-remap': ['cargo', 'test', '--locked', '-p', 'mettail-grammar-core', '--lib', 'remap_visits_every_immediate_field_in_exact_visitor_order', '--', '--test-threads=1'],
        'refined-store': ['cargo', 'test', '--locked', '-p', 'mettail-grammar-core', '--lib', 'function_parameter_refined', '--', '--test-threads=1'],
        'macro-capture': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'gen::runtime::wpda_codegen::authored_capture', '--', '--test-threads=1'],
        'context-items': ['cargo', 'test', '--locked', '-p', 'mettail-grammar-core', '--test', 'context_items_admission', '--', '--test-threads=1'],
        'binder-classifier': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'classifier_projection_tests', '--', '--test-threads=1'],
        'collection-parity': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'owned_collection_reuse', '--', '--test-threads=1'],
        'carrier': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'function_carrier', '--', '--test-threads=1'],
    },
}[args.stage]

for name, command in commands.items():
    attempt = 1
    while (out / f'{name}-attempt{attempt}.log').exists():
        attempt += 1
    log_path = out / f'{name}-attempt{attempt}.log'
    start = time.monotonic()
    with log_path.open('w') as log:
        result = subprocess.run(command, cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT)
    content = '\n'.join(line.rstrip() for line in log_path.read_text().splitlines()).rstrip()
    log_path.write_text(content + '\n' if content else '')
    summaries = re.findall(r'^test result: .*$', content, re.M)
    passed = sum(int(n) for n in re.findall(r'^test result: ok\. (\d+) passed; 0 failed;', content, re.M))
    receipt = dict(command=command, exit_code=result.returncode, seconds=round(time.monotonic() - start, 3),
                   summaries=summaries, passed=passed, log=log_path.name,
                   log_sha256=hashlib.sha256(log_path.read_bytes()).hexdigest())
    log_path.with_suffix('.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt), flush=True)
    if result.returncode or not passed:
        print(content[-5000:], flush=True)
        raise SystemExit(result.returncode or 1)
