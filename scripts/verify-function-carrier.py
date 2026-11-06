from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parents[1]
out = root / 'formal/rocq/rewrite_extension/evidence/20261106-function-carrier-r1'
parser = argparse.ArgumentParser()
parser.add_argument('--stage', choices=['scoped', 'current-consumers'], required=True)
args = parser.parse_args()
env = os.environ.copy()
env['CARGO_BUILD_JOBS'] = '1'
env['TMPDIR'] = str(root / 'target/tmp')
Path(env['TMPDIR']).mkdir(parents=True, exist_ok=True)
proof = json.loads((out / 'proof-recheck.json').read_text())
source = root / proof['source']
assert hashlib.sha256(source.read_bytes()).hexdigest() == proof['source_sha256']
assert proof['result'] == 'pass'
commands = {
    'type-walk': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'gen::type_expr_walk', '--', '--test-threads=1'],
    'enum-types': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'gen::types::enums', '--', '--test-threads=1'],
    'field-info': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'gen::term_ops::subst', '--', '--test-threads=1'],
    'demand': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'logic::common', '--', '--test-threads=1'],
    'synthetic': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'gen::runtime::wpda_codegen::synthetic', '--', '--test-threads=1'],
} if args.stage == 'scoped' else {
    'current-consumers': ['cargo', 'test', '--locked', '-p', 'languages', '--no-default-features', '--features', 'calculator,lambda', '--test', 'hol_family_demand_driven', '--', '--exact', 'current_parser_only_consumers_emit_exact_ordered_hol_rosters', '--test-threads=1']
}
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
