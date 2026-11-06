from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parents[1]
out = root / 'formal/rocq/rewrite_extension/evidence/20261105-macro-graph-aliases-r1'
parser = argparse.ArgumentParser()
parser.add_argument('--stage', choices=['ast', 'macro', 'oracles', 'libraries', 'all'], default='all')
args = parser.parse_args()
out.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env['CARGO_BUILD_JOBS'] = '1'
env['TMPDIR'] = str(root / 'target/tmp')
Path(env['TMPDIR']).mkdir(parents=True, exist_ok=True)
commands = {
    'ast': ['cargo', 'test', '--locked', '-p', 'ast', '--lib', '--test', 'recursive_graph_aliases', '--test', 'rewrite_family_context', '--test', 'type_expr_stack_safety', '--test', 'named_rewrite_graphs', '--', '--test-threads=1'],
    'macro': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'graph_alias', '--', '--test-threads=1'],
    'oracles': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'recursive_oracle', '--', '--test-threads=1'],
    'libraries': ['cargo', 'check', '--locked', '-p', 'rholang-codegen', '-p', 'testkit', '-p', 'simulation', '--lib'],
}
for name, command in commands.items():
    if args.stage not in ['all', name]:
        continue
    started = time.monotonic()
    log_path = out / f'{name}.log'
    with log_path.open('w') as log:
        result = subprocess.run(command, cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT)
    content = log_path.read_text()
    log_path.write_text(content.rstrip() + '\n' if content else '')
    record = {'command': command, 'exit_code': result.returncode, 'seconds': round(time.monotonic() - started, 3), 'log': log_path.name, 'summaries': re.findall(r'^test result: .*$', content, re.M)}
    (out / f'{name}.json').write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps(record), flush=True)
    print('\n'.join(content.splitlines()[-35:]), flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
