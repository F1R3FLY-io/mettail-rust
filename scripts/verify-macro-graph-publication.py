from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parents[1]
out = root / 'formal/rocq/rewrite_extension/evidence/20261105-macro-graph-publication-r1'
parser = argparse.ArgumentParser()
parser.add_argument('--stage', choices=['ast', 'macro', 'rho-unit', 'rho', 'generated', 'analytical', 'libraries', 'repl', 'broad-macros', 'all'], default='all')
args = parser.parse_args()
env = os.environ.copy()
env['CARGO_BUILD_JOBS'] = '1'
commands = {
    'ast': ['cargo', 'test', '--locked', '-p', 'ast', '--lib', '--test', 'named_rewrite_graphs', '--', '--test-threads=1'],
    'macro': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'macro_graphs', '--', '--test-threads=1'],
    'rho-unit': ['cargo', 'test', '--locked', '-p', 'rholang-codegen', '--lib', '--', '--test-threads=1'],
    'rho': ['cargo', 'test', '--locked', '-p', 'rholang-codegen', '--test', 'named_rewrite_graphs', '--', '--test-threads=1'],
    'generated': ['cargo', 'test', '--locked', '-p', 'languages', '--no-default-features', '--features', 'rho-codegen,dovetail-codegen', '--test', 'named_rewrite_graphs', '--', '--test-threads=1'],
    'analytical': ['cargo', 'test', '--locked', '-p', 'testkit', '--lib', 'analytical::', '--', '--test-threads=1'],
    'libraries': ['cargo', 'test', '--locked', '-p', 'runtime', '-p', 'simulation', '--lib', '--', '--test-threads=1'],
    'repl': ['cargo', 'check', '--locked', '-p', 'repl', '--lib', '--no-default-features'],
    'broad-macros': ['cargo', 'test', '--locked', '-p', 'macros', '--lib', '--', '--test-threads=1'],
}
for name, command in commands.items():
    if args.stage not in ['all', name] or (args.stage == 'all' and name == 'broad-macros'):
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
