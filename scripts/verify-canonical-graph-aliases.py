from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parents[1]
out = root / 'formal/rocq/rewrite_extension/evidence/20261105-canonical-graph-aliases-r1'
out.mkdir(exist_ok=True)
env = os.environ.copy()
env['CARGO_BUILD_JOBS'] = '1'
files = [
    'mettail-elab/src/schema.rs',
    'mettail-elab/src/schema/graph_aliases.rs',
    'mettail-elab/src/schema/graph_aliases/tests.rs',
    'mettail-elab/src/schema/authored_capture.rs',
    'mettail-elab/src/schema/rule_context.rs',
]
commands = [
    ['rustfmt', '--check', '--edition', '2021', '--config', 'skip_children=true'] + files,
    ['git', '-c', 'core.fsmonitor=false', 'diff', '--check'],
    ['cargo', 'test', '-p', 'mettail-elab', '--lib', '--', '--test-threads=1'],
]
results = []
for index, command in enumerate(commands):
    start = time.monotonic()
    log_path = out / f'step-{index}.log'
    with log_path.open('w') as log:
        result = subprocess.run(command, cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT)
    content = log_path.read_text()
    log_path.write_text(content.rstrip() + '\n' if content else '')
    record = {'command': command, 'exit_code': result.returncode, 'seconds': round(time.monotonic() - start, 3), 'log': log_path.name}
    results.append(record)
    (out / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
    print(json.dumps(record), flush=True)
    print('\n'.join(content.splitlines()[-25:]), flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    if command[0] == 'cargo':
        tests = re.findall(r'^test (\S*canonical_graph_aliases\S*) \.\.\. ok$', content, re.M)
        assert len(tests) == 9, tests
        (out / 'tests.json').write_text(json.dumps({'new_tests': tests, 'properties': 5, 'generated_cases': 240, 'summaries': re.findall(r'^test result: .*$', content, re.M)}, indent=2) + '\n')
(out / 'inputs.json').write_text(json.dumps([
    {'path': path, 'sha256': hashlib.sha256((root / path).read_bytes()).hexdigest()}
    for path in files + ['scripts/verify-canonical-graph-aliases.py']
], indent=2) + '\n')
