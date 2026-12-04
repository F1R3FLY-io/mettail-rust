import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument('--root', type=Path, required=True)
parser.add_argument('--checks', type=Path, required=True)
parser.add_argument('--sources', type=Path, required=True)
parser.add_argument('--out', type=Path, required=True)
parser.add_argument('--attempt', required=True)
args = parser.parse_args()
root = args.root.resolve()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=True)
tmp = root / 'target/tmp'
tmp.mkdir(parents=True, exist_ok=True)
group = next(line.split(':', 2)[2] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
group_path = Path('/sys/fs/cgroup') / group.lstrip('/')
policy = {key: (group_path / key).read_text().strip() for key in ('memory.max', 'memory.swap.max')}
assert policy == {'memory.max': str(14 * 1024**3), 'memory.swap.max': '0'}, policy
assert subprocess.check_output(['stat', '-f', '-c', '%T', str(tmp)], text=True).strip() != 'tmpfs'
env = dict(os.environ, CARGO_BUILD_JOBS='1', CARGO_INCREMENTAL='0', CARGO_PROFILE_DEV_DEBUG='0', CARGO_PROFILE_TEST_DEBUG='0', RUST_TEST_THREADS='1', TMPDIR=str(tmp), CARGO_TARGET_DIR=str(root / 'target'))
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
paths = json.loads(args.sources.read_text())
sources = {path: digest(root / path) for path in paths}
checks = json.loads(args.checks.read_text())
head = subprocess.check_output(['git', '-c', 'core.fsmonitor=false', 'rev-parse', 'HEAD'], cwd=root, text=True).strip()
manifest = out / f'{args.attempt}-inputs.json'
assert not manifest.exists(), manifest
manifest.write_text(json.dumps({'head': head, 'sources': sources, 'checks': checks, 'resource_policy': policy, 'runner_sha256': digest(Path(__file__))}, indent=2) + '\n')
reports = []
for index, check in enumerate(checks, 1):
    command = check['command']
    log = out / f'{args.attempt}-check-{index}.log'
    started = time.time()
    with log.open('x') as stream:
        result = subprocess.run(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT)
    content = log.read_text(errors='replace')
    summaries = re.findall(r'^test result: .*$', content, re.M)
    counts = re.findall(r'^test result: (?:ok|FAILED)\. (\d+) passed; (\d+) failed;', content, re.M)
    passed = sum(int(row[0]) for row in counts)
    failed = sum(int(row[1]) for row in counts)
    unchanged = all(digest(root / path) == expected for path, expected in sources.items())
    valid = result.returncode == 0 and passed == check['expected_tests'] and failed == 0 and unchanged
    report = dict(check, head=head, started_at=started, seconds=round(time.time() - started, 3), exit_code=result.returncode, passed=passed, failed=failed, source_unchanged=unchanged, status='passed' if valid else 'failed', summaries=summaries, inputs=manifest.name, inputs_sha256=digest(manifest), log=log.name, log_sha256=digest(log))
    log.with_suffix('.json').write_text(json.dumps(report, indent=2) + '\n')
    reports.append(report)
    print(json.dumps({key: report[key] for key in ('task', 'seconds', 'exit_code', 'passed', 'failed', 'expected_tests', 'source_unchanged', 'status')}), flush=True)
    if not valid:
        print("\n".join(line for line in content.splitlines() if line.startswith(("error", "test result:", "thread ", "minimal failing input", "Test failed"))), flush=True)
    if not unchanged or (result.returncode != 0 and not summaries and 'could not compile' in content):
        break
(out / f'{args.attempt}-summary.json').write_text(json.dumps(reports, indent=2) + '\n')
raise SystemExit(0 if len(reports) == len(checks) and all(row['status'] == 'passed' for row in reports) else 1)
