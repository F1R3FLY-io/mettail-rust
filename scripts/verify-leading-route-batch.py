from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

root = Path(__file__).resolve().parents[1]
out = root / 'formal/rocq/prattail_wpda_runtime/evidence/20261113-leading-routes-r1'
parser = argparse.ArgumentParser()
parser.add_argument('--stage', choices=['build', 'tests'], required=True)
parser.add_argument('--case')
args = parser.parse_args()
out.mkdir(parents=True, exist_ok=True)
(root / 'target/tmp').mkdir(parents=True, exist_ok=True)
cgroup = next(line.split(':', 2)[2] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
cgroup_path = Path('/sys/fs/cgroup') / cgroup.lstrip('/')
policy = {name: (cgroup_path / name).read_text().strip() for name in ('memory.max', 'memory.swap.max')}
assert policy == {'memory.max': str(6 * 1024**3), 'memory.swap.max': '0'}, policy
assert subprocess.check_output(['stat', '-f', '-c', '%T', str(root/'target/tmp')], text=True).strip() != 'tmpfs'
policy.update(cgroup=cgroup, jobs=1, tmpdir=str(root/'target/tmp'))
(out/'resource-policy.json').write_text(json.dumps(policy, indent=2)+'\n')

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

reuse = json.loads((out/'proof-reuse-before-tests.json').read_text())
assert reuse['result'] == 'pass'
assert digest(root/reuse['source']) == reuse['source_sha256']
assert digest(root/reuse['reused_receipt']) == reuse['receipt_sha256']
env = dict(os.environ, CARGO_BUILD_JOBS='1', TMPDIR=str(root/'target/tmp'), CARGO_TARGET_DIR=str(root/'target'))
base = ['cargo', 'test', '--locked', '-p', 'macros', '-p', 'prattail']
sources = ['prattail/src/wpda_transitions/lexical_fork.rs', 'macros/src/gen/runtime/wpda_codegen/prefix.rs', 'macros/tests/support/owned_engine_parity.rs', 'prattail/src/wpda_owned/engine.rs', 'prattail/src/wpda_transitions/prefix.rs', 'prattail/src/wpda_transitions/prefix_dispatch.rs', 'macros/src/gen/runtime/wpda_codegen/forks.rs', 'macros/src/gen/runtime/wpda_codegen/engine_impl.rs']

def executables(report):
    assert report['exit_code'] == 0
    for path, expected in report['sources'].items():
        assert digest(root/path) == expected, path
    log = out/report['log']
    assert digest(log) == report['log_sha256']
    paths = re.findall(r'^  Executable .+ \((.+)\)$', log.read_text(), re.M)
    assert len(paths) == 3, paths
    rows = {}
    for path in paths:
        executable = root/path
        name = executable.name
        key = 'owned-engine-parity' if name.startswith('owned_engine_parity-') else 'generated-route-property' if name.startswith('mettail_macros-') else 'lexical-route-property'
        rows[key] = dict(path=path, sha256=digest(executable), cwd=str(root/('prattail' if key == 'lexical-route-property' else 'macros')))
    assert len(rows) == 3
    return rows

if args.stage == 'build':
    commands = [('shared-build', [*base, '--lib', '--test', 'owned_engine_parity', '--no-run'], str(root), None)]
else:
    builds = [json.loads(path.read_text()) for path in sorted(out.glob('shared-build-attempt*.json'))]
    build = next(report for report in reversed(builds) if report['exit_code'] == 0)
    selected = executables(build)
    manifest = out/'executables.json'
    if manifest.exists():
        assert json.loads(manifest.read_text()) == selected
    else:
        manifest.write_text(json.dumps(selected, indent=2)+'\n')
    commands = [(name, [str(root/row['path']), *([] if name == 'owned-engine-parity' else ['leading_routes_']), '--test-threads=1'], row['cwd'], row) for name,row in selected.items()]
if args.case:
    commands = [row for row in commands if row[0] == args.case]
    assert commands, args.case
for name, command, cwd, executable in commands:
    attempt = 1
    while (out/f'{name}-attempt{attempt}.log').exists():
        attempt += 1
    log = out/f'{name}-attempt{attempt}.log'
    started = time.monotonic()
    with log.open('w') as stream:
        result = subprocess.run(command, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
    content = '\n'.join(line.rstrip() for line in log.read_text().splitlines()).rstrip()+'\n'
    log.write_text(content)
    tests = re.findall(r'^test (.+) \.\.\. ok$', content, re.M)
    report = dict(command=command, cwd=cwd, executable=executable, exit_code=result.returncode, seconds=round(time.monotonic()-started,3), tests=tests, summaries=re.findall(r'^test result: .*$', content, re.M), log=log.name, log_sha256=digest(log), sources={path:digest(root/path) for path in sources})
    log.with_suffix('.json').write_text(json.dumps(report, indent=2)+'\n')
    if args.stage == 'build' and result.returncode == 0:
        (out/'executables.json').write_text(json.dumps(executables(report), indent=2)+'\n')
    print(json.dumps({key:value for key,value in report.items() if key != 'sources'}), flush=True)
    if result.returncode or (args.stage == 'tests' and not tests):
        print(content[-6000:], flush=True)
        raise SystemExit(result.returncode or 1)
