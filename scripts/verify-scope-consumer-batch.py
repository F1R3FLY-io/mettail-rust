from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

root = Path(__file__).resolve().parents[1]
out = root / 'formal/rocq/rewrite_extension/evidence/20261111-scope-consumer-batch-r1'
fixture = root / 'target/indexed-scope-consumer-fixture'
parser = argparse.ArgumentParser()
parser.add_argument('--stage', required=True, choices=['build', 'emit', 'fixtures', 'regressions'])
parser.add_argument('--case')
args = parser.parse_args()
for directory in [out, fixture / 'src', root / 'target/tmp']:
    directory.mkdir(parents=True, exist_ok=True)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

cgroup = next(line.split(':', 2)[2] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
cgroup_path = Path('/sys/fs/cgroup') / cgroup.lstrip('/')
policy = {name: (cgroup_path / name).read_text().strip() for name in ('memory.max', 'memory.swap.max')}
assert policy == {'memory.max': str(6 * 1024**3), 'memory.swap.max': '0'}, policy
assert subprocess.check_output(['stat', '-f', '-c', '%T', str(root/'target/tmp')], text=True).strip() != 'tmpfs'
policy.update(cgroup=cgroup, jobs=1, tmpdir=str(root/'target/tmp'))
(out/'resource-policy.json').write_text(json.dumps(policy, indent=2)+'\n')
for name in ['indexed-scope-identity', 'indexed-scope-observations', 'indexed-scope-segments']:
    receipt = root / f'formal/rocq/rewrite_extension/evidence/20261111-{name}-r1/proof-before-rust.json'
    proof = json.loads(receipt.read_text())
    assert proof['result'] == 'pass'
    assert digest(root / proof['source']) == proof['source_sha256']
reuse = json.loads((root/'formal/rocq/rewrite_extension/evidence/20261111-indexed-scope-normalization-r1/reused-proof-before-rust.json').read_text())
assert digest(root/reuse['receipt']) == reuse['receipt_sha256']

env = dict(os.environ, CARGO_BUILD_JOBS='1', TMPDIR=str(root / 'target/tmp'),
    CARGO_TARGET_DIR=str(root / 'target'),
    METTAIL_INDEXED_SCOPE_CONSUMERS_FIXTURE=str(fixture / 'src/lib.rs'))
commands = {
    'build': [('shared-consumer-build', ['cargo', 'test', '--locked', '-p', 'macros', '--lib', '--no-run'])],
    'emit': [('consumer-emitters', ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'indexed_scope_consumers_emit_executable_fixture', '--', '--test-threads=1'])],
    'regressions': [(name, ['cargo', 'test', '--locked', '-p', 'macros', '--lib', selector, '--', '--test-threads=1']) for name,selector in [
        ('comparison-regressions', 'gen::term_ops::iterative_cmp::'),
        ('hash-regressions', 'gen::term_ops::iterative_hash::'),
        ('semantic-hash-regressions', 'gen::term_ops::semantic_hash::'),
        ('depth-regressions', 'gen::term_ops::depth::'),
        ('ground-regressions', 'gen::term_ops::ground::'),
        ('debug-regressions', 'gen::syntax::debug::'),
        ('source-regressions', 'gen::term_ops::source_profile::'),
        ('normalization-regressions', 'gen::term_ops::normalize::'),
        ('semantic-layout-regressions', 'gen::runtime::dovetail_report::semantic_adapter::'),
        ('semantic-lowering-regressions', 'gen::runtime::dovetail_report::typed_lowering::'),
        ('semantic-reconstruction-regressions', 'gen::runtime::dovetail_report::reconstruct::')]],
    'fixtures': [('compiled-consumer-fixture', ['cargo', 'test', '--offline', '--manifest-path', str(fixture / 'Cargo.toml'), '--', '--test-threads=1'])],
}[args.stage]
if args.case:
    commands = [(name, command) for name, command in commands if name == args.case]
    assert commands, 'unknown case'
if args.stage == 'fixtures':
    assert (fixture / 'src/lib.rs').exists()
    (fixture / 'Cargo.toml').write_text('cargo-features = ["codegen-backend"]\n[package]\nname = "indexed-scope-consumer-fixture"\nversion = "0.0.0"\nedition = "2021"\n[workspace]\n[features]\ndefault = ["dovetail-codegen"]\ndovetail-codegen = []\n[dependencies]\n' +
        f'mettail-runtime = {{ package = "runtime", path = "{root / "runtime"}" }}\n' +
        f'mettail-prattail = {{ package = "prattail", path = "{root / "prattail"}" }}\n' +
        f'mettail-grammar-core = {{ path = "{root / "grammar-core"}" }}\n' +
        f'dovetail = {{ path = "{root / "dovetail"}" }}\n' +
        f'rigail = {{ path = "{root / "rigail"}" }}\n' +
        'moniker = { version = "=0.5.0", features = ["moniker-derive"] }\nproptest = "1"\nindexmap = "2"\n' +
        '[profile.dev]\ncodegen-backend = "cranelift"\ndebug = "line-tables-only"\n' +
        '[profile.dev.package.gxhash]\ncodegen-backend = "llvm"\n[profile.test.package.gxhash]\ncodegen-backend = "llvm"\n')
    if not (fixture / 'Cargo.lock').exists():
        shutil.copyfile(root / 'Cargo.lock', fixture / 'Cargo.lock')

failed = 0
for name, command in commands:
    attempt = 1
    while (out / f'{name}-attempt{attempt}.log').exists():
        attempt += 1
    log = out / f'{name}-attempt{attempt}.log'
    started = time.monotonic()
    with log.open('w') as stream:
        result = subprocess.run(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT)
    content = '\n'.join(line.rstrip() for line in log.read_text().splitlines()).rstrip()
    log.write_text(content + '\n' if content else '')
    passed = sum(int(n) for n in re.findall(r'^test result: ok\. (\d+) passed; 0 failed;', content, re.M))
    files = subprocess.check_output(['git','-c','core.fsmonitor=false','ls-files','-m','-o','--exclude-standard'], cwd=root, text=True).splitlines()
    sources = {name: digest(root / name) for name in files if (root/name).is_file() and '/evidence/' not in name}
    report = dict(command=command, exit_code=result.returncode, seconds=round(time.monotonic()-started,3), passed=passed,
        summaries=re.findall(r'^test result: .*$',content,re.M), log=log.name, log_sha256=digest(log), sources=sources)
    log.with_suffix('.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key:value for key,value in report.items() if key != 'sources'}), flush=True)
    if result.returncode or (args.stage != 'build' and not passed):
        print(content[-7000:], flush=True)
        failed = result.returncode or 1
if failed:
    raise SystemExit(failed)
