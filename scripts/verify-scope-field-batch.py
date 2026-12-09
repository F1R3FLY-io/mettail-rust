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
out = root / 'formal/rocq/rewrite_extension/evidence/20261111-scope-field-batch-r1'
fixture = root / 'target/indexed-scope-fixture'
parser = argparse.ArgumentParser()
parser.add_argument('--stage', required=True, choices=['build', 'core', 'emit', 'descriptors', 'fixtures', 'regressions'])
parser.add_argument('--case')
args = parser.parse_args()
for directory in [out, fixture / 'src', root / 'target/tmp']:
    directory.mkdir(parents=True, exist_ok=True)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

for name in ['indexed-scope-binding', 'indexed-scope-lifecycle', 'optional-scope-codec', 'scope-action-association']:
    receipt = root / f'formal/rocq/rewrite_extension/evidence/20261111-{name}-r1/proof-before-rust.json'
    proof = json.loads(receipt.read_text())
    assert proof['result'] == 'pass'
    # RewriteScopeActionAssociation.v moved byte-identical to prattail_wpda_runtime on 2026-12-09.
    source = proof['source'].replace('rewrite_extension/theories/RewriteScopeActionAssociation.v', 'prattail_wpda_runtime/theories/RewriteScopeActionAssociation.v')
    assert digest(root / source) == proof['source_sha256']

env = dict(os.environ, CARGO_BUILD_JOBS='1', TMPDIR=str(root / 'target/tmp'),
    CARGO_TARGET_DIR=str(root / 'target'),
    METTAIL_INDEXED_SCOPE_LIFECYCLE_FIXTURE=str(fixture / 'src/lifecycle.rs'),
    METTAIL_INDEXED_SCOPE_ACTION_FIXTURE=str(fixture / 'src/actions.rs'))
commands = {
    'build': [('shared-lib-build', ['cargo', 'test', '--locked', '-p', 'macros', '-p', 'mettail-grammar-core', '--lib', '--no-run'])],
    'core': [(name, ['cargo', 'test', '--locked', '-p', 'mettail-grammar-core', '--lib', selector, '--', '--test-threads=1']) for name, selector in [('optional-scope-core', 'optional_scope'), ('semantic-term-compatibility', 'semantic_term::tests'), ('semantic-machine-compatibility', 'semantic_machine::tests')]],
    'emit': [('indexed-scope-emitters', ['cargo', 'test', '--locked', '-p', 'macros', '--lib', 'indexed_scope', '--', '--test-threads=1'])],
    'descriptors': [('binder-descriptors', ['cargo', 'test', '--locked', '-p', 'prattail', '--test', 'binder_rule_reader', '--test', 'binder_optional_reader', '--test', 'prefix_discovery', '--', '--test-threads=1'])],
    'regressions': [(name, ['cargo', 'test', '--locked', '-p', 'macros', '--lib', selector, '--', '--test-threads=1']) for name,selector in [
        ('binder-classifier', 'classifier_projection_tests'),
        ('binder-actions','wpda_codegen::binder::tests'), ('optional-actions','model_lifecycle_tests'), ('scope-layout','gen::capture::'),
        ('binding-regressions','term_ops::subst::'), ('clone-regressions','term_ops::iterative_clone::tests'),
        ('drop-regressions','term_ops::iterative_drop::dummy_plan_tests')]],
    'fixtures': [('compiled-scope-fixtures', ['cargo', 'test', '--offline', '--manifest-path', str(fixture / 'Cargo.toml'), '--', '--test-threads=1'])],
}[args.stage]
if args.case:
    commands = [(name, command) for name, command in commands if name == args.case]
    assert commands, 'unknown case'
if args.stage == 'fixtures':
    assert (fixture / 'src/lifecycle.rs').exists() and (fixture / 'src/actions.rs').exists()
    (fixture / 'src/lib.rs').write_text('#[cfg(test)]\nmod lifecycle;\n#[cfg(test)]\nmod actions;\n')
    (fixture / 'Cargo.toml').write_text('cargo-features = ["codegen-backend"]\n[package]\nname = "indexed-scope-fixture"\nversion = "0.0.0"\nedition = "2021"\n[workspace]\n[dependencies]\n' +
        f'mettail-runtime = {{ package = "runtime", path = "{root / "runtime"}" }}\n' +
        f'mettail-prattail = {{ package = "prattail", path = "{root / "prattail"}" }}\n' +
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
