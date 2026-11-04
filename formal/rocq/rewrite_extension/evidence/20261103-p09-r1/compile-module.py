from pathlib import Path
import json
import hashlib
import os
import resource
import shutil
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
prior = root / 'p08b3-closure-20261103-r1'
stage = root / 'p09-source-work'
receipt = json.loads((prior / 'checked-sources.json').read_text())
if not (stage / 'prepared.json').exists():
    for row in receipt:
        source = prior / row['stage_path']
        assert hashlib.sha256(source.read_bytes()).hexdigest() == row['sha256']
        assert hashlib.sha256(source.with_suffix('.vo').read_bytes()).hexdigest() == row['vo_sha256']
        target = stage / row['stage_path']
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        shutil.copyfile(source.with_suffix('.vo'), target.with_suffix('.vo'))
    (stage / 'prepared.json').write_text(json.dumps({'prior': str(prior), 'reused': len(receipt)}))
flags = ['-Q', str(stage / 'proof'), 'IntegratedRewrite']
for namespace in ['Dovetail', 'RuntimeGrammar', 'RhoBridge', 'PrattailWpdaRuntime']:
    flags += ['-Q', str(stage / 'deps' / namespace), namespace]
env = os.environ.copy()
env['TMPDIR'] = str(root / 'tmp')
env['OCAMLRUNPARAM'] = 'o=50'

def cap():
    resource.setrlimit(resource.RLIMIT_AS, (1610612736, 1610612736))

for name in sys.argv[1:]:
    draft = root / name
    assert draft.parent == root and draft.suffix == '.v'
    source = stage / 'proof' / name
    shutil.copyfile(draft, source)
    log = root / (source.stem + '.compile.log')
    start = time.monotonic()
    with log.open('w') as output:
        result = subprocess.run(['coqc', *flags, str(source)], env=env,
                                stdout=output, stderr=subprocess.STDOUT,
                                preexec_fn=cap, timeout=120)
    row = dict(source=name, exit_code=result.returncode,
               seconds=round(time.monotonic()-start, 3),
               peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(json.dumps(row), flush=True)
    if result.returncode:
        print(log.read_text()[-4000:], flush=True)
        raise SystemExit(result.returncode)
