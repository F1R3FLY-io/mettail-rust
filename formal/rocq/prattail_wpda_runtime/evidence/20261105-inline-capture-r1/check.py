from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import time

out = Path(__file__).parent.resolve()
flags = ['-Q', str(out / 'theories'), 'PrattailWpdaRuntime']
env = os.environ.copy()
env['OCAMLRUNPARAM'] = 'o=50'
env['TMPDIR'] = str(out)
modules = ['InfixClassifierProjection', 'InfixTokenCapture']
names = []
hashes = {}
for module in modules:
    source = (out / 'theories' / (module + '.v')).read_text()
    assert not re.search(r'^\s*(Admitted|Axioms?|Parameters?|Abort)\b', source, re.M)
    hashes[module] = hashlib.sha256(source.encode()).hexdigest()
    names.extend(module + '.' + module + '.' + name for name in re.findall(r'^(?:Theorem|Lemma|Corollary)\s+(\w+)', source, re.M))
query = out / 'CaptureAssumptions.v'
query.write_text('From PrattailWpdaRuntime Require Import ' + ' '.join(modules) + '.\n' + ''.join('Print Assumptions ' + name + '.\n' for name in names))
steps = []
for label, command in [
    ('assumptions', ['coqc', *flags, str(query)]),
    ('kernel', ['coqchk', '-silent', *flags, *['PrattailWpdaRuntime.' + name for name in ['InfixTokenCapture', 'AuthoredInfixProjection', 'AtomicClassifierProjection', 'CollectionClassifierProjection', 'UnaryPrefixReaderProjection']]]),
]:
    start = time.monotonic()
    with (out / (label + '.log')).open('w') as log:
        result = subprocess.run(command, cwd=out, env=env, stdout=log, stderr=subprocess.STDOUT)
    steps.append({'check': label, 'command': command, 'exit_code': result.returncode, 'seconds': round(time.monotonic() - start, 3)})
    print(json.dumps(steps[-1]), flush=True)
    if result.returncode:
        print((out / (label + '.log')).read_text()[-4000:])
        raise SystemExit(result.returncode)
assert (out / 'assumptions.log').read_text().splitlines().count('Closed under the global context') == len(names)
receipt = {'status': 'passed', 'source_hashes': hashes, 'closed_declarations': names, 'steps': steps, 'rust_correction_implemented': False}
(out / 'result.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'status': 'passed', 'closed_declarations': len(names)}), flush=True)
