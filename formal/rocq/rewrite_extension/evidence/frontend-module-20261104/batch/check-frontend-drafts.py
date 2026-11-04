from pathlib import Path
import hashlib
import json
import os
import re
import resource
import shutil
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
stage = root / 'p09-source-work'
prior = root / 'ddl-lowering-closure-r1/checked-sources.json'
output = root / sys.argv[1]
output.mkdir(exist_ok=False)
env = os.environ.copy()
env['TMPDIR'] = str(root / 'tmp')
env['OCAMLRUNPARAM'] = 'o=50'
namespaces = ['Dovetail', 'RuntimeGrammar', 'RhoBridge', 'PrattailWpdaRuntime', 'Trampoline']
flags = ['-R', str(stage / 'proof'), 'IntegratedRewrite']
for namespace in namespaces:
    flags += ['-Q', str(stage / 'deps' / namespace), namespace]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def cap():
    resource.setrlimit(resource.RLIMIT_AS, (1610612736, 1610612736))

known = {row['module']: row for row in json.loads(prior.read_text())}
cache = root / 'frontend-draft-object-cache.json'
if cache.exists():
    known.update(json.loads(cache.read_text()))
sources = {}
dependencies = {}
order = []

def visit(module):
    if module in sources:
        return
    namespace, *subpath, name = module.split('.')
    draft = root / (name + '.v')
    if module in {'IntegratedRewrite.RewriteMacroExtensionTransport', 'IntegratedRewrite.RewriteModuleExtensionTransport'}:
        path = draft
    elif module in known and 'path' in known[module]:
        row = known[module]
        path = (repo / 'formal/rocq/rewrite_extension' if row['storage'] == 'package' else repo) / row['path']
    elif module in known and 'source' in known[module]:
        path = Path(known[module]['source'])
    else:
        base = {'IntegratedRewrite': 'formal/rocq/rewrite_family/theories',
                'RuntimeGrammar': 'formal/rocq/runtime_grammar/theories',
                'RhoBridge': 'formal/rocq/rho_bridge/theories',
                'Trampoline': 'formal/rocq/trampoline/theories',
                'PrattailWpdaRuntime': 'formal/rocq/prattail_wpda_runtime/theories',
                'Dovetail': 'dovetail/formal/rocq/theories'}[namespace]
        path = repo / base / Path(*subpath) / (name + '.v')
    text = path.read_text()
    sources[module] = path
    dependencies[module] = []
    for prefix, names in re.findall(r'From\s+([\w.]+)\s+Require\s+Import\s+([^.]*)\.', text):
        if prefix.split('.')[0] not in namespaces + ['IntegratedRewrite']:
            continue
        for name in names.split():
            imported = prefix + '.' + name
            dependencies[module].append(imported)
            visit(imported)
    order.append(module)

visit('IntegratedRewrite.RewriteMacroExtensionTransport')
visit('IntegratedRewrite.RewriteModuleExtensionTransport')
operations = []
checked = []
changed = set()
for module in order:
    path = sources[module]
    namespace, *subpath, name = module.split('.')
    target = stage / ('proof' if namespace == 'IntegratedRewrite' else 'deps/' + namespace) / Path(*subpath) / (name + '.v')
    before = known.get(module)
    forced = module in sys.argv[2:]
    reused = not forced and before and before['sha256'] == digest(path) and target.exists() and digest(target) == digest(path) and target.with_suffix('.vo').exists() and digest(target.with_suffix('.vo')) == before['vo_sha256'] and not any(dep in changed for dep in dependencies[module])
    if not reused:
        changed.add(module)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
        log = output / (module + '.log')
        started = time.monotonic()
        with log.open('w') as stream:
            result = subprocess.run(['coqc', *flags, str(target)], stdout=stream, stderr=subprocess.STDOUT,
                                    env=env, preexec_fn=cap, timeout=600)
        row = dict(module=module, exit_code=result.returncode, seconds=round(time.monotonic()-started, 3),
                   peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        operations.append(row)
        (output / 'operations.json').write_text(json.dumps(operations, indent=2)+'\n')
        print(json.dumps(row), flush=True)
        if result.returncode:
            print(log.read_text()[-4000:], flush=True)
            raise SystemExit(result.returncode)
    checked.append(dict(module=module, source=str(path), sha256=digest(path), compiled_source=str(target),
                        vo_sha256=digest(target.with_suffix('.vo')), reused=bool(reused)))
    known[module] = checked[-1]
    cache.write_text(json.dumps(known, indent=2)+'\n')
(output / 'checked-sources.json').write_text(json.dumps(checked, indent=2)+'\n')
print(json.dumps(dict(status='draft_compiled', source_modules=len(checked), changed_modules=len(changed))), flush=True)
