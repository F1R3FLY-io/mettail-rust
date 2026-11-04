from pathlib import Path
import hashlib
import json
import re
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent
prior = root / 'p08b3-closure-20261103-r1'
receipt = json.loads((prior / 'checked-sources.json').read_text())
known = {row['module']: prior / row['stage_path'] for row in receipt}
changed = ['RewriteExpectedScopeTyping', 'RewriteExpectedSourceTyping', 'RewriteConstructorArguments',
           'RewriteRecursiveSourceTyping', 'RewriteUnkeyedFieldCorrespondence',
           'RewriteKeyedFieldCorrespondence', 'RewriteAggregateAdoption']
for name in changed:
    known['IntegratedRewrite.' + name] = root / (name + '.v')
deps = {}
for module, path in known.items():
    text = path.read_text()
    found = []
    for namespace, imports in re.findall(r'From\s+(\w+)\s+Require\s+Import\s+([^.]*)\.', text):
        found.extend(namespace + '.' + item for item in imports.split())
    deps[module] = [item for item in found if item in known]
needed = set()
order = []
active = set()

def visit(module):
    if module in needed:
        return
    assert module not in active, module
    active.add(module)
    for dep in deps[module]:
        visit(dep)
    active.remove(module)
    needed.add(module)
    order.append(module)

visit('IntegratedRewrite.RewriteAggregateAdoption')
dirty = {'IntegratedRewrite.' + name for name in changed}
for module in order:
    if any(dep in dirty for dep in deps[module]):
        dirty.add(module)
pending = [module for module in order if module in dirty]
print(json.dumps({'changed_modules': changed, 'affected_modules': pending}), flush=True)
for module in pending:
    path = known[module]
    target = root / path.name
    if path != target:
        shutil.copyfile(path, target)
    result = subprocess.run([sys.executable, str(root / 'check-p09-draft.py'), path.name])
    if result.returncode:
        raise SystemExit(result.returncode)
