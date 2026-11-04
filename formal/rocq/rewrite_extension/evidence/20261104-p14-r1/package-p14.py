from pathlib import Path
import json
import shutil

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
package = root / 'm1-p14-package'
assert not package.exists()
shutil.copytree(repo / 'formal/rocq/rewrite_extension', package,
    ignore=shutil.ignore_patterns('evidence', '__pycache__', '*.vo', '*.vos', '*.vok', '*.glob', '.*.aux'))
for source, destination in [('RewriteStoredFunctionSafety.v', 'theories/RewriteStoredFunctionSafety.v'),
    ('RewriteStoredFunctionSafety.json', 'contracts/RewriteStoredFunctionSafety.json'), ('P14.md', 'docs/P14.md')]:
    shutil.copyfile(root / source, package / destination)
sources = json.loads((package / 'sources.json').read_text())
known = {r['module'] for r in sources}
known.update(json.loads(p.read_text())['module'] for p in (package / 'contracts').glob('*.json'))
for row in json.loads((root / 'p14-draft-r10/checked-sources.json').read_text()):
    if row['module'] in known:
        continue
    namespace, module = row['module'].split('.')
    path = Path(row['source'])
    stage_path = ('proof/' if namespace == 'IntegratedRewrite' else 'deps/' + namespace + '/') + module + '.v'
    sources.append(dict(module=row['module'], stage_path=stage_path,
        sha256=row['sha256'], storage='repository', path=str(path.relative_to(repo)), role='existing_exact_source'))
(package / 'sources.json').write_text(json.dumps(sources, indent=2) + '\n')
readme = package / 'README.md'
readme.write_text(readme.read_text() + '\n## Stored transformer safety\n\n'
    '[P14](docs/P14.md) connects actual stored function fields to existing scope application and returned-evidence validation.\n'
    'It preserves complete arguments, captured scope, exact modes, and existing refusal behavior.\n'
    'Identity, Fst, Scope, and guard controls retain the same source observations and complete evidence.\n'
    'Implementation properties remain assigned to tasks 12363, 12365, and 12366.\n')
print(json.dumps({'package': str(package), 'source_entries': len(sources)}))
