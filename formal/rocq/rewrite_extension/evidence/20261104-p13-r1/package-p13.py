from pathlib import Path
import json
import shutil

root = Path(__file__).resolve().parent
repo = Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
package = root / 'm1-p13-package'
assert not package.exists()
shutil.copytree(repo / 'formal/rocq/rewrite_extension', package,
    ignore=shutil.ignore_patterns('evidence', '__pycache__', '*.vo', '*.vos', '*.vok', '*.glob', '.*.aux'))
for source, destination in [('RewriteGraphLevelClosure.v', 'theories/RewriteGraphLevelClosure.v'),
    ('RewriteGraphLevelClosure.json', 'contracts/RewriteGraphLevelClosure.json'), ('P13.md', 'docs/P13.md')]:
    shutil.copyfile(root / source, package / destination)
sources = json.loads((package / 'sources.json').read_text())
known = {r['module'] for r in sources}
known.update(json.loads(p.read_text())['module'] for p in (package / 'contracts').glob('*.json'))
for row in json.loads((root / 'p13-draft-r8/checked-sources.json').read_text()):
    if row['module'] in known:
        continue
    namespace, module = row['module'].split('.')
    path = Path(row['source'])
    sources.append(dict(module=row['module'], stage_path='deps/' + namespace + '/' + module + '.v',
        sha256=row['sha256'], storage='repository', path=str(path.relative_to(repo)), role='existing_exact_source'))
(package / 'sources.json').write_text(json.dumps(sources, indent=2) + '\n')
for name, destination in [("P11E3.md", "docs/P11E3.md"), ("RewriteEvidenceEquationUse.json", "contracts/RewriteEvidenceEquationUse.json")]:
    shutil.copyfile(root / name, package / destination)
readme = package / "README.md"
readme.write_text(readme.read_text() + "\n## Finite graph-level evidence closure\n\n[P13](docs/P13.md) connects each higher evidence operand to its exact valid lower endpoints.\nIt reuses the existing registry, source execution, codec, and operand admission.\nFinite controls cover three levels and parallel or nonparallel lower endpoints.\nThe declared equation control uses distinct source sides.\nImplementation properties remain assigned to tasks 12351, 12352, 12353, 12367, and 12368.\n")
print(json.dumps({"package": str(package), "source_entries": len(sources)}))
