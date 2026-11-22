import hashlib,json,pathlib,re,shutil,subprocess,time
from datetime import datetime,timezone
repo=pathlib.Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
cache=pathlib.Path('/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang/target/scratch/campaign-253006b4/owned-field-layout-proof')
evidence=repo/'formal/rocq/rewrite_extension/evidence/20261120-installed-argument-join-r1'
source=repo/'formal/rocq/rewrite_extension/theories/InstalledArgumentJoin.v'
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
old_receipt=repo/'formal/rocq/rewrite_extension/evidence/20261120-field-layout-syntax-r1/proof-result.json'
old=json.loads(old_receipt.read_text())
compiled=json.loads((cache/'compiled.json').read_text())
validated=[]
for row in old['dependency_sources']:
    namespace,name=row['module'].rsplit('.',1)
    cached=cache/namespace/(name+'.v')
    assert digest(cached)==row['sha256'],row['module']
    assert compiled.get(row['module'])==row['sha256'],row['module']
    assert cached.with_suffix('.vo').exists(),row['module']
    validated.append({'module':row['module'],'source_sha256':row['sha256'],'object_sha256':digest(cached.with_suffix('.vo'))})
new_dependencies=[
 ('PrattailWpdaRuntime.AuthoredActionOccurrenceRetention','formal/rocq/prattail_wpda_runtime/evidence/20261120-action-occurrences-r1/proof-before-rust.json'),
 ('IntegratedRewrite.RewriteFieldProvenance','formal/rocq/rewrite_extension/evidence/20261110-field-provenance-r1/proof-before-rust.json')]
flags=[]
for ns in sorted(p.name for p in cache.iterdir() if p.is_dir()): flags+=['-R' if ns=='IntegratedRewrite' else '-Q',str(cache/ns),ns]
attempt=len(list(evidence.glob('attempt-*.json')))+1
logpath=evidence/f'attempt-{attempt}.log'
commands=[]; started=time.monotonic()
result={'task_id':14547,'status':'running','source':str(source.relative_to(repo)),'source_sha256':digest(source),'checked_at':datetime.now(timezone.utc).isoformat(),'dependency_receipt':str(old_receipt.relative_to(repo)),'dependency_receipt_sha256':digest(old_receipt),'unchanged_dependencies':validated,'additional_dependencies':[],'commands':commands,'log':logpath.name}
with logpath.open('w') as log:
    def run(command):
        log.write('\n'+' '.join(command)+'\n');log.flush()
        before=time.monotonic(); r=subprocess.run(command,stdout=log,stderr=subprocess.STDOUT)
        commands.append({'command':command,'exit_code':r.returncode,'seconds':round(time.monotonic()-before,3)})
        if r.returncode: raise RuntimeError(f'command exited {r.returncode}')
    try:
        for module,receiptpath in new_dependencies:
            receipt=repo/receiptpath; details=json.loads(receipt.read_text()); original=repo/details['source']
            assert digest(original)==details['source_sha256'],module
            namespace,name=module.rsplit('.',1); target=cache/namespace/(name+'.v')
            if not target.exists() or digest(target)!=details['source_sha256'] or not target.with_suffix('.vo').exists():
                shutil.copyfile(original,target);run(['coqc',*flags,str(target)])
            result['additional_dependencies'].append({'module':module,'receipt':receiptpath,'receipt_sha256':digest(receipt),'source_sha256':digest(original),'object_sha256':digest(target.with_suffix('.vo'))})
        target=cache/'IntegratedRewrite'/source.name
        shutil.copyfile(source,target);run(['coqc',*flags,str(target)])
        declarations=re.findall(r'^(?:Lemma|Theorem|Example)\s+(\w+)\s*:',source.read_text(),re.M)
        assumptions=cache/'IntegratedRewrite'/'InstalledArgumentJoinAssumptions.v'
        assumptions.write_text('From IntegratedRewrite Require Import InstalledArgumentJoin.\n'+''.join('Print Assumptions InstalledArgumentJoin.InstalledArgumentJoin.'+name+'.\n' for name in declarations))
        log.flush();offset=log.tell();run(['coqc',*flags,str(assumptions)]);log.flush()
        with logpath.open('rb') as inp: inp.seek(offset);text=inp.read().decode()
        assert text.splitlines().count('Closed under the global context')==len(declarations),text
        run(['coqchk','-silent',*flags,'IntegratedRewrite.InstalledArgumentJoin'])
        result.update(status='passed',object_sha256=digest(target.with_suffix('.vo')),declarations=declarations,closed_assumptions=len(declarations))
    except Exception as exc:
        result.update(status='failed',error=str(exc))
result['elapsed_seconds']=round(time.monotonic()-started,3)
result['log_sha256']=digest(logpath)
(evidence/f'attempt-{attempt}.json').write_text(json.dumps(result,indent=2)+'\n')
if result['status']=='passed': (evidence/'proof-before-rust.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','source_sha256','elapsed_seconds','log']}))
if result['status']!='passed': print(logpath.read_text()[-2500:]);raise SystemExit(1)
