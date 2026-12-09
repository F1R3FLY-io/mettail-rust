import hashlib,json,os,pathlib,re,shutil,subprocess,time
from datetime import datetime,timezone
repo=pathlib.Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
node=pathlib.Path('/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang')
cache=node/'target/scratch/campaign-253006b4/owned-field-layout-proof'
build=node/'target/scratch/campaign-253006b4/installed-stored-field-proof'
evidence=pathlib.Path(__file__).parent
source=repo/'formal/rocq/rewrite_extension/theories/InstalledStoredFieldTransport.v'
receipt=repo/'formal/rocq/rewrite_extension/evidence/20261120-installed-argument-join-r1/proof-before-rust.json'
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
previous=json.loads(receipt.read_text())
assert previous['status']=='passed'
validated=[]
for row in previous['unchanged_dependencies']:
    namespace,name=row['module'].rsplit('.',1)
    cached=cache/namespace/(name+'.v')
    assert digest(cached)==row['source_sha256'],row['module']
    assert digest(cached.with_suffix('.vo'))==row['object_sha256'],row['module']
    validated.append(row)
for module,relative in [
 ('IntegratedRewrite.MonikerLeafOperations','formal/rocq/rho_bridge/theories/MonikerLeafOperations.v'),
 ('IntegratedRewrite.RewriteProjectionBytes','formal/rocq/rewrite_extension/theories/RewriteProjectionBytes.v'),
 ('IntegratedRewrite.RewriteSourceBoundTyping','formal/rocq/rewrite_extension/theories/RewriteSourceBoundTyping.v')]:
    row=next(value for value in validated if value['module']==module)
    assert digest(repo/relative)==row['source_sha256'],module
for directory in cache.iterdir():
    if not directory.is_dir():
        continue
    target=build/directory.name
    target.mkdir(parents=True,exist_ok=True)
    for path in directory.iterdir():
        link=target/path.name
        if path.is_file() and not link.exists():
            link.symlink_to(path)
flags=[]
for directory in sorted(path for path in build.iterdir() if path.is_dir() and path.name!='tmp'):
    flags+=['-R' if directory.name=='IntegratedRewrite' else '-Q',str(directory),directory.name]
temporary=build/'tmp'
temporary.mkdir(exist_ok=True)
os.environ['TMPDIR']=str(temporary)
cgroup_line=next(line for line in pathlib.Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
cgroup=pathlib.Path('/sys/fs/cgroup')/cgroup_line[3:].lstrip('/')
assert (cgroup/'memory.max').read_text().strip()==str(768*1024**2)
assert (cgroup/'memory.swap.max').read_text().strip()=='0'
attempt=len(list(evidence.glob('attempt-*.log')))+1
logpath=evidence/f'attempt-{attempt}.log'
declarations=re.findall(r'^Theorem ([a-zA-Z0-9_]+)',source.read_text(),re.MULTILINE)
commands=[]
started=time.monotonic()
result={'task_id':14586,'status':'running','checked_before_rust':True,
 'source':str(source.relative_to(repo)),'source_sha256':digest(source),
 'checked_at':datetime.now(timezone.utc).isoformat(),
 'reuse_receipt':str(receipt.relative_to(repo)),'reuse_receipt_sha256':digest(receipt),
 'unchanged_dependencies':validated,'local_dependencies':[],
 'memory_cap_bytes':768*1024**2,'swap_cap_bytes':0,
 'temporary_directory':str(temporary),'commands':commands,'log':logpath.name,
 'declarations':declarations}
with logpath.open('w') as log:
    def run(command):
        log.write('\n'+' '.join(command)+'\n')
        log.flush()
        before=time.monotonic()
        completed=subprocess.run(command,stdout=log,stderr=subprocess.STDOUT)
        commands.append({'command':command,'exit_code':completed.returncode,
            'seconds':round(time.monotonic()-before,3)})
        if completed.returncode:
            raise RuntimeError(f'command exited {completed.returncode}')
    try:
        for module,relative in [
         ('RuntimeGrammar.NativeReflectionCodec','formal/rocq/runtime_grammar/theories/NativeReflectionCodec.v'),
         ('IntegratedRewrite.RewriteExpectedScopeTyping','formal/rocq/rewrite_extension/theories/RewriteExpectedScopeTyping.v')]:
            namespace,name=module.rsplit('.',1)
            original=repo/relative
            target=build/namespace/(name+'.v')
            if not target.exists() or digest(target)!=digest(original) or not target.with_suffix('.vo').exists():
                assert not target.is_symlink()
                shutil.copyfile(original,target)
                run(['coqc',*flags,str(target)])
            result['local_dependencies'].append({'module':module,'source':relative,
                'source_sha256':digest(original),'object_sha256':digest(target.with_suffix('.vo'))})
        target=build/'IntegratedRewrite'/source.name
        assert not target.is_symlink()
        shutil.copyfile(source,target)
        run(['coqc',*flags,str(target)])
        assumptions=build/'IntegratedRewrite/InstalledStoredFieldTransportAssumptions.v'
        assumptions.write_text('From IntegratedRewrite Require Import InstalledStoredFieldTransport.\n'+''.join(
            f'Print Assumptions InstalledStoredFieldTransport.InstalledStoredFieldTransport.{name}.\n' for name in declarations))
        offset=log.tell()
        run(['coqc',*flags,str(assumptions)])
        log.flush()
        with logpath.open('rb') as captured:
            captured.seek(offset)
            assumptions_text=captured.read().decode()
        assert assumptions_text.splitlines().count('Closed under the global context')==len(declarations)
        run(['coqchk','-silent',*flags,'IntegratedRewrite.InstalledStoredFieldTransport'])
        result.update(status='passed',object_sha256=digest(target.with_suffix('.vo')),closed_assumptions=len(declarations))
    except Exception as error:
        result.update(status='failed',error=str(error))
result['elapsed_seconds']=round(time.monotonic()-started,3)
result['log_sha256']=digest(logpath)
(evidence/f'attempt-{attempt}.json').write_text(json.dumps(result,indent=2)+'\n')
if result['status']=='passed':
    (evidence/'proof-before-rust.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({key:result[key] for key in ('status','source_sha256','elapsed_seconds','log')}))
if result['status']!='passed':
    print(logpath.read_text()[-2200:])
    raise SystemExit(1)
