from pathlib import Path
import hashlib
import json
import os
import re
import resource
import subprocess
import sys
import time

root=Path(__file__).resolve().parent
repo=Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
package=repo/'formal/rocq/rewrite_extension'
stage=root/'p09-source-work'
receipt=root/sys.argv[1]/'checked-sources.json'
output=root/sys.argv[2]
output.mkdir(exist_ok=False)
contract=json.loads((root/'RewriteIntegratedExtension.contract.json').read_text())
sources=json.loads(receipt.read_text())
flags=['-R',str(stage/'proof'),'IntegratedRewrite']
for namespace in ['Dovetail','RuntimeGrammar','RhoBridge','PrattailWpdaRuntime','Trampoline']:
    flags+=['-Q',str(stage/'deps'/namespace),namespace]
env=os.environ.copy()
env['TMPDIR']=str(root/'tmp')
env['OCAMLRUNPARAM']='o=50'
operations=[]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def write(path,value):
    path.write_text(json.dumps(value,indent=2)+'\n')

def cap():
    resource.setrlimit(resource.RLIMIT_AS,(3221225472,3221225472))

def run(label,command):
    log=output/(label+'.log')
    started=time.monotonic()
    with log.open('w') as stream:
        result=subprocess.run(command,stdout=stream,stderr=subprocess.STDOUT,
            env=env,preexec_fn=cap,timeout=900)
    row=dict(operation=label,command=command,exit_code=result.returncode,
        seconds=round(time.monotonic()-started,3),log=log.name,
        peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    operations.append(row)
    write(output/'operations.json',operations)
    print(json.dumps(row),flush=True)
    if result.returncode:
        print(log.read_text()[-4000:],flush=True)
        raise SystemExit(result.returncode)
    return log

for row in sources:
    assert digest(Path(row['source']))==row['sha256'],row['source']
    compiled=Path(row['compiled_source'])
    assert digest(compiled)==row['sha256'],compiled
    assert digest(compiled.with_suffix('.vo'))==row['vo_sha256'],compiled
source=root/'RewriteIntegratedExtension.v'
assert digest(source)==contract['source_sha256']
assert not re.search(r'^\s*(Admitted|Axioms?|Parameters?|Abort|Check|Show)\b',source.read_text(),re.M)
assert len(contract['invariants'])==contract['declaration_count']
assert len(set(row['qualified_name'] for row in contract['invariants']))==contract['declaration_count']
for row in contract['invariants']:
    assert row['statement'] and row['behavior_contract'] and row['owner_task_id']
    assert row['planned_property_locations'] and row['implementation_property_status']=='planned'
for row in contract['reused_contracts']:
    assert digest(package/row['contract'])==row['contract_sha256']
    assert digest(package/row['source'])==row['source_sha256']
for row in contract['source_observations']:
    assert digest(repo/row['path'])==row['sha256'],row['path']
for row in contract['required_negative_controls']:
    assert digest(package/row['source'])==row['source_sha256']

names=[row['qualified_name'] for row in contract['invariants']+contract['required_negative_controls']]
query=output/'G01Assumptions.v'
query.write_text('From IntegratedRewrite Require Import RewriteIntegratedExtension.\n'+
    ''.join('Print Assumptions '+name+'.\n' for name in names))
log=run('G01.assumptions',['coqc',*flags,str(query)])
assert log.read_text().splitlines().count('Closed under the global context')==len(names)
run('G01.kernel',['coqchk','-silent',*flags,'IntegratedRewrite.RewriteIntegratedExtension'])
write(output/'checked-sources.json',sources)
write(output/'result.json',dict(status='passed',source_modules=len(sources),
    closed_declarations=contract['declaration_count'],reused_negative_controls=len(contract['required_negative_controls']),
    source_sha256=digest(source),contract_sha256=digest(root/'RewriteIntegratedExtension.contract.json'),
    receipt_sha256=digest(receipt),script_sha256=digest(Path(__file__)),
    kernel_check_mode='independent_full_dependency_closure',address_space_limit_bytes=3221225472,
    compiler_version=subprocess.check_output(['coqc','--version'],text=True).strip(),
    repository_installed=False,extension_rust_changed=False,implementation_properties_run=False))
print(json.dumps(dict(status='passed',source_modules=len(sources),closed_declarations=contract['declaration_count'])),flush=True)
