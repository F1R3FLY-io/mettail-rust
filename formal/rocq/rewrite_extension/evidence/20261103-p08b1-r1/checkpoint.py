from pathlib import Path
import hashlib,json,os,re,resource,shutil,subprocess,time
root=Path(__file__).resolve().parent
package=root/'m1-p08b1-package'
old=root/'p07-closure-20261103-r1'
output=root/'p08b1-closure-20261103-r1'
repo=Path('/home/dylon/Workspace/f1r3fly.io/mettail-module-dev/mettail-rust')
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def write(name,data): (output/name).write_text(json.dumps(data,indent=2)+'\n')
env=os.environ.copy();env['OCAMLRUNPARAM']='o=50';env['TMPDIR']=str(root/'tmp')
subprocess.run(['python3',str(package/'verify.py'),'--repo',str(repo),'--output',str(output),'--check-inputs-only'],env=env,check=True)
prior=json.loads((old/'checked-sources.json').read_text())
sources=json.loads((package/'sources.json').read_text())
old_by_module={r['module']:r for r in prior}
assert len(sources)==105 and len(prior)==104
checked=[]
new_dependencies=[]
for row in sources:
 if row['module'] not in old_by_module:
  new_dependencies.append(row);continue
 before=old_by_module[row['module']];src=old/row['stage_path'];dst=output/row['stage_path']
 assert row['sha256']==before['sha256']==digest(src)==digest(dst)
 assert digest(src.with_suffix('.vo'))==before['vo_sha256']
 shutil.copyfile(src.with_suffix('.vo'),dst.with_suffix('.vo'))
 checked.append({**row,'compiled_source':str(dst),'vo_sha256':digest(dst.with_suffix('.vo')),'reused_from':str(src),'prior_receipt_sha256':digest(old/'checked-sources.json')})
contract_path=package/'contracts/RewriteInstalledValueAdoption.json'
contract=json.loads(contract_path.read_text());module=contract['module'];name=module.split('.')[-1]
source=output/contract['proof_source']['stage_path'];assert digest(source)==contract['source_sha256']
flags=['-R',str(output/'proof'),'IntegratedRewrite']
for namespace in ['Dovetail','RuntimeGrammar','RhoBridge','PrattailWpdaRuntime']: flags+=['-Q',str(output/'deps'/namespace),namespace]
operations=[]
def run(label,cmd):
 log=output/(label+'.log');started=time.monotonic()
 with log.open('w') as stream: result=subprocess.run(cmd,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=600)
 row=dict(operation=label,command=cmd,exit_code=result.returncode,elapsed_seconds=round(time.monotonic()-started,3),log=log.name,peak_child_rss_kib_so_far=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
 operations.append(row);write('operations.json',operations);print(json.dumps(row),flush=True)
 if result.returncode: print(log.read_text()[-2500:],flush=True);raise SystemExit(result.returncode)
 return log
for row in new_dependencies:
 path=output/row['stage_path'];assert digest(path)==row['sha256']
 run(row['module']+'.compile',['coqc',*flags,str(path)])
 checked.append({**row,'compiled_source':str(path),'vo_sha256':digest(path.with_suffix('.vo'))})
run(module+'.compile',['coqc',*flags,str(source)])
declarations=re.findall(r'^(?:Lemma|Theorem|Corollary|Example)\s+(\w+)\s*:',source.read_text(),re.M)
assert len(declarations)==contract['declaration_count']==len(set(declarations))
assert set(declarations)=={r['name'] for r in contract['invariants']}
assert not re.search(r'^\s*(Admitted|Axioms?|Parameters?|Abort)\b',source.read_text(),re.M)
assumptions=output/'proof'/f'{name}Assumptions.v'
assumptions.write_text('From IntegratedRewrite Require Import '+name+'.\n'+''.join('Print Assumptions '+module+'.'+name+'.'+declaration+'.\n' for declaration in declarations))
log=run(module+'.assumptions',['coqc',*flags,str(assumptions)])
assert log.read_text().splitlines().count('Closed under the global context')==len(declarations)
run(module+'.kernel',['coqchk','-silent',*flags,module])
for row in checked:
 path=Path(row['compiled_source']);assert digest(path)==row['sha256'] and digest(path.with_suffix('.vo'))==row['vo_sha256']
for row in contract['source_observations']: assert digest(repo/row['path'])==row['sha256']
assert digest(source)==contract['source_sha256']==digest(package/contract['source'])
checked.append({**contract['proof_source'],'compiled_source':str(source),'vo_sha256':digest(source.with_suffix('.vo'))})
write('checked-sources.json',checked)
for row in contract['invariants']: row.update(compile='passed',exported_assumptions='closed',kernel_check='passed')
contract.update(compile='passed',exported_assumptions='closed',kernel_check='passed',kernel_check_mode='separate_process_full_dependency_closure')
write('P08B1-result.json',contract)
write('result.json',dict(status='passed',source_modules=len(checked),unchanged_compiled_dependencies_reused=len(prior),new_unchanged_dependencies_compiled=len(new_dependencies),dependency_receipt_sha256=digest(old/'checked-sources.json'),declaration_count=len(declarations),source_sha256=digest(source),contracts_sha256=digest(contract_path),kernel_check_mode='separate_process_full_dependency_closure',memory_max_bytes=1610612736,memory_swap_max_bytes=0,ocamlrunparam=env['OCAMLRUNPARAM'],peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,integrated_gate_passed=False,extension_rust_changed=False,implementation_properties_run=False,task_completion_audits_run=False,compiler_version=subprocess.check_output(['coqc','--version'],text=True).strip(),input_checker_sha256=digest(package/'verify.py'),checkpoint_script_sha256=digest(Path(__file__))))
print(json.dumps({'status':'passed','declarations':len(declarations)}),flush=True)
