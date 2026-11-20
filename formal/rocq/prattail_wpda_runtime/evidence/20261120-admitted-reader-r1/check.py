import hashlib,json,pathlib,re,shutil,subprocess
from datetime import datetime,timezone
ev=pathlib.Path(__file__).resolve().parent
root=ev.parents[4]
cache=root.parent.parent/"f1r3node-rust-f1r3lang/target/scratch/campaign-253006b4/owned-field-layout-proof/PrattailWpdaRuntime"
source_root=root/"formal/rocq/prattail_wpda_runtime/theories"
hashes={}
flags=["-Q",str(cache),"PrattailWpdaRuntime"]
for name in ["TermParamReaderProjection","BinderOptionalProjection","BinderRuleProjection"]:
    source=source_root/(name+".v")
    assert source.read_bytes()==(cache/source.name).read_bytes(),name
    hashes[name]=hashlib.sha256(source.read_bytes()).hexdigest()
log=ev/"proof.log"
commands=[]
with log.open("x") as out:
    for name in ["SyntheticRuleProjection","AuthoredRuleStoreProjection","AdmittedAuthoredReader"]:
        source=source_root/(name+".v")
        target=cache/source.name
        shutil.copyfile(source,target)
        hashes[name]=hashlib.sha256(source.read_bytes()).hexdigest()
        command=["coqc",*flags,str(target)]
        commands.append(command)
        result=subprocess.run(command,stdout=out,stderr=subprocess.STDOUT)
        if result.returncode:raise SystemExit(result.returncode)
    command=["coqchk",*flags,"PrattailWpdaRuntime.AdmittedAuthoredReader"]
    commands.append(command)
    result=subprocess.run(command,stdout=out,stderr=subprocess.STDOUT)
    if result.returncode:raise SystemExit(result.returncode)
laws=re.findall(r"^Theorem (\w+)",(source_root/"AdmittedAuthoredReader.v").read_text(),re.M)
text=log.read_text()
assert text.count("Closed under the global context")>=len(laws)
receipt={"task_id":14545,"status":"passed","checked_at":datetime.now(timezone.utc).isoformat(),"checked_before_rust":True,"source_sha256":hashes,"new_declarations":laws,"commands":commands,"reuse":"Validation and immutable-store laws remain in AuthoredRuleStoreProjection. Only the shallow keyed-type observation changes."}
(ev/"proof-result.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps({"status":"passed","new_declarations":laws}),flush=True)
