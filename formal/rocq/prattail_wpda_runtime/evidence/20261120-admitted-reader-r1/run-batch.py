import hashlib,json,os,pathlib,subprocess,sys
from datetime import datetime,timezone
ev=pathlib.Path(__file__).resolve().parent
root=ev.parents[4]
env=os.environ.copy()
env.update(CARGO_BUILD_JOBS="1",CARGO_INCREMENTAL="0",CARGO_PROFILE_DEV_DEBUG="0",CARGO_PROFILE_TEST_DEBUG="0",RUST_TEST_THREADS="1")
label=sys.argv[1]
paths=[root/"prattail/src/wpda_rule_analysis.rs",*sorted((root/"prattail/src/wpda_rule_analysis").rglob("*.rs"))]
hashes={str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
stages=[["-p","prattail","--lib","wpda_rule_analysis::"],["-p","macros","--lib","gen::capture::"]]
results=[]
for index,args in enumerate(stages):
    command=["systemd-run","--user","--scope","-p","MemoryMax=8G","-p","MemorySwapMax=0","/usr/bin/time","-v","cargo","test",*args,"--","--test-threads=1"]
    log=ev/("batch-"+label+"-"+str(index)+".log")
    started=datetime.now(timezone.utc).isoformat()
    print(json.dumps({"stage":index,"state":"started","args":args}),flush=True)
    with log.open("x") as out:
        result=subprocess.run(command,cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT)
    results.append({"stage":index,"started_at":started,"completed_at":datetime.now(timezone.utc).isoformat(),"command":command,"exit_code":result.returncode,"log":log.name})
    (ev/("batch-"+label+".json")).write_text(json.dumps({"task_ids":[14545,14546],"source_sha256":hashes,"results":results},indent=2)+"\n")
    output=log.read_text()
    print(json.dumps({"stage":index,"exit_code":result.returncode,"summary":[line for line in output.splitlines() if "test result:" in line or "Maximum resident" in line or "Elapsed (wall" in line]}),flush=True)
    if result.returncode:
        print(output[-8000:],flush=True)
        raise SystemExit(result.returncode)
