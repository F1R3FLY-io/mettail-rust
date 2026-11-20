import hashlib,json,os,pathlib,subprocess,sys
from datetime import datetime,timezone
ev=pathlib.Path(__file__).resolve().parent
root=ev.parents[4]
env=os.environ.copy()
env.update(CARGO_BUILD_JOBS="1",CARGO_INCREMENTAL="0",CARGO_PROFILE_DEV_DEBUG="0",CARGO_PROFILE_TEST_DEBUG="0",RUST_TEST_THREADS="1")
label=sys.argv[1]
stages=[
    ["prattail","wpda_rule_analysis::field_layout::tests::"],
    ["prattail","wpda_rule_analysis::authored::tests::"],
    ["macros","gen::capture::"],
    ["mettail-grammar-core","term_param_walk::tests::"],
]
sources=["prattail/src/wpda_rule_analysis/field_layout.rs","prattail/src/wpda_rule_analysis/field_layout/tests.rs","grammar-core/docs/rewrite-families.md","formal/rocq/rewrite_extension/theories/RewriteFieldLayoutCallbacks.v","formal/rocq/rewrite_extension/property-maps/FieldLayoutCallbacks.json"]
hashes={p:hashlib.sha256((root/p).read_bytes()).hexdigest() for p in sources}
results=[]
for index,(package,test_filter) in enumerate(stages):
    command=["systemd-run","--user","--scope","-p","MemoryMax=6G","-p","MemorySwapMax=0","/usr/bin/time","-v","cargo","test","-p",package,"--lib",test_filter,"--","--test-threads=1"]
    log=ev/("tests-"+label+"-"+str(index)+".log")
    started=datetime.now(timezone.utc).isoformat()
    with log.open("x") as out:
        result=subprocess.run(command,cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT)
    results.append({"started_at":started,"completed_at":datetime.now(timezone.utc).isoformat(),"command":command,"exit_code":result.returncode,"log":log.name})
    (ev/("test-run-"+label+".json")).write_text(json.dumps({"source_sha256":hashes,"results":results},indent=2)+"\n")
    text=log.read_text()
    print(json.dumps({"package":package,"filter":test_filter,"exit_code":result.returncode,"summary":[line for line in text.splitlines() if "test result:" in line or "Maximum resident" in line or "Elapsed (wall" in line]}),flush=True)
    if result.returncode:
        print(text[-5500:],flush=True)
        raise SystemExit(result.returncode)
