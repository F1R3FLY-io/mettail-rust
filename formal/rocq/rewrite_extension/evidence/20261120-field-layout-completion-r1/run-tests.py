import hashlib,json,os,pathlib,subprocess
from datetime import datetime,timezone
ev=pathlib.Path(__file__).resolve().parent
root=ev.parents[4]
env=os.environ.copy()
env.update(CARGO_BUILD_JOBS="1",CARGO_INCREMENTAL="0",CARGO_PROFILE_DEV_DEBUG="0",CARGO_PROFILE_TEST_DEBUG="0",RUST_TEST_THREADS="1")
command=["systemd-run","--user","--scope","-p","MemoryMax=6G","-p","MemorySwapMax=0","/usr/bin/time","-v","cargo","test","-p","prattail","--lib","wpda_rule_analysis::authored::tests::","--","--test-threads=1"]
sources=["prattail/src/wpda_rule_analysis/authored.rs","prattail/src/wpda_rule_analysis/field_layout.rs","grammar-core/docs/rewrite-families.md","formal/rocq/rewrite_extension/theories/RewriteFieldLayoutCompletion.v","formal/rocq/rewrite_extension/property-maps/FieldLayoutCompletion.json"]
hashes={p:hashlib.sha256((root/p).read_bytes()).hexdigest() for p in sources}
started=datetime.now(timezone.utc).isoformat()
with (ev/"tests-completion-r1.log").open("x") as log:
    result=subprocess.run(command,cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT)
(ev/"test-run-completion-r1.json").write_text(json.dumps({"started_at":started,"completed_at":datetime.now(timezone.utc).isoformat(),"command":command,"exit_code":result.returncode,"stage":"concrete field layout completion","source_sha256":hashes},indent=2)+"\n")
print((ev/"tests-completion-r1.log").read_text()[-5000:])
raise SystemExit(result.returncode)
