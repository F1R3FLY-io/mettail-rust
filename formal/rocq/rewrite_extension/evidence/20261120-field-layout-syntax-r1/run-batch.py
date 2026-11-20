import hashlib,json,os,pathlib,subprocess,sys
from datetime import datetime,timezone
ev=pathlib.Path(__file__).resolve().parent
mtl=ev.parents[4]
node=mtl.parent.parent/"f1r3node-rust-f1r3lang"
env=os.environ.copy()
env.update(CARGO_BUILD_JOBS="1",CARGO_INCREMENTAL="0",CARGO_PROFILE_DEV_DEBUG="0",CARGO_PROFILE_TEST_DEBUG="0",RUST_TEST_THREADS="1")
label=sys.argv[1]
start=int(sys.argv[2]) if len(sys.argv)>2 else 0
stages=[
(mtl,["-p","prattail","--lib","wpda_rule_analysis::field_layout::tests::"]),
(mtl,["-p","prattail","--lib","wpda_rule_analysis::authored::tests::"]),
(mtl,["-p","macros","--lib","gen::capture::"]),
(mtl,["-p","mettail-grammar-core","--lib","term_param_walk::tests::"]),
(mtl,["-p","rholang-runtime","--lib","rholang_ast::preparation_source::body_tests::"]),
(mtl,["-p","dovetail-runtime","--test","lookahead_kernel_diff"]),
(mtl,["-p","dovetail-runtime","--lib","rewrite_step_roster"]),
(node,["--locked","-p","casper","--lib","rust::util::event_converter::tests::"]),
]
sources={
str(mtl):["prattail/src/wpda_rule_analysis/field_layout.rs","prattail/src/wpda_rule_analysis/field_layout/tests.rs","grammar-core/docs/rewrite-families.md","formal/rocq/rewrite_extension/theories/RewriteFieldLayoutSyntax.v","formal/rocq/rewrite_extension/theories/RewriteFieldLayoutCallbacks.v","formal/rocq/rewrite_extension/property-maps/FieldLayoutSyntax.json","formal/rocq/rewrite_extension/property-maps/FieldLayoutCallbacks.json","rholang-runtime/src/rholang_ast/preparation_source/body_tests.rs","dovetail-runtime/tests/lookahead_kernel_diff.rs","dovetail-runtime/src/theory_image_compiler.rs"],
str(node):["casper/src/rust/util/event_converter.rs","docs/casper/theory/cost-accounting-impl/resting-event-wire.md"],
}
hashes={str(pathlib.Path(base)/p):hashlib.sha256((pathlib.Path(base)/p).read_bytes()).hexdigest() for base,paths in sources.items() for p in paths if (pathlib.Path(base)/p).is_file()}
results=[]
for index,(root,args) in enumerate(stages):
    if index<start:continue
    command=["systemd-run","--user","--scope","-p","MemoryMax="+env.get("M1_BUILD_MEMORY_MAX","8G"),"-p","MemorySwapMax=0","/usr/bin/time","-v","cargo","test",*args,"--","--test-threads=1"]
    log=ev/("batch-"+label+"-"+str(index)+".log")
    started=datetime.now(timezone.utc).isoformat()
    print(json.dumps({"stage":index,"state":"started","cwd":str(root),"args":args}),flush=True)
    with log.open("x") as out:
        result=subprocess.run(command,cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT)
    results.append({"stage":index,"cwd":str(root),"started_at":started,"completed_at":datetime.now(timezone.utc).isoformat(),"command":command,"exit_code":result.returncode,"log":log.name})
    (ev/("batch-"+label+".json")).write_text(json.dumps({"source_sha256":hashes,"results":results},indent=2)+"\n")
    text=log.read_text()
    print(json.dumps({"stage":index,"exit_code":result.returncode,"summary":[line for line in text.splitlines() if "test result:" in line or "Maximum resident" in line or "Elapsed (wall" in line]}),flush=True)
    if result.returncode:
        print(text[-6500:],flush=True)
        raise SystemExit(result.returncode)
