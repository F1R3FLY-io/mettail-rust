from pathlib import Path
import subprocess,sys
e=Path(__file__).resolve().parent
logpath=e/('run-'+sys.argv[1]+'.log')
with logpath.open('x') as log:
 r=subprocess.run(['systemd-run','--user','--scope','-p','MemoryMax=6G','-p','MemorySwapMax=0','/usr/bin/time','-v','python3',str(e/'check.py'),'--output','/home/dylon/Workspace/f1r3fly.io/f1r3node-rust-f1r3lang/target/scratch/campaign-253006b4/owned-field-layout-proof'],stdout=log,stderr=subprocess.STDOUT)
print('exit',r.returncode)
print('\n'.join(x for x in logpath.read_text().splitlines() if len(x)<800)[-4500:])
raise SystemExit(r.returncode)
