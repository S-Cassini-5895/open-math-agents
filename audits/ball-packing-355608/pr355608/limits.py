"""Measure limits immediately after the checker's setup, before reading a tiny ordinary input.
Run on 64-bit Linux with unlimited initial CPU/AS limits. Only child processes lower limits.
"""
import importlib.util, pathlib, resource, json, sys, os, subprocess, tempfile
P=pathlib.Path(sys.argv[1]).resolve()
cfg=next(P.glob('tools/chemistry/records/ball-packing*.json'))
if len(sys.argv)==2:
    with tempfile.TemporaryDirectory() as d:
        data=pathlib.Path(d)/'points'
        data.write_text("poly 0 1\ninterval -1 1\nn 3\n1 0 0 0 0\n-1 1 0 0 1\n-1 -1 0 0 1\n")
        for test in ('normal','inherited'):
            proc=subprocess.run([sys.executable,'-I',__file__,str(P),test,str(data)],capture_output=True,text=True)
            assert proc.returncode==1 and json.loads(proc.stdout)['contacts']==3,(proc.stdout,proc.stderr)
            print(test,proc.stderr.strip())
    sys.exit(0)
spec=importlib.util.spec_from_file_location("bp",P/"tools/chemistry/ball_packing.py")
bp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(bp)
base=bp.address_space()
assert base>0
cpu,space=resource.RLIMIT_CPU,resource.RLIMIT_AS
if sys.argv[2]=='inherited':
    resource.setrlimit(cpu,(242,242))
    resource.setrlimit(space,(base+2176*2**20,)*2)
original=bp.read_lines
def measure(*a):
    print('CPU (s)',resource.getrlimit(cpu),'additional AS (MiB)',tuple((b-base)//2**20 for b in resource.getrlimit(space)),file=sys.stderr,flush=True)
    return original(*a)
bp.read_lines=measure
sys.argv=['ball_packing.py',str(cfg),sys.argv[3]]
bp.main()
