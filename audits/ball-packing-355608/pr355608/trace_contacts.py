"""Record the exact zero-mask pairs in the submitted checker without editing it.
For this witness the code must make no individual sign calls for pairs."""
import importlib.util, sys, pathlib, json, hashlib, collections
from fractions import Fraction
P=pathlib.Path(sys.argv[1])
spec=importlib.util.spec_from_file_location("bp",P/"tools/chemistry/ball_packing.py")
bp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(bp)
record=json.loads(next(P.glob('tools/chemistry/records/ball-packing*.json')).read_text())
file=next(P.glob('evidence/chemistry/ball-packing*/devon7y-1/answer.txt'))
digest=hashlib.sha256()
count=blocks=rows=0
def profile(frame,event,arg):
    global count,blocks,rows
    if event!="return" or frame.f_code is not bp.FastTables.block.__code__: return
    d=frame.f_locals
    i=d['i0']
    assert i==rows and arg is not None and arg[2] is None
    a,b=d["zero"].nonzero()
    assert len(a)==arg[1] and len(d["rows"])==0
    for x,y in zip((a+i).tolist(),(b+i+1).tolist()):
        assert x<y
        digest.update(f"{x} {y}\n".encode('ascii'))
    rows=arg[0]
    blocks+=1
    count+=len(a)
lines=bp.read_lines(file,2097152,4096,200000)[0]
sys.setprofile(profile)
v=bp.check(record,lines)
sys.setprofile(None)
assert v['improved'] and v['details']['contacts']==count and rows==25598
edges=pathlib.Path(sys.argv[2]).read_bytes()
assert digest.hexdigest()==hashlib.sha256(edges).hexdigest()
deg=collections.Counter(map(int,edges.split()))
assert sum(deg.values())==2*count and len(deg)==rows+1
print('blocks',blocks,'rows',rows,'edges',count,'SHA256',digest.hexdigest())
print('highest degree (zero-based ball, degree)',deg.most_common(1))
print('degree distribution',sorted(collections.Counter(deg.values()).items()))
print('mean',Fraction(2*count,len(deg)),'margin',Fraction(2*count,len(deg))-Fraction(7656,607))
print('one contact less, score:',(count-1)*2*607-len(deg)*7656)
