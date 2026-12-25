"""End-to-end CLI checks, including changed copies of the complete input.
Run using Python -I. Never edits the supplied project.
"""
from pathlib import Path
import concurrent.futures as cf
import hashlib, json, os, sys, tempfile, subprocess
P=Path(sys.argv[1]).resolve()
checker=P/"tools/chemistry/ball_packing.py"
record=json.loads(next(P.glob("tools/chemistry/records/ball-packing*.json")).read_text())
raw=next(P.glob('evidence/chemistry/ball-packing*/devon7y-1/answer.txt')).read_bytes()
assert hashlib.sha256(raw).hexdigest()=='205e033f3aa1cf790cc7c98aa095994fdc282ecc938c2a83baec34fbd9f4342b'
rows=raw.decode('ascii').splitlines()[3:]
def neg(x):
    return x[1:] if x.startswith('-') else ('-'+x if x!='0' else '0')
def reencode(line):
    cs=line.split()
    return ' '.join(cs[:4]+[','.join(neg(x) if k%2 else x for k,x in enumerate(cs[4].split(',')))])
def exercise(name):
    header=raw.split(b'\n',3)[:3]
    data=rows[:]
    rec=dict(record)
    expect=1
    reason=''
    extra={}
    flags=[]
    if name=='same-set':
        header[1]=b'interval -2 -3/2'
        data=[reencode(s) for s in reversed(rows)]
        expect=0
        extra=dict(contacts=161439,value=1002)
    elif name=='exact-tie':
        rec.update(record_numerator=107626,record_denominator=8533)
        extra=dict(contacts=161439,value=0)
        reason='no improvement'
    elif name=='last-pair':
        data[-1]=data[-2]
        extra=dict(pair=[25597,25598],step=3)
        reason='overlap'
    elif name=='bad-orientation':
        data[-1]=reencode(data[-1])
        extra=dict(step=3)
        reason='v5 + w5'
    elif name=='no-numpy':
        flags=['-S']
        reason='numpy is needed'
        expect=2
    elif name=='extra-factor':
        # Same coordinates and isolated root, multiply f by x-10^9. The numeric cap may bind.
        H=10**9
        header[0]=f'poly {-5*H} 5 {5*H} -5 {-H} 1'.encode()
        reason='numbers too large'
    elif name=='final-norm':
        data[-1]='0 0 0 0 0'
        extra=dict(ball=25598,step=2)
    else: raise RuntimeError(name)
    bs=b'\n'.join(header)+b'\n'+('\n'.join(data)+'\n').encode('ascii')
    assert len(bs)<=rec['limits']['max_bytes']
    with tempfile.TemporaryDirectory() as td:
        d=Path(td)
        (d/'record.json').write_text(json.dumps(rec))
        (d/'answer.txt').write_bytes(bs)
        p=subprocess.run([sys.executable,'-I',*flags,str(checker),'record.json','answer.txt'],cwd=d,
            capture_output=True,timeout=600,env={'PATH':os.environ['PATH'],'LC_ALL':'C'})
    assert len(p.stdout.splitlines())==1 and not p.stderr,(name,p)
    r=json.loads(p.stdout)
    assert r['file_sha256']==hashlib.sha256(bs).hexdigest()
    assert (r['problem'],r['checker'])==(record['id'],'ball_packing')
    assert p.returncode==expect and r['verdict']==['accepted','refused','error'][expect] and reason in r['reason'],(name,r)
    for k,v in extra.items(): assert r[k]==v,(name,r)
    return name,r
with cf.ThreadPoolExecutor(max_workers=3) as pool:
    for name,r in pool.map(exercise,['same-set','exact-tie','last-pair','bad-orientation','no-numpy','extra-factor','final-norm']):
        print(name,json.dumps(r,sort_keys=True),flush=True)
