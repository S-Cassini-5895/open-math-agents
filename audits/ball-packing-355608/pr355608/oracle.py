"""Independent reference answers from rational Euclidean geometry, plus arithmetic tests.
Usage: python3 -I oracle.py path/to/PR.  Do not use python -O.
"""
import importlib.util,json,pathlib,sys,random,itertools,collections
from fractions import Fraction as F
import sympy as S
P=pathlib.Path(sys.argv[1])
spec=importlib.util.spec_from_file_location("bp",P/"tools/chemistry/ball_packing.py")
bp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(bp)
rec=json.loads(next(P.glob("tools/chemistry/records/ball-packing*.json")).read_text())
np=bp.np
assert np is not None and __debug__
R=random.Random(355608)
status=collections.Counter()
paths=collections.Counter()
def trial(f,lo,hi,rows,E,offset=0,tag=''):
    n=len(rows)
    q=2*(E or 0)+offset
    record=dict(rec,record_numerator=q,record_denominator=n)
    lines=list(enumerate(['poly '+f,f'interval {lo} {hi}',f'n {n}']+rows,1))
    for backend in [np,None]:
        bp.np=backend
        try:
            res=bp.check(record,lines)
        except bp.Refuse as exc:
            assert E is None and exc.details.get('step')==3,(tag,exc,rows)
            paths['invalid pair']+=1
        else:
            d=res['details']
            assert E is not None and d['contacts']==E and d['pairs']==n*(n-1)//2,(tag,E,d,rows)
            assert res['improved']==(n>=3 and offset<0) and res['value']==-offset*n
            paths[d['arithmetic']]+=1
            if d.get('filter_shift',0)>0: paths['shift used']+=1
            if '64-bit' in d['arithmetic'] and 'filter_bits' not in d: paths['no filter possible']+=1
    bp.np=np
    status[(tag,'overlap' if E is None else 'accept' if offset<0 else 'tie' if offset==0 else 'below')]+=1
def euclidean(balls,off,tag):
    def lift(b):
        *x,r=map(F,b)
        h=sum(t*t for t in x)-r*r
        return ' '.join(map(str,[t/r for t in x]+[(h-1)/(2*r),(h+1)/(2*r)]))
    gaps=[sum((a[k]-b[k])**2 for k in range(3))-(a[-1]+b[-1])**2 for a,b in itertools.combinations(balls,2)]
    E=None if min(gaps)<0 else gaps.count(0)
    trial('0 1','-1','1',list(map(lift,balls)),E,off,tag)
for k in range(420):
    n=R.randrange(3,16)
    r=[F(R.randint(1,7),R.choice([1,2,3])) for _ in range(n)]
    balls=[]
    x=F(R.randint(-3,3))
    for i in range(n):
        if i:
            x+=r[i-1]+r[i]+R.choice([0,0,0,1])
        balls.append((x,1,-2,r[i]))
    if k%4==0:
        balls[-1]=(*balls[-2][:3],r[-1])
    R.shuffle(balls)
    euclidean(balls,k%3-1,'unequal')
for k in range(240):
    grid=[(*z,1) for z in itertools.product(range(-2,4,2),repeat=3)]
    balls=R.sample(grid,R.randint(6,24))
    if k%4==0: balls.append((1,0,0,1))
    R.shuffle(balls)
    euclidean(balls,k%3-1,'grid')
for k in range(1,61):
    # A large ball around the origin can have v5 negative. The other balls are exterior.
    for delta in [-1,0,1]:
        euclidean([(0,0,0,3),(4+F(delta,2**k),0,0,1),(-4,0,0,1)],-1,'negative-v5')
# At the 64-bit threshold straddle maxC=2^62. Two antipodal caps + a third tangent to both.
for z in [10**9,1518500248,1518500249,1518500250,1518500251,10**16]:
    trial('-2 0 1',1,2,[f'{z} -1 0 0 {z}',f'-{z} -1 0 0 {z}','0 1 0 0 0'],2,-1,'wide')
# A huge alpha with a small coefficient bound. Forces the unfiltered fallback.
M=10**25
trial(f'1 0 -{M} 1',M-1,M,['0,1 -1 0 0 0,1','0,-1 -1 0 0 0,1','0 1 0 0 0'],2,-1,'no-filter')
# Degree 2..8, positive or negative root, t=1+(a*b^k-c)/b^k near 1.
# a=2^(1/d), floor(a*2^k) by exact integer roots. Norm of (-t,1,0,0,t) always 1.
for d in range(2,9):
    for sign in (-1,1):
        f=' '.join(map(str,[-2]+[0]*(d-1)+[sign**d]))
        for k in (3,15,24,29,45,80,119):
            h=2**k
            u,eq=S.integer_nthroot(2*h**d,d)
            assert not eq
            for above in (0,1):
                a=F(h-u-above,h)
                rows=['1 0 0 0 0',f'{-a},{-sign} 1 0 0 {a},{sign}','-1 -1 0 0 1']
                R.shuffle(rows)
                trial(f,*sorted([sign,2*sign]),rows,None if above else 2,-1,'near-contact')
# Reducible m shrinks on a pair only. Cross-block rebuild, and an overlap after the rebuild.
# R^3 unit balls in a line at distances 2. Add x^2-2 times a null direction
# to ONE lifted ball at 0, orthogonal to that ball, so norm stays exactly one.
# At c=0 the lift is (0,0,0,-1,0) and the null vector is (1,0,0,0,1).
def late_rows(n):
    return ['-2,0,1 0 0 -1 -2,0,1']+[f'{2*i} 0 0 {2*i*i-1} {2*i*i}' for i in range(1,n)]
# v5 above would reveal alpha early. Instead take the special ball at c=2
# and add along (-1,0,0,0,-1) which is orthogonal to it.
def late(n):
    r=late_rows(n)
    r[0]='0 0 0 -1 0'
    r[1]='4,0,-1 0 0 1 4,0,-1'
    return r
for n in (5,13,37):
    old=bp.FastTables.__init__
    def tiny(self,*args):
        old(self,*args)
        self.rows=2
    bp.FastTables.__init__=tiny
    a=late(n)
    for turn in (0,1):
        trial('6 0 -5 0 1',1,'3/2',a,n-1,-1,'shrink')
        trial('6 0 -5 0 1',1,'3/2',a+[a[-1]],None,-1,'shrink')
        a.reverse()
    bp.FastTables.__init__=old
print('geometry cases, each run with and without NumPy',sum(status.values()))
for key,val in sorted(status.items()): print(*key,val)
print('execution counts (shift, no-filter are subsets)',dict(paths))
# Distinct real roots, endpoint multiplicities, small random polynomials, exact sign comparison.
x=S.symbols('x')
hist=collections.Counter()
signs=0
for k in range(1200):
    deg=R.randint(1,8)
    co=[R.randint(-10,10) for _ in range(deg)]+[R.choice([-7,-1,1,3])]
    f=S.Poly.from_list(co[::-1],x,domain=S.ZZ)
    if k%4==0:
        h=R.randint(-2,2)
        f=S.Poly((x-h)**R.randint(1,3)*(x+1)*(x*x-2)*(x-2)**2,x,domain=S.ZZ)
        co=list(map(int,f.all_coeffs()[::-1]))
    lo,hi=sorted(R.sample(range(-4,5),2))
    roots=int(f.sqf_part().count_roots(lo,hi))
    hist[roots]+=1
    try: alpha=bp.Alpha(co,F(lo),F(hi))
    except bp.Refuse as exc:
        assert roots!=1 and f'contains {roots} real roots' in exc.reason
        continue
    assert roots==1
    # Oracle uses exact rational endpoints of SymPy's continued-fraction isolation.
    (bounds,_) ,=f.sqf_part().intervals(inf=lo,sup=hi,eps=S.Rational(1,10**60))
    u,v=bounds
    for _ in range(5):
        p=[R.randint(-10,10) for _ in range(R.randint(1,10))]
        g=S.Poly.from_list(p[::-1],x,domain=S.ZZ)
        if f.gcd(g).count_roots(lo,hi):
            expected=0
        else:
            assert not g.count_roots(u,v)
            expected=int(S.sign(g.eval(u)))
        assert alpha.sign(p)==expected,(co,p,u,v,expected)
        signs+=1
    assert alpha.sign(co)==0
    signs+=1
print('Sturm instances',sum(hist.values()),'by roots',sorted(hist.items()),'exact signs',signs)
print('PASS')
