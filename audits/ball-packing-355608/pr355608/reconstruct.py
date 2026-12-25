"""Reverse engineer the submitted patch using only exact integer operations.
Identify each new atom by its 96-element set. Indices of absent caps direct
the traversal. Verify all geometry again by equality of the reconstructed set.
"""
from itertools import permutations,product
from collections import Counter,deque
from pathlib import Path
import sys
# a+b*phi, phi^2=phi+1. The stored last coordinate is v5/theta.
def decode(row):
    out=[]
    for i,col in enumerate(row.split()):
        c=list(map(int,col.split(',')))
        c+=[0]*(4-len(c))
        h=int(i==4)
        assert c[1-h]==c[3-h]==0
        out.append((c[h]+2*c[h+2],c[h+2]))
    return tuple(out)
def scale(s,w):
    return (s*w[0],s*w[1])
def timesphi(w):
    a,b=w
    return (b,a+b)
def reflect(v,p):
    # p=twice a pole, q=p/2, H=(q,phi/theta).
    # <H,H> = 1/theta^2. k=2<v,H>, theta^2=2+phi.
    a,b=timesphi(v[4])
    u=sum(s*z[0] for s,z in zip(p,v))-2*a
    w=sum(s*z[1] for s,z in zip(p,v))-2*b
    m,n=2*u+w,u+3*w
    assert all((s*m)%2==(s*n)%2==0 for s in p)
    return tuple((a-s*m//2,b-s*n//2) for (a,b),s in zip(v,p))+((v[4][0]-w,v[4][1]-u-w),)
def apply(v,word):
    for face in reversed(word):
        v=reflect(v,face)
    return v
data=Path(sys.argv[1]).read_text().splitlines()[3:]
given={decode(x):i for i,x in enumerate(data)}
assert len(given)==len(data)
poles=list(product((-1,1),repeat=4))+[tuple(s*int(i==j) for i in range(4)) for s in (-2,2) for j in range(4)]
caps=[tuple((0,z) for z in p)+((0,1),) for p in poles]
base=[(1,1),(0,1),(1,0),(0,0)]
def atom(parity):
    for perm in permutations(range(4)):
        if sum(i>j for k,i in enumerate(perm) for j in perm[k+1:])%2==parity:
            for signs in product((-1,1),repeat=3):
                yield tuple(scale(signs[i] if i!=3 else 1,base[i]) for i in perm)+((0,1),)
parts=[list(atom(j)) for j in (0,1)]
A,=[a for a in parts if set(a)<=given.keys()]
assert len(set(A))==96 and len(set(caps))==24
queue=deque([((),None)])
patch={}
covered=set()
outside=[]
graph={}
while queue:
    word,parent=queue.popleft()
    cells=frozenset(apply(v,word) for v in A)
    assert len(cells)==96 and cells<=given.keys()
    first=cells not in patch
    idx=patch.setdefault(cells,len(patch))
    if first: graph[idx]=set()
    if parent is not None:
        graph[parent].add(idx)
        graph[idx].add(parent)
    if not first: continue
    covered.update(cells)
    assert idx<1000
    for p,v in zip(poles,caps):
        cap=apply(v,word)
        if cap in given:
            outside.append(cap)
        else:
            queue.append((word+(p,),idx))
shared=set.intersection(*(set(c) for c in patch))
assert not covered.intersection(outside) and covered.union(outside)==given.keys()
assert len(set(outside))==len(outside)
print('atoms',len(patch),'shared indices',[given[x] for x in shared])
print('atom union',len(covered),'distinct exposed caps',len(outside),'total',len(given))
print('joins',sum(map(len,graph.values()))//2,'neighbors',sorted(Counter(map(len,graph.values())).items()))
assert len(outside)+sum(map(len,graph.values()))==24*len(patch)
rings=[]
def walk(path):
    for b in graph[path[-1]]:
        if b==path[0] and len(path)>2:
            assert len(path)==10
            if path[1]<path[-1]: rings.append(path)
        elif b>path[0] and b not in path and len(path)<10:
            walk(path+[b])
for j in graph: walk([j])
print('distinct 10-cycles',len(rings),'atoms on at least one',len(set().union(*rings)))
assert len(rings)==35 and len(patch)==len(set().union(*rings))==245 and len(shared)==1
