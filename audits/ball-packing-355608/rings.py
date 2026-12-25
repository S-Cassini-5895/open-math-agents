"""Enumerate Coxeter matrices in the basis of the three unit mirror normals.
The union of all triangles incident to B_{k+1} is obtained from the
previous union by filling all three vertex stars of each triangle."""
import sys
from collections import Counter,deque
from functools import lru_cache
one=tuple(tuple(int(i==j and k==0) for j in range(3) for k in range(2)) for i in range(3))
@lru_cache(None)
def cross(g,i):
    # Right composition with mirror i negates column i, adds phi times old column i to the other columns.
    v=g[i]
    m=tuple(z for a,b in zip(v[::2],v[1::2]) for z in (b,a+b))
    return tuple(tuple(-x for x in v) if j==i else tuple(x+y for x,y in zip(col,m)) for j,col in enumerate(g))
def layers(upto):
    previous={one}
    for k in range(upto+1):
        patch=set(previous)
        for g in previous:
            for i,j in ([(0,1)] if not k else [(0,1),(0,2),(1,2)]):
                t=g
                for f in (i,j)*5:
                    t=cross(t,f)
                    patch.add(t)
                assert g==t
        seen={one:''}; todo=deque([one]); hist=Counter(); pairs=0
        with open(f'level{k}.txt','w') as out:
            while todo:
                t=todo.popleft()
                mask=0
                for i in range(3):
                    y=cross(t,i)
                    if y in patch:
                        mask|=1<<i
                        if y not in seen:
                            todo.append(y);seen[y]=seen[t]+str(i)
                print(seen[t] or '-',mask,file=out)
                hist[mask.bit_count()]+=1
                pairs+=mask.bit_count()
        assert set(seen)==patch and pairs%2==0
        stars=Counter()
        for t in patch:
            for i,j in ((0,1),(0,2),(1,2)):
                y=t; ring=[y]
                for f in ((i,j)*5)[:-1]:
                    y=cross(y,f);ring.append(y)
                if min(x for x in ring if x in patch)==t: stars[sum(x in patch for x in ring)]+=1
        print(k,'triangles',len(patch),'joins',pairs//2,'boundary edges',3*len(patch)-pairs,'word length',max(map(len,seen.values())),'degree',sorted(hist.items()),'stars',sorted(stars.items()),flush=True)
        previous=patch
if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=2 or sys.argv[1] not in '012345' or len(sys.argv[1])!=1:
        sys.exit('Usage: python3 rings.py K (0 through 5, assertions required)')
    layers(int(sys.argv[1]))
