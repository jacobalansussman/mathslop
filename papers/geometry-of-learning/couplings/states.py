"""Recompute all residual score classes by contracting equality constraints."""
from itertools import product,combinations
from random import Random
from collections import Counter
from functools import lru_cache
from symmetry import check
import json

def tests():
    rng=Random(22108)
    count=levels=matches=peak=0
    for trial in range(12):
        n=7
        k=3+trial%2
        A=rng.sample(list(combinations(range(n),k)),7)
        terms={T:rng.choice([-2,-1,1,2]) for r in [1,2,3] for T in combinations(range(7),r) if rng.random()<0.18}
        @lru_cache(None)
        def components(T):
            blocks=[]
            for j in T:
                B=set(A[j])
                rest=[]
                for C in blocks:
                    if B&C:B|=C
                    else:rest.append(C)
                blocks=rest+[B]
            return blocks
        @lru_cache(None)
        def inner(u,v):
            if u>v:return inner(v,u)
            # Row restrictions for the two prefixes use separate pinned vertices.
            i=len(u)
            result=0
            for S,a in terms.items():
                for T,b in terms.items():
                    # Two disjoint copies of the prefix, one shared suffix.
                    ids=list(range(n+i))
                    def root(h):
                        while ids[h]!=h:h=ids[h]
                        return h
                    for U,off in ((S,0),(T,n)):
                        for C in components(U):
                            j=[x if x>=i else x+off for x in C]
                            for y in j[1:]:ids[root(y)]=root(j[0])
                    pins={}
                    for j in range(i):
                        pins.setdefault(root(j),set()).add(u[j])
                        pins.setdefault(root(j+n),set()).add(v[j])
                    if any(len(bits)>1 for bits in pins.values()):continue
                    free=len({root(x) for x in range(i,n)}-set(pins))
                    result+=a*b*(1<<free)
            return result
        def equal(u,v):return inner(u,u)+inner(v,v)==2*inner(u,v)
        vals=[]
        for bits in product((0,1),repeat=n):
            bad=[len({bits[i] for i in row})==1 for row in A]
            vals.append(sum(a for T,a in terms.items() if all(bad[j] for j in T)))
        hist=Counter(vals)
        S={():1}
        for i in range(n+1):
            m=1<<(n-i)
            W=len({tuple(vals[j:j+m]) for j in range(0,len(vals),m)})
            check(len(S)==W)
            peak=max(W,peak);levels+=1
            if i==n:break
            new=Counter()
            for u,c in S.items():
                for h in (0,1):
                    w=u+(h,)
                    for v in new:
                        if equal(w,v):
                            new[v]+=c;matches+=1
                            break
                    else:new[w]=c
            S=new
        got=Counter()
        for u,c in S.items():
            got[vals[int(''.join(map(str,u)),2)]]+=c
        check(got==hist)
        count+=1
    return dict(tasks=count,layer_widths=levels,merges=matches,peak=peak,assignments=2**7*count)
if __name__=='__main__':print(json.dumps(tests(),indent=2))
