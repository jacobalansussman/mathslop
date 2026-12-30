"""Audit an explicit finite weighted prime tree by trial division and integer products."""
import json
from math import gcd, prod, isqrt
from pathlib import Path
from collections import Counter, deque

def check():
    raw=json.loads(Path(__file__).with_name("witness.json").read_text())
    a={int(p):e for p,e in raw.items()}
    assert a[13]==1 and all(e>=1 and (p==13 or e%2==0) for p,e in a.items())
    for p in a:
        assert p>=7 and p%2==1 and all(p%d for d in range(3,isqrt(p)+1,2))
        assert ((p-1)&(p-2))!=0
    adj={p:set() for p in a}
    copies=Counter()
    outside={}
    two=0
    edges=0
    n=prod(p**e for p,e in a.items())
    sigma=1
    for p,e in a.items():
        val=sum(p**i for i in range(e+1))
        sigma*=val
        while val%2==0:
            two+=1
            val//=2
        for q in a:
            if val%q==0:
                assert q!=p and p not in adj[q]
                adj[p].add(q)
                adj[q].add(p)
                edges+=1
                while val%q==0:
                    copies[q]+=1
                    val//=q
        assert val==1 or val==sum(p**i for i in range(e+1))
        outside[p]=val
    assert two==1 and edges==len(a)-1
    depth={13:0}
    todo=deque([13])
    while todo:
        p=todo.popleft()
        for q in adj[p]:
            if q not in depth:
                depth[q]=depth[p]+1
                todo.append(q)
    assert set(depth)==set(a)
    assert all(copies[p]<=a[p] for p in a)
    assert all(copies[p]==a[p] and outside[p]==1 for p in a if depth[p]<=2)
    assert sigma<2*n and gcd(sigma,n)==prod(q**c for q,c in copies.items())
    assert sigma==2*prod(outside.values())*gcd(sigma,n)
    print("Tree vertices, edges, exact internal input counts",len(a),edges,
          sum(copies[p]==a[p] for p in a))
    print("Through radius two",sorted(p for p in a if depth[p]<=2))
    print("Rows exporting factors, abundancy times 10^9 rounded down",
          sum(v>1 for v in outside.values()),10**9*sigma//n)
    # Every simple root has exactly one bad lift and all the others give one copy.
    lifts=0
    for q in range(7,160):
        if any(q%i==0 for i in range(2,isqrt(q)+1)):
            continue
        for d in (3,5,7,11,13,17,19):
            if (q-1)%d:
                continue
            roots=[r for r in range(2,q) if pow(r,d,q)==1]
            assert len(roots)==d-1
            for r in roots:
                assert sum(pow(r+i*q,d,q*q)==1 for i in range(q))==1
                lifts+=q
    print("Residue lifts checked",lifts)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check()

