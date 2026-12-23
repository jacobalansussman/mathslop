"""Labeled and permutation-invariant tensor ranks from exact recurrences."""
from math import comb
from itertools import product, combinations_with_replacement
import json


def budget(a,p,ds):
    total=0
    i=0
    while a:
        total+=(a%p)*p**(i+ds[min(i,len(ds)-1)])
        a//=p
        i+=1
    return total


def inverse_euler(counts):
    # Remove each allowed part when its first positive coefficient occurs.
    c=counts[:]
    answer=[]
    for v in range(1,len(c)):
        if not c[v]:continue
        assert c[v]==1
        answer.append(v)
        for j in range(len(c)-1,v-1,-1):
            c[j]-=c[j-v]
    assert c==[1]+[0]*(len(c)-1)
    return answer


def ranks(p,ds,D=512):
    cost=[budget(i,p,ds) for i in range(D+1)]
    allowed=[v for v in cost[1:] if v<=D]
    P=[1]+[0]*D
    for v in allowed:
        for k in range(v,D+1):
            P[k]+=P[k-v]
    assert inverse_euler(P)==allowed
    A=[1]+[0]*64
    points=[]
    for m in range(1,65):
        A=[sum(A[k-v] for v in [0]+allowed if v<=k) for k in range(65)]
        if m in [1,2,3,4,8,16,32,64]:
            h=sum(A[:m+1])
            q=sum(P[:m+1])
            if ds==[0]:assert h==comb(2*m,m)
            if m<=5:
                assert h==sum(sum(cost[a] for a in xs)<=m for xs in product(range(m+1),repeat=m))
            if m<=8:
                assert q==sum(sum(cost[a] for a in xs)<=m for xs in
                              combinations_with_replacement(range(m+1),m))
            points.append(dict(m=m,labeled=h,symmetric=q))
    return dict(p=p,offsets_extended_by_last=ds,initial_allowed=allowed[:12],
                inverse_euler_verified_through=D,ranks=points,
                symmetric_512=sum(P))


if __name__=="__main__":
    print(json.dumps([ranks(p,d) for p,d in [(2,[0]),(2,[0,1]),(2,[0,0,1]),
                          (2,[0,1,2]),(3,[0,1]),(5,[0,1])]],indent=2))
