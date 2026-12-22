"""Exact alternating collisions and separating probes. No sampling in the identities."""
from itertools import permutations,product,combinations_with_replacement,combinations
from math import prod,comb,factorial
from collections import Counter
from random import Random
import json

def check(b):
    if not b:raise ArithmeticError('failed test')
def parity(p):
    return (-1)**sum(x>y for j,x in enumerate(p) for y in p[j+1:])
def orbit(blocks,r):
    """Values in each block are distinct bit masks of the rows using a vertex."""
    out=Counter()
    for parts in product(*(list(permutations(b)) for b in blocks)):
        slots=sum(parts,())
        rows=tuple(sorted(tuple(i for i,m in enumerate(slots) if m>>j&1) for j in range(r)))
        out[rows]+=prod(parity(P) for P in parts)
    norms=set(map(abs,out.values()))
    check(len(norms)==1 and 0 not in norms)
    return {e:v//next(iter(norms)) for e,v in out.items()}
def power(k):return 2*(k-k%2)
def phi(A,z,t):
    k=len(A);u=sum(z[i] for i in A)
    return ((u if k%2==0 else 1)*prod(u-(k-2*j)*t for j in range(1,k)))**2
def compare(relation,probes,p=None):
    D={A:sum(c*(phi(A,z,t) if p is None else sum(z[j] for j in A)**p)
             for z,t,c in probes) for A in set().union(*relation)}
    return [sum(prod(D[A] for A in rows) for rows,a in relation.items() if a==sign)
            for sign in [1,-1]]
def trials(R,rng,n,c):
    args=[([rng.randrange(-3,4) for _ in range(n)],rng.randrange(-2,3),rng.randrange(1,5)) for i in range(c)]
    return args,compare(R,args)
def witness(R,n,c,rng):
    for _ in range(50):
        a,v=trials(R,rng,n,c)
        if v[0]!=v[1]:return dict(probes=a,results=list(map(str,v)))
    raise RuntimeError('no distinction')
def tests():
    rng=Random(122205)
    cases=[(2,3,[(0,1,2,3),(0,1,2)],1),
           (3,3,[(0,1,2,3,4,5,6)],2),
           (3,4,[tuple(range(8))],1)]
    records=[]
    for r,k,blocks,c in cases:
        R=orbit(blocks,r);n=sum(map(len,blocks))
        check(all(len(A)==k for rows in R for A in rows))
        check(sum(R.values())==0)
        for j in range(1,c+1):
            for _ in range(16):
                args,v=trials(R,rng,n,j)
                check(v[0]==v[1])
        rec=dict(order=r,k=k,n=n,per_side=len(R)//2,indistinguishable_through=c,
                 tests=c*16,separation=witness(R,n,c+1,rng))
        if r==2:
            check(len(R)==72)
            a=[([i+1 for i in range(n)],0,1)]
            v=compare(R,a,5)
            check(v[0]!=v[1])
            rec['fifth_powers']=v
        records.append(rec)
    return records

if __name__=='__main__':print(json.dumps(tests(),indent=2))
