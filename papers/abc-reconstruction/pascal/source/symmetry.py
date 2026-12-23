"""Exact cycle-invariant and Pascal replication checks. Standard library.
The cycle computation uses elementary symmetric functions only.
"""
from collections import defaultdict
from math import comb
import json
from descent import partitions, primes, rank, projection, mul, coordinates


def invariants(D,p):
    # Insert all l-th roots of a formal parameter (l prime, l != p).
    # E(T) -> E(T)*(1-(-T)^l z), z = a^l.
    basis=list(partitions(D))
    rows=defaultdict(lambda:[0]*len(basis))
    for col,part in enumerate(basis):
        for l in primes(D):
            if l==p:
                continue
            terms={(0,()):1}
            for j in part:
                tmp=defaultdict(int)
                for (k,t),c in terms.items():
                    tmp[k,t+(j,)]+=c
                    if j>=l:
                        tt=tuple(sorted(t+(j-l,))) if j>l else t
                        tmp[k+1,tt]+=(-1)**(l-1)*c
                terms=tmp
            for (k,t),c in terms.items():
                if k:
                    rows[l,k,t][col]=c
    dim=len(basis)-rank(list(rows.values()),p)
    predicted=sum(all(a==1 or (a%p==0 and is_power(a,p)) for a in t) for t in basis)
    assert dim==predicted
    return dim


def is_power(a,p):
    while a%p==0:
        a//=p
    return a==1


def replication(D,p):
    # H(T) = 1 / E(-T) after the ghost projection. Compare coefficients
    # in the ordinary polynomial ring with no use of X^p = X.
    e,W=projection(D,p)
    h=[e[0]]
    for m in range(1,D+1):
        poly=defaultdict(int)
        for j in range(1,m+1):
            for a,u in mul(e[j],h[m-j],p).items():
                poly[a]+=(-1)**(j+1)*u
        h.append({a:u%p for a,u in poly.items() if u%p})
    for j in range(D+1):
        left=defaultdict(int)
        for a,u in h[j].items():
            if not a[0]:
                left[tuple(p*t for t in a[1:])+(0,)]+=u
        left={a:c%p for a,c in left.items() if c%p}
        right={} if j%p else {tuple(p*t for t in a):u for a,u in h[j//p].items()}
        assert left==right
    for r in range(D+2):
        t=coordinates(r,p,W)
        for j in range(D+1):
            val=sum(c*product_mod(a,t,p) for a,c in h[j].items())%p
            assert val==(comb(r+j-1,j)%p if r else int(j==0))
    # Entry test in the subalgebra where Xi has exponent a multiple of p^di.
    for ds in [[0]+[1]*(len(W)-1), list(range(len(W))),
               [0]+[2]*(len(W)-1)]:
        for s in range(max(ds)+1):
            first=next((j for j,f in enumerate(h)
                        if any(any(x*p**s % p**d for x,d in zip(a,ds)) for a in f)),None)
            assert first==next((w for w,d in zip(W,ds) if d>s),None)
    return {"p":p,"max_degree":D,"coefficients":len(h),"monomials":sum(map(len,h))}


def product_mod(a,t,p):
    out=1
    for i,x in zip(a,t):
        out=out*pow(x,i,p)%p
    return out


def binary_shift():
    # Binary first jump gives sigma(x,y)=(x+1,y+x^2).
    # H1=x, with H2 and H3 chosen by the trace construction.
    # Exact operation in F2[x,y] via a set of monomials.
    one={(0,0)}
    x={(1,0)}
    y={(0,1)}
    def mult(a,b):
        v=set()
        for i,j in a:
            for k,l in b:
                v^={(i+k,j+l)}
        return v
    def move(a):
        v=set()
        for i,j in a:
            z=one
            for _ in range(i):
                z=mult(z,x^one)
            for _ in range(j):
                z=mult(z,y^{(2,0)})
            v^=z
        return v
    h=[one,x]
    for j in (2,3):
        u=mult(x,y)
        g=move(h[-1])
        tr=set()
        v=set()
        s=set()
        for _ in range(4):
            v^=mult(u,s)
            s^=g
            tr^=u
            u,g=move(u),move(g)
        assert not s and tr==one
        h.append(v-one)
        assert move(h[j])^h[j]==move(h[j-1])
    # 2*(x,y)=(0,x^4) under the delayed law.
    left={(4*j,0) for i,j in h[2] if not i}
    assert left!={(2,0)}
    return dict(H=[sorted(f) for f in h],replication_error=sorted(left^{(2,0)}))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions")
    dims={p:[invariants(D,p) for D in range(1,13)] for p in (2,3,5,7,13)}
    reps=[replication(16,p) for p in (2,3,5,7)]
    print(json.dumps(dict(dimensions=dims,replication=reps,binary=binary_shift()),indent=2))
