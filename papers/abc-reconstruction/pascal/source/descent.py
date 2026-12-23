"""Finite global descent checks. All field computations use exact residues.
Python 3.10+, standard library. Variables of the source basis are e_1,...,e_D.
"""
from fractions import Fraction
from math import prod, comb
from itertools import product
from collections import defaultdict
import json


def partitions(D, start=1):
    yield ()
    for i in range(start,D+1):
        for t in partitions(D-i,i):
            yield (i,)+t


def primes(n):
    return [p for p in range(2,n+1) if all(p%j for j in range(2,p))]


def rank(rows,p):
    basis = {}
    for row in rows:
        v = [a%p for a in row]
        for i in range(len(v)):
            if not v[i]:
                continue
            if i in basis:
                c = v[i]
                v = [(a-c*b)%p for a,b in zip(v,basis[i])]
            else:
                c = pow(v[i],-1,p)
                basis[i] = [(a*c)%p for a in v]
                break
    return len(basis)


def mul(A,B,p=None):
    C = defaultdict(int)
    for a,x in A.items():
        for b,y in B.items():
            C[tuple(i+j for i,j in zip(a,b))] += x*y
    if p:
        C = {a:x%p for a,x in C.items() if x%p}
    return dict(C)


def projection(D,p):
    # Newton identities for elementary functions with specialized power sums.
    weights = [1]
    while weights[-1]*p<=D:
        weights.append(weights[-1]*p)
    zero = (0,)*len(weights)
    e = [{zero:Fraction(1)}]
    for j in range(1,D+1):
        poly = defaultdict(Fraction)
        for k in range(1,j+1):
            z = k
            while z%p == 0:
                z //= p
            y = k//z
            ghost = {tuple(y//w if u==w else 0 for u in weights):w
                     for w in weights if w<=y}
            for a,c in mul(e[j-k],ghost).items():
                poly[a] += Fraction((-1)**(k-1),j)*c
        e.append({a:x for a,x in poly.items() if x})
    assert all(c.denominator%p and sum(i*w for i,w in zip(a,weights))<=j
               for j,b in enumerate(e) for a,c in b.items())
    return [{a:(c.numerator*pow(c.denominator,-1,p))%p for a,c in poly.items()}
            for poly in e], weights


def coordinates(n,p,weights):
    # Integral coordinates of the sum of n copies of [1] from its ghosts.
    x = []
    for v in weights:
        r = n-sum(w*a**(v//w) for w,a in zip(weights,x))
        assert r%v == 0
        x.append(r//v)
    return [a%p for a in x]


def local(D, p, ds):
    e,W = projection(D,p)
    P = list(partitions(D))
    ds = (list(ds)+[ds[-1]]*len(W))[:len(W)]
    S = [p**d for d in ds]
    assert ds[0]==0 and ds==sorted(ds)
    weights = [a*b for a,b in zip(S,W)]
    v = []
    for part in P:
        c = e[0]
        for j in part:
            c = mul(c,e[j],p)
        v.append(c)
    bad = {a for f in v for a,x in f.items() if x%p and
           any(i%k for i,k in zip(a,S))}
    constraints = [[f.get(a,0) for f in v] for a in sorted(bad)]
    diag = [[prod(comb(n,j) for j in part) for part in P] for n in range(D+1)]
    for n,row in enumerate(diag):
        t = coordinates(n,p,W)
        assert all((sum(c*prod(pow(x,i,p) for x,i in zip(t,a))
                        for a,c in f.items())-y)%p==0 for f,y in zip(v,row))
    # rank of diagonal on the kernel of all forbidden coefficient equations
    h = rank(constraints+diag,p)-rank(constraints,p)
    predicted = sum(sum(x*y for x,y in zip(a,weights))<=D
                    for a in product(range(p),repeat=len(W)))
    assert h==predicted
    indices = [P.index(t) for t in [()]+[(j,) for j in range(1,D+1)]]
    fixed = len(indices)-rank([[r[i] for i in indices] for r in constraints],p)
    return dict(D=D,p=p,d=ds,full_source=len(P),passing=h,elementary_span=fixed)


def CRT_example():
    # Degree 5, first extra exponent at 2 and 3. Solve for each desired
    # basis vector in a common lift using modular row reduction.
    D=5
    P=list(partitions(D))
    free = [t for t in P if len(t)>=2]
    def newton(t):
        vals=[prod(comb(n,j) for j in t) for n in range(D+1)]
        a=[]
        while vals:
            a.append(vals[0])
            vals=[y-x for x,y in zip(vals,vals[1:])]
        return a
    def bare(j):
        return () if j==0 else (j,)
    kernel=[{t:1,**{bare(j):-c for j,c in enumerate(newton(t)) if c}} for t in free]
    def evaluate(v):
        return [sum(c*newton(t)[j] for t,c in v.items()) for j in range(D+1)]
    assert all(not any(evaluate(v)) for v in kernel)
    def project(p):
        e,W=projection(D,p)
        result={}
        for t in P:
            f=e[0]
            for j in t:
                f=mul(f,e[j],p)
            result[t]={a:x for a,x in f.items() if x%p and any(v%p for v in a[1:])}
        return result
    eqs={p:project(p) for p in (2,3)}
    def obstruction(p,v):
        z=defaultdict(int)
        for t,c in v.items():
            for a,x in eqs[p][t].items():
                z[a]+=x*c
        return {a:x%p for a,x in z.items() if x%p}
    def fix(p,v):
        basis={}
        for j,b in enumerate(kernel):
            z=obstruction(p,b)
            c=[int(k==j) for k in range(len(kernel))]
            while z:
                a=min(z)
                if a not in basis:
                    basis[a]=z,c
                    break
                y,d=basis[a]
                s=z[a]*pow(y[a],-1,p)%p
                z={u:(z.get(u,0)-s*y.get(u,0))%p for u in z.keys()|y.keys()
                   if (z.get(u,0)-s*y.get(u,0))%p}
                c=[(i-s*j)%p for i,j in zip(c,d)]
        z=obstruction(p,v)
        while z:
            a=min(z)
            if a not in basis:
                return False
            y,d=basis[a]
            s=z[a]*pow(y[a],-1,p)%p
            for b,c in zip(kernel,d):
                for t,x in b.items():
                    v[t]-=s*c*x*(3 if p==2 else 4)
            z=obstruction(p,v)
        return True
    lifts=[]
    for j in range(D+1):
        for m in (1,2,3,6):
            v=defaultdict(int,{bare(j):m})
            if all(fix(p,v) for p in (2,3)):
                assert not any(obstruction(p,v) for p in (2,3))
                assert evaluate(v)==[m*int(i==j) for i in range(D+1)]
                lifts.append(dict(j=j,m=m,terms={str(t):x for t,x in v.items() if x}))
                break
    assert [v["m"] for v in lifts]==[1,1,1,3,6,6]
    return lifts


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions")
    rows=[local(D,p,d) for D in range(2,11) for p in primes(D)
          for d in ((0,),(0,1),(0,0,1),(0,2),(0,1,2))]
    print(json.dumps(dict(cases=len(rows),strict=sum(
        r["passing"]>r["elementary_span"] for r in rows),
        sample=[r for r in rows if r["D"] in (4,5,10) and r["p"] in (2,3)
                and r["d"][1]==1],lifts=CRT_example()),indent=2))
