"""Check multiplication, sampling and extremal pencils exactly in small extensions."""
from random import Random
from itertools import product
import json


def field(p, relation):
    # Polynomial basis. relation gives the lower coefficients of X^d.
    d = len(relation)
    el = list(product(range(p), repeat=d))
    el.sort(key=lambda v: sum(x*p**i for i,x in enumerate(v)))
    encode = lambda v: sum((x%p)*p**i for i,x in enumerate(v[:d]))
    def multiply(u,v):
        a = [0]*(2*d-1)
        for i,x in enumerate(u):
            for j,y in enumerate(v):
                a[i+j] += x*y
        for i in range(2*d-2,d-1,-1):
            for j,z in enumerate(relation):
                a[i-d+j] += a[i]*z
        return encode(a)
    add = [[encode([x-y for x,y in zip(u,v)]) for v in el] for u in el]
    mul = [[multiply(u,v) for v in el] for u in el]
    assert all(1 in row for row in mul[1:])
    return add,mul


def check(p,rel,q):
    rng = Random(2000+p+q)
    sub,mul = field(p,rel)
    k = len(mul)
    def power(a,d):
        v=1
        for _ in range(d):
            v=mul[v][a]
        return v
    def rank(A):
        a = [row[:] for row in A]
        r = 0
        for j in range(len(a[0])):
            i = next((i for i in range(r,len(a)) if a[i][j]),None)
            if i is None:
                continue
            a[i],a[r] = a[r],a[i]
            u = mul[a[r][j]].index(1)
            for i in range(r+1,len(a)):
                c = mul[u][a[i][j]]
                a[i] = [sub[x][mul[c][y]] for x,y in zip(a[i],a[r])]
            r += 1
        return r
    checks = 0
    # T(s)=sB-F0-s^q F1. Inputs have degree below L.
    for trial in range(18):
        r = rng.randrange(1,5)
        B,F,G = [[[rng.randrange(k) for _ in range(r)] for _ in range(r)]
                 for _ in range(3)]
        if trial%3==0:
            B[-1] = [0]*r
        def evaluate(s):
            return [[sub[sub[mul[s][B[i][j]]][F[i][j]]][mul[power(s,q)][G[i][j]]]
                     for j in range(r)] for i in range(r)]
        def coeff(m,i,j):
            if m==1:
                return B[i][j]
            if m==0:
                return sub[0][F[i][j]]
            return sub[0][G[i][j]] if m==q else 0
        for L in [q,2*q, k-q]:
            assert L+q<=k
            A = [[coeff(a-b,i,j) for b in range(L) for j in range(r)]
                  for a in range(L+q) for i in range(r)]
            sample = rng.sample(range(k),L+q)
            lhs = (L-L//q)*rank(B)
            assert lhs <= rank(A) <= sum(rank(evaluate(s)) for s in sample)
            checks+=1
    for t in range(k):
        # Multiplication by a formal q-th root on the basis 1,...,u^(q-1).
        D = [[sub[t if i==j else 0][1 if i==j+1 else
              (power(t,q) if i==0 and j==q-1 else 0)] for j in range(q)] for i in range(q)]
        assert rank(D)==q-1
    return dict(characteristic=p, q=q, cardinality=k, sample_checks=checks, sharp_ranks=k)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    cases=[(2,[1,1,0,0],2),(2,[1,1,0,0],4),(3,[1,1,0],3),(5,[2,0],5)]
    print(json.dumps([check(*t) for t in cases],indent=2))
