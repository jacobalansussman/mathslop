"""Finite checks for VisitBounds.md, Python 3.10+ without -O.
Orders and valuations are exact. The flow argument holds for arbitrary
positive weights per prime and any strict ordering. Integer weights are
used in place of log primes to test the recurrence and geometric sum in Section 2 with exact fractions.
No claim that these tests prove the asymptotics or verify external inputs.
"""
from fractions import Fraction as Q
from random import Random
from collections import Counter
from functools import lru_cache
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Use Python without -O")

@lru_cache(None)
def factors(n):
    assert n > 0
    f = Counter()
    p = 2
    while p*p <= n:
        while n % p == 0:
            f[p] += 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        f[n] += 1
    return f

def val(n,p):
    assert n > 0
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v

@lru_cache(None)
def order(x,q):
    assert x % q
    return next(j for j in range(1,q) if pow(x,j,q) == 1)

def geometric(x,n):
    return (pow(x,n)-1)//(x-1)


def make_graph(a,reverse):
    primes = sorted(a,reverse=reverse)
    sums = {x:geometric(x,a[x]+1) for x in primes}
    U = prod(sums.values())
    N = prod(x**a[x] for x in primes)
    U //= gcd(U,N)
    out = set()
    orders = {}
    used = 1
    for q in primes:
        spare = a[q]
        for p in primes:
            v = min(spare,val(sums[p],q))
            if v:
                assert p!=q
                r = order(p,q)
                assert (a[p]+1)%r == (q-1)%r == 0
                out.add((p,q))
                orders[p,q] = r
                spare -= v
                used *= q**v
        assert sum(y==q for _,y in out)<=a[q]
    assert used*U==prod(sums.values())
    return out,orders

def descend(a,arrows,w,cut,step,z):
    # Only the first source may exceed cut. At every extension,
    # require a strict fall by a factor exceeding step.
    h = {p: a[p]*w[p] for p in a}
    H = sum(h.values())
    tail = sum(h[p] for p in a if p>cut)
    adj = {p:[q for x,q in arrows if x==p] for p in a}
    deficit = sum(max(0,z*h[p]-sum(w[q] for q in adj[p])) for p in a)
    bad = sum(Q(w[p]*w[q],h[p]) for x,p in arrows if p<=cut
              for q in adj[p] if p<=step*q)
    E = deficit+bad
    curr = {(x,p):Q(w[p]) for x,p in arrows if p<=cut}
    F0 = sum(curr.values())
    assert F0>=z*H-E-tail
    j = joins = 0
    while curr:
        F = sum(curr.values())
        nxt = Counter()
        arrivals = Counter()
        loss = Q(0)
        for (x,p),value in curr.items():
            assert 0<value<=w[p] and p<=cut
            arrivals[p] += value
            for q in adj[p]:
                share = value*w[q]/h[p]
                if p<=step*q:
                    loss += share
                else:
                    joins += ((p,q) in nxt)
                    nxt[p,q] += share
        assert loss<=bad
        assert all(arrivals[p]<=h[p] for p in a)
        assert sum(nxt.values())>=z*F-E
        curr = nxt
        j += 1
        assert j<=len(a)
    assert z**(j+1)*H <= z**j*tail + sum(z**i for i in range(j+1))*E
    return j,joins

def check():
    rng = Random(12861)
    primes = [p for p in range(3,94,2) if factors(p)=={p:1}]
    tests = merges = longest = cycles = 0
    for i in range(420):
        a = {p:rng.choice([2,4,6,8,10,12,14,18,20,26,34,44,62]) for p in primes}
        a[rng.choice(primes)] = rng.choice([1,5,9,13])
        for rev in (True,False):
            arrows,r = make_graph(a,rev)
            cycles += sum((p,x) in arrows for x,p in arrows)
            for z in [Q(1,2),Q(1,10),Q(3,4)]:
                w = {p:rng.randrange(1,41) for p in a}
                cut = rng.choice(primes[len(primes)//2:])
                step = rng.choice([Q(1),Q(5,4),Q(2)])
                j,m = descend(a,arrows,w,cut,step,z)
                longest = max(longest,j)
                tests += 1
                merges += m
    assert merges and cycles and longest>=3
    print("exact descent trials, merged extensions, longest run:",tests,merges,longest)


def positive(x):
    return max(0,x)

def stationary_graph(n,rng):
    # Synthetic balanced stationary flows. Vertex 0 supplies the
    # exceptional correction. Integer equality tests use rational data.
    V = range(n)
    r = [Q(1)]+[Q(rng.randint(12,16),10) for i in range(n-1)]
    r[2] = r[1]
    F = {}
    for i in V:
        for j in range(i+1,n):
            F[i,j] = F[j,i] = 30*n if i==0 else rng.randrange(5)
    total = sum(F.values())
    M = {(i,j):Q(w,total)/r[i] for (i,j),w in F.items() if w}
    h = [sum(M[i,j] for j in V if (i,j) in M) for i in V]
    b = [sum(M[j,i] for j in V if (j,i) in M)-h[i] for i in V]
    B = -2*b[0]
    b[0] += B
    assert 0<B==sum(b)
    assert all(0<b[i]<=h[i] for i in V)
    assert sum(h[i]*r[i] for i in V)==1
    assert all(sum(r[j]*M[j,i] for j in V if (j,i) in M)==h[i]*r[i] for i in V)
    return V,M,h,r,b,B

def integral_tests():
    rng = Random(1220)
    thresholds = subsets = 0
    for it in range(48):
        V,M,h,r,b,B = stationary_graph(rng.randint(4,8),rng)
        def boundary(U):
            return B*(0 in U)+sum(m for (i,j),m in M.items() if i not in U and j in U)
        for t in set(r+[Q(1,2),Q(3,2),Q(2)]):
            g = [min(t,x) for x in r]
            Z = sum(h[i]*g[i] for i in V)
            cuts = sorted({Q(0),*g,t})
            levels = []
            for a,y in zip(cuts,cuts[1:]):
                u = (a+y)/2
                U = {i for i in V if r[i]>u}
                gap = sum(m*abs(r[i]-u) for (i,j),m in M.items() if (i in U)!=(j in U))
                assert gap==u*(sum(b[i] for i in U)-B*(0 in U))
                levels.append((y-a,U))
            D = sum(b[i]*g[i] for i in V)-B*g[0]
            A = sum(m*positive(g[j]-g[i]) for (i,j),m in M.items())
            assert 0<=D<=min(Z,B*(t-g[0]))
            assert sum(m*(g[j]-g[i])**2/(2*max(g[i],g[j])) for (i,j),m in M.items())<=D
            assert (2*A-D)**2<=2*D*(Z+A)
            assert 2*(A-D)**2<=D*Z
            integ = sum(width*boundary(U) for width,U in levels)
            assert integ==B*g[0]+A
            assert 2*positive(integ-B*t)**2<=B*t*Z
            tv = sum(positive(sum(g[i]*M[i,j] for i in V if (i,j) in M)-h[j]*g[j]) for j in V)
            assert tv<=B*t
            thresholds += 1
            for mask in [0,2**len(V)-1]+[rng.randrange(2**len(V)) for _ in range(16)]:
                F = {i for i in V if mask>>i&1}
                mass = sum(h[i]*g[i] for i in F)
                inward = sum(m*g[i] for (i,j),m in M.items() if i not in F and j in F)
                outward = sum(m*g[i] for (i,j),m in M.items() if i in F and j not in F)
                assert abs(inward-outward)<=tv
                assert inward<=Z-mass
                assert sum(width*sum(h[i] for i in F&U) for width,U in levels)==mass
                assert sum(width*boundary(F&U) for width,U in levels)<=inward+integ
                subsets += 1
    print("density caps, cut integrals for subsets:",thresholds,subsets)

if __name__=="__main__":
    check()
    integral_tests()
