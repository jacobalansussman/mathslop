"""Reproducible finite checks for Gaps.md. Python >=3.10 without -O.
All checks are integer or rational. No floating-point log comparisons.
The variance identity uses arbitrary exact scores instead of log primes.
These tests verify finite ingredients and cannot prove the theorems.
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


stats = Counter()

def allocation(a, rev=False):
    primes = sorted(a, reverse=rev)
    m = Counter()
    c = Counter()
    d = Counter()
    loss = {}
    n = prod(p**a[p] for p in a)
    s = {p:geometric(p,a[p]+1) for p in a}
    for p in primes:
        left = s[p]
        for q in primes:
            copies = min(val(left,q), a[q]-c[q])
            if copies:
                assert p != q
                m[p,q] = copies
                c[q] += copies
                d[p] += copies
                left //= q**copies
        loss[p] = left
    common = gcd(n,prod(s.values()))
    U = prod(loss.values())
    assert prod(q**c[q] for q in a) == common
    assert U*common == prod(s.values())
    assert n//common == prod(q**(a[q]-c[q]) for q in a) <= U
    return m,c,d,s,loss,n,U

def check_variance(a,m,c,d,score):
    # score substitutes for log p in the expansion on the full matrix.
    xi = {p: Q(3,2) if a[p]==2 and d[p]==3 else Q(1) for p in a}
    z = {p: Q(score[p])/xi[p] for p in a}
    lhs = sum(w*xi[q]*(z[p]-z[q])**2 for (p,q),w in m.items())
    rhs = sum(c[q]*xi[q]*z[q]**2 for q in a)
    rhs += sum(w*(xi[q]*z[p]**2-2*z[p]*score[q]) for (p,q),w in m.items())
    assert lhs == rhs
    stats["variance"] += 1
    stats["nonunit labels"] += sum(x!=1 for x in xi.values())

def check_one(a,rev):
    stats["allocations"] += 1
    if not a:
        assert allocation(a)[-1]==1
        return
    m,c,d,s,loss,N,U = allocation(a,rev)
    P = max(a)
    M = max(2,max(a.values()))
    Delta = sum(max(a[p]-d[p],0) for p in a)
    assert sum(max(d[p]-a[p],0) for p in a)<=Delta
    for p in a:
        if loss[p]==1 and d[p]<a[p]:
            assert p**M < P**(M-1)
    # (8) rounded outwards via ln x <= bit_length(x).
    gap2 = sum(w*(p-q)**2 for (p,q),w in m.items())
    assert gap2 <= 2*P*P*((2*P).bit_length()*Delta+U.bit_length())
    gaps = {}
    orders = {}
    deep = {}
    for (p,q),w in m.items():
        stats["copies"] += w
        stats["repeated pairs"] += (w>1)
        u = p-q
        assert u and u%2==0
        j = a[p]
        gaps.setdefault((u,j),set()).add(q)
        r = order(p,q)
        assert (j+1)%r==0 and (q-1)%r==0
        e = max(0,w-val(j+1,q))
        assert e<=val(pow(p,r)-1,q)==val(pow(p,q-1)-1,q)
        stats["length reductions"] += (e<w)
        orders.setdefault((p,r),[]).append((q,e))
        if e:
            deep.setdefault(q,[]).append((p,e))
        A = (pow(p,j+1)-1)//(q**w)
        assert A>=p-1 and q**w*A+1==p**(j+1)
    for (u,j),qs in gaps.items():
        g = abs(geometric(u,j+1))
        assert 0<g<=(2*P)**j and g%prod(qs)==0
        stats["shared differences"] += len(qs)>1
    for (p,r),pairs in orders.items():
        assert len(pairs)<=P//r
        assert (pow(p,r)-1)%prod(q**e for q,e in pairs)==0
    for q,pairs in deep.items():
        for f in {e for _,e in pairs}:
            eligible = [p for p,e in pairs if e>=f]
            products = {1}
            for p in eligible:
                products |= {x*p for x in products if x*p<q**f}
            assert len(products)<=q-1
            assert all(pow(x,q-1,q**f)==1 for x in products)
    check_variance(a,m,c,d,{p:p.bit_length() for p in a})
    for cap in (2,4):
        T = {p for p in a if a[p]>cap}
        z = {p:v for p,v in a.items() if p not in T}
        _,_,_,_,_,Z,Uz = allocation(z,rev)
        assert Uz <= U*(N//Z)
        high = {p:a[p] for p in T}
        _,_,_,_,_,_,Ut = allocation(high,rev)
        beta = prod(s[p] for p in T)//prod(q**w for (p,q),w in m.items()
                                           if p in T and q in T)
        assert beta%Ut==0
        assert beta==prod(loss[p] for p in T)*prod(q**w for (p,q),w in m.items()
                                                     if p in T and q not in T)
        assert beta<=U*prod(q**w for (p,q),w in m.items() if p in T and q not in T)
        stats["cut copies"] += sum(w for (p,q),w in m.items() if p in T and q not in T)

def check_links():
    links = {}
    for p in range(5,10000,6):
        if factors(p)!=Counter({p:1}):
            continue
        values = factors(geometric(p,3))
        for q in values:
            assert q%3==1
        if sum(values.values())<=2:
            q = max(values)
            assert q>p and q not in links
            links[q]=p
        if sum(values.values())==3 and p<2500:
            check_one({p:2, **{q:4 for q in values}},False)
    stats["distinct largest links"]=len(links)
    # Parity test on the complete output of small quartic rows.
    for q in range(7,750,6):
        if factors(q)!=Counter({q:1}):
            continue
        values = factors(geometric(q,5))
        assert all(p==5 or p%5==1 for p in values)
        if all(p%3==2 for p in values):
            assert sum(values.values())%2==1
            stats["quartic parity"] += 1

def check_discrepancy():
    # Substitute weight bit_length(q)^2 for log q. The labelled entries
    # and the two-sided norm estimate are then exact rational quantities.
    for n in range(3,5002,2):
        a = factors(n)
        S = prod(geometric(p,b+1) for p,b in a.items())
        c = factors(S)
        def height(m):
            return sum(p.bit_length()**2*b for p,b in factors(m).items())
        z = []
        for p in sorted(a.keys()|c.keys()):
            for j in range(1,1+max(a[p],c[p])):
                z.append(p.bit_length()*(int(j<=a[p])-int(j<=c[p])))
        G = gcd(n,S)
        norm2 = sum(x*x for x in z)
        assert norm2==height(S//G)+height(n//G)
        assert norm2==2*height(S//G)-(height(S)-height(n))
        # Test matrix with off-diagonal entries (-1)^(i+j)/(2k).
        k = len(z)
        correction = sum((-1)**j * v for j,v in enumerate(z))**2 - norm2
        E = norm2+Q(correction,2*k)
        eps = Q(k-1,2*k)
        assert (1-eps)*norm2<=E<=(1+eps)*norm2
        stats["labelled matrices"] += 1

def check_thresholds():
    c0 = Q(3)/(Q(16,25)+Q(4,3))
    assert c0 == Q(225,148)
    assert 3-Q(11,6)*c0>0
    for j in range(1000):
        C = c0-(c0-Q(3,2))*Q(1,2**j)
        s = (Q(16,25)*C+3-Q(4,3)*C)/2
        delta = (Q(2,3)*C-1+(1-s)/2)/2
        assert Q(1,2)<s<1 and 2*s>C
        assert 4*(2*C-2*s)<9*s/2<5*s
        assert delta>0 and s+2*delta<1 and Q(2,3)*C-delta<1
        stats["cutoffs"] += 1
    for b in range(1,101):
        for a3 in range(2*b+1):
            a2 = 3*b//2-a3
            if 3*b==2*(a2+a3) and 4*b==2*a2+3*a3:
                assert a3==b==2*a2
                assert Q(3,2)*2+1==4
                stats["limiting patterns"] += 1

if __name__=="__main__":
    rng = Random(141239)
    pool = [p for p in range(3,160,2) if factors(p)==Counter({p:1})]
    cases = [{}, {3:4, 11:2, 7:4, 19:2}, {3:2,13:2,61:2,97:4},
             {3:6,5:8,7:2,13:2,19:2,31:4,37:2,43:2,73:2},
             {p:2 for p in pool}, {p:4 for p in pool}]
    for j in range(800):
        choices = ((2,4),(1,2,3,4,5,6,8,10,11,12,18,26),(2,2,2,4,6,8))[j%3]
        cases.append({p:rng.choice(choices) for p in rng.sample(pool,rng.randint(1,23))})
    for a in cases:
        for reverse in (False,True):
            check_one(a,reverse)
    check_links()
    check_discrepancy()
    check_thresholds()
    print(dict(sorted(stats.items())))
    assert all(count>0 for count in stats.values())
    print("All finite checks passed.")
