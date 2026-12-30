"""Finite checks for Descent.md, Python 3.10+ without -O.
Orders and valuations are exact. The flow argument holds for arbitrary
positive weights per prime and any strict ordering. Integer weights are
used in place of log primes to test (10) and (11) with exact fractions.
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

def count_paths(arrows,r):
    total = 0
    for x,p in arrows:
        for y,q in arrows:
            if p!=y:
                continue
            total += 1
            d,e = r[x,p],r[p,q]
            assert p == 1+d*((p-1)//d)
            assert pow(p,e,q)==1
            if d%q==0:
                assert e==1
            if e>1 and (p-1)//d<q:
                progression = [(1+d*j)%q for j in range(1,1+(p-1)//d)]
                assert len(progression)==len(set(progression))
                group = {pow(p,j,q) for j in range(e)}
                assert p%q in group.intersection(progression)
                assert len(group)==e
    return total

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
    assert z**(j+1)*H <= z**j*tail + (j+1)*E
    return j,joins

def check():
    rng = Random(12861)
    primes = [p for p in range(3,94,2) if factors(p)=={p:1}]
    tests = paths = merges = longest = cycles = 0
    for i in range(420):
        a = {p:rng.choice([2,4,6,8,10,12,14,18,20,26,34,44,62]) for p in primes}
        a[rng.choice(primes)] = rng.choice([1,5,9,13])
        for rev in (True,False):
            arrows,r = make_graph(a,rev)
            paths += count_paths(arrows,r)
            cycles += sum((p,x) in arrows for x,p in arrows)
            for z in [Q(1,2),Q(1,10),Q(3,4)]:
                w = {p:rng.randrange(1,41) for p in a}
                cut = rng.choice(primes[len(primes)//2:])
                step = rng.choice([Q(1),Q(5,4),Q(2)])
                j,m = descend(a,arrows,w,cut,step,z)
                longest = max(longest,j)
                tests += 1
                merges += m
    assert paths and merges and cycles and longest>=3
    print("two-step paths checked, including returns:",paths,cycles)
    print("exact descent trials, merged extensions, longest run:",tests,merges,longest)

if __name__=="__main__":
    check()
