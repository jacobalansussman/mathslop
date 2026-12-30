"""Finite checks for Overlap.md. Use Python 3.10+ without -O."""
from collections import Counter, defaultdict
from itertools import product
from math import gcd, lcm, prod
from random import Random

stats = Counter()


def factors(n):
    out = Counter()
    d = 2
    while d*d <= n:
        while n%d == 0:
            out[d] += 1
            n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        out[n] += 1
    return out


def assign(a, rows, X, reverse):
    labels = list(a)[::(-1 if reverse else 1)]
    n = prod(p**a[p] for p in labels)
    total = prod(rows.values())
    M = lcm(*rows.values())
    r = dict(rows)
    dest = defaultdict(list)
    e = {}
    for q in labels:
        vals = {}
        for p in labels:
            v, t = 0, rows[p]
            while t % q == 0:
                v += 1
                t //= q
            vals[p] = v
        p = max(vals, key=vals.get)
        e[q] = min(a[q], vals[p])
        if e[q]:
            dest[p].append(q)
            r[p] //= q**e[q]
    assert prod(r.values()) == total // gcd(n, M)
    assert prod(q**(a[q]-e[q]) for q in labels) == n // gcd(n, M)
    V = n // gcd(n,total)
    heavy = prod(t for t in r.values() if t >= X)
    exceptional = {p for p in labels if p<X or a[p]%2}
    missing = [q for q in labels if q >= X and e[q] < a[q]]
    assert heavy * V % prod(q**(a[q]-e[q]) for q in missing) == 0
    assert sum(len(dest[p])>1 for p in labels) <= sum(not dest[p] for p in labels)
    kept = {}
    for p in labels:
        if not dest[p] and p not in exceptional:
            assert r[p] >= X**2
        if p in exceptional or r[p] >= X or len(dest[p]) != 1:
            continue
        q, = dest[p]
        if q in exceptional or e[q] < a[q]:
            continue
        assert rows[p] == r[p] * q**a[q]
        kept[p] = q
    assert len(set(kept.values())) == len(kept)
    paths = [(p,q) for p,q in kept.items() if q in kept]
    assert len(paths) >= 2*len(kept)-len(labels)
    paid = prod(r[p]**3*r[q]**2 for p,q in paths)
    assert (prod(t for t in r.values() if t<X)**5) % paid == 0
    extra = max(0,len(labels)-len(kept)-3*len(exceptional))
    assert X**(2*extra) <= heavy**5 * V**2
    stats["assignments"] += 1
    stats["successive_pairs"] += len(paths)


def composite(p,n):
    ell = min(factors(n))
    if ell == n:
        return
    m = n//ell
    A = (p**m-1)//(p-1)
    B = (p**n-1)//(p**m-1)
    assert gcd(A,B) in (1,ell)
    if A % ell == 0:
        assert B % ell == 0 and B % (ell*ell)
    stats["composite_lengths"] += 1


def determinant(a,b):
    m = 10*b
    N = 2*a*m
    d = a // gcd(a,b)
    assert N >= 4*m*d
    assert 20*d*(m+2*b)-7*(N-1) <= -32*d*b
    assert (d*b) % a == 0 and b%2 == 0
    stats["determinant_margins"] += 1


def eisenstein(u,v,b):
    # w^2 = -1-w
    c,d = 1,0
    for _ in range(b):
        c,d = c*u-d*v, c*v+d*u-d*v
    assert c*c-c*d+d*d == (u*u-u*v+v*v)**b
    stats["norms"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    for n in range(3,50002,2):
        a = factors(n)
        rows = {p:(p**(v+1)-1)//(p-1) for p,v in a.items()}
        for rev in (False,True):
            assign(a,rows,3,rev)
    rng = Random(761)
    labels = [p for p in range(3,102,2) if factors(p)=={p:1}]
    for _ in range(500):
        # Synthetic assignments test only combinatorics.
        a = {p:rng.choice([2,2,4,6,8]) for p in labels}
        targets = labels[1:]+labels[:1]
        rows = {p:q**a[q]*rng.choice([1,1,3,5,7,11]) for p,q in zip(labels,targets)}
        for p in labels:
            if rows[p] < p**a[p]:
                rows[p] *= p**a[p]
        assign(a,rows,13,True)
    for p,n in product(labels,range(3,302,2)):
        composite(p,n)
    for a,b in product(range(2,402,2),repeat=2):
        determinant(a,b)
    for u,v,b in product(range(-10,11),range(-10,11),range(2,22,2)):
        eisenstein(u,v,b)
    print(dict(sorted(stats.items())))
