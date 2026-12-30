"""Finite checks for Transport.md with Python 3.10+ and assertions enabled."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import gcd, lcm, prod
from functools import cache

stats = Counter()


@cache
def fac(n):
    a = Counter()
    d = 2
    while d*d <= n:
        while n % d == 0:
            a[d] += 1
            n //= d
        d += 1
    if n > 1:
        a[n] = 1
    return a


@cache
def divs(n):
    return [prod(z) for z in product(*[[p**j for j in range(a+1)]
                                         for p,a in fac(n).items()])]


def tau(n):
    return len(divs(n))


def phi(n):
    return prod((p-1)*p**(a-1) for p,a in fac(n).items())


@cache
def primitive(n):
    return phi(n)-sum(primitive(d) for d in divs(n) if d<n)


def sigma(p,a):
    return (p**(a+1)-1)//(p-1)


def check_rank(n, S, M):
    # Use two copies of mu_n for every n. Z need not have this size.
    ds = divs(n)
    rank = sum(primitive(c)*min(2*tau(n//c),sum(tau(n//d) for d in ds if d%c==0))
               for c in ds)
    assert rank == 2*n-primitive(n)-sum(primitive(n//p) for p in fac(n))
    assert rank >= 2*n-phi(n)
    g = gcd(n,M)
    via_orbits = sum(phi(gcd(d,g)) for d in ds for c in ds if c%d==0)
    via_formula = 1
    for p,a in fac(n).items():
        e = fac(g)[p]
        t = a-e
        via_formula *= sigma(p,e)+t*p**e+phi(p**e)*t*(t+1)//2
    assert via_orbits == via_formula
    assert g <= via_orbits <= prod(S)
    stats["rank_tests"] += 1


def orbit_test(p,parts):
    # Every source orbit of exact order p^j has size phi(p^j).
    A,b = sum(parts),max(parts)
    total = p**A
    prev = 0
    available = Counter()
    cost = 0  # conditional entropy times total, measured in log p
    for j in range(A+1):
        count = p**sum(min(m,j) for m in parts)
        available[j] = (count-prev)//phi(p**j)
        assert available[j]*phi(p**j) == count-prev
        prev = count
        target = phi(p**j)
        remaining = target
        for i in range(j,-1,-1):
            size = phi(p**i)
            used = min(available[i], remaining//size)
            if used:
                assert (i==0 and j==0) or (i>=1 and target==size*p**(j-i))
            available[i] -= used
            remaining -= used*size
            cost += used*size*(j-i)
        assert remaining == 0
    assert not any(available.values())
    predicted = sum(p**sum(min(m,j) for m in parts)-p**j for j in range(1,A))
    assert cost == predicted
    assert 0 <= ((A-b)*total-cost)*(p-1) <= total
    stats["orbit_packings"] += 1


def depth_tests(n, S):
    a = fac(n)
    T = prod(S)
    A = fac(T)
    balanced = [p for p in a if A[p]==a[p]]
    primes = set(a)
    for r in balanced:
        primes.update(fac(r-1))
    for q in primes:
        choices = [r for r in balanced if (r-1)%q==0]
        h = max(a[q],A[q]) if q in a else 0
        for t in [None]+list(range(1,h)):
            for bits in product([0,1],repeat=len(choices)):
                R = [r for r,b in zip(choices,bits) if b]
                if not R and t is None:
                    continue
                # Build g-1 with exactly the prescribed capped valuations.
                shift = lcm(n,T)
                for r in R:
                    shift //= r**a[r]
                fr = prod(F((a[r]+1)*r**a[r],sigma(r,a[r])) for r in R)
                if t is not None:
                    shift //= q**(h-t)
                    f = sum(min(t,fac(row)[q]) for row in S)
                    B = sum(q**min(i,t) for i in range(a[q]+1))
                    fr *= F(B*q**(A[q]-f), sigma(q,a[q]))
                # Only valuations of g-1 enter these gcd expressions.
                x = prod(gcd(shift,row) for row in S)
                z = sum(gcd(shift,d) for d in divs(n))
                assert F(z,x)==fr
                stats["character_tests"] += 1
                if t is None:
                    assert z>x
                elif z==x:
                    assert f==A[q]
                    j = max(0,a[q]-t)
                    assert q**j <= (j+1)*prod(a[r]+1 for r in R)
                    stats["nonidentity_matches"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    for n in range(3,20002,2):
        S = [sigma(p,a) for p,a in fac(n).items()]
        check_rank(n,S,lcm(*S))
        depth_tests(n,S)
    for q in [2,3,5,7,11]:
        for length in range(1,7):
            for parts in combinations_with_replacement(range(1,6),length):
                orbit_test(q,parts)
    print(dict(sorted(stats.items())))
