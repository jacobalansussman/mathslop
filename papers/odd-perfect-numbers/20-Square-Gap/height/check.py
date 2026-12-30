"""Finite arithmetic checks for length, coset and subproduct bounds. Python 3.11+."""
from math import gcd, isqrt
from fractions import Fraction as Q
from itertools import product

def factor(n):
    assert n > 0
    out = {}
    d = 2
    while d*d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                e += 1
                n //= d
            out[d] = e
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = 1
    return out

def geometric(p, n):
    return (p**n-1)//(p-1)

def sweep():
    count = rows = pays = subsets = 0
    for x in range(3,24000,2):
        y = x*x
        powers = {p:2*e for p,e in factor(x).items()}
        outputs = {p:geometric(p,a+1) for p,a in powers.items()}
        sigma = 1
        for s in outputs.values():
            sigma *= s
        G = gcd(y,sigma)
        A, D = sigma//G,y//G
        if not (1 < A < 2*D and gcd(A,y) == 1):
            continue
        count += 1
        for B in [(3,), (5,), (3,5,7), tuple(powers)]:
            pay = 1
            capacity = 1
            for ell in B:
                capacity *= ell**powers.get(ell,0)
                for p,a in powers.items():
                    if (p-1)%ell == 0:
                        v = factor(a+1).get(ell,0)
                        assert outputs[p]%ell**v == 0 and outputs[p]%ell**(v+1) != 0
                        pay *= ell**v
            assert (A*capacity)%pay == 0
            pays += 1
        primes = tuple(powers)
        for flags in product([0,1],repeat=len(primes)):
            u = s = 1
            kept = [p for p,flag in zip(primes,flags) if flag]
            for p in kept:
                s *= outputs[p]
                u *= p**powers[p]
            assert (A*(y//u))%(s//gcd(s,u)) == 0
            subsets += 1
            # Exponentiate (6) and its upper bound exactly.
            cost = repeated = 1
            for q,a in powers.items():
                distinct = sum(outputs[p]%q == 0 for p in kept)
                num = 0
                t = s
                while t%q == 0:
                    num += 1
                    t //= q
                assert distinct <= num <= a
                if q in kept:
                    cost *= q**(a-distinct)
                repeated *= q**(num-distinct)
            assert cost <= D*(y//u)*2*repeated
            rows += len(kept)
    return count,rows,pays,subsets

def cosets():
    primes = [x for x in range(3,1100,2) if len(factor(x)) == 1 and next(iter(factor(x))) == x]
    cases = classes = supplied = 0
    for ell in (3,5,7,11,13):
        for q in primes:
            if q == ell:continue
            N = ell
            while N <= 450:
                roots = {u for u in range(1,q) if pow(u,N,q)==1}
                assert len(roots)==gcd(N,q-1)
                chosen = {p for p in primes if p<q and p%ell==1 and geometric(p,N)%q==0}
                assert chosen.issubset(roots)
                assert len(chosen) <= (ell-1)*N//ell
                if len(roots)==N:
                    group = {u for u in roots if pow(u,ell,q)==1}
                    assert len(group)==ell
                    todo = set(roots)
                    while todo:
                        u = min(todo)
                        block = {u*g%q for g in group}
                        assert len(block)==ell and block.issubset(todo)
                        assert sum(block)%q == 0 and any(x%ell!=1 for x in block)
                        todo -= block
                        classes += 1
                supplied += len(chosen)
                cases += 1
                N *= ell
    return cases, classes, supplied

def envelope():
    checked = 0
    for ell in (3,5,7,11,13):
        beta = 1-Q(ell-1,ell**2)
        for m in range(3,257):
            N = ell
            while N <= m:
                # Ideal bound before discarding the negligible deficient columns.
                cap = sum(N//ell if j<N//ell else N for j in range(m))
                assert cap == m*N-Q(ell-1,ell**2)*N*N
                assert cap <= beta*m*m
                checked += 1
                N *= ell
    return checked

if __name__ == "__main__":
    print("Qualifying squares, retained rows, payment tests, subproducts",*sweep())
    print("Order tests, complete cosets, eligible smaller suppliers",*cosets())
    print("Capacity envelopes",envelope())

