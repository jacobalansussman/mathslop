"""Finite controls for the order-law, two-step and entropy estimates. Python 3."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd, log

B = log(2)
TOL = 2e-11


def factor(x):
    """Exact trial division for the small controls only."""
    assert x > 0
    result = Counter()
    k = 2
    while k*k <= x:
        while x % k == 0:
            result[k] += 1
            x //= k
        k += 1 if k == 2 else 2
    if x > 1:
        result[x] += 1
    return result


def phi(n):
    value = n
    for p in factor(n):
        value = value // p * (p-1)
    return value


def ideal(n):
    return {d: F(phi(d), n-1) for d in range(2, n+1) if n % d == 0}


def entropy(law):
    return -sum(x*log(x) for x in law if x)


def order(p, q, n):
    x = 1
    for d in range(1, n+1):
        x = x*p % q
        if x == 1:
            assert n % d == 0 and (q-1) % d == 0
            return d
    raise AssertionError("not an order divisor")


def verify_length(n):
    L = ideal(n)
    counts = Counter(n//gcd(n, u) for u in range(1, n))
    assert L == {d: F(k, n-1) for d, k in counts.items()}
    assert sum(L.values()) == 1 and max(L.values()) == F(phi(n), n-1)
    assert entropy(L.values()) + TOL >= -log(max(L.values()))
    if phi(n) != n-1:
        ell = min(factor(n))
        assert max(L.values()) <= F(ell, ell+1)
    for ell in factor(n):
        assert sum(w for d, w in L.items() if d % ell == 0) >= F(ell-1, ell)
    if sum(n % i == 0 for i in (3, 5, 7)) >= 2:
        assert sum(w for d, w in L.items() if gcd(d, 105) in (15, 21, 35, 105)) >= F(8, 15)


def verify_row(p, n, value):
    """Independently factor G_n(p), then assign each output to its true order."""
    L = ideal(n)
    h = (n-1)*log(p)
    copies = factor(value)
    assert copies[2] == int(n % 2 == 0)
    observed = Counter()
    for q, a in copies.items():
        if q == 2:
            continue
        d = order(p, q, n)
        excess = factor(n)[q]
        if d == 1:
            assert a == excess
        else:
            assert a == factor(p**d-1)[q] + excess
        observed[d] += a*log(q)/h
    total = sum(observed.values())
    assert total > 0 and abs(total-1) <= B/h + TOL
    e = min(1, (2*B+log(n)+2*len(L)/(p-1))/h)
    deficit = sum(max(0, float(w)-observed[d]) for d, w in L.items())
    assert deficit <= e + TOL
    # A normalized log row is a control for the perturbation and entropy
    # calculations, not a claim about the unknown stationary distribution.
    norm = {d: w/total for d, w in observed.items()}
    tv = sum(abs(float(L.get(d, 0))-norm.get(d, 0)) for d in L.keys() | norm.keys())/2
    assert tv <= e + TOL
    t = min(e, 0.5)
    penalty = entropy((t, 1-t)) + e*log(len(L)+1)
    assert entropy(norm.values()) + penalty + TOL >= entropy(L.values())
    return sum(copies.values()) - copies[2]


def projection(weights, primes):
    """Exact maximum over cross-intersecting families on the occupied masks."""
    assert sum(weights.values()) == 1
    def mask(d):
        return frozenset(ell for ell in primes if d % ell == 0)
    rho, lam = Counter(), Counter()
    for n, probability in weights.items():
        lam[mask(n)] += probability
        for d, w in ideal(n).items():
            rho[mask(d)] += probability*w
    assert sum(rho.values()) == sum(lam.values()) == 1
    best = F(0)
    for k in range(len(rho)+1):
        for family in combinations(rho, k):
            x = sum(rho[a] for a in family)
            y = sum(w for c, w in lam.items() if all(a & c for a in family))
            best = max(best, x+y-1)
    return best


def verify_alternating():
    """Check the residue obstruction and the entropy charge per supplier."""
    pairs = rows = 0
    for u in (3, 5, 7, 11):
        for v in (3, 5, 7, 11, 13):
            if u == v or u % v == 1:
                continue
            pairs += 1
            for p in range(3, 1000, 2):
                if p % v != 1 or phi(p) != p-1:
                    continue
                y = (p**u-1)//(p-1)
                assert y % v == u % v and y % v not in (0, 1)
                if y <= 10**10:
                    copies = factor(y)
                    assert any(m % (v-1) for m in copies.values())
                    assert all(q == u or q % u == 1 for q in copies)
                rows += 1
    for a in range(2, 501):
        for m in range(1, a):
            assert m*log(a/m) >= B-TOL
    assert (F(1, 2*(5-1)) + F(1, 2*(3-1))) == F(3, 8)
    for k in (5, 11, 17, 23, 29):
        for copies in range(1, 501):
            if pow(2, copies, 3) == k % 3:
                assert copies % 2 and abs(F(copies, 2) - 1) >= F(1, 2)
    delta = F(1, 20)
    assert 4*delta == F(1,2)*(F(1,2)-2*delta)
    print("Ordered residue pairs:", pairs, "rows:", rows, "entropy charges through 500")


def main():
    verify_alternating()
    for n in range(2, 1001):
        verify_length(n)
    rows = copies = witnesses = 0
    for p in range(3, 100, 2):
        if phi(p) != p-1:
            continue
        for n in range(2, 39):
            value = (p**n-1)//(p-1)
            if value > 10**10:
                break
            if n % 2 == 0 and (p % 4 != 1 or n % 4 != 2):
                continue
            copies += verify_row(p, n, value)
            rows += 1
    # Explicit consecutive deliveries. For each possible recipient q, vary
    # the next odd length over all odd values through 105.
    for p in (3, 5, 7, 11, 13, 17, 19):
        for n in (3, 5, 7, 9):
            for q in factor((p**n-1)//(p-1)):
                d = order(p, q, n)
                for m in range(3, 106, 2):
                    for ell in factor(gcd(d, m)):
                        assert (q-1) % ell == 0
                        assert sum(pow(q, j, ell) for j in range(m)) % ell == 0
                        witnesses += 1
    assert witnesses > 0
    S = (3, 5, 7)
    weights = {15: F(26,100), 21: F(26,100), 35: F(26,100), 11: F(22,100)}
    single = [projection(weights, (ell,)) for ell in S]
    joint = projection(weights, S)
    assert not any(single)
    assert joint == F(3988,14875) and joint >= F(23,15)*F(78,100)-1
    assert projection({3: F(1,2), 5: F(1,2)}, S) == 0
    assert projection({9: F(1)}, S) == 1
    print("Lengths 2..1000 passed. Integer rows:", rows, "odd copies:", copies)
    print("Two-step divisibility witnesses:", witnesses)
    print("Singleton deficiencies:", *single, "joint deficiency:", joint)


if __name__ == "__main__":
    main()
