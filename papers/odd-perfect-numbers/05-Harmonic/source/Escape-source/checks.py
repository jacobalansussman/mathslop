"""Finite arithmetic checks for Cyclotomic orders and simultaneous cancellation.

Run with Python 3.12 and assertions enabled. No external packages are required.
These tests do not prove asymptotic results or verify the Vojta assumption.
"""
from functools import cache
from itertools import combinations, product, permutations
from math import gcd, isqrt, lcm, prod, log

if not __debug__:
    raise SystemExit("Enable assertions.")


def primes(n):
    return [p for p in range(2, n+1) if all(p % a for a in range(2, isqrt(p)+1))]


def val(n, q):
    assert n > 0
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v


@cache
def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


@cache
def phi(d):
    return sum(gcd(d, i) == 1 for i in range(1, d+1))


@cache
def cyc(p, d):
    num = p**d-1
    den = prod(cyc(p, c) for c in divisors(d) if c != d)
    assert num % den == 0
    return num//den


@cache
def order(p, q):
    assert p % q
    return next(d for d in divisors(q-1) if pow(p, d, q) == 1)


def sigma(p, a):
    if p == 1:
        return a+1
    return (p**(a+1)-1)//(p-1)


def check_orders():
    ps, qs = primes(151)[1:], primes(401)[1:]
    counts = [0, 0, 0, 0]
    for p in ps:
        for d in range(3, 106, 2):
            v = cyc(p, d)
            assert v > d and phi(d)**2 >= d
            assert abs(log(v)-phi(d)*log(p)) < 1
            assert sigma(p, d-1) == prod(cyc(p, j) for j in divisors(d) if j > 1)
            counts[0] += 1
            for q in qs:
                if v % q:
                    continue
                h = order(p, q)
                if h != d:
                    assert val(v, q) == 1 and d == h*q**val(d, q)
                    assert q == max(r for r in primes(d) if d % r == 0)
                    counts[1] += 1
                    continue
                counts[2] += 1
                for j in divisors(d):
                    if j == 1:
                        continue
                    y = p**(d//j)
                    assert order(y, q) == j
                    assert val(y**j-1, q) == val(v, q) == val(cyc(y, j), q)
                    counts[3] += 1
    assert min(counts) > 0
    print("Cyclotomic pairs / nonprimitive / primitive contacts / lifts", *counts)


def supported(m, seq):
    return prod(q**val(m, q) for q in seq)


def check_missing():
    # Iterate actual internal subsets, including those with nonprimitive contacts.
    ps = primes(31)[1:]
    cases = nz = full = 0
    for p in ps:
        for n in range(3, 46, 2):
            out = sigma(p, n-1)
            candidates = [q for q in primes(151)[1:] if out % q == 0]
            for sub in product([False, True], repeat=len(candidates)):
                inside = [q for q, yes in zip(candidates, sub) if yes]
                b = lcm(*(order(p, q) for q in inside))
                assert n % b == 0
                if b == n:
                    full += 1
                    continue
                for ell in primes(n//b):
                    if n//b % ell:
                        continue
                    y = p**(n//ell)
                    factor = cyc(y, ell)
                    assert out % factor == 0
                    assert all(y % q == 1 for q in inside)
                    c = supported(factor, inside)
                    assert c in (1, ell)
                    cases += 1
                    nz += c > 1
    assert min(cases, nz, full) > 0
    print("Missing-order choices / internal exceptional prime / full lcm", cases, nz, full)


def check_products():
    # Page 10, including a partition with M,H,E all nonempty.
    ps = [3, 5, 7, 11, 13, 17, 19, 23, 31]
    checked = nontrivial = 0
    for selected in combinations(ps, 4):
        for lengths in product((3, 5, 9, 15), repeat=4):
            n = dict(zip(selected, lengths))
            m = prod(p**(n[p]-1) for p in selected)
            total = prod(sigma(p, n[p]-1) for p in selected)
            U = total//gcd(total, m)
            for d in (3, 5):
                M = [p for p in selected if n[p] % d == 0 and (p-1) % d != 0]
                if not M:
                    continue
                rest = [p for p in selected if p not in M]
                H, E = rest[:1], rest[1:]
                F = prod(cyc(p**(n[p]//d), d) for p in M)
                assert total % F == 0
                outside = F//supported(F, set(H) | {d})
                assert gcd(outside, prod(M)) == 1
                assert (U*prod(p**(n[p]-1) for p in E)) % outside == 0
                checked += 1
                nontrivial += bool(E and H and outside > 1)
    assert nontrivial > 0
    print("Product divisibilities / nontrivial three-set instances", checked, nontrivial)


def check_matrices():
    # All three-vertex patterns with bounded columns, no loops, and positive
    # internal receipt. Exact arithmetic for J^3 uses a common denominator.
    count = excluded = 0
    V = range(3)
    for a in product(range(1, 5), repeat=3):
        choices = [[col for col in product(range(v+1), repeat=3)
                    if col[j] == 0 and 1 <= sum(col) <= v]
                   for j, v in enumerate(a)]
        den = lcm(*a)
        for cols in product(*choices):
            viable = all(any(sum(cols[j][i] for i in S) < a[j] for j in S)
                         for size in (1, 2, 3) for S in combinations(V, size))
            steps = [den*sum(cols[j])//a[j] for j in V]
            for _ in range(2):
                steps = [sum(cols[j][i]*steps[i] for i in V)*(den//a[j]) for j in V]
            assert viable == (max(steps) < den**3)
            if not viable:
                excluded += 1
                continue
            B = [[a[i] if i == j else -cols[j][i] for j in V] for i in V]
            det = sum((-1)**sum(perm[i] > perm[j] for i, j in combinations(V, 2))
                      * prod(B[i][perm[i]] for i in V) for perm in permutations(V))
            assert det > 0
            count += 1
    assert count and excluded
    print("Invertible three-vertex patterns / excluded patterns", count, excluded)


def check_examples():
    # This is a fragment, not an odd perfect number.
    assert sigma(3, 2) == 13 and sigma(13, 2) == 3*61
    assert sigma(13, 2) % 9 != 0
    solutions = []
    for x in primes(1500)[1:]:
        y = sigma(x, 2)
        if sigma(y, 2) % x == 0:
            solutions.append((x, y, sigma(y, 2)//x))
    assert solutions == [(3, 13, 61)]
    print("Illustrative two-vertex pattern (x, y, external part)", solutions[0])
    # Internal receipt fails at the one-vertex boundary.
    assert all(sigma(x, 2) == x*x+x+1 for x in range(1, 10001))
    print("Integral singleton parameters checked (primality not required)", 10000)


if __name__ == "__main__":
    check_orders()
    check_missing()
    check_products()
    check_matrices()
    check_examples()
