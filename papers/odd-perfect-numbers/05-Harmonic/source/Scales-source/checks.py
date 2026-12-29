"""Finite checks for Prime powers and the return of divisor sums.

These computations do not verify (V), its applications, or nonexistence.
Run under Python 3.12 with assertions enabled. No dependencies.
"""
from collections import defaultdict
from itertools import combinations, product
from math import gcd, isqrt
import sys

if not __debug__:
    sys.exit("Assertions must be enabled.")


def primes(upper):
    return [r for r in range(2, upper+1)
            if all(r % d for d in range(2, isqrt(r)+1))]


def phi(q):
    return q*q+q+1


def sigma(q, b):
    return (q**(b+1)-1)//(q-1)


def val(q, p):
    assert q > 0
    v = 0
    while q % p == 0:
        q //= p
        v += 1
    return v


def divisors(n):
    for d in range(1, isqrt(n)+1):
        if n % d == 0:
            yield d
            if n != d*d:
                yield n//d


# 3-adic lifting and order, including even and odd exponents.
lifts = nonresidues = 0
for r in primes(1000)[1:]:
    for b in range(1, 101):
        want = val(b+1, 3) if r % 3 == 1 else 0
        if r % 3 == 2 and b % 2:
            want = val(b+1, 3)+val(r+1, 3)
        assert val(sigma(r, b), 3) == want
        lifts += 1
    if r % 12 == 5:
        assert pow(3, (r-1)//2, r) == r-1
        assert all(pow(3, m, r) != 1 for m in range(1, 401, 2))
        nonresidues += 1
print("Valuations at 3:", lifts, "Primes congruent to 5 mod 12:", nonresidues)

mods = 0
for p in primes(50)[1:]:
    for v in range(1, 6):
        M = p**v
        if M > 20000:
            break
        for b in range(1, 13):
            roots = [q for q in range(M) if sum(pow(q, j, M) for j in range(b+1)) % M == 0]
            assert len(roots) <= b+1
            if b == 2:
                assert len(roots) == (2 if p % 3 == 1 else int(p == 3 and v == 1))
                assert len({r % p for r in roots}) == len(roots)
            mods += 1
print("Root counts at odd prime powers:", mods)

# Test the page 8 identity on prime s and divisors Q, including composite Q.
cases = shared = 0
for p in primes(40)[1:]:
    for a in range(1, 10):
        x = p**(a+1)
        for s in primes(250)[1:]:
            if (x-1) % s:
                continue
            c = (x-1)//s
            for Q in divisors(phi(s)):
                if Q == 1:
                    continue
                g = gcd(Q+1, x)
                A, B = (Q+1)//g, x//g
                w = (B-A)**2+(B-A)*A*c+(A*c)**2
                assert w > 0 and w % Q == 0
                cases += 1
                shared += int(g > 1)
assert shared > 0
print("Quadratic divisibility:", cases, "with shared prime:", shared)

# Theorem 5. Integer grid for normalized linear inequalities.
scenarios = 0
for W in range(1, 121):
    for U in range(W+1):
        for z in range(U, 2*W+1):
            if z <= 2*(W-U) or z >= 4*U-2*W:
                assert 3*(2*(W-U)+z) >= 4*W
                scenarios += 1
            assert 2*(2*max(U, W-U)+U) >= 3*W
            assert 4*(W-U)+3*z >= 3*W
print("Admissible size triples on integer grid:", scenarios)

# Lemma 9. Test the subtraction identity independently of a solution.
signs = 0
for e1, e2, h1, h2, m0, m1, M in product([-1, 1], [-1, 1], range(-4,5),
                                         range(-4,5), range(1,6), range(1,6), [7,13,49]):
    y0 = 11
    y1, y2 = e1*y0+h1*M, e2*y0+h2*M
    R0 = y0*y0+3-2*m0*M*(y1-1)
    R1 = y1*y1+3-2*m1*M*(y2-1)
    A = 2*(e1*h1-m1*e2+m0*e1)
    B = h1*h1-2*m1*h2+2*m0*h1
    C = 2*(m1-m0)
    assert R1-R0 == M*(A*y0+B*M+C)
    signs += 1
assert phi(37) == 3*7*67 and phi(67) % 7 == 0
print("Two-link identities for both root signs:", signs)

# Lemma 10. Build actual triples by grouping divisors of Phi(s)/M.
# Include both noncoprime moduli and determinants that are nonunits.
def triple(M, N, edges):
    (s0,r0,m0), (s1,r1,m1), (s2,r2,m2) = edges
    for s,r,m in edges:
        assert phi(s) == M*r*m and (s-s0) % M == (r-r0) % N == phi(r) % N == 0
    h1,h2 = 2*(s1-s0)//M, 2*(s2-s0)//M
    d1,d2 = m1-m0, m2-m0
    delta = h1*h2*(h2-h1)
    D = 3*delta**2
    A = 2*(h2*h2*d1-h1*h1*d2)
    B = 4*(h1*d2-h2*d1)
    J = 4*m0*delta*B-A*A
    assert delta and (delta*(2*s0+1)-A*r0) % N == 0 and (delta*M-B*r0) % N == 0
    assert (D-J*r0*r0) % N == 0
    assert D*D+D*J+J*J > 0 and (D*D+D*J+J*J) % N == 0
    return gcd(delta, N) != 1


count = nonunit = common = varied = 0
for M in [3, 7, 13, 19, 21, 31, 37, 49, 91]:
    groups = defaultdict(dict)
    for s in range(2, 6000):
        if phi(s) % M:
            continue
        for r in sorted(divisors(phi(s)//M)):
            if r < 2:
                continue
            for N in [3, 7, 13, 19, 21, 31, 37, 49, 91]:
                if phi(r) % N == 0:
                    groups[N, s % M, r % N].setdefault(s, (s, r, phi(s)//(M*r)))
    for (N, _, _), choices in sorted(groups.items()):
        for edges in combinations(list(choices.values())[:20], 3):
            nonunit += triple(M, N, edges)
            common += int(gcd(M, N) > 1)
            varied += int(len({r for s, r, m in edges}) == 3)
            count += 1
assert min(nonunit, common, varied) > 0 and nonunit < count
print("Three-link triples:", count, "nonunit determinant:", nonunit,
      "noncoprime moduli:", common, "distinct targets:", varied)

for d in range(2, 101):
    sizes = [d**i for i in range(d)]
    weights = [d**(d-i) for i in range(d)]
    total = sum(a*b for a,b in zip(sizes, weights))
    assert all(weights[i] == d*weights[i+1] for i in range(d-1))
    error = weights[0]+sizes[-1]*weights[-1]
    assert error*d == 2*total
print("Weighted levels, d=2 through 100: verified")
# Page 20. Count units in a finite analogue with integer row weights.
# b_j represents mass of J and h_j its base weight. The rest of B
# is allowed to contribute to J and to send to T out of its own output.
tests = 0
for z in range(0,9):
    for h_j in range(z, 16):
        for b_j in range(2*h_j-z, 41):
            for tail in range(0, 13):
                for from_g in range(h_j-z+1):
                    needed_from_b = b_j-from_g
                    max_return_to_T = (b_j+tail)-needed_from_b
                    assert max_return_to_T <= tail+h_j-z
                    # Check the second inequality of page 20 after multiplying by 2.
                    assert 2*max_return_to_T-b_j <= 2*tail-z
                    tests += 1
print("Finite instances of the incoming weight inequality:", tests)
print("All finite checks passed.")
