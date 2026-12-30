"""Finite arithmetic checks for Prefixes.md. Python 3.9+, standard library.
Run with python verify.py. No test assumes an odd perfect number exists.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod



def support(n):
    assert n > 0
    factors = set()
    d = 2
    while d*d <= n:
        while n % d == 0:
            factors.add(d)
            n //= d
        d += 1
    if n > 1:
        factors.add(n)
    return factors


def check_rows(rows, perfect):
    sums = {p: (p**(a+1)-1)//(p-1) for p, a in rows.items()}
    final = prod(F(sums[p], p**a) for p, a in rows.items())
    events = sorted((p**e, p, e == 1)
                    for p, a in rows.items() for e in [1, a+1])
    assert len(set(t[0] for t in events)) == len(events)
    if perfect:
        assert final == 2
    I, J = set(), set()
    val = F(1)
    count = 0
    for power, p, opening in events:
        assert val == prod(F(sums[q], q**rows[q]) if q in J
                           else F(q, q-1) for q in I)
        # The tail estimate works against the actual full product.
        ratio = val / final
        a, d = ratio.numerator, ratio.denominator
        assert abs(a-d)*power <= 4*len(rows)*max(a, d)
        if not perfect:
            # Exactly one exponent 1 at a prime congruent to 1 mod 4.
            # The same 2-adic proof excludes equality with the full product.
            assert a != d
        R = val / 2
        A, D = R.numerator, R.denominator
        assert max(A, D) <= 2*prod(I)*prod(q**(rows[q]+1) for q in J)
        if not perfect:
            assert A % 2 == 1
            count += 1
        if perfect:
            # Even perfect numbers may have val=2 at a proper prefix.
            # Use these only to check support and radical accounting.
            pool = {2} | I
            for q in I-J:
                pool |= support(q-1)
            assert support(A*D) <= pool
            for q in J:
                assert support(sums[q]) <= I | {2}
        if opening:
            I.add(p)
            val *= F(p, p-1)
        else:
            assert p in I and p not in J
            J.add(p)
            val *= F(power-1, power)
    assert I == J == set(rows) and val == final
    return count


tests = sum(check_rows({2: n-1, 2**n-1: 1}, True)
            for n in (2, 3, 5, 7, 13))
for E in [5, 13, 17]:
    for primes in combinations([p for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] if p != E], 3):
        for exps in product([2, 4, 6], repeat=3):
            tests += check_rows({E: 1, **dict(zip(primes, exps))}, False)
assert tests == 3*84*27*8
print(tests, "odd prefixes checked")


def rounding(X, c, d, r):
    h = (c-1)*X+1
    f = F((X-1)*(c*X+1), c*X*X)
    e = (1+F(d, r))*f-1
    delta = f*e/((1-f)*(1-f+e))
    J = c*X*(c-1)-(c-1)**2-c
    num = d*(c*X-c)-(c-1)*r
    assert num % 2 == 1
    assert num == F(d*(X-1), h)+d*(c-1)*delta
    assert (c-1)**2*r == d*J+F(d*c, h)-d*(c-1)**2*delta
    if d == (c-1)**2 and r == J:
        assert gcd(d, r) == 1 and e == F(1, r*X*X)


for X in range(3, 150, 2):
    for c in range(2, 102, 2):
        J = c*X*(c-1)-(c-1)**2-c
        d = (c-1)**2
        for r in (J-2, J, J+2):
            rounding(X, c, d, r)
print("Both integer identities and unit numerator checked")

# Check both branches of the recurrence with rational samples.
for i in range(101):
    xi = F(i, 50)
    alpha = 1/(3-xi)
    assert F(3, 2)*alpha-F(1, 2) <= xi/2
    for j in range(101):
        xip = F(j, 50)
        x = max(0, 1-xip)*(3-xi)
        z = max(0, x-F(3, 2))
        assert min(z, (1-alpha)*x) >= F(3, 2)-xi-3*xip
for K in range(3, 9):
    for ms in product(range(4), repeat=K):
        if not ms[-1] or sum(ms) != K:
            continue
        u = ms.count(0)
        assert sum(max(0, m-1) for m in ms) == u
        failures = sum(ms[i:i+2] != (1, 1) for i in range(K-2))
        assert failures <= 4*u

t = F(16, 100)
assert F(8, 5)*(1-1/(3-t)) > 1
assert 3*t-F(1, 2) == -F(2, 100)
assert -1+6*t == -F(4, 100)
assert F(8, 5)/t == 10 and 4/t == 25
assert 10*4+25 == 65 and 3*65 == 195
# e^{-x} < 1/(1+x) for positive x.
assert 3/(1+F(1, 195)) < F(2985, 1000)
print("Shortfall estimates and strict numerical bound passed")
