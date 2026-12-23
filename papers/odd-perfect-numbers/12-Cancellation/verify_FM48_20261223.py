"""FM48: finite arithmetic and structural checks, standard library, Python 3.9+."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions are required.")


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def factors(n):
    x = 2
    while x*x <= n:
        if n % x == 0:
            e = 0
            while n % x == 0:
                e += 1
                n //= x
            yield x, e
        x += 1
    if n > 1:
        yield n, 1


def G(n, x):
    return (x**n - 1)//(x-1)


def valuation(n, p):
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def labels():
    count = two = 0
    for b in range(3, 102, 2):
        for n in range(3, 34, 2):
            if G(n, b) > 10**10:
                continue
            fs = list(factors(G(n, b)))
            count += 1
            if len(fs) == 2:
                two += 1
                assert prime(n) or (isqrt(n)**2 == n and prime(isqrt(n)))
                if not prime(n):
                    l = isqrt(n)
                    assert b % l != 1
                    assert gcd(G(l, b), G(l, b**l)) == 1
                    assert {G(l, b), G(l, b**l)} == {q**e for q, e in fs}
            for q, e in fs:
                if e >= 2 and len(fs) <= 2:
                    assert n % q
            if prime(n):
                for q, e in fs:
                    assert (q == n and e == 1 and b % n == 1) or q % (2*n) == 1
    assert G(5, 3) == 11**2
    assert valuation(G(5, 5), 11) == valuation(G(5, 71), 11) == 1
    print("geometric rows, two-factor rows:", count, two)


def zero_case():
    n = 0
    for Q in range(5, 200, 4):
        if not prime(Q):
            continue
        for l in (3, 5, 7, 11, 13, 17, 19):
            assert (Q+1)//2 > 1
            assert G(2*l, Q) == (Q+1)*G(l, Q)*G(l, -Q)
            for v in (Q, -Q):
                f = G(l, v)
                assert f > l and valuation(f, l) <= 1
                for r in range(3, 60, 2):
                    if r != l and prime(r) and f % r == 0:
                        order = next(j for j in range(1, 2*l+1) if pow(Q,j,r)==1)
                        assert order == (l if v > 0 else 2*l)
            n += 1
    for x in (3, 5, 7, 11, 13):
        for a in range(2, 18, 2):
            assert valuation(G(a+1, x)-1, x) == 1
            assert valuation(G(x, 1+x*a), x) == 1
    print("odd-exponent order factorizations:", n)


def order_checks():
    count = lifted = 0
    for p in range(3, 44, 2):
        if not prime(p):
            continue
        # Units with order prime to p modulo p^2. Enumerate the subgroup
        # directly, then test closure against 1+p and its forbidden order.
        mod = p*p
        units = [i for i in range(1, mod) if pow(i, p - 1, mod) == 1]
        assert len(units) == p - 1
        for x, y in product(units, repeat=2):
            count += 1
            assert x*y % mod != 1 + p
        for e in range(2, 36, 2):
            assert G(e+1, p) % mod == 1+p
            for s in {1, e-1}:
                assert gcd(s, e+1) == 1
                lifted += 1
    print("joint residue tests, split exponents:", count, lifted)


def arrows():
    words = 0
    for n in range(1, 16):
        for w in product("LR", repeat=n):
            words += 1
            assert ("RL" not in "".join(w)) == (list(w) == sorted(w))
    assert 2**3 * 3 > 2**4  # strict bound used in the adjacent switch
    for a in range(4, 104, 2):
        assert gcd(a-1, a+1) == 1
        for v in range(3, 70, 2):
            assert G(3, v) < v**(a-1)
    # Test the two log steps as exact multiplicative equations.
    tests = 0
    for A in range(4, 42, 2):
        for B in range(2, A, 2):
            d = (A-1)*(B-1)
            assert d >= 3 and B <= d-1 and B*(A-1) <= 3*(d-1)
            for p, q, z in product((7, 13, 19), repeat=3):
                f = F(q**(B-1), p)
                g = F(z**(A-1), q)
                assert p*f*g**(B-1) == z**d
                tests += 1
    print("orientation words, two-step identities:", words, tests)


def lifts():
    count = perturb = 0
    for B in (2, 4, 6, 10, 12, 16, 18, 22, 28):
        for x in range(2*(B+1)+1, 600, 2*(B+1)):
            if not prime(x):
                continue
            # Lift roots y modulo x. These are local congruence tests,
            # with no requirement that the lifted residue itself be prime.
            for a in range(2, x):
                if pow(a, B+1, x) != 1:
                    continue
                y = a
                for i in range(1, 5):
                    m = x**i
                    exponent = (B-1)*(B+1)
                    residue = (pow(y, exponent, m*x)*pow(1-x, B+1, m*x)-1) % (m*x)
                    assert residue % m == 0
                    deriv = exponent*pow(y, exponent-1, x) % x
                    y += m*((-(residue//m)*pow(deriv, -1, x)) % x)
                    v = m*x
                    assert (pow(y, exponent, v)*pow(1-x, B+1, v)) % v == 1
                    w = pow((1-x)*pow(y, B-1, v), -1, v)
                    assert pow(w, B+1, v) == 1
                    assert w*pow(y, B-1, v) % v == G(i+1, x) % v
                    if i == 2:
                        rhs = (B-1)**2+(B*B-1)*x+B*(B+1)*x*x
                        assert ((B-1)**2*pow(y, B+1, v)-rhs) % v == 0
                        for j in (1, 2):
                            bad = y + j*m
                            assert (pow(bad, exponent, v)*pow(1-x, B+1, v)) % v != 1
                            perturb += 1
                    if B == 2 and i == 4:
                        assert (y**3-(1+3*x+6*x*x+10*x**3+15*x**4)) % v == 0
                count += 1
    x, y = 37, 28537
    assert prime(x) and prime(y)
    assert y**3 - 1 - 3*x - 6*x*x == 458796159*x**3
    assert G(5, x) % y != 0  # a lifted root alone does not give the edge
    print("lifted local roots, rejected perturbations:", count, perturb)


def square_obstruction():
    for x in range(7, 5000, 6):
        r = 1+3*x+6*x*x
        assert 0 < r < x**3 and r % 2 == 0
        assert (r*(1-x)**3-1) % (x**3) == 0
    # Build congruent triples with y odd and prime x < y from z^2 = x + d*y.
    # Test the projection to the quadratic form independently of the lift.
    triples = reduced = 0
    for z in range(5, 152, 2):
        if not prime(z):
            continue
        for x in range(3, z//2+1, 2):
            for d in range(2, z, 2):
                norm = x*x - x*d + d*d
                assert 0 < norm <= max(x*x, d*d) < z*z
                triples += 1
                y, rem = divmod(z*z-x, d)
                if rem or y % 2 == 0 or not prime(x):
                    continue
                assert y > z
                assert (d*d*G(3, y) - norm) % (z*z) == 0
                assert G(3, y) % (z*z) != 0
                reduced += 1
    assert reduced > 100
    # Count squares and path lengths after the local exclusions.
    longest = 0
    for length in range(1, 1000):
        inner = range(5, length-5)
        assert length-len(inner) <= 10
        for parity in (0, 1):
            if not any(i % 2 == parity for i in inner):
                longest = max(longest, length)
    assert longest == 11 and 1+2*longest == 23
    assert 1+2*10 == 21
    print("quadratic form tests, congruent triples, two-exponent path bound:",
          triples, reduced, longest)


def bounds():
    for m in range(10, 2000):
        assert 2*m/(F(m)-F(101, 100)) < F(223, 100)
    assert F(600, 201) > F(298, 100)
    for L in range(4, 120):
        X = 2**L
        assert 2*X**9/ F(3**(16*L)) <= F(1, X**8)
        assert 20*(2+X**6*L) <= X**9
        # Use ceil(16 L) + 1 <= 16 L + 2 before comparing coefficients.
        assert 20*(16*L+2) <= 400*L
    print("suffix constants, dyadic scales:", 1990, 116)


def events():
    count = 0
    for primes in combinations((3, 5, 7, 11, 13, 17, 19, 23), 4):
        for exps in product((1, 2, 4, 6), repeat=4):
            if sum(valuation(G(a+1, p), 2) for p, a in zip(primes, exps)) > 1:
                continue
            ev = []
            final = F(1)
            for p, a in zip(primes, exps):
                end = p**(a+1)
                ev.extend([(p, F(p, p-1), 1), (end, F(end-1, end), -1)])
                final *= F(G(a+1, p), p**a)
            if final >= 2:
                continue
            cur, denominator_bound, pending = F(1), 1, 0
            for key, change, direction in sorted(ev):
                assert cur <= 3 and cur != 2
                assert cur.denominator <= denominator_bound
                assert abs(cur-2) * denominator_bound >= 1
                if pending:
                    assert valuation(cur.numerator, 2) <= valuation(cur.denominator, 2)
                cur *= change
                pending += direction
                denominator_bound *= key
                count += 1
            assert pending == 0 and cur == final
    print("rational prefix checks on deficient examples:", count)


if __name__ == "__main__":
    labels()
    zero_case()
    order_checks()
    arrows()
    lifts()
    square_obstruction()
    bounds()
    events()
    print("All finite tests passed. Local and synthetic tests do not certify the theorem.")
