"""Finite checks for Kernels.md. Run with Python 3.10+ without -O.

The tests use ordinary integers and abstract incidence tables. They do not
assume an odd perfect number exists or verify any height inequality.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt


def S(x, a=2):
    return (x ** (a + 1) - 1) // (x - 1)


def primes(n):
    sieve = [True] * (n + 1)
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i*i::i] = [False] * ((n-i*i)//i + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


small = primes(100_001)


def split(n):
    """Return c, u with n = c*u^2 and c squarefree for tested inputs."""
    assert 0 < n <= small[-1] ** 2
    u = 1
    for q in small:
        if q*q > n:
            break
        while n % (q*q) == 0:
            n //= q*q
            u *= q
        if n % q == 0:
            # Residual single copies remain in n.
            assert n % (q*q)
    return n, u


def pell():
    # X^2 - 3 V^2 = -3, multiplied by 7 + 4 sqrt(3).
    X, V = 3, 2
    for _ in range(12):
        X, V = 7*X + 12*V, 4*X + 7*V
        x, U = (X-1)//2, V//2
        assert S(x) == 3*U*U
        yield x, U


def spacing_and_pairs():
    seen = defaultdict(list)
    pairs = gaps = common = 0
    rows = [(x, *split(S(x))) for x in range(2, 20_001)]
    rows.extend((x, 3, U) for x, U in pell() if x > 20_000)
    for x, c, U in rows:
        assert c*U*U == S(x)
        for X, V in seen[c]:
            g = gcd(U, V)
            determinant = abs((2*X+1)*U - (2*x+1)*V)
            assert determinant > 0 and determinant % g == 0
            assert 16*c*X*X*determinant**2 < 9*x*x
            gaps += 1
            common += int(g > 1)
        seen[c].append((x, U))
        if x > 20_000:
            continue
        for y in range(2, U+1):
            if U % y:
                continue
            d, z = split(S(y))
            u = U // y
            assert (4*c*u*u*y*y-3)*S(y) == d*((2*x+1)*z)**2
            # Equation (5) after multiplying by Q and collecting
            # conjugate terms. Check positivity by squared comparisons.
            assert 4*c*U*U-(2*x+1)**2 == 4*d*z*z-(2*y+1)**2 == 3
            assert F(4*U, u) == 2*(2*y+1)-2
            pairs += 1
    assert min(pairs, gaps, common) > 0
    return pairs, gaps, common


def collisions():
    delta = F(101, 100)*(F(2, 13)+3*(F(3, 13)+F(2, 101)))
    assert delta == F(1189, 1300) < 1
    # Use unrestricted small exponents to exercise genuine collisions.
    seen = defaultdict(list)
    cases = nontrivial = 0
    for p in primes(5000)[1:]:
        for a in (2, 4, 6, 8):
            if S(p, a) > small[-1]**2:
                break
            c, u = split(S(p, a))
            Y, w = p**(a+1), (p-1)*u*u
            assert Y == 1 + c*w
            for q, Z, v in seen[c]:
                if p == q:
                    continue
                g = gcd(w, v)
                A, B = Y*(v//g), Z*(w//g)
                assert A-B == (v-w)//g != 0
                assert gcd(A, B) == 1 and max(A, B) >= max(Y, Z)
                cases += 1
                nontrivial += int(g > 1)
            seen[c].append((p, Y, w))
    # Also test the cancellation identity on coprime composite or
    # prime bases. Only coprimality is needed for this identity.
    prior = []
    for p, u in pell():
        Y, w = p**3, (p-1)*u*u
        assert Y == 1+3*w
        for q, Z, v in prior:
            if gcd(p, q) > 1:
                continue
            g = gcd(w, v)
            A, B = Y*(v//g), Z*(w//g)
            assert A-B == (v-w)//g != 0
            assert gcd(A, B) == 1 and max(A, B) >= max(Y, Z)
            cases += 1
            nontrivial += int(g > 1)
        prior.append((p, Y, w))
    assert nontrivial
    return cases, nontrivial


def rank(columns):
    pivots = {}
    for col in columns:
        v = sum((b % 2) << i for i, b in enumerate(col))
        while v:
            j = v.bit_length()-1
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)


def tables():
    # Each omitted part of a bounded column may come from the Euler row.
    checks = 0
    cols = [w for w in product(range(5), repeat=3) if sum(w) <= 4]
    for mat in product(cols, repeat=3):
        active = sum(any(v[i] % 2 for v in mat) for i in range(3))
        assert active <= 4*rank(mat)
        checks += 1
    counts = 0
    # Columns can be assigned once to a kept supplier or left unused.
    # Allow self-assignment in this abstract test to enlarge the family.
    for k in range(1, 7):
        for D in range(k+1):
            kept = k-D
            for owners in product(range(kept+1), repeat=k):
                L = J = 0
                for i in range(kept):
                    targets = [j for j, v in enumerate(owners) if v == i]
                    L += int(not targets)
                    J += int(len(targets) == 1 and targets[0] < kept)
                assert k <= 3*D + 2*L + J
                counts += 1
    return checks, counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Pairs, gaps, gaps with common divisor:", spacing_and_pairs())
    print("Collisions, nontrivial gcd:", collisions())
    print("Parity matrices, assignment tables:", tables())
