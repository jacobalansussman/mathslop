#!/usr/bin/env python3
"""Finite checks for ASN2, using exact integers. No OPN existence test."""
from collections import Counter
from itertools import product
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Enable Python assertions.")


def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % j for j in range(3, isqrt(n) + 1, 2))


def factors(n):
    assert n > 0
    d, ans = 2, Counter()
    while d * d <= n:
        while n % d == 0:
            ans[d] += 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        ans[n] += 1
    return ans


def v(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def G(x, n):
    return (pow(x, n) - 1) // (x - 1)


def ordmod(x, p):
    assert x % p
    t = p - 1
    for d in factors(t):
        while t % d == 0 and pow(x, t // d, p) == 1:
            t //= d
    return t


def fermat(p):
    return ((p - 1) & (p - 2)) == 0


def local():
    rows = pure = norm = 0
    for x in range(3, 122, 2):
        if not prime(x):
            continue
        for n in range(3, 32):
            if n % 4 == 0 or (n % 2 == 0 and x % 4 != 1):
                continue
            g = G(x, n)
            if g > 10**13:
                continue
            fs = factors(g)
            assert prod(p**b for p, b in fs.items()) == g
            assert fs[2] == int(n % 2 == 0)
            active, inactive = {}, {}
            for p, b in fs.items():
                if p == 2:
                    continue
                t = ordmod(x, p)
                assert n % t == 0
                if t > 2:
                    assert not fermat(p)
                    active[p] = b
                    assert v(g, p) == v(x**t - 1, p) + v(n, p)
                else:
                    inactive[p] = b
                    if n % 2 == 1:
                        assert t == 1 and b == v(n, p)
            rows += 1
            d = len(active)
            assert d >= sum(factors(n if n % 2 else n // 2).values())
            if n % 2 == 0:
                continue
            k = sum(b for p, b in inactive.items() if fermat(p) and p >= 5)
            odd = sum(b % 2 for b in active.values())
            assert odd >= k
            if not odd:
                assert (x, n) == (3, 5) or (n == 3 and g == 3 * isqrt(g // 3)**2)
            if d > 1:
                assert sum(fermat(p) and p >= 5 for p in inactive) <= d - 1
                continue
            assert prime(n)
            y, b = next(iter(active.items()))
            assert g == n**int(x % n == 1) * y**b
            if inactive:
                norm += 1
                assert inactive == {n: 1}
            else:
                pure += 1
                assert v(y**b - 1, x) == 1
                # A hypothetical reciprocal supplier of the whole x^(n-1).
                t = ordmod(y, x)
                m = x**(n-1) if t == 1 else t*x**(n-2)
                assert b % t == 0
                assert (n-1)//2 <= v(m, x)-1
                if m <= 15000:
                    assert v(G(y, m), x) == n-1
    print(f"Local divisor-sum rows {rows}, regular nonsplit pure {pure}, normalized {norm}")


def active_returns():
    assert factors(5**3 - 1) == {2: 2, 31: 1}
    assert (150**3 + 1) % 31**4 == 604438
    cases = 0
    for u in range(11, 602, 2):
        if not prime(u):
            continue
        for L in factors(u-1):
            if L < 5:
                continue
            a = L-1
            m = u**a
            g = G(u, L)
            assert g % L == 0 and (1-u)*g == 1-u**L
            for n in range(3, 33):
                c = (L*(u-1))**n - (-1)**n
                assert 0 < c < u**(2*n)
                if pow(g//L, n, m) == 1:
                    assert c % m == 0 and a <= 2*(n-1) and n != 3
                cases += 1
    for delta in range(1, 51):
        for A in range(2*delta):
            assert 4*A+2*(A+2)*delta <= 4*delta**2+10*delta-4
    print(f"Normalized return tests {cases}, exponent-two boundary excluded")


def parity_example():
    # Here an order-5 odd valuation becomes even and a new odd one is needed.
    x, f, z, p = 11, 5, 3221, 2789387
    assert all(prime(n) for n in (x, f, z, p))
    assert G(x, f) == f*z
    assert ordmod(x, z) == f and ordmod(x, p) == z
    g = G(x, f*z)
    assert v(g, z) == 2 and v(g, p) == 1 and v(g, f) == 1
    print(f"Order chain {f} -> {z} -> {p}, final valuations 2 and 1")


def pell():
    X, T = 2, 1
    for _ in range(500):
        assert X*X - 3*T*T == 1 and X % 2 == 0
        x, y = (3*T-1)//2, X//2
        assert G(x, 3) == 3*y*y if x > 1 else y == 1
        if y > 1:
            assert G(y, 3) != 3*isqrt(G(y, 3)//3)**2
        X, T = 7*X+12*T, 4*X+7*T
        assert X//2 >= 13*y
    x, a, b = 86136917171761, 181, 274757858101
    assert all(prime(n) for n in (x, 313, a, b))
    assert G(x, 3) == 3*(a*b)**2 and G(313, 3) == 3*a*a
    assert G(3, 5) == 11**2 and G(11, 3) == 7*19
    print("Pell recurrence 500 steps, prime-base split and nonsplit examples verified")


def joint_charges():
    # One row of disjoint primes. Entries represent valuations at odd primes in the
    # length, with each entry assigned to U, to F, or left unused.
    count = 0
    for width in range(1, 5):
        # U is coded by negative values, F by positive values.
        for row in product(range(-7, 8), repeat=width):
            if -1 in row:
                continue
            D = max(0, sum(map(abs, row))-1)
            u_cost = sum((1 if -j == 2 else (1-j)//2) for j in row if j < 0)
            f_cost = sum(max(j-1, 0) for j in row)
            assert u_cost + f_cost <= D
            count += 1
    print(f"Disjoint length charges {count}")


def accounts():
    # Affine relaxations at simultaneous worst-case endpoints. These include
    # states which might never be realized by any divisor-sum graph.
    c1 = c2 = c3 = 0
    for D, Q, B, C, s in product(range(7), repeat=5):
        delta = D+Q+B+C
        for DF in range(D+1):
            for sf in range(s+1):
                for ef, eu in ((0, 0), (1, 0), (0, 1)):
                    F = ef+DF+sf
                    U = eu+s+D-DF+Q
                    assert delta-1+2*F+U <= 3*delta+3*s+1
                    assert 2*(delta-1+F+D+Q+sf) <= 6*delta+4*s
                    c1 += 1
    for D, Q, B, C, h, R in product(range(7), repeat=6):
        delta = D+Q+B+C
        # Maximize over A_M >= 2h and e <= 1.
        A = 2*h
        k = h+delta+D+R
        Fplus = D+k
        u = delta+D+k
        w = 2*delta+3*Fplus-2*A-h+2*u+3
        assert w <= 9*delta+10*D+3+5*R+4*h-2*A <= 19*delta+3+5*R
        c2 += 1
        L = min(D, R)  # sweeps every L from 0 to D, unrelated to chains
        for V in range(delta-C+L+1):
            u = delta-C+L-V
            Fplus = h+u+V
            w = 2*delta+3*Fplus-2*A-h+2*u+3-L
            assert w <= 7*delta+3-A-5*C+4*L-2*V <= 11*delta+3
            c3 += 1
    print(f"Account endpoints, Theorem 1 {c1}, Theorem 2 {c2}, conditional bound {c3}")


if __name__ == "__main__":
    local()
    active_returns()
    parity_example()
    pell()
    joint_charges()
    accounts()
    print("All finite checks passed.")
