#!/usr/bin/env python3
"""Exact finite illustrations for the order-lift obstruction note.

The infinite theorem uses Hensel lifting and Dirichlet's theorem and is not
proved by this script.  This checker constructs exact d=3, r=7 lifts, checks
the uniform-layer ascent inequality, and illustrates why one lossy edge per
long cycle is not a uniform spectral gap.
"""

from __future__ import annotations

from fractions import Fraction
from math import isqrt


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        s += 1
        d //= 2
    # Deterministic for unsigned 64-bit integers.
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def valuation(n: int, p: int) -> int:
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def lift_roots_f3(r: int, max_e: int) -> dict[int, list[int]]:
    roots = [x for x in range(r) if (x * x + x + 1) % r == 0]
    assert len(roots) == 2
    out = {1: roots}
    modulus = r
    for e in range(2, max_e + 1):
        nxt = []
        for root in roots:
            for digit in range(r):
                x = root + digit * modulus
                if (x * x + x + 1) % (modulus * r) == 0:
                    nxt.append(x)
        assert len(nxt) == 2
        roots = nxt
        modulus *= r
        out[e] = roots
    return out


def least_prime_exact_lifts(r: int = 7, max_e: int = 7) -> None:
    roots = lift_roots_f3(r, max_e)
    rows = []
    for e in range(1, max_e + 1):
        modulus = r**e
        best = None
        for root in roots[e]:
            # Start with a positive representative in the progression.
            for k in range(0, 200_000):
                p = root + k * modulus
                if p <= r or not is_prime(p):
                    continue
                v = valuation(p * p + p + 1, r)
                if v == e:
                    if best is None or p < best:
                        best = p
                    break
        assert best is not None
        assert valuation(best * best + best + 1, r) == e
        rows.append((e, best))
    print("Exact lifts for v_7(p^2+p+1)=E:")
    for e, p in rows:
        print(f"  E={e}: p={p}")


def uniform_layer_ascent_check(limit: int = 100_000) -> None:
    # For every odd p and even a in the range, sigma(p^a)<(p+1)^a.
    # Hence any larger prime r with r^e|sigma(p^a) has e<=a-1.
    tests = 0
    for p in range(3, limit + 1, 2):
        for a in (2, 4, 6, 8, 10):
            sigma = (p ** (a + 1) - 1) // (p - 1)
            assert sigma < (p + 1) ** a
            tests += 1
    print(f"Uniform-layer ascent inequalities checked exactly: {tests}")


def one_loss_is_not_spectral_gap() -> None:
    # A k-cycle with k-1 unit edges and one edge c has return product c,
    # but Perron radius c^(1/k), which tends to 1.
    c = Fraction(1, 2)
    print("One-loss cycle radii (c=1/2):")
    for k in (3, 5, 10, 25, 50, 100):
        radius = float(c) ** (1 / k)
        assert 0 < radius < 1
        print(f"  k={k:3d}: radius={radius:.12f}")
    assert float(c) ** (1 / 100) > 0.99


if __name__ == "__main__":
    least_prime_exact_lifts()
    uniform_layer_ascent_check()
    one_loss_is_not_spectral_gap()
