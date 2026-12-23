#!/usr/bin/env python3
"""Exact checks for FM40's cofactor contraction and height barrier.

Finite exact-integer regression checks, not formal verification.
"""

from math import gcd


def check(nmax: int = 5000) -> None:
    a, b = 1, 0
    samples = []
    for n in range(1, nmax + 1):
        a, b = 2 * a + 3 * b, a + 2 * b
        u, v = 2 * a + 3 * b, a + 2 * b

        # Obtain the odd-index coordinates from the half-index pair.
        a2, b2 = a * a + 3 * b * b, 2 * a * b
        am, bm = 2 * a2 + 3 * b2, a2 + 2 * b2
        x = (3 * bm - 1) // 2
        z = am // 2
        s = a + b

        assert a * a - 3 * b * b == 1
        assert u * u - 3 * v * v == 1

        # FM39 tensor and its all-n gcd strengthening.
        assert x - 1 == 3 * b * u
        assert z - 1 == 3 * b * v
        assert z + 1 == a * u
        assert x + 2 == 3 * a * v
        assert gcd(a, b) == 1
        assert gcd(a, 3 * b) == 1
        assert gcd(u, v) == 1
        assert gcd(u, 3 * v) == 1
        assert gcd(x - 1, z - 1) == 3 * b
        assert gcd(x - 1, z + 1) == u
        assert gcd(z - 1, (x + 2) // 3) == v
        assert gcd(z + 1, (x + 2) // 3) == a

        # Exact cofactor contraction and coefficient primitivity.
        assert u * z - v * x == s
        assert u - v == s
        assert gcd(u, v) == gcd(u, s) == gcd(v, s) == 1

        # Uniform residual and height facts.
        assert 0 < s < v < u
        assert x > z > s
        assert x * z > u * z
        # Exact rational error: U/V - x/z = s/(Vz).
        assert (u * z - v * x) * v * z == s * v * z
        # Elementary denominator-only upper bound.
        assert 3 * v * v <= 4 * z
        assert 3 * s * v < 4 * z

        if n <= 3:
            samples.append((n, 2 * n + 1, s, u, v, x, z))

    print(f"checked n=1..{nmax} (m=2n+1)")
    print("sample rows (n,m,s,U,V,x,z):")
    for row in samples:
        print(row)
    print("all tensor, gcd, contraction, primitivity, and height assertions passed")


if __name__ == "__main__":
    check()
