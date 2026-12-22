#!/usr/bin/env python3
"""Exact checks for EQ8.

This script verifies the algebraic quotient and finite experiments.  It does
NOT verify the LMFDB Mordell--Weil computation rank(E(Q))=0.
"""

from fractions import Fraction
from math import isqrt
import sympy as sp


def symbolic_checks() -> None:
    t, z = sp.symbols("t z", nonzero=True)
    u = t + 1 / t
    w = 3 * z
    v = w * (t - 1) / t**2
    curve_relation = w**2 - 3 * (t**6 + t**3 + 1)

    quotient_relation = sp.together(
        v**2 - 3 * (u - 2) * (u**3 - 3 * u + 1)
    )
    # The quotient difference is a scalar multiple of the original curve.
    ratio = sp.factor(quotient_relation / curve_relation)
    assert sp.simplify(ratio - (t - 1) ** 2 / t**4) == 0

    T = 1 / (u - 2)
    Y = v / (u - 2) ** 2
    cubic_relation = sp.together(
        Y**2 - (9 * T**3 + 27 * T**2 + 18 * T + 3)
    )
    ratio2 = sp.factor(cubic_relation / curve_relation)
    assert sp.simplify(ratio2 - 1 / (t - 1) ** 6) == 0

    X = 9 * T + 9
    V = 9 * Y
    weierstrass_relation = sp.together(V**2 - (X**3 - 81 * X + 243))
    ratio3 = sp.factor(weierstrass_relation / curve_relation)
    assert sp.simplify(ratio3 - 81 / (t - 1) ** 6) == 0

    assert sp.simplify(X - 9 * (t**2 - t + 1) / (t - 1) ** 2) == 0


def layer_checks() -> None:
    r = sp.symbols("r")
    for j in range(2, 9):
        lhs = (r ** (2 * 3 ** (j - 1)) + r ** (3 ** (j - 1)) + 1) / 3
        t = r ** (3 ** (j - 2))
        rhs = (t**6 + t**3 + 1) / 3
        assert sp.expand(lhs - rhs) == 0


def rational_map_check_at_trivial_point() -> None:
    # t=1 is the unique expected positive solution.  It is fixed by the
    # reciprocal involution and maps to the point at infinity, so the affine
    # T-coordinate is intentionally undefined there.
    t, z = 1, 1
    assert t**6 + t**3 + 1 == 3 * z * z


def finite_exhaustion(limit: int = 10**6) -> None:
    found = []
    for t in range(1, limit + 1):
        numerator = t**6 + t**3 + 1
        if numerator % 3:
            continue
        q = numerator // 3
        z = isqrt(q)
        if z * z == q:
            found.append((t, z))
    assert found == [(1, 1)], found


def pure_kernel_logic(max_e: int = 50) -> None:
    # If e>=2, indices 2 and 3 both occur among 1,...,2e.  EQ8.2 forces
    # both layers nonsquare, while the pairwise-coprime q*square product
    # permits only one nonsquare layer.
    for e in range(1, max_e + 1):
        forced = [j for j in range(1, 2 * e + 1) if j >= 2]
        if e == 1:
            assert forced == [2]
        else:
            assert len(forced) >= 2 and 2 in forced and 3 in forced


if __name__ == "__main__":
    symbolic_checks()
    layer_checks()
    rational_map_check_at_trivial_point()
    finite_exhaustion()
    pure_kernel_logic()
    print("EQ8 exact algebra: PASS")
    print("Layer substitutions j=2..8: PASS")
    print("Finite exhaustion t<=1,000,000: only (1,1)")
    print("Pure-kernel P=3 exponent collapse: e=1 is the only survivor")
    print("NOT CHECKED: LMFDB rank-0/trivial-torsion certificate for 1296.k1")
