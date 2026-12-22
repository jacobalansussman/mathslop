#!/usr/bin/env python3
"""Exact algebra and finite regression checks for ES10.

This script does not prove the Mordell--Weil rank of LMFDB curve 200.d2.
"""

from math import isqrt
import sympy as sp


def symbolic_checks() -> None:
    t, W, U, V, s, D, z, X, Y, x, y = sp.symbols(
        "t W U V s D z X Y x y"
    )

    phi5 = t**4 + t**3 + t**2 + t + 1
    # Quotient by the reciprocal involution.
    assert sp.expand(phi5 / t**2 - ((t + 1 / t) ** 2 + (t + 1 / t) - 1)) == 0

    U_of_s = (2 * s**2 - 10 * s + 15) / (s**2 - 5)
    V_line = 5 + s * (U - 2)
    conic_intersection = sp.factor(V_line**2 - 5 * (U**2 + U - 1))
    assert conic_intersection == (U - 2) * (
        U * s**2 - 5 * U - 2 * s**2 + 10 * s - 15
    )
    quotient_rhs = (
        -5 * (2 * s - 5) * (4 * s**2 - 10 * s + 5) / (s**2 - 5) ** 2
    )
    assert sp.simplify(U_of_s**2 - 4 - quotient_rhs) == 0

    cubic = sp.expand(-5 * (2 * s - 5) * (4 * s**2 - 10 * s + 5))
    assert cubic == -40 * s**3 + 200 * s**2 - 300 * s + 125

    # X=-40s, Y=-40z transforms z^2=cubic to E.
    e_rhs = X**3 + 200 * X**2 + 12000 * X + 200000
    assert sp.expand(e_rhs.subs(X, -40 * s) - 1600 * cubic) == 0

    # X=4x-68, Y=8y gives the minimal model 200.d2.
    min_rhs = x**3 - x**2 - 83 * x - 88
    assert sp.expand(e_rhs.subs(X, 4 * x - 68) / 64 - min_rhs) == 0
    assert min_rhs.subs(x, -8) == 0

    # The torsion point x=-8 corresponds to s=5/2, then z=D(s^2-5)=0.
    assert sp.solve(sp.Eq(17 - 10 * s, -8), s) == [sp.Rational(5, 2)]
    assert sp.Rational(5, 2) ** 2 - 5 == sp.Rational(5, 4)


def finite_integer_search(limit: int = 5_000_000) -> int:
    tested = 0
    for t in range(6, limit + 1, 5):  # t == 1 mod 5 and t > 1
        f = (t**4 + t**3 + t**2 + t + 1) // 5
        y = isqrt(f)
        assert y * y != f, (t, y)
        tested += 1
    return tested


def known_p3_counterexample() -> None:
    value = (313**2 + 313 + 1) // 3
    assert value == 181**2


if __name__ == "__main__":
    symbolic_checks()
    tested = finite_integer_search()
    known_p3_counterexample()
    print("ES10 symbolic identities: PASS")
    print(f"P=5 integer regression tests: PASS ({tested} values, t <= 5,000,000)")
    print("P=3 normalized-square counterexample: PASS")
    print("Mordell--Weil rank/torsion of 200.d2: EXTERNAL INPUT (not checked here)")
