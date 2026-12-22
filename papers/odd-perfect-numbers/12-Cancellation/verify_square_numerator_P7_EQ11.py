#!/usr/bin/env python3
"""Exact algebra/regression checks for EQ11; does not certify Mordell--Weil rank."""

from math import isqrt
import sympy as sp

t, y, s, k, u, v, X, W, x, z = sp.symbols("t y s k u v X W x z")

phi7 = sum(t**i for i in range(7))
s_of_t = (t - 1) / (t + 1)
k_of_ty = 56 * y / (t + 1) ** 3
sextic = s**6 + 21*s**4 + 35*s**2 + 7

# Reciprocal identity: after replacing y^2 by Phi_7(t)/7, k^2 = 7*f(s).
reciprocal_residual = sp.factor(
    (k_of_ty**2 - 7 * sextic.subs(s, s_of_t)).subs(y**2, phi7 / 7)
)
assert reciprocal_residual == 0

# Second elliptic quotient of k^2=7*f(s), using u=1/s^2 and v=k/s^3.
quotient_residual = sp.expand(
    (7 * sextic / s**6).subs(s**-2, u)
    - (49*u**3 + 245*u**2 + 147*u + 7)
)
assert quotient_residual == 0

# Integral quotient model: X=49u, W=49v.
quotient_rhs = 49*u**3 + 245*u**2 + 147*u + 7
integral_rhs = X**3 + 245*X**2 + 7203*X + 16807
assert sp.expand(integral_rhs.subs(X, 49*u) - 49**2 * quotient_rhs) == 0

# Minimal change X=4x-83, W=8z.
minimal_rhs = x**3 - x**2 - 800*x + 8359
assert sp.expand(integral_rhs.subs(X, 4*x - 83) - 64*minimal_rhs) == 0


def invariants(a1, a2, a3, a4, a6):
    b2 = a1*a1 + 4*a2
    b4 = 2*a4 + a1*a3
    b6 = a3*a3 + 4*a6
    b8 = a1*a1*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3*a3 - a4*a4
    c4 = b2*b2 - 24*b4
    c6 = -b2**3 + 36*b2*b4 - 216*b6
    disc = -b2*b2*b8 - 8*b4**3 - 27*b6**2 + 9*b2*b4*b6
    return c4, c6, disc, sp.Rational(c4**3, disc)


old_inv = invariants(0, 245, 0, 7203, 16807)
min_inv = invariants(0, -1, 0, -800, 8359)
assert old_inv[0] == 2**4 * min_inv[0]
assert old_inv[1] == 2**6 * min_inv[1]
assert old_inv[2] == 2**12 * min_inv[2]
assert old_inv[3] == min_inv[3] == 12544
assert min_inv[2] == 2**4 * 7**10

# Twist correction: the source gives 7*v^2=cubic, not v^2=cubic.
untwisted = X**3 + 35*X**2 + 147*X + 49
assert untwisted.subs(X, 7) == 56**2
# With X=7u, equation (3) is exactly 7v^2=untwisted(X).
assert sp.expand(untwisted.subs(X, 7*u) - 7*quotient_rhs) == 0

# Finite search is only a regression test, never the proof.
checked = 0
for tv in range(2, 200001):
    if tv % 7 != 1:
        continue
    q, r = divmod(sum(tv**i for i in range(7)), 7)
    assert r == 0
    assert isqrt(q) ** 2 != q
    checked += 1

print("EQ11 exact symbolic checks: PASS")
print("minimal model: z^2 = x^3 - x^2 - 800*x + 8359")
print("invariants: discriminant=2^4*7^10, j=12544")
print(f"finite regression: {checked} values t == 1 (mod 7), 2 <= t <= 200000")
print("Mordell-Weil rank/torsion are external inputs and are NOT certified here")

