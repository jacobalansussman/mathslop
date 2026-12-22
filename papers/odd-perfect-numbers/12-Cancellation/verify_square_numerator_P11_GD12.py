#!/usr/bin/env python3
"""Exact checks for GD12.  No Jacobian rank or Chabauty claim is made."""

from math import isqrt
import sympy as sp

t, y, z, u = sp.symbols("t y z u")
phi = sum(t**i for i in range(11))
H = 2*t**4 + 3*t**3 + t**2 + 3*t + 2
A = (t - 1) * H
V = t * (t**3 + 1)
B = t**8 + t**7 + t**6 + t**2 + t + 1

assert sp.expand(4*phi - A**2 - 11*V**2) == 0
assert sp.expand(-t*phi + B*(t**3 + 1)) == 1

# Reciprocal genus-four model and its two genus-two quotients.
T = (1 + z) / (1 - z)
F = sp.cancel((1-z)**10 * sum(T**i for i in range(11)))
F_expected = z**10 + 55*z**8 + 330*z**6 + 462*z**4 + 165*z**2 + 11
assert sp.expand(F - F_expected) == 0

P = u**5 + 55*u**4 + 330*u**3 + 462*u**2 + 165*u + 11
Prev = 11*u**5 + 165*u**4 + 462*u**3 + 330*u**2 + 55*u + 1
assert sp.expand(F_expected.subs(z**2, u) - P) == 0
assert sp.expand(u**5 * P.subs(u, 1/u) - Prev) == 0
second_rhs = sp.expand(11*Prev)
assert second_rhs == 121*u**5 + 1815*u**4 + 5082*u**3 + 3630*u**2 + 605*u + 11

# Mod-3 orientation check.  For t=1 mod 3, y=+/-1 and V=2.
sq3 = {a*a % 3 for a in range(3)}
orientation_two_survives = False
for yy in (1, 2):
    rr = (2*yy - 2) * pow(4, -1, 3) % 3
    ss = (2*yy + 2) * pow(4, -1, 3) % 3
    if rr in sq3 and ss * pow(11, -1, 3) % 3 in sq3:
        orientation_two_survives = True
assert not orientation_two_survives

# Exact mod-5 table for RS=C/4 and S^2-11R^2=V/2.
table = []
for tv in range(5):
    hv = (2*tv**4 + 3*tv**3 + tv**2 + 3*tv + 2) % 5
    c = (tv-1)*hv*pow(44, -1, 5) % 5
    v = tv*(tv**3+1)*pow(2, -1, 5) % 5
    sols = [(R,S) for R in range(5) for S in range(5)
            if R*S % 5 == c and (S*S-11*R*R-v) % 5 == 0]
    table.append((tv, c, v, len(sols)))
assert table == [(0,2,0,0), (1,0,1,4), (2,2,4,0), (3,4,2,0), (4,3,0,0)]

# Mod-8 obstruction to t=5 after t=1 mod 4.
sq8 = {a*a % 8 for a in range(8)}
assert not any((S2 - 3*R2 - 7) % 8 == 0 for R2 in sq8 for S2 in sq8)

# Direct finite regression, restricted to the proved residue class.
checked = 0
for tv in range(1321, 500001, 1320):
    q, rem = divmod(sum(tv**i for i in range(11)), 11)
    assert rem == 0
    assert isqrt(q)**2 != q
    checked += 1

print("GD12 exact algebra and residue checks: PASS")
print("mod-5 table:", table)
print("necessary condition for odd solutions: t == 1 (mod 1320)")
print("second genus-2 quotient: v^2 =", second_rhs)
print(f"finite regression: {checked} candidates through t=500000")
print("P=11 rational-point problem remains OPEN")

