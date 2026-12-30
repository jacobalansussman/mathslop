"""Finite tests for Branching.tex. Use Python 3 with assertions enabled."""
from fractions import Fraction as Q
from itertools import product
from math import gcd
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions to run these tests.")

x = sp.symbols("x")

def S(d, y):
    return sum(y**i for i in range(d+1))

def v2(n):
    assert n > 0
    return (n & -n).bit_length()-1

# Critical-point identity, separability, and the finite branch values.
for d in range(2, 30, 2):
    p = S(d, x)
    u = sp.diff(p, x)
    assert sp.expand((x-1)**2*u - (d*x**(d+1)-(d+1)*x**d+1)) == 0
    assert sp.gcd(p, u) == 1
    assert sp.gcd(u, sp.diff(u, x)) == 1
    t = sp.Symbol("t")
    f = sp.Poly(sp.resultant(p-t, u, x), t)
    assert f.degree() == d-1 and f.sqf_part().degree() == d-1
assert sp.Poly(sp.diff(S(4, x), x), x).is_irreducible
assert S(2, Q(-1, 2)) == Q(3, 4)
print("Critical points and distinct critical values checked through degree 28")

for d in range(4, 302, 2):
    vals = [v2(i) for i in range(1, d+1)]
    assert vals[0] == vals[-2] == 0 and vals[-1] >= 1
    for k in range(2, 501):
        assert k**(d+1) > (d+1)*k+d
    for n in range(2, 301):
        assert (d-1)*n-2*(n-1) > d-1
    assert 2*d-4 >= 4
for n in range(3, 302, 2):
    assert gcd(2, n) == 1
    assert all(Q(2*i, n) < 2 for i in range(1, n))
print("Newton polygon endpoints, rational-root bounds and ramification inequalities checked")

for a, k in product(range(2, 202, 2), range(1, 201)):
    allowed = (a-1-Q(1, 6))*k <= a
    assert allowed == (k == 1 or (a, k) == (2, 2))
for q in range(1, 10001):
    assert q*q < S(2, q) < (q+1)**2
for a in range(4, 70, 2):
    assert Q(a-1)-Q(4, 3) >= Q(5, 3)
    for m in range(1, 301):
        assert a*max(1, m-1) > m+1
print("Radical exceptions, quadratic gap, forward and singleton inequalities checked")

# Nonzero integral test cases for the two quadratic-cover formulas.
c, d, v = sp.symbols("c d v")
for b in range(2, 20, 2):
    p = S(b, v)
    assert sp.expand(d*d*S(2, p/d) - (p*p+d*p+d*d)) == 0
    assert sp.expand(d*d*((2*x+1)**2+3)-4*c*p**2 -
                     4*(d*d*S(2, x)-c*p**2)) == 0
for p in sp.primerange(5, 251):
    roots = [i for i in range(p) if S(2, i) % p == 0]
    for modulus in (p, p*p, p**3):
        if modulus > p:
            roots = [r + j*(modulus//p) for r in roots for j in range(p)
                     if S(2, r + j*(modulus//p)) % modulus == 0]
        if roots:
            assert p % 3 == 1 and len(roots) == 2 and sum(roots)+1 == modulus
print("Quadratic-cover substitutions and paired roots modulo prime powers checked")

# Verify exact telescope of the limiting weights and strict order of the
# constant terms of compositions with arbitrary positive odd scales.
cases = 0
for degrees in product((2, 4, 6), repeat=5):
    for scales in product((1, 3), repeat=5):
        h = Q(1)
        total = Q(0)
        previous = Q(0)
        for j, degree in enumerate(degrees):
            h /= degree
            total += (degree-1)*h
            assert total == 1-h
            t = Q(0)
            for i in reversed(range(j+1)):
                t = S(degrees[i], t)/scales[i]
            assert t > previous
            previous = t
        cases += 1
print("Reserve telescope and distinct constant terms verified for", cases, "scaled chains")

# The finite-window summation has only two boundary terms. No
# integrality, limiting or sign hypothesis is inferred from this test.
a, k, h, h_next, m, flag = sp.symbols("a k h h_next m flag")
e = h-(k-1)*h_next-m+flag
r = a*h-k*h_next-m
assert sp.expand(r - ((a-2)*h+e-flag+h-h_next)) == 0
print("Finite-window identity verified symbolically")
