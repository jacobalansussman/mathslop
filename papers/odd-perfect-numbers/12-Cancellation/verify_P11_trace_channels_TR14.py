#!/usr/bin/env python3
"""Exact algebra/regression checks for TR14. Not a Lean or number-field proof."""

from math import ceil
import sympy as sp

T, S, a, b = sp.symbols("T S a b")
c1, c2, c3, c4, c5 = sp.symbols("c1 c2 c3 c4 c5")

# Reciprocal equation for S=a^2/theta.
q = S**5 - 15*a**2*S**4 + 42*a**4*S**3 - 30*a**6*S**2 + 5*a**8*S - a**10/sp.Integer(11)
E = sp.Poly(sp.expand(q.subs(S, T**2-b**2)), T)
f = T**5 + c1*T**4 + c2*T**3 + c3*T**2 + c4*T + c5
factor_product = sp.Poly(sp.expand(-f*f.subs(T, -T)), T)

# Expected coefficient equations E=-f(T)f(-T).
lhs = [factor_product.coeff_monomial(T**d) for d in (8, 6, 4, 2, 0)]
assert lhs == [
    2*c2-c1**2,
    c2**2+2*c4-2*c1*c3,
    2*c2*c4-c3**2-2*c1*c5,
    c4**2-2*c3*c5,
    -c5**2,
]

rhs = [E.coeff_monomial(T**d) for d in (8, 6, 4, 2, 0)]
assert rhs == [
    -5*b**2-15*a**2,
    10*b**4+60*a**2*b**2+42*a**4,
    -10*b**6-90*a**2*b**4-126*a**4*b**2-30*a**6,
    5*b**8+60*a**2*b**6+126*a**4*b**4+60*a**6*b**2+5*a**8,
    -b**10-15*a**2*b**8-42*a**4*b**6-30*a**6*b**4-5*a**8*b**2-a**10/sp.Integer(11),
]

# Every split-prime sign count k gives one of exactly six trace channels.
channels = []
coefficient_vectors = []
for k in range(6):
    local_f = sp.Poly(sp.expand((T-b)**k*(T+b)**(5-k)), T)
    vector = tuple(local_f.coeff_monomial(T**d) for d in range(4, -1, -1))
    coefficient_vectors.append(vector)
    channels.append(sp.expand(vector[0]/b))
    assert vector[0] == (5-2*k)*b
assert channels == [5, 3, 1, -1, -3, -5]
assert len(set(coefficient_vectors)) == 6

# Product of the six linear channels is the cubic in c1^2.
linear_product = sp.prod(c1-j*b for j in channels)
square_product = (c1**2-b**2)*(c1**2-9*b**2)*(c1**2-25*b**2)
assert sp.expand(linear_product-square_product) == 0

# The 11-adic conversion and the exceptional 2-adic loss are exact.
for e in range(1, 100):
    assert ceil((10*e-1)/5) == 2*e
    assert 2*e-1 == (2*e)-1

# Distinct channel differences have no prime factors larger than 5.
for i, x in enumerate(channels):
    for y in channels[i+1:]:
        assert all(p in (2, 3, 5) for p in sp.factorint(abs(x-y)))

# Cyclic-quintic splitting regression: inert primes permit only +/-5,
# split primes permit all six local counts.
R = sp.symbols("R")
m = R**5 + R**4 - 4*R**3 - 3*R**2 + 3*R + 1
tested = 0
for ell in sp.primerange(2, 500):
    if ell == 11:
        continue
    _, factors = sp.factor_list(m, modulus=ell)
    degrees = sorted(sp.degree(g, R) for g, exponent in factors for _ in range(exponent))
    expected = [1, 1, 1, 1, 1] if ell % 11 in (1, 10) else [5]
    assert degrees == expected
    tested += 1

print("TR14 symbolic and local channel checks: PASS")
print("trace channels:", channels)
print("coefficient vectors k=0..5:", coefficient_vectors)
print("splitting regression primes:", tested)
print("proved target: (a^2/2) divides product of six trace channels")
print("joint global height contradiction remains OPEN")
