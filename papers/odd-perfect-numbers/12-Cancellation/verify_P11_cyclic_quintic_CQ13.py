#!/usr/bin/env python3
"""Exact algebra/regression checks for CQ13.  Not a class-group or Lean proof."""

from fractions import Fraction
from math import isqrt
import sympy as sp

t, U, R, T = sp.symbols("t U R T")

phi = sum(t**i for i in range(11))
a = (t - 1) / 2
b = (t + 1) / 2
P = U**5 + 55*U**4 + 330*U**3 + 462*U**2 + 165*U + 11
h = T**5 - 55*T**4 + 330*T**3 - 462*T**2 + 165*T - 11
m = R**5 + R**4 - 4*R**3 - 3*R**2 + 3*R + 1

# The genus-two expression is exactly the cyclic-quintic norm.
assert sp.factor(b**10 * P.subs(U, (a/b)**2) - phi) == 0

# theta=(2-r)/(2+r), with r=2(1-theta)/(1+theta).
transformed = sp.factor((1 + T)**5 * m.subs(R, 2*(1-T)/(1+T)))
assert sp.expand(transformed + h) == 0

# Polynomial and field discriminants used in the proof.
assert sp.discriminant(h, T) == 2**40 * 11**4
assert sp.discriminant(m, R) == 11**4
assert h.subs(T, 0) == -11

# Exact Minkowski bound: 5!/5^5 * sqrt(11^4) < 5.
minkowski = Fraction(120 * 121, 5**5)
assert minkowski == Fraction(2904, 625)
assert minkowski < 5

def prime_factors_degrees(poly, variable, prime):
    coeff, fs = sp.factor_list(poly, modulus=prime)
    return sorted([sp.degree(f, variable) for f, exponent in fs for _ in range(exponent)])

# 2 and 3 are inert in the real cyclic quintic.
assert prime_factors_degrees(m, R, 2) == [5]
assert prime_factors_degrees(m, R, 3) == [5]

# For unramified primes in a cyclic extension of degree five: split iff +/-1 mod 11,
# otherwise inert.  Check the first several hundred primes as a regression.
tested = 0
for ell in list(sp.primerange(2, 1000)):
    if ell == 11:
        continue
    degs = prime_factors_degrees(m, R, ell)
    expected = [1,1,1,1,1] if ell % 11 in (1,10) else [5]
    assert degs == expected, (ell, degs, expected)
    tested += 1

# Unit signatures.  Embeddings are indexed by k=1,...,5 for 2cos(2*pi*k/11).
# Multiplication by 2 modulo +/-1 generates the Galois 5-cycle.
def canonical_mod_11(x):
    x %= 11
    return min(x, 11-x)

ks = list(range(1, 6))
perm = [ks.index(canonical_mod_11(2*k)) for k in ks]
base = [0,0,1,1,1]  # signs of 2cos(2*pi*k/11): 1 means negative
rows = []
v = base
for _ in range(5):
    rows.append(v)
    v = [v[perm[i]] for i in range(5)]

def gf2_rank(matrix):
    words = [sum((bit & 1) << j for j, bit in enumerate(row)) for row in matrix]
    rank = 0
    for col in range(5):
        pivot = next((i for i in range(rank, len(words)) if (words[i] >> col) & 1), None)
        if pivot is None:
            continue
        words[rank], words[pivot] = words[pivot], words[rank]
        for i in range(len(words)):
            if i != rank and ((words[i] >> col) & 1):
                words[i] ^= words[rank]
        rank += 1
    return rank

assert gf2_rank(rows) == 5

# Finite sanity scan of the already-proved t == 1 mod 1320 progression.
checked = 0
for tv in range(1321, 500001, 1320):
    q, rem = divmod(sum(tv**i for i in range(11)), 11)
    assert rem == 0 and isqrt(q)**2 != q
    checked += 1

print("CQ13 exact algebra and splitting checks: PASS")
print("Minkowski bound:", minkowski)
print("unit-signature rows:", rows, "rank=5")
print("unramified splitting regression primes:", tested)
print("finite t scan candidates:", checked)
print("proved reduction target: a^2 + theta*b^2 = theta*delta^2")
print("general P=11 nonexistence remains OPEN")

