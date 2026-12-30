"""Finite checks for Concentration.md. Run with python verify.py.
These use arbitrary binary matrices and positive sequences, not hypothetical
odd perfect numbers. No abc assertion is tested.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import sqrt


def pivots(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length()
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def union(rows):
    result = 0
    for row in rows:
        result |= row
    return result


# Every quadratic column has at most two nonzero entries.
columns = [n for n in range(32) if bin(n).count("1") <= 2]
for group in product(columns, repeat=4):
    assert bin(union(group)).count("1") <= 2*pivots(group)
print(len(columns)**4, "quadratic column systems checked")


def filtration(rows, weights):
    def weight(row):
        return sum(w for j, w in enumerate(weights) if row & (1 << j))
    rows = sorted(rows, key=weight)
    basis = []
    for row in rows:
        if pivots(basis + [row]) > len(basis):
            basis.append(row)
        assert row & ~union(basis) == 0
        if row == 0:
            continue
        v = 0
        for i, u in enumerate(basis):
            assert 16*v < weight(row)
            v += weight(u)
            if 16*v >= weight(row):
                break
        else:
            raise AssertionError("missing assignment")
        assert row & ~union(basis[:i])
    for j in range(1, len(basis)+1):
        sub = [r for r in rows if weight(r) <= weight(basis[j-1])]
        j0 = pivots(sub)  # include ties at cutoff
        for i in range(j0+1):
            outside = ~union(basis[:i])
            assert pivots([r & outside for r in sub]) <= j0-i

    w = [weight(r) for r in basis]
    d = len(w)
    prefix = sum(2**(d-i)*sqrt(sum(w[:i+1])) for i in range(d))
    suffix = sum(2**i*sqrt(sum(w[i:])) for i in range(d))
    assert prefix <= 2*sum(2**(d-i)*sqrt(x) for i, x in enumerate(w))
    assert suffix <= 2*sum(2**i*sqrt(x) for i, x in enumerate(w))


rng = Random(8128)
for _ in range(500):
    size = rng.randrange(2, 13)
    weights = [rng.randrange(1, 101)**4 for _ in range(size)]
    rows = [rng.randrange(2**size) for _ in range(20)]
    filtration(rows, weights)
print("500 weighted parity filtrations checked")


for a in range(4, 500):
    assert F(19, 20)*(a+1)-2-F(a, 2) >= F(3*a, 16)
    assert F(9*a, 16) < a-1-F(a, 8)
assert (2-F(1, 2)+F(1, 4))/2 == F(7, 8)
assert 2*sqrt(F(1, 64)) == F(1, 4)

# Saturate the upper bound in the recurrence, with initial cost 1.
for bits in product([0, 1], repeat=9):
    for A in (4, 19, 101):
        C = 5
        roots = []
        total = 1
        for i, b in enumerate(bits, start=1):
            term = C*(1+sum(2**(i-j)*A**bits[j-1]*v
                            for j, v in enumerate(roots, start=1)))
            assert F(term, 2**i) <= C*total
            total += F(term*A**b, 2**i)
            assert total <= (1+C)**i*A**sum(bits[:i])
            roots.append(term)
print("Constants and weighted recurrences checked")
