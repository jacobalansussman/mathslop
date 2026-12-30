"""Finite elementary checks for Projection.md. Standard Python 3.10+."""
from fractions import Fraction as F
from itertools import product


def span(rows):
    values = {0}
    for row in rows:
        values |= {v ^ row for v in values}
    return values


def projections():
    checks = 0
    # All 3 by 5 binary matrices with column suffix projections.
    for rows in product(range(32), repeat=3):
        space = span(rows)
        for cut in range(6):
            images = {v >> cut for v in space}
            small = {v for v in space if v < 2**cut}
            assert len(space) == len(small)*len(images)
            assert images == span([v >> cut for v in rows])
            checks += 1
    return checks


def harmonic():
    # Exhaust finite rational spacings for the normalized log heights
    # log(x)/log(q). The proof allows arbitrary real spacings >= 1.
    checks = 0
    for n in range(1, 8):
        bound = sum(F(1, j) for j in range(1, n+1))
        for gaps in product((F(1), F(5, 4), F(3, 2), F(2)), repeat=n):
            height = value = F(0)
            for d in gaps:
                height += d
                value += 1/height
            assert value <= bound
            checks += 1
    return checks


def values():
    checks = 0
    for m, n in product(range(1, 51), range(-50, 51)):
        if n == 0:
            continue
        for beta in (3, -1):
            B = F(beta)**(2*m)*F(-3)**(-n)
            assert B**2 != F(3)**(2*m-2*n)
            checks += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Projections:", projections())
    print("Spacings:", harmonic())
    print("Constant comparisons:", values())
