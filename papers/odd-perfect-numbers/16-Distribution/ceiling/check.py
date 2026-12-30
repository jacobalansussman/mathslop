"""Finite exact checks for the multiplicative rank draft. Run with Python 3.9+."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod

PRIMES = (3, 5, 7, 11, 13, 17)


def divisor_sum(p, n):
    return (p**n - 1) // (p - 1)


def test_corrections():
    """Exercise both signs and internal cancellations in the correction products."""
    tests = 0
    for lengths in product((3, 5), repeat=4):
        factors = [Q(p**n - 1, p**n) for p, n in zip(PRIMES, lengths)]
        for coeffs in product(range(-2, 3), repeat=4):
            if not any(coeffs):
                continue
            pos = prod((a**b for a, b in zip(factors, coeffs) if b > 0), start=Q(1))
            neg = prod((a**-b for a, b in zip(factors, coeffs) if b < 0), start=Q(1))
            assert gcd(pos.denominator, neg.denominator) == 1
            assert min(pos, neg) < 1 and pos != neg
            tests += 1
    return tests


def pivots(rows):
    """Exact elimination, recording the coordinates which distinguish row vectors."""
    basis = {}
    for row in rows:
        v = list(map(Q, row))
        for i, b in basis.items():
            v = [x - v[i] * y for x, y in zip(v, b)]
        if any(v):
            i = next(j for j, x in enumerate(v) if x)
            basis[i] = [x / v[i] for x in v]
    return list(basis)


def test_support():
    # Synthetic valuation rows with a nontrivial relation and a repeated row.
    rows = [(0, 0, 1, 0, 0), (1, 0, 0, 1, 0), (1, 0, 1, 1, 0),
            (0, 0, 0, 0, 1), (1, 1, 0, 0, 0), (0, 0, 0, 0, 1)]
    tests = 0
    for k in range(len(rows) + 1):
        for sub in combinations(rows, k):
            cols = pivots(sub)
            assert len(set(sub)) == len({tuple(v[i] for i in cols) for v in sub})
            for v in rows:
                if len(pivots(sub + (v,))) == len(cols):
                    assert all(not x or any(w[i] for w in sub) for i, x in enumerate(v))
                tests += 1
    return tests


def test_intervals():
    """Check telescoping and the interval covering count with arbitrary jump positions."""
    tests = 0
    for start in (0, 1, 2):
        for increments in product(range(3), repeat=8):
            ranks = [start]
            marks = {0, 1, 2}
            for j, inc in enumerate(increments):
                ranks.append(ranks[-1] + inc)
                if inc:
                    marks.update(range(max(0, j - 1), j + 4))
            ranks.append(ranks[-1])
            r = ranks[-1]
            capacity = ranks[1] + sum(ranks[j+1] - ranks[j-1]
                                      for j in range(1, len(ranks)-1))
            assert capacity == 2*r - start
            assert len(marks) + capacity + 2 <= 7*r + 5
            tests += 1
    return tests


def test_cover_sweep():
    """Exercise the abstract sweep with overlaps, point hits and endpoint equality."""
    tests = 0
    # The toy intervals use log heights on an integer grid. Only the order matters.
    windows = [(a, b) for a in range(7) for b in range(a + 1, 8)]
    for pair in combinations(windows, 2):
        for points in combinations(range(10), 2):
            x = power = double = 0
            while True:
                hits = [b for a, b in pair if a < x+2 and x <= b]
                singles = [v for v in points if x <= v < x+2]
                if hits:
                    x = max(x+2, max(hits)+1)
                    double += 1
                elif singles:
                    x += 2
                    power += 1
                else:
                    break
                assert double <= len(pair) and power <= len(points)
            assert all(b < x or x+2 <= a for a, b in pair)
            assert all(v < x or x+2 <= v for v in points)
            tests += 1
    return tests


def valuation_two(x):
    def ord2(n):
        return (n & -n).bit_length() - 1
    return ord2(x.numerator) - ord2(x.denominator)


def test_abundancy():
    """Exact finite products, with one component of exponent one at 5."""
    ns = (3, 2, 5, 3, 3, 5)
    exact = [Q(divisor_sum(p, n), p**(n-1)) for p, n in zip(PRIMES, ns)]
    top = [Q(p, p-1) for p in PRIMES]
    true = prod(exact)
    assert valuation_two(true) == 1
    tests = 0
    for choices in product(range(3), repeat=len(PRIMES)):
        terms = [(a, b, Q(1))[i] for a, b, i in zip(exact, top, choices)]
        approx = prod(terms)
        denom = prod(term.denominator for term in terms)
        error = sum((0, Q(1, p**n), Q(1, p))[i]
                    for p, n, i in zip(PRIMES, ns, choices))
        assert abs(true - approx) <= prod(top) * error
        assert denom % approx.denominator == 0
        assert approx == 2 or abs(approx - 2) >= Q(1, denom)
        if 1 in choices:
            assert valuation_two(approx) <= 0
        elif 2 in choices:
            assert approx < true
        tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    for check in (test_corrections, test_support, test_intervals, test_cover_sweep, test_abundancy):
        print(check.__name__, check(), "passed")
