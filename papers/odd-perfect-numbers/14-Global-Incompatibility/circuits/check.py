"""Exact prefix support checks for the rank argument in README.md.

The output matrix can come from any divisor sums. No example is assumed
to be an odd perfect number. Uses only the Python standard library.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def check(condition):
    if not condition:
        raise ArithmeticError("failed check")


def factor(n):
    out = Counter()
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] += 1
            n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        out[n] += 1
    return out


def primes(n):
    return [k for k in range(3, n+1, 2) if factor(k) == {k: 1}]


def prefix(rows):
    """Sort by positive integer scale, retain independent original rows."""
    basis = {}
    seen = set()
    pivots = []
    report = []
    for scale, original in sorted(rows, key=lambda pair: pair[0]):
        check(scale >= 1 and all(v > 0 for v in original.values()))
        residual = {p: Fraction(v) for p, v in original.items()}
        seen.update(original)
        while residual:
            p = min(residual)
            c = residual[p]
            if p not in basis:
                basis[p] = {q: v/c for q, v in residual.items()}
                pivots.append(original)
                break
            for q, v in basis[p].items():
                w = residual.get(q, 0)-c*v
                if w:
                    residual[q] = w
                else:
                    residual.pop(q, None)
        check(seen == set().union(*pivots))
        report.append((len(pivots), len(seen)))
    return report


def run():
    # Includes repeated columns, repeated rows, zero rows and dependencies.
    choices = [{p: v for p, v in zip((5, 7, 11), t) if v}
               for t in product(range(3), repeat=3)]
    trials = 0
    for a, b, c in product(choices, repeat=3):
        prefix([(1, a), (2, b), (3, c)])
        trials += 1
    rows = [(x**a, factor((x**(a+1)-1)//(x-1)))
            for x in primes(97) for a in (2, 4)]
    # This test only uses complete integer divisor sums, without a graph.
    for power, values in rows:
        n = prod(p**v for p, v in values.items())
        check(power < n < 2*power)
    report = prefix(rows)
    # An actual two-vertex family from Circuits, Section 10.
    # S_2(3)=13. Use odd n divisible once by 3 and set a_13=n-1.
    for n in (3, 15, 21, 33, 39, 51):
        g = (13**n-1)//12
        check(g % 3 == 0 and g % 9 and g % 13)
        check((g//3) > 1 and (3**3-1)//2 == 13)
    # Two examples sharing the same final rank can differ at an early
    # prefix because their support enters at different scales.
    sparse = prefix([(1, {5: 1}), (2, {5: 2}), (100, {7: 1})])
    early = prefix([(1, {5: 1}), (2, {7: 1}), (100, {5: 1, 7: 1})])
    check(sparse == [(1, 1), (1, 1), (2, 2)])
    check(early == [(1, 1), (2, 2), (2, 2)])
    print(trials, "ordered matrices checked")
    print(len(rows), "geometric sums, final (rank, support)", report[-1])
    print("late versus early support", sparse, early)
    print("six local cycles checked")


if __name__ == "__main__":
    run()
