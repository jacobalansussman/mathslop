"""Exact checks for Square-part-three-step-2026-12-21.md.

Python 3.10+, standard library only. Run with assertions enabled.
The finite searches are evidence, separate from the general proof.
"""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Run without -O")


def sieve(n):
    flag = bytearray(b"\x01") * (n + 1)
    flag[:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if flag[p]:
            flag[p * p:n + 1:p] = b"\x00" * (((n - p * p) // p) + 1)
    return flag, [p for p in range(2, n + 1) if flag[p]]


def factor(n, primes):
    out = {}
    for p in primes:
        if p * p > n:
            break
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def matmul(a, b):
    n = len(a)
    return [[sum(a[i][k] * b[k][j] for k in range(n))
             for j in range(n)] for i in range(n)]


def abstract_warning():
    # Full-edge graph: 2 -> 0 -> 1 and 3 -> 0 -> 1. It is acyclic.
    # Yet a three-step walk from 0 returns with certainty.
    q = [
        [F(0), F(1), F(0), F(0)],
        [F(0), F(0), F(1, 2), F(1, 2)],
        [F(1), F(0), F(0), F(0)],
        [F(1), F(0), F(0), F(0)],
    ]
    q3 = matmul(matmul(q, q), q)
    assert q3[0][0] == 1
    full = {(i, j) for i in range(4) for j in range(4) if q[i][j] == 1}
    assert full == {(0, 1), (2, 0), (3, 0)}
    print("abstract acyclic-full-edge control", q3[0][0])


def arithmetic_search(bound=200_000):
    flag, primes = sieve(bound)
    odd_primes = [p for p in primes if p > 2]
    # edge[target][source] is the target valuation, capped at two.
    edge = {}
    repeated = 0
    for source in odd_primes:
        fs = factor(source * source + source + 1, primes)
        for target, exponent in fs.items():
            if target <= bound and target != source and flag[target]:
                edge.setdefault(target, {})[source] = min(2, exponent)
                repeated += exponent >= 2

    two_full = []
    for p, first in edge.items():
        for q, epq in first.items():
            if epq < 1 or q == p:
                continue
            for r, eqr in edge.get(q, {}).items():
                if eqr >= 2 and len({p, q, r}) == 3 and edge.get(r, {}).get(p, 0) >= 2:
                    two_full.append((p, q, r))
    assert not two_full

    # Search the complete local support forced by Q^3[p,p] = 1.
    certainty = []
    for p in odd_primes:
        second = [r for r, e in edge.items() if e.get(p, 0) >= 2]
        if not second:
            continue
        options = []
        for q, epq in edge.get(p, {}).items():
            full = [(r,) for r in second if edge.get(q, {}).get(r, 0) >= 2]
            split = [(r, s) for r, s in combinations(second, 2)
                     if edge.get(q, {}).get(r, 0) >= 1
                     and edge.get(q, {}).get(s, 0) >= 1]
            for support in full + split:
                options.append((q, epq, support))
        for q, epq, support in options:
            if epq >= 2:
                certainty.append((p, ((q, support),)))
        for a, b in combinations(options, 2):
            if a[0] != b[0] and a[1] >= 1 and b[1] >= 1:
                certainty.append((p, ((a[0], a[2]), (b[0], b[2]))))
    assert not certainty

    print("prime bound", bound, "odd primes", len(odd_primes))
    print("capped edges", sum(map(len, edge.values())), "repeated-factor edges", repeated)
    print("two-full triangles", len(two_full), "certainty patterns", len(certainty))


def proof_controls():
    assert F(4, 3) * F(6, 5) * F(8, 7) * F(12, 11) < 2
    for p in range(13, 10_000, 2):
        # If distinct odd primes q1+q2+1=p, their product exceeds 2p.
        for q in range(3, (p - 1) // 2 + 1, 2):
            r = p - 1 - q
            if r > q:
                assert q * r > 2 * p
    assert 3 * 7 == 21 < 22  # Small numerical boundary; 11 has no roots of x^2+x+1.
    assert all((x * x + x + 1) % 11 for x in range(11))
    print("product and small-prime controls passed")


if __name__ == "__main__":
    proof_controls()
    abstract_warning()
    arithmetic_search()
