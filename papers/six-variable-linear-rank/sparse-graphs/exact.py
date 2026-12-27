from itertools import combinations, permutations, product
from math import gcd, lcm
from fractions import Fraction as F
from functools import lru_cache
import json, os


def comb(x, y, s, t):
    return tuple(a * s + b * t for a, b in zip(x, y))


def norm(x):
    g = gcd(*x)
    return tuple(v // g for v in x) if g > 1 else tuple(x)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def unit(n, i):
    return tuple(int(i == j) for j in range(n))


def invrows(A, n):
    # diagonal pivot basis and dual columns
    C = [unit(n, i) for i in range(n)]
    used = []
    free = set(range(n))
    for j, row in enumerate(A):
        d = [dot(row, c) for c in C]
        p = next((i for i in sorted(free) if d[i]), None)
        if p is None:
            continue
        free.remove(p)
        used.append((p, j))
        if d[p] < 0:
            C[p] = tuple(-x for x in C[p])
            d[p] = -d[p]
        for i in range(n):
            if i != p and d[i]:
                C[i] = norm(comb(C[i], C[p], d[p], -d[i]))
        if not free:
            break
    assert not free
    return [j for i, j in used], [C[i] for i, j in used]


def add(rays, row, bit, n):
    # rays dict tuples->bitmask of active constraints
    P = []
    N = []
    out = {}
    for x, b in rays.items():
        s = dot(x, row)
        if s > 0:
            P.append((x, b, s))
            out[x] = b
        elif s < 0:
            N.append((x, b, s))
        else:
            out[x] = b | bit
    if N:
        assert P
        pop = (
            int.bit_count if hasattr(int, "bit_count") else lambda i: bin(i).count("1")
        )
        for x, b, s in N:
            for y, c, t in P:
                h = b & c
                if pop(h) < n - 2:
                    continue
                if any(h & m == h and m != b and m != c for m in rays.values()):
                    continue
                out[norm(comb(y, x, -s, t))] = h | bit
    return out


def DD(A, n):
    ind, C = invrows(A, n)
    mask = sum(1 << i for i in ind)
    R = {x: mask ^ (1 << i) for x, i in zip(C, ind)}
    for j, row in enumerate(A):
        if j not in ind:
            R = add(R, row, 1 << j, n)
    return R


def rank(rows):
    P = {}
    for x in rows:
        for j in range(len(x)):
            if not x[j]:
                continue
            if j not in P:
                P[j] = x
                break
            y = P[j]
            v = tuple(a * y[j] - b * x[j] for a, b in zip(x, y))
            if not any(v):
                break
            x = norm(v)
    return len(P)
