"""Exact seven-dimensional description for one missing block."""

import json
from itertools import combinations
from pathlib import Path
from exact import DD, dot, rank, unit, norm

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def neg(x):
    return tuple(-v for v in x)


def facets():
    d, a, b, c, r, s, t = (unit(7, i) for i in range(7))
    G = [add(d, neg(x)) for x in [a, b, c, r, s, t]]
    for tr in [(a, b, r), (a, c, s), (t, b, r), (t, c, s)]:
        for x in tr:
            G.append(add(*tr, neg(x), neg(x)))
    for x in [b, c, r, s]:
        G.extend([add(a, x, neg(t)), add(t, x, neg(a))])
    for x in [b, r]:
        for y in [c, s]:
            G.append(add(d, a, t, neg(x), neg(y)))
    return G


def rk5(U):
    A = [list(row) for row in U]
    n = 0
    for j in range(len(A[0])):
        i = next((k for k in range(n, len(A)) if A[k][j] % 5), None)
        if i is None:
            continue
        A[i], A[n] = A[n], A[i]
        for k in range(n + 1, len(A)):
            A[k] = [(u * A[n][j] - v * A[k][j]) % 5 for u, v in zip(A[k], A[n])]
        n += 1
    return n


def subrank(B, I, J):
    return rk5(
        [[B[i][j][2 * p + q] for j in J for q in (0, 1)] for i in I for p in (0, 1)]
    )


def verify(tup):
    v, (M, X, Y) = tup
    assert len(v) == 7 and v[0] in (1, 2)
    assert all(
        len(z) == 4 and all(type(i) == int and 0 <= i < 5 for i in z) for z in (M, X, Y)
    )
    I = (1, 0, 0, 1)
    B = [[I, I, I], [I, add(I, M), add(I, X)], [I, add(I, Y), (0, 0, 0, 0)]]
    d, a, b, c, r, s, t = [j * 2 // v[0] for j in v]
    get = lambda R, C: subrank(B, R, C)
    for i in range(3):
        for j in range(3):
            assert get([i], [j]) == (0 if i == j == 2 else d)
    ranks = [
        get(R, C) - d
        for R in combinations(range(3), 2)
        for C in combinations(range(3), 2)
    ]
    assert ranks == [a, b, r, c, d, d, s, d, d]
    assert get(range(3), range(3)) == 2 * d + t
    return tuple(v)


def main():
    A = facets()
    data = json.loads(Path("corner.json").read_text())
    V = set(map(verify, data))
    assert len(V) == len(data) == 36 and len(set(A)) == len(A) == 30
    assert rank(V) == rank(A) == 7
    assert all(dot(f, v) >= 0 for f in A for v in V)
    assert all(rank(v for v in V if not dot(f, v)) == 6 for f in A)
    assert all(rank(f for f in A if not dot(f, v)) == 6 for v in V)
    assert all(norm(v) == v for v in V)
    assert set(DD(A, 7)) == V
    assert set(DD(list(reversed(A)), 7)) == V
    assert set(DD(sorted(V), 7)) == set(A)
    assert sum(v[0] == 1 for v in V) == 14
    print("One zero block. Dimension 7, 30 facets, 36 extreme rays.")
    print(
        "All 36 realized by 2 x 2 blocks over GF(5). Both primal orders and dual enumeration agree."
    )


if __name__ == "__main__":
    main()
