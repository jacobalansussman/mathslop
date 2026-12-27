"""One missing block, including all rectangular ranks and the old projection."""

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


def projection():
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
    assert len(v) in (7, 9) and v[0] in (1, 2)
    assert all(
        len(z) == 4 and all(type(i) == int and 0 <= i < 5 for i in z) for z in (M, X, Y)
    )
    I = (1, 0, 0, 1)
    B = [[I, I, I], [I, add(I, M), add(I, X)], [I, add(I, Y), (0, 0, 0, 0)]]
    d, a, b, c, r, s, t = [j * 2 // v[0] for j in v[:7]]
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
    if len(v) == 9:
        u, z = (j * 2 // v[0] for j in v[7:])
        # Recompute every nonempty subset rank independently.
        for mask in range(1, 64):
            R = tuple(i for i in range(3) if not (mask >> i) & 1)
            C = tuple(i for i in range(3) if (mask >> (3+i)) & 1)
            measured = get(R, C) if R and C else 0
            if not R or not C:
                expect = 0
            elif min(len(R), len(C)) == 1:
                expect = 0 if R == C == (2,) else d
            elif len(R) == len(C) == 3:
                expect = 2*d+t
            elif len(C) == 3:
                expect = d+z if R == (0,1) else 2*d
            elif len(R) == 3:
                expect = d+u if C == (0,1) else 2*d
            else:
                pairs = [(0,1),(0,2),(1,2)]
                expect = d+[[a,b,r],[c,d,d],[s,d,d]][pairs.index(R)][pairs.index(C)]
            assert measured == expect, (v, R, C, measured, expect)
    return tuple(v)


def main():
    d, a, b, c, r, s, t, u, z = (unit(9, i) for i in range(9))
    G = [add(d, a, t, neg(u), neg(z))]
    for m, f, g in [(u,c,s), (z,b,r)]:
        G.append(add(d, neg(m)))
        G.extend(add(m, neg(x)) for x in (a,f,g,t))
        G.extend(add(x,y,neg(m)) for x,y in [(a,f),(a,g),(f,g),(f,t),(g,t)])
    W = set(map(verify, json.loads(Path("corner9.json").read_text())))
    assert len(W) == 49 and rank(W) == rank(G) == 9
    assert len(set(G)) == 21 and sum(x[0] == 1 for x in W) == 14
    assert all(norm(v) == v and min(dot(f,v) for f in G) >= 0 for v in W)
    assert all(rank(v for v in W if not dot(f,v)) == 8 for f in G)
    assert all(rank(f for f in G if not dot(f,v)) == 8 for v in W)
    assert set(DD(G,9)) == set(DD(G[::-1],9)) == W
    assert set(DD(sorted(W),9)) == set(G)
    print("Full one-zero-block face. Dimension 9, 21 facets, 49 extreme rays.")
    print("All 63 ranks checked for every realization over GF(5).")
    A = projection()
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
    assert all(dot(f,w[:7]) >= 0 for w in W for f in A)
    print("Projection. Dimension 7, 30 facets, 36 extreme rays.")
    print(
        "All 36 realized by 2 x 2 blocks over GF(5). Both primal orders and dual enumeration agree."
    )


if __name__ == "__main__":
    main()

