"""Small gain graphs. Exhaustion by markings, with exact Tietze reductions."""

from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")


def partitions(n):
    if n == 0:
        yield ()
        return
    for p in partitions(n - 1):
        for i in range(max(p, default=-1) + 2):
            yield p + (i,)


def mask(p):
    return sum(
        1 << k
        for k, (i, j) in enumerate(combinations(range(len(p)), 2))
        if p[i] == p[j]
    )


def permaps(n):
    pairs = list(combinations(range(n), 2))
    return [
        tuple(pairs.index(tuple(sorted((a[i], a[j])))) for i, j in pairs)
        for a in permutations(range(n))
    ]


def all_patterns(r, c):
    # backtrack through row pairs with column equivalences
    R = list(combinations(range(r), 2))
    C = list(combinations(range(c), 2))
    P = sorted(mask(p) for p in partitions(c))
    Q = sorted(mask(p) for p in partitions(r))
    opts = []
    for k in range(len(R)):
        i, j = R[k]
        opts.append(
            [
                (R.index(tuple(sorted((i, x)))), R.index(tuple(sorted((j, x)))))
                for x in range(r)
                if x != i
                and x != j
                and tuple(sorted((i, x))) in R[:k]
                and tuple(sorted((j, x))) in R[:k]
            ]
        )

    @lru_cache(None)
    def allowed(pos, neg):
        return [m for m in P if m & pos == pos and not m & neg]

    def rows(t):
        k = len(t)
        if k == len(R):
            yield t
            return
        pos = neg = 0
        for a, b in opts[k]:
            pos |= t[a] & t[b]
            neg |= t[a] ^ t[b]
        for m in allowed(pos, neg):
            yield from rows(t + (m,))

    G = permaps(r)
    H = [
        {m: sum(1 << k for k, i in enumerate(g) if (m >> i) & 1) for m in P}
        for g in permaps(c)
    ]
    seen = set()
    for t in rows(()):
        if t in seen:
            continue
        forms = [t]
        if r == c:
            forms.append(
                tuple(
                    sum(1 << i for i, x in enumerate(t) if x >> j & 1)
                    for j in range(len(R))
                )
            )
        for s in forms:
            for g in H:
                v = tuple(g[x] for x in s)
                for p in G:
                    seen.add(tuple(v[i] for i in p))
        yield t
    assert len(seen) == {(3, 5): 24670, (4, 4): 164928}[r, c]


# Signed generator indices represent free words. Index zero is the identity.
def inv(w):
    return tuple(-i for i in reversed(w))


def red(w, cy=True):
    a = []
    for x in w:
        if not x:
            continue
        if a and a[-1] == -x:
            a.pop()
        else:
            a.append(x)
    if cy:
        while a and a[0] == -a[-1]:
            a = a[1:-1]
    return tuple(a)


def canon(w):
    w = red(w)
    return min((a[i:] + a[:i] for a in (w, inv(w)) for i in range(len(w))), default=())


# Eliminate a generator with a single occurrence in one relator.
def simp(W):
    W = {canon(w) for w in W} - {()}
    while True:
        if not W:
            return ()
        X = sorted(W, key=lambda w: (len(w), w))
        op = next(
            (
                (w, i)
                for w in X
                for i, a in enumerate(w)
                if w.count(a) + w.count(-a) == 1
            ),
            None,
        )
        if op is None:
            return tuple(X)
        w, i = op
        a = w[i]
        q = w[i + 1 :] + w[:i]
        W = {
            canon(v for j in u for v in (inv(q) if j == a else q if j == -a else (j,)))
            for u in X
            if u != w
        } - {()}


# Complete the grid with free letters, then set the first row and column to I.
def rels(r, c, t):
    def v(i, a):
        return 1 + (i - 1) * (c - 1) + (a - 1) if i * a else 0

    return [
        (v(i, a), -v(j, a), v(j, b), -v(i, b))
        for (i, j), m in zip(combinations(range(r), 2), t)
        for l, (a, b) in enumerate(combinations(range(c), 2))
        if m >> l & 1
    ]


# Row/column permutations and optional transposition identify supports.
def masks(r, c):
    seen = set()
    perms = [(a, b) for a in permutations(range(r)) for b in permutations(range(c))]
    for m in range((1 << (r * c)) - 1, -1, -1):
        if m in seen:
            continue

        def ok(s):
            return s[0] * c + s[1]

        edges = [(i, j) for i in range(r) for j in range(c) if m >> ok((i, j)) & 1]
        for a, b in perms:
            seen.add(sum(1 << (a[i] * c + b[j]) for i, j in edges))
            if r == c:
                seen.add(sum(1 << (b[j] * c + a[i]) for i, j in edges))
        yield set(edges)


# Every induced simple cycle using at least three row vertices.
def longer(r, c, E):
    L = []
    for k in range(3, min(r, c) + 1):
        for I in combinations(range(r), k):
            for J in combinations(range(c), k):
                neighbors = {i: [a for a in J if (i, a) in E] for i in I}
                if not all(len(l) == 2 for l in neighbors.values()):
                    continue
                co = {a: [i for i in I if (i, a) in E] for a in J}
                if not all(len(l) == 2 for l in co.values()):
                    continue
                i = I[0]
                a = neighbors[i][0]
                cycle = []
                while True:
                    j = next(j for j in co[a] if j != i)
                    cycle += [(i, a, 1), (j, a, -1)]
                    if j == I[0]:
                        break
                    i = j
                    a = next(b for b in neighbors[i] if b != a)
                if len(cycle) == 2 * k:
                    L.append(cycle)
    return L


# All doubly transitive sets of marked rectangles on a specified support.
def edge_choices(r, c, E):
    C = list(combinations(range(c), 2))
    R = list(combinations(range(r), 2))
    allowed = []
    for i, j in R:
        P = sorted(
            {
                sum(
                    1 << k
                    for k, (x, y) in enumerate(C)
                    if p[x] == p[y] and all((u, v) in E for u in (i, j) for v in (x, y))
                )
                for p in partitions(c)
            }
        )
        T = [
            (R.index(tuple(sorted((i, z)))), R.index(tuple(sorted((j, z)))))
            for z in range(r)
            if z not in (i, j)
            and tuple(sorted((i, z))) < (i, j)
            and tuple(sorted((j, z))) < (i, j)
        ]
        allowed.append((P, T))

    def rows(t):
        if len(t) == len(R):
            yield t
            return
        P, T = allowed[len(t)]
        pos = neg = 0
        for a, b in T:
            pos |= t[a] & t[b]
            neg |= t[a] ^ t[b]
        for m in P:
            if m & pos == pos and not m & neg:
                yield from rows(t + (m,))

    yield from rows(())


def cases(r, c):
    count = 0
    for E in masks(r, c):
        L = longer(r, c, E)
        if not L:
            continue
        count += 1

        def v(i, j):
            return 1 + (i - 1) * (c - 1) + (j - 1) if i * j else 0

        F = [tuple(s * v(i, j) for i, j, s in u) for u in L]
        for t in edge_choices(r, c, E):
            W = rels(r, c, t)
            for m in range(1, 1 << len(L)):
                yield sorted(E), t, m, W + [w for i, w in enumerate(F) if m >> i & 1]
    assert count == {(3, 5): 13, (4, 4): 24}[r, c]


def typ(w):
    d = {}
    return tuple(
        tuple(d.setdefault(abs(i), len(d) + 1) * (1 if i > 0 else -1) for i in u)
        for u in w
    )


def blocks(n):
    # Group of same-column diagonal components with disjoint nontrivial supports.
    out = set()
    for p in partitions(n):
        out.add(
            tuple(
                sorted(
                    tuple(i for i, j in enumerate(p) if j == a)
                    for a in set(p)
                    if p.count(a) > 1
                )
            )
        )
    return sorted(out)


def by_label(r, c):
    from itertools import combinations_with_replacement

    seen = set()
    for labs in combinations_with_replacement(blocks(r), c):
        cols = tuple(j for p in labs for j in p)
        if len(cols) <= c or labs in seen:
            continue
        if min(sum(i in a for a in cols) for i in range(r)) < 2:
            continue
        for p in permutations(range(r)):
            seen.add(
                tuple(
                    sorted(
                        tuple(sorted(tuple(sorted(p[i] for i in t)) for t in h))
                        for h in labs
                    )
                )
            )
        yield labs


# Chordless cycles remain observable if no unused sibling in a selected
# label touches a selected row. Distinct components of one label may occur.
def extensions(r, c):
    for labs in by_label(r, c):
        K = [u for t in labs for u in t]
        n = len(K)
        E = {(i, j) for j, U in enumerate(K) for i in U}
        labels = [j for j, t in enumerate(labs) for u in t]

        def good(u):
            R = {i for i, j, s in u}
            C = {j for i, j, s in u}
            return all(
                not (R & set(K[a]))
                for j in C
                for a in range(n)
                if labels[j] == labels[a] and a not in C
            )

        L = [l for l in longer(r, n, E) if good(l)]

        def v(i, j):
            return 1 + (i - 1) * (n - 1) + j - 1 if i * j else 0

        F = [tuple(s * v(i, j) for i, j, s in u) for u in L]
        yield labs, E, n, F


# The manuscript reduces these residual presentations explicitly.
def family(W):
    u = typ(W)
    if not u:
        return "free"
    if len(u) == 1:
        w = u[0]
        mid = len(w) // 2
        if w[:mid] == w[mid:] and len(set(map(abs, w[:mid]))) == mid:
            return "C2"
        if w == (-1, -1, -1):
            return "C3"
        if w in ((-1, -2, 1, 2), (-1, 2, -3, -2, 1, 3)):
            return "Z2"
        if w in ((-1, -2, -1, 2), (-1, 2, -3, -2, 1, -4, -3, 4)):
            return "Klein"
    if u == ((-1, 2, 3, -1, 2, 3), (-1, 2, -4, -2, 1, -3, -4, 3)):
        return "Dinf"
    raise AssertionError(u)


def display(case, rows, expected):
    cnt = Counter(family(simp(w)) for w in rows)
    counts = tuple(cnt[i] for i in ("free", "C2", "C3", "Z2", "Klein", "Dinf"))
    assert counts == expected, (case, counts)
    assert sum(counts) == sum(cnt.values())
    print(case, sum(counts), *counts)


def extra(r, c):
    a = 0
    for labs, E, n, F in extensions(r, c):
        a += 1
        for t in edge_choices(r, n, E):
            W = rels(r, n, t)
            for m in range(1 << len(F)):
                yield W + [w for i, w in enumerate(F) if m >> i & 1]
    assert a == {(4, 4): 105, (5, 3): 151, (6, 2): 17}[r, c]


def nine():
    # Each entry uses the same row/column normalization as in the proof.
    # Input indices are zero based. The last rectangle is the only relator left.
    data = {(i, j): () for i in range(4) for j in range(5) if not i * j}
    data[1, 1] = (1,)
    data[2, 2] = (2,)
    steps = [
        (3, 4, 0, 0),
        (3, 3, 0, 0),
        (3, 2, 2, 0),
        (3, 1, 0, 2),
        (2, 4, 0, 2),
        (2, 1, 1, 0),
        (2, 3, 0, 1),
        (1, 2, 0, 0),
        (1, 4, 3, 2),
        (1, 3, 3, 1),
        (1, 3, 2, 4),
    ]
    for i, j, k, l in steps:
        assert i != k and j != l
        v = red(data[i, l] + inv(data[k, l]) + data[k, j], False)
        if (i, j) not in data:
            data[i, j] = v
        else:
            assert (i, j, k, l) == steps[-1]
            assert data[i, j] == (1, -2) and v == (-2, -2, 1)
            assert red((2, 2) + data[i, j] + (2,), False) == (2, 2, 1)
            assert red((2, 2) + v + (2,), False) == (1, 2)
    assert len(data) == 20
    for n in range(3, 100, 2):
        T = tuple((x + 1) % n for x in range(n))
        M = tuple(2 * x % n for x in range(n))
        assert len(set(M)) == n
        assert all(M[T[x]] == T[T[M[x]]] for x in range(n))
    print(
        "Nine labels. Eleven rectangles leave MT = T^2 M. Odd-cycle examples checked through 99."
    )


if __name__ == "__main__":
    print("Family total free C2 C3 Z^2 Klein Dinf")
    for r, c, rect, more in [
        (3, 5, (108, 3, 0, 0, 0, 0), (282, 0, 0, 0, 0, 0)),
        (4, 4, (331, 19, 1, 2, 1, 0), (1973, 0, 0, 1, 0, 0)),
    ]:
        display(f"R{r}{c}", (rels(r, c, t) for t in all_patterns(r, c)), rect)
        display(f"L{r}{c}", (w for *_, w in cases(r, c)), more)
    for r, c, counts in [
        (4, 4, (19818, 140, 0, 1, 1, 1)),
        (5, 3, (8300, 171, 0, 0, 0, 0)),
        (6, 2, (342, 0, 0, 0, 0, 0)),
    ]:
        display(f"S{r}{c}", extra(r, c), counts)
    nine()
