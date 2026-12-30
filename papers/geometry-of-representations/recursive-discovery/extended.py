"""Four-copy transfer test on Noisy W. No model, fitting or search thresholds here."""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import prod

from finite import need, present
from finite.reference import equality as nw

N = 4
ORDERS = tuple(permutations(range(N)))
SEED = 723414
SIZE = 119


def plane(i, j, x, y):
    return sum(nw.edge(i, j, u, v) << (4*r+c)
               for r, u in enumerate(x) for c, v in enumerate(y))


@lru_cache(maxsize=32768)
def _columns(code, p):
    # Column signatures after row permutation p, with rows spaced four bits apart.
    m = sum(((code >> (4*r)) & 15) << (4*t) for t, r in enumerate(p))
    return tuple((m >> c) & 0x1111 for c in range(4))


def _pack(cols, q):
    a, b, c, d = q
    return cols[a] | cols[b] << 1 | cols[c] << 2 | cols[d] << 3


@lru_cache(maxsize=4096)
def _minpairs(code):
    best, choices = 1 << 16, []
    for p in ORDERS:
        cols = _columns(code, p)
        for q in ORDERS:
            a = _pack(cols, q)
            if a < best:
                best, choices = a, []
            if a == best:
                choices.append((p, q))
    return best, choices


def canonical(z):
    """Minimize (A,C,B) over all six role permutations and all copy relabelings."""
    best = (1 << 16,)*3
    for i, j, k in nw.perms:
        a, pq = _minpairs(plane(i, j, z[i], z[j]))
        if a > best[0]:
            continue
        B, C = plane(i, k, z[i], z[k]), plane(j, k, z[j], z[k])
        for p, q in pq:
            b, c = _columns(B, p), _columns(C, q)
            # Earlier bits are cheaper. Among tied C columns, minimize B.
            h = sorted(range(4), key=lambda u: (c[u], b[u]), reverse=True)
            best = min(best, (a, _pack(c, h), _pack(b, h)))
    a, c, b = best
    return a, b, c


def four_distinct(z):
    # Only source 2 has enough labels for four distinct neighborhoods.
    return len({tuple(nw.edge(i, 2, u, v) for i in (0, 1) for u in z[i])
                for v in z[2]}) == 4


@lru_cache(maxsize=1)
def targets():
    words = [list(combinations_with_replacement(s, N)) for s in nw.sets]
    return tuple(sorted({canonical(z) for z in product(*words) if four_distinct(z)}))


@lru_cache(maxsize=8192)
def _groups(i, j, first):
    groups = [[] for _ in range(16)]
    for b in nw.sets[j]:
        groups[sum(nw.edge(i, j, a, b) << r for r, a in enumerate(first))].append(b)
    return tuple(tuple(g) for g in groups)


@lru_cache(maxsize=16384)
def _patterns(plane):
    return tuple(sum((plane >> (4*r+c) & 1) << r for r in range(4)) for c in range(4))


def domains(i, j, first, plane):
    groups = _groups(i, j, first)
    return tuple(groups[d] for d in _patterns(plane))


def features(j, k, Y, Z, C):
    """The 12 original features, with eight domains and 16 local pair tests."""
    widths = [len(d) for d in Y+Z]
    pairs = []
    for r, y in enumerate(Y):
        for c, z in enumerate(Z):
            expected = C >> (4*r+c) & 1
            pairs.append(sum(nw.edge(j, k, u, v) == expected for u in y for v in z)
                         / (len(y)*len(z)))
    return dict(
        width=sum(widths)/8, width_product=prod(widths),
        singleton=widths.count(1)/8,
        spread=max(widths)-min(widths),
        width_imbalance=abs(sum(map(len, Y))-sum(map(len, Z)))/4,
        reuse_y=len(set(Y)), reuse_z=len(set(Z)),
        pair_density=sum(pairs)/16, pair_squares=sum(x*x for x in pairs)/16,
        weak_pairs=sum(0 < a < 0.5 for a in pairs)/16,
        uncertain=sum(0 < a < 1 for a in pairs)/16,
        asymmetry=abs(sum(pairs[:4])-sum(pairs[-4:]))/4)


def valid(j, k, Y, Z, C):
    for y in product(*Y):
        possible = domains(j, k, y, C)
        if all(any(v in col for v in allow) for col, allow in zip(possible, Z)):
            return True
    return False


def task(planes):
    A, B, C = planes
    actions, inputs, labels = [], [], []
    for i, j, k in nw.perms:
        for first in product(nw.sets[i], repeat=N):
            Y = domains(i, j, first, A)
            if not all(Y):
                continue
            Z = domains(i, k, first, B)
            if not all(Z):
                continue
            actions.append((i, j, k, first))
            inputs.append(features(j, k, Y, Z, C))
            labels.append(valid(j, k, Y, Z, C))
    need(any(labels), "generated target lost all witnesses")
    packed = A + (B << 16) + (C << 32)
    return present("extended", str(packed), actions, inputs, labels,
                   dict(planes=planes, copies=N, source="papers/binary-triangle/noisy-w/equality.py"),
                   SEED + packed)


def generate():
    """Exhaust the four-distinct, mixed-outcome orbits. No accuracy-based filtering."""
    count = 0
    for planes in targets():
        row = task(planes)
        if row is not None:
            yield row
            count += 1
    need(count == SIZE, "mixed task count changed")
