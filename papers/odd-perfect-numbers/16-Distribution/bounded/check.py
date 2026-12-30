"""Finite checks of the graph and arithmetic reductions, using only Python 3."""
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, prod, lcm


def paths(graph, start, used=()):
    route = used + (start,)
    yield route
    for target in graph[start]:
        if target not in route:
            yield from paths(graph, target, route)


def graph_check():
    cases = roots = 0
    for n in range(1, 5):
        vertices = tuple(range(n))
        arrows = [(i, j) for i in vertices for j in vertices if i != j]
        for mask in range(1 << len(arrows)):
            graph = [set() for _ in vertices]
            for pos, (i, j) in enumerate(arrows):
                if (mask >> pos) & 1:
                    graph[i].add(j)
            routes = [list(paths(graph, v)) for v in vertices]
            reach = [{route[-1] for route in ps} for ps in routes]
            labels = [min(w for w in reach[v] if v in reach[w]) for v in vertices]
            dag = [set() for _ in vertices]
            for v in vertices:
                dag[labels[v]].update(labels[w] for w in graph[v]
                                      if labels[v] != labels[w])
            for v in vertices:
                k = max(map(len, routes[v]))
                height = max(map(len, paths(dag, labels[v])))
                assert height <= k
                for w in reach[v]:
                    assert max(map(len, routes[w])) <= k**2
                    if labels[w] != labels[v]:
                        assert labels[v] not in {labels[z] for z in reach[w]}
                        assert max(map(len, paths(dag, labels[w]))) < height
                roots += 1
            cases += 1
    print(f"Loopless directed graphs checked: {cases}, starting vertices: {roots}")


def geom(p, d):
    return (p**(d + 1) - 1) // (p - 1)


def valuation(value, prime):
    count = 0
    while value % prime == 0:
        count += 1
        value //= prime
    return count


def inverse(matrix):
    n = len(matrix)
    rows = [[Fraction(v) for v in row] + [int(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for i in range(n):
        pivot = next((k for k in range(i, n) if rows[k][i]), None)
        if pivot is None:
            return None
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for k in range(n):
            if k != i:
                rows[k] = [x - rows[k][i] * y for x, y in zip(rows[k], rows[i])]
    return [row[n:] for row in rows]


def block_check():
    primes = [p for p in range(3, 501, 2)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    degrees = (2, 4, 6, 10, 12)
    rows = {(p, d): geom(p, d) for p in primes for d in degrees}
    neighbors = {(p, d): {q for q in primes if value % q == 0}
                 for (p, d), value in rows.items()}
    outgoing = {p: set().union(*(neighbors[p, d] for d in degrees)) for p in primes}
    checked = {2: 0, 3: 0}
    for m in checked:
        for bases in combinations(primes, m):
            available = [tuple(d for d in degrees if neighbors[p, d].intersection(bases))
                         for p in bases]
            if not all(available):
                continue
            if any(not any(q in outgoing[p] for p in bases) for q in bases):
                continue
            for ds in product(*available):
                outputs = [rows[p, d] for p, d in zip(bases, ds)]
                M = [[valuation(y, p) for p in bases] for y in outputs]
                graph = [{j for j, e in enumerate(row) if e} for row in M]
                if any(len({route[-1] for route in paths(graph, v)}) != m
                       for v in range(m)):
                    continue
                A = [y // prod(q**e for q, e in zip(bases, row))
                     for y, row in zip(outputs, M)]
                G = [[(ds[i] if i == j else 0) - M[i][j] for j in range(m)]
                     for i in range(m)]
                H = inverse(G)
                # This finite sample may test positivity directly.
                # The argument in the note only needs it for large bases.
                assert H and all(x > 0 for row in H for x in row), (bases, ds, G)
                scale = lcm(*(x.denominator for row in H for x in row))
                U_scaled = [prod(a**int(scale * h) for a, h in zip(A, row))
                            for row in H]
                for i, p in enumerate(bases):
                    assert U_scaled[i] > p**scale
                    assert U_scaled[i]**ds[i] == A[i]**scale * prod(
                        u**e for u, e in zip(U_scaled, M[i]))
                checked[m] += 1
    assert min(checked.values()) > 0
    print(f"Strongly connected prime blocks with selected degrees checked: {checked}")


if __name__ == "__main__":
    graph_check()
    block_check()
