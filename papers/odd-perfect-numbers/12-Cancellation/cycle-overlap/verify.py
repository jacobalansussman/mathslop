"""Finite tests for Overlapping cycles in the prime graph of an odd perfect number.

Run with Python 3.11+ and SymPy 1.14, with assertions enabled.
See lengths.cpp for the larger independent check of the seven rows.
"""
from collections import Counter
from itertools import combinations, product
from math import gcd, prod
from random import Random

from sympy import divisors, factorint, isprime, n_order, primerange

if not __debug__:
    raise RuntimeError("Rerun without -O")


def G(x, n):
    return (x**n - 1) // (x - 1)


def val(x, p):
    assert x > 0
    k = 0
    while x % p == 0:
        k += 1
        x //= p
    return k


def rank(vertices, edges):
    """Return components and cycle rank, cross-checking by binary elimination."""
    vertices = list(vertices)
    rows = {v: i for i, v in enumerate(vertices)}
    graph = {i: set() for i in vertices}
    basis = {}
    for a, b in edges:
        assert a != b and b not in graph[a]
        graph[a].add(b)
        graph[b].add(a)
        w = (1 << rows[a]) ^ (1 << rows[b])
        while w and w.bit_length() in basis:
            w ^= basis[w.bit_length()]
        if w:
            basis[w.bit_length()] = w
    todo = set(vertices)
    count = 0
    while todo:
        count += 1
        stack = [todo.pop()]
        while stack:
            a = stack.pop()
            unseen = graph[a] & todo
            todo -= unseen
            stack.extend(unseen)
    assert len(basis) == len(vertices) - count
    return count, len(edges) - len(basis)


def incidences():
    assert rank(range(5), list(product(range(2), range(2, 5)))) == (1, 2)
    rng = Random(20261223)
    for _ in range(4000):
        n = rng.randrange(2, 11)
        edges = {(rng.randrange(b), b) for b in range(1, n)}
        edges |= {e for e in combinations(range(n), 2) if rng.randrange(4) == 0}
        components, c = rank(range(n), edges)
        assert components == 1
        labels = [rng.sample(range(4), rng.randrange(1, 5)) for _ in range(n)]
        D = sum(len(row) - 1 for row in labels)
        s = X = U = J = beta = kappa = 0
        layers = [[] for _ in range(4)]
        for a, b in sorted(edges):
            if rng.randrange(3) == 0:
                s += 1
                continue
            for p, q in [(a, b), (b, a)]:
                copies = rng.sample(labels[p], rng.randint(1, len(labels[p])))
                X += len(copies) - 1
                for t in copies:
                    layers[t].append((p, n + q))
        for t, arcs in enumerate(layers):
            left = [i for i, row in enumerate(labels) if t in row]
            deg = Counter(v for u, v in arcs)
            k, b = rank(left + list(deg), arcs)
            kappa += k
            beta += b
            U += sum(v == 1 for v in deg.values())
            J += sum(max(0, v - 2) for v in deg.values())
        assert 2*c == 2*(1+s+beta+D-kappa) + U-J-X
    print("Rank identity: 4000 synthetic systems and K(2,3) checked by binary elimination.")


def pairs():
    primes = list(primerange(3, 101))
    payments = {}
    for p in primes:
        phi = {}
        for j in range(2, 46):
            phi[j] = G(p, j) // prod(phi[i] for i in divisors(j) if 1 < i < j)
            assert phi[j] % p == 1
        for n in range(2, 46):
            if n % 2 == 0 and (p % 4 != 1 or n % 4 != 2):
                continue
            row = [phi[j] for j in divisors(n) if j > 1]
            assert prod(row) == G(p, n)
            for q in primes:
                if G(p, n) % q == 0:
                    powers = [val(v, q) for v in row]
                    payments.setdefault((p, q), []).append((n, powers))
    total = split = singles = 0
    for p, q in combinations(primes, 2):
        for (m, g), (n, h) in product(payments.get((p, q), ()), payments.get((q, p), ())):
            if m % 2 == n % 2 == 0:
                continue
            total += 1
            silent = []
            for a, b, powers, length in [(p, q, h, n), (q, p, g, m)]:
                d = int(n_order(a, b))
                erased = all(u % d == 0 for u in powers)
                silent.append(erased)
                split += int(sum(powers) % d == 0 and not erased)
                if length % a == 0:
                    assert 1 in powers
                    singles += 1
                if d > 1:
                    for ell, exponent in factorint(d).items():
                        if all(u % (ell**exponent) == 0 for u in powers):
                            assert length % a
            assert not all(silent)
    assert min(total, split, singles) > 0
    print(f"Reciprocal pairs: {total} length assignments, {singles} unit-valuation checks.")
    print(f"Whole-row silence reversed by cyclotomic splitting: {split} orientations.")


def forests():
    count = paths = lifts = 0
    for a, b in [(1, 2), (2, 3), (3, 4), (3, 5), (4, 4)]:
        options = [s for size in range(2, b+1)
                   for s in combinations(range(a, a+b), size)]
        for sets in product(options, repeat=a):
            edges = [(i, j) for i, targets in enumerate(sets) for j in targets]
            deg = Counter(j for i, j in edges)
            if len(deg) != b:
                continue
            count += 1
            if len(edges) >= a+b or any(deg[j] == 1 for j in range(a+2, a+b)):
                continue
            k, beta = rank(range(a+b), edges)
            if beta:
                continue
            assert k == 1 and all(len(t) == 2 for t in sets)
            assert [deg[j] for j in range(a, a+b)] == [1, 1] + [2]*(b-2)
            paths += 1
    assert paths
    for z in primerange(5, 200):
        assert (2*z+1)**(z-2) > G(z, z)
        for Z in primerange(3, z):
            t = G(z, Z)
            assert (2*z+1)**(z-2) > t
            assert pow(1+t, Z, t*t) != pow(z, Z, t*t)
            lifts += 1
    print(f"Path lemma: {count} small bipartite graphs, {paths} forests satisfying the leaf rules.")
    print(f"Incompatible final lifts: {lifts} prime pairs with 3 <= Z < z < 200.")


def fm50():
    table = [(6361, 53, 30), (271177, 11299, 6), (287257, 11969, 6),
             (318841, 2657, 30), (679033, 9431, 1), (747673, 31153, 6),
             (949513, 39563, 6), (978217, 40759, 6)]
    assert 1800000000**499 > 40759**1000
    assert 210*50000*499*50000 > 1800000000*144*1000
    for residue in range(105):
        if gcd(residue, 105) == 1:
            assert sum(gcd(1+2*residue*j, 105) == 1 for j in range(1, 106)) == 48
    print("Spacing bound: all coprime classes mod 105 and integer size checks passed.")
    count = 0
    for Q, M, multiple in table:
        y = (Q+1)//2
        assert all(isprime(x) for x in [Q, y, M])
        assert Q % 4 == 1 and n_order(y, Q) == M and (y-1) % M == 0
        d = int(n_order(M, y))
        assert d == multiple*M
        S = G(y, M)
        assert val(S, M) == val(S, Q) == 1
        R = S // (Q*M)
        if d % 2 == 0:
            assert int(n_order(R % y, y)) == d//2
            assert d % 4 == 2 and M in factorint(d//2)
            assert all(e == 1 for e in factorint(d//2).values())
            for H in primerange(3, 1001):
                assert gcd(R, G(M, H)) == 1
                count += 1
            status = "even order, gcd checks through 1000 passed"
        else:
            assert d == M and (2*M+1)**(M-2) > G(M, M)
            status = "odd order equal to M"
        print(f"Q={Q} y={y} M={M} ord_y(M)={d} | {status}")
    assert count == 7*167
    assert len(list(primerange(3, 50001))) == 5132
    print(f"Independent gcd checks: {count}. See lengths.cpp for the range through 50000.")
    # Minimum vertices V and degree t of y in its component of length M.
    for V in range(3, 101):
        for t in range(1, V):
            if V == 3 and t == 1:
                continue
            for omega in (2, 3):
                rhs = 2 + (t+omega-2) + 2*(V-1) - 1 - int(t == 1)
                assert rhs >= 7


def short_column():
    # Explicit small example using the required valuations rather than the
    # stronger sufficient congruences in the paper. Rule out ascending links
    # directly. The Euler length is kept as a symbolic least common multiple.
    ps, ns, ds, bs = [], [], [], []
    m = 3
    for i in range(m):
        n = 45 * prod(ps)
        for step in range(2, 50000, 4):
            p = 1 + step * 5 * prod(ps)
            if p <= 10*m + 1 or not isprime(p):
                continue
            if any(val(p-1, q) != 1 or pow(q, j, p) == 1 for q, j in zip(ps, ns)):
                continue
            break
        else:
            raise AssertionError("no suitable base")
        assert p < 2**64 and p % 4 == 3 and p % 5 == 1
        d = int(n_order(5, p))
        assert d % 2 == 1 and pow(5, d, p*p) != 1  # w = 1
        assert n % 2 == 1 and n-1 > 1+m+2
        for q in [5] + ps:
            assert val(n, q) == 1
            assert (pow(p, n, q*q*(p-1)) - 1) // (p-1) % (q*q) in range(q, q*q, q)
        ps.append(p)
        ns.append(n)
        ds.append(d)
        bs.append(n-1-(m-1-i)-1)
    for i, p in enumerate(ps):
        e = max([bs[i]] + [val(d, p) for d in ds])
        assert e == bs[i] and 1+e+(m-1-i) == ns[i]-1
    assert 5*prod(ps) < 8*prod(p-1 for p in ps)
    assert 2*ps[0]**bs[0] > m+1
    leak = G(ps[0], ns[0])//5
    assert leak > 1 and gcd(leak, 10*prod(ps)) == 1
    print(f"Short column example: p={ps}, n={ns}, d={ds}, b={bs}.")
    print(f"All {m} regular columns exact by lifting, cycle rank {m*(m-1)//2}.")


if __name__ == "__main__":
    incidences()
    pairs()
    forests()
    fm50()
    short_column()
    print("All finite Python checks passed. No formal proof is claimed.")
