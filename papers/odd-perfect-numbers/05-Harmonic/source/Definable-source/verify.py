"""Finite checks for Definable.md. Run with python3 -B verify.py."""
from itertools import combinations_with_replacement, product
from math import comb, isqrt, prod


def check(condition):
    if not condition:
        raise AssertionError("invariant failed")


def valuation(n, q):
    check(n > 0)
    b = 0
    while n % q == 0:
        n //= q
        b += 1
    return b


def is_prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))


def arithmetic():
    primes = [p for p in range(3, 250, 2) if is_prime(p)]
    rows = occupied = lifted = multiples = 0
    for x in primes:
        for n in range(3, 122, 2):
            rows += 1
            s = (x**n-1)//(x-1)
            btotal = 1
            for q in primes:
                if s % q:
                    continue
                occupied += 1
                a = valuation(s, q)
                b = min(a, valuation(n, q))
                e = a-b
                btotal *= q**b
                if e:
                    lifted += 1
                    multiples += int(e > 1)
                    check(pow(x, q-1, q**e) == 1)
                if a == 1:
                    R = s//q
                    check(pow(x, n, R) == 1 % R)
                    T = (q+x-1)//x
                    check(x <= R*T)
            check(n % btotal == 0)
    check(multiples > 0)
    print("Rows, occupied, positive e, e above one:", rows, occupied, lifted, multiples)


def roots():
    counts = batches = 0
    for q in (3, 5, 7, 11, 13, 17, 19):
        for b in (1, 2, 3):
            modulus = q**b
            root_set = {p for p in range(1, modulus) if pow(p, q-1, modulus) == 1}
            check(len(root_set) == q-1)
            counts += 1
            for j in (1, 2, 3, 4):
                suppliers = [p for p in root_set if is_prime(p) and p**j < modulus]
                if not suppliers:
                    continue
                values = {prod(t) for t in combinations_with_replacement(suppliers, j)}
                check(values <= root_set)
                check(len(values) == comb(len(suppliers)+j-1, j))
                batches += 1
    print("Root sets and product tests:", counts, batches)


def partial_powers():
    cases = partial = 0
    primes = (3, 5, 7, 11)
    for exponents in product((0, 4, 5, 6), repeat=len(primes)):
        full = prod(q**e for q, e in zip(primes, exponents))
        for limit in (100, 300, 1000, 10000, 100000, 1000000):
            if full < limit:
                continue
            chosen, truncated = 1, 0
            for q, e in zip(primes, exponents):
                added = 0
                while added < e and q*chosen <= limit:
                    chosen *= q
                    added += 1
                if added < e:
                    truncated = int(added > 0)
                    break
            check(full % chosen == 0 and chosen <= limit < 11*chosen)
            rad = prod(q for q in primes if chosen % q == 0)
            check(rad**4 <= limit * 11**4)
            partial += truncated
            cases += 1
    check(partial > 0)
    print("Truncations and partial last powers:", cases, partial)


def graphs(n):
    # -1 is a missing edge. Any subset of labels may be exceptional.
    masks = increasing = paths = 0
    for f in product(range(-1, n), repeat=n):
        degree = [f.count(j) for j in range(n)]
        if all(y < 0 or y > x for x, y in enumerate(f)):
            stops = f.count(-1)
            b = max(degree)
            layers = [0]*n
            for x in reversed(range(n)):
                if f[x] >= 0:
                    layers[x] = 1 + layers[f[x]]
            check(n <= stops * sum(b**j for j in range(max(layers)+1)))
            increasing += 1
        for mask in range(1 << n):
            outside = [j for j in range(n) if not (mask >> j) & 1]
            if any(degree[j] == 0 for j in outside):
                continue
            t = n-len(outside)
            edges = {x:y for x,y in enumerate(f) if y in outside and degree[y]==1}
            check(len(edges) >= n-2*t)
            masks += 1
            # Remove all edges that do not strictly decrease a test weight.
            g = {x:y for x,y in edges.items() if x > y}
            starts = set(range(n)) - set(g.values())
            check(len(starts) <= 2*t + len(edges)-len(g))
            seen = set()
            for x in starts:
                while True:
                    check(x not in seen)
                    seen.add(x)
                    if x not in g:
                        break
                    x = g[x]
            check(len(seen) == n)
            paths += int(bool(g))
    print("Admissible masks, increasing graphs, nonempty path sets:", masks, increasing, paths)


if __name__ == "__main__":
    arithmetic()
    roots()
    partial_powers()
    graphs(5)
