"""Finite regression checks for the two-weight escape theorem. No dependencies."""
from itertools import combinations, permutations, product
from math import gcd, isqrt, prod


def det(matrix):
    n = len(matrix)
    total = 0
    for s in permutations(range(n)):
        inversions = sum(i > j for i, j in combinations(s, 2))
        total += (-1) ** inversions * prod(row[j] for row, j in zip(matrix, s))
    return total


def rooted_tree_count(arcs, root):
    nodes = [i for i in range(len(arcs)) if i != root]
    total = 0
    for choices in product(*(arcs[i] for i in nodes)):
        parent = dict(zip(nodes, choices))
        seen = {root}
        for _ in nodes:
            seen.update(i for i in nodes if parent[i] in seen)
        total += len(seen) == len(arcs)
    return total


def test_cofactors():
    checked = connected = 0
    # All loopless simple digraphs up to 4 vertices and all multiplicities
    # 0,1,2 up to 3 vertices, with no zero reverse outdegree.
    for n in (2, 3, 4):
        edges = list(permutations(range(n), 2))
        for items in product(range(2 if n == 4 else 3), repeat=len(edges)):
            matrix = [[0] * n for _ in range(n)]
            for (p, q), count in zip(edges, items):
                matrix[p][q] = count
            exps = list(map(sum, zip(*matrix)))
            if not all(exps):
                continue
            arcs = [[p for p in range(n) for _ in range(matrix[p][q])]
                    for q in range(n)]
            laplacian = [[(exps[q] if p == q else -matrix[p][q])
                          for p in range(n)] for q in range(n)]
            trees = []
            for p in range(n):
                minor = [row[:p] + row[p+1:]
                         for i, row in enumerate(laplacian) if i != p]
                count = det(minor)
                assert count == rooted_tree_count(arcs, p)
                trees.append(count)
            checked += 1
            if not all(trees):
                continue
            connected += 1
            w = [t // gcd(*trees) for t in trees]
            assert all(sum(matrix[p][q] * w[q] for q in range(n)) == exps[p] * w[p]
                       for p in range(n))
    print(f"Cofactors and trees agree on {checked} digraphs, "
          f"including {connected} strongly connected.")


def even_partitions(budget, least=2):
    """All nondecreasing nonempty lists of positive even offsets up to budget."""
    for h in range(least, budget + 1, 2):
        yield (h,)
        for rest in even_partitions(budget - h, h):
            yield (h,) + rest


def geom(p, a):
    return (p ** (a + 1) - 1) // (p - 1)


def prime(p):
    return p >= 2 and all(p % r for r in range(2, isqrt(p) + 1))


def test_first_row():
    tested = 0
    for p in range(3, 42, 2):
        found = []
        # The linear term alone bounds the total by p+1. Allow composite
        # blocks too and test the complete product, without assuming s=p+1.
        for hs in even_partitions(p + 1):
            tested += 1
            if prod(p*p + h for h in hs) == geom(p, 2 * len(hs)):
                found.append(hs)
        assert sorted(found) == ([(2, 2), (4,)] if p == 3 else [(p+1,)])
    assert geom(3, 4) == 11**2
    for a in range(1, 500):
        assert geom(11, a) % (4 if a % 2 else 3) == (0 if a % 2 else 1)
    print(f"First row, {tested} exact offset products through odd base 41. "
          "Only multiple-block case is 3^4 -> 11^2.")


def test_second_row():
    cases = 0
    for p in range(3, 2002, 2):
        for h in range(2, p + 2, 2):
            z = p * p + h
            # Compare the original upper bound to the claimed integer
            # ceilings directly by cross-multiplication.
            denom = p*p * (z-1)
            upper_num = z * (z*z - denom)
            if h <= p-1:
                assert upper_num < (h+2) * denom
            else:
                assert h == p+1
                assert upper_num < (p+5) * denom
                assert p + 5 <= 2 * (p*p - 2)
            assert p * (p+2) >= z+2
            cases += 1
    print(f"Second row, {cases} exact interval checks through odd base 2001.")


def test_endpoint():
    cases = 0
    for p in range(3, 62, 2):
        if not prime(p):
            continue
        z = p*p + p + 1
        # Compute the geometric sum by appending two terms at a time,
        # independently of its linear binomial approximation.
        residue = final_power = 1
        for b in range(2, 2*p*p+1, 2):
            residue = (residue + final_power * (z + z*z)) % (p*p)
            final_power = final_power*z*z % (p*p)
            assert residue == (b+1) * (1 + (z-1) * (b//2)) % (p*p)
            assert (residue == 0) == ((b+1) % (p*p) == 0)
            cases += 1
    print(f"Endpoint congruence and divisibility agree on {cases} prime/exponent pairs.")


def factor(n):
    factors = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        factors[n] = 1
    return factors


def degree(p, n):
    result = 0
    while n >= p:
        result += 1
        n //= p
    return result


def test_local_minima():
    considered = feasible = layers = mixed = 0
    for p in range(3, 44, 2):
        if not prime(p):
            continue
        for a in range(2, 30, 2):
            if geom(p, a) > 10**12:
                break
            row = factor(geom(p, a))
            length = factor(a+1)
            for A in range(1, 16):
                if p * (p-1)**A < p**A:
                    break
                considered += 1
                mixed += len(length) > 1
                # A common denominator A and height increase cap every
                # numerator by floor(log_p(q^A)). The total cap is at most
                # a*A since G_p^A < p^(a*A+1). Equality forces all caps.
                caps = {q: degree(p, q**A) for q in row}
                total = sum(row[q] * caps[q] for q in row)
                assert total <= a*A
                if total < a*A or min(caps.values()) == 0:
                    continue
                feasible += 1
                assert len(length) == 1
                (ell, t), = length.items()
                for j in range(t):
                    L = ell**j
                    C = geom(p**L, ell-1)
                    layers += j > 0
                    for q in row:
                        if C % q:
                            continue
                        common = gcd(caps[q], A)
                        u, n = caps[q] // common, A // common
                        assert p**L < n * p**u
                if len(set(caps.values())) == 1 and min(caps.values()) % A == 0:
                    assert t == 1 and (ell-1) % (min(caps.values()) // A) == 0
    assert mixed and layers and feasible
    print(f"Minimum-height rows, {feasible}/{considered} admissible denominator "
          f"tests, {mixed} with mixed lengths, {layers} higher layers checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so checks remain enabled.")
    test_cofactors()
    test_first_row()
    test_second_row()
    test_endpoint()
    test_local_minima()
