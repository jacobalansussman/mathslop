"""FM49. Finite tests for the local and joint arguments. Python 3.9+."""
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def primes(n):
    return [p for p in range(3, n + 1, 2)
            if all(p % i for i in range(3, isqrt(p) + 1, 2))]


@lru_cache(None)
def factors(m):
    assert m > 0 and m % 2 == 1
    fs = {}
    p = 3
    while p*p <= m:
        if m % p == 0:
            fs[p] = 0
            while m % p == 0:
                fs[p] += 1
                m //= p
        p += 2
    if m > 1:
        fs[m] = 1
    return fs


def v(n, p):
    assert n > 0
    j = 0
    while n % p == 0:
        n //= p
        j += 1
    return j


def order(a, p):
    # Call only with a prime modulus.
    assert gcd(a, p) == 1
    e = p - 1
    d = 2
    n = e
    while d*d <= n:
        if n % d == 0:
            while n % d == 0:
                n //= d
            while e % d == 0 and pow(a, e//d, p) == 1:
                e //= d
        d += 1
    if n > 1 and pow(a, e//n, p) == 1:
        e //= n
    assert pow(a, e, p) == 1
    return e


def divs(n):
    return [d for d in range(1, n+1) if n % d == 0]


def G(n, y):
    return (y**n - 1)//(y-1)


@lru_cache(None)
def phi(n, y):
    if n == 1:
        return y-1
    q, rem = divmod(y**n-1, prod(phi(d, y) for d in divs(n) if d < n))
    assert rem == 0 and q > 0
    return q


def fermat(a, Q):
    u = pow(a, Q-1, Q*Q)
    assert u % Q == 1
    return u//Q


def indices(y, n, z):
    e = order(y, z)
    if n % e:
        return {}
    ans = {e: v(abs(y**e - 1), z)} if e > 1 else {}
    for j in range(1, v(n, z)+1):
        ans[e*z**j] = 1
    return ans


def rows():
    links = powers = lifts = 0
    for y in primes(80):
        for n in range(3, 32, 2):
            if G(n, y) > 10**11:
                continue
            for a in (y, -y):
                whole = G(n, a)
                fs = factors(whole)
                assert prod(phi(d, a) for d in divs(n) if d > 1) == whole
                for z, h in fs.items():
                    links += 1
                    seen = {m: v(phi(m, a), z) for m in divs(n)
                            if m > 1 and phi(m, a) % z == 0}
                    assert seen == indices(a, n, z)
                    assert sum(seen.values()) == h
                    for m in seen:
                        assert z**h >= m
                        lifts += 1
                        powers += z < m
    assert powers > 0
    print("index tests, full power bounds, cases with base too small:",
          links, lifts, powers)


def returning_row(Q, y, n):
    assert Q % 4 == 1 and n % 2 == 1 and order(Q, y) % 4 == 2
    h = v(G(n, y), Q)
    seen = indices(y, n, Q)
    assert h == sum(seen.values())
    odd = {m for m in seen if seen[m] % 2}
    d = order(y, Q)
    if h:
        assert n % d == 0 and d % 2 == 1
        assert (not odd) == (d > 1 and n % Q != 0 and h % 2 == 0)
        if not odd:
            assert fermat(y, Q) == 0 and h >= 2
    used = set()
    for m in sorted(odd):
        assert v(phi(m, y), Q) % 2 == 1
        choices = {z for z in factors(phi(m, y))
                   if z != Q and order(z, y) % 2 == 0}
        assert choices and used.isdisjoint(choices)
        for z in choices:
            assert z**v(G(n, y), z) >= m
            assert all(G(b, z) % y for b in range(3, 34, 2))
        used.update(choices)
    return h, odd, used


def witnesses():
    # These are actual geometric sums, with no assertion of perfectness.
    assert order(5, 61) == 30
    assert indices(61, 25, 5) == {5: 1, 25: 1}
    for m, supplied in [(5, [5, 131, 21491]),
                        (25, [5, 50951, 342989401, 359398201, 16203819081551])]:
        assert prod(supplied) == phi(m, 61)
        assert all(p > 1 and all(p % r for r in range(2, isqrt(p)+1))
                   for p in supplied)
        assert any(p != 5 and order(p, 61) % 2 == 0 for p in supplied)
    assert order(13, 653) == 326
    assert returning_row(13, 653, 3) == (2, set(), set())
    assert factors(G(3, 653)) == {7: 1, 13: 2, 19: 2}
    assert order(7, 653) == order(19, 653) == 163
    assert returning_row(73, 37, 9) == (1, {9}, {3})
    assert factors(phi(9, 37)) == {3: 1, 73: 1, 127: 1, 92251: 1}
    assert v(G(9, 37), 3) == 2 and order(3, 37) == 18
    assert phi(3, -17) == 273
    assert v(phi(3, -17), 7) == v(phi(21, -17), 7) == 1
    assert fermat(7, 17) == 3
    assert (5*2*28) % 31 == 1
    assert [order(b, 31) for b in (5, 2, 28)] == [3, 5, 15]
    calls = forced = silent = 0
    for y in primes(320):
        for n in range(3, 26, 2):
            if G(n, y) > 10**11:
                continue
            for Q in factors(G(n, y)):
                if Q % 4 == 1 and order(Q, y) % 4 == 2:
                    h, a, b = returning_row(Q, y, n)
                    assert h > 0
                    calls += 1
                    forced += len(a)
                    silent += not a
    print("named examples passed; other returns, forced layers, silent rows:",
          calls, forced, silent)


def squarefree(Q, k):
    ps = factors(k)
    t = len(ps)
    cols = {}
    nodes = {}
    for sz in range(1, t+1):
        for group in combinations(ps, sz):
            d = prod(group)
            sign = (-1)**sz
            nodes[d] = sign
            c = phi(d, -Q)
            assert (Q**k+1) % c == 0
            assert (c-1-sign*Q) % (Q*Q) == 0
            assert fermat(c, Q) == (-sign) % Q
            acc = 0
            for y, w in factors(c).items():
                assert order(Q, y) % 4 == 2
                term = w*fermat(y, Q) % Q
                acc += term
                if term:
                    cols.setdefault(y, []).append((d, w))
            assert acc % Q == (-sign) % Q
    if not t:
        return 0
    edges, private = {}, set()
    for y, entries in cols.items():
        if len(entries) == 1:
            private.add(entries[0][0])
        else:
            (a, w), (b, u) = sorted(entries)
            assert u == 1 and a*y == b and a == order(-Q, y)
            assert y in ps and y > min(ps) and b not in edges
            edges[b] = a, w
    assert len(cols) >= 2**t-t
    root, W = {}, {}
    for d in sorted(nodes):
        if d in edges:
            a, w = edges[d]
            root[d], W[d] = root[a], w*W[a]
        else:
            root[d], W[d] = d, 1
    P = prod(1+w for a, w in edges.values())
    deficient = 0
    for r in set(root.values()):
        group = {d for d in nodes if root[d] == r}
        if private.isdisjoint(group):
            total = sum(W[d] for d in group)
            assert total % Q == 0 and total > 0
            deficient += 1
    assert Q**deficient <= P
    assert len(cols) + deficient >= len(nodes)
    return len(edges)


def tests():
    count = overlaps = 0
    for Q in primes(250):
        if Q % 4 != 1:
            continue
        for k in range(3, 80, 2):
            for a in (-Q, Q):
                c = phi(k, a)
                assert c > max(factors(k))
                if c <= 10**10:
                    assert any(order(a, y) == k for y in factors(c))
            if max(phi(d, -Q) for d in divs(k) if d > 1) <= 10**11:
                overlaps += squarefree(Q, k)
                count += 1
    overlaps += squarefree(17, 21)
    assert overlaps
    print("squarefree systems (including named replay), shared columns:",
          count+1, overlaps)
    support = [set() for _ in range(8)]
    for u, w in product(range(17), repeat=2):
        ok = (u == 1, (u+w) % 17 == 16, w == 1)
        for mask in range(8):
            if all(ok[i] for i in range(3) if mask >> i & 1):
                support[mask].add((u, w))
    assert all(support[i] for i in (3, 5, 6)) and not support[7]
    print("joint system: all three pairs feasible and full triple infeasible")


def forest():
    # Test the cancellation on abstract rooted trees independently of rows.
    # Parent indices precede children. Assign alternating signs by depth.
    cases = lost = 0
    for n in range(2, 7):
        for parents in product(*(range(i) for i in range(1, n))):
            for weights in product((1, 2, 3), repeat=n-1):
                W, rhs = [1], [1]
                for p, w in zip(parents, weights):
                    W.append(W[p]*w)
                    rhs.append(-rhs[p])
                assert sum(W) <= prod(1+w for w in weights)
                for Q in (5, 13, 17):
                    # Eliminate from leaves upward in equations
                    # f_in + sum(w_child * f_child) = rhs_at_node,
                    # omitting the first (incoming) term at the root.
                    residual = rhs[:]
                    for i in range(n-1, 0, -1):
                        residual[parents[i-1]] -= weights[i-1]*residual[i]
                    assert residual[0] == sum(W)
                    if residual[0] % Q == 0:
                        assert prod(1+w for w in weights) >= Q
                        lost += 1
                    cases += 1
    assert 0 < lost < cases
    print("weighted tree tests, zero residue cases:", cases, lost)


def height():
    cases = light = 0
    for Q in primes(5000):
        if Q % 4 != 1:
            continue
        fs = factors((Q+1)//2)
        for flags in product((0, 1, 2), repeat=len(fs)):
            R = D = J = 1
            for (y, s), role in zip(fs.items(), flags):
                d = order(y, Q)
                if role == 0:
                    R *= y**s
                elif role == 1:
                    D *= d
                else:
                    J = lcm(J, d)
            # Abstract splits include more options than perfectness permits.
            assert pow(2*R, J*D, Q) == 1
            assert (Q+1).bit_length() <= R*D*J+1
            assert Q.bit_length() <= R*D*J
            cases += 1
            light += J == 1
    print("order partitions, cases with J=1:", cases, light)


if __name__ == "__main__":
    rows()
    witnesses()
    tests()
    forest()
    height()
    print("All finite checks passed. No general proof is machine certified.")
