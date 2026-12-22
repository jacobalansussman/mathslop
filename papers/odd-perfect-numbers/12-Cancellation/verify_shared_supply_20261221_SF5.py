"""Finite tests for SF5. Python 3.9+, standard library only. No Lean or OPN claim."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def prime(x):
    return x >= 2 and all(x % i for i in range(2, isqrt(x) + 1))


def geom(x, n):
    return (x**n - 1)//(x - 1)


def val(x, p):
    assert x > 0
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def factor(x):
    out = {}
    k = 2
    while k*k <= x:
        if x % k == 0:
            out[k] = val(x, k)
            x //= k**out[k]
        k += 1 if k == 2 else 2
    if x > 1:
        out[x] = 1
    return out


def blocks(x, n):
    prior = 1
    for l, s in sorted(factor(n).items(), reverse=True):
        ram = (x - 1) % l == 0
        lengths = ([1]*(s % 2) + [2]*(s//2)) if ram else [1]*s
        i = 1
        for t in lengths:
            yield l, i, t, ram, geom(x**prior, l**t)
            prior *= l**t
            i += t
    assert prior == n


def check_stages():
    total = pairs = exc = tested = exact = 0
    for x in range(3, 200, 2):
        for n in range(3, 202, 2):
            pieces = list(blocks(x, n))
            whole = geom(x, n)
            assert prod(b[-1] for b in pieces) == whole
            reduced = 1
            demand = 0
            for l, i, t, ram, f in pieces:
                total += 1
                pairs += (t == 2)
                assert val(f, l) == (t if ram else 0)
                clean = f//l**t if ram else f
                assert gcd(reduced, clean) == 1
                reduced *= clean
                exceptional = x == 3 and l == 5 and i == 1 and max(factor(n)) == 5
                assert (isqrt(f)**2 == f) == exceptional
                exc += exceptional
                if exceptional:
                    continue
                demand += 1
                if ram and t == 1:
                    assert val(whole, l) % 2
                else:
                    assert isqrt(clean)**2 != clean
                    if clean < 10**10:
                        r = min(r for r, e in factor(clean).items() if e % 2)
                        assert val(whole, r) % 2 and (r - 1) % (2*l**i) == 0
                        tested += 1
            if whole < 10**11:
                assert sum(e % 2 for e in factor(whole).values()) >= demand
                exact += 1
    print("Stage tests:", total, "blocks,", pairs, "ramified pairs,", exc,
          "exceptional blocks,", tested, "order checks,", exact, "whole factorizations")
    assert geom(7, 3) == 3*19 and geom(7**3, 3) % 3 == 0
    assert val(geom(7, 9), 3) == 2
    assert geom(3, 5) == 11**2 and geom(11, 3) == 7*19
    print("Repeated label example 7^8:", factor(geom(7, 9)))


def check_ledger():
    count = 0
    for d in range(1, 9):
        for row in combinations_with_replacement(range(1, 9), d):
            a = sum(row)
            k = sum(v % 2 for v in row)
            assert k % 2 == a % 2 and k <= 2*(d-1) + a % 2
            for s in range(k+1):
                assert d-1 >= max(0, s-1 + int(s % 2 != a % 2))
            count += 1
    print("Incoming valuation multisets:", count)

    def readings(x, b):
        assert prime(x)
        return tuple(val(geom(x, b+1), r) for r in (7, 13))
    left = [readings(x, 2) for x in [107, 7604977]]
    right = [readings(x, 8) for x in [6841, 69143]]
    assert left == [(1,1),(3,3)] and right == [(3,1),(1,3)]
    assert all({a[i] for a in left} == {4-b[i] for b in right} for i in (0,1))
    sign = lambda a: (a[0]-2)*(a[1]-2)
    for a, b in product(left, right):
        assert all((x+y) % 2 == 0 for x,y in zip(a,b))
        assert tuple(x+y for x,y in zip(a,b)) != (4,4)
        assert sign(a) == 1 and sign(b) == -1
    print("Two-target profiles:", left, right, "joint matches 0")
    for d in range(1, 10):
        rows = list(product([1,3], repeat=d))
        assert {tuple(4-x for x in a) for a in rows} == set(rows)
        assert len(rows) == 2**d
    print("Abstract single-orbit complementary profiles through 9 targets: PASS")


def check_forest():
    # Upper envelopes of normalized path sums at bounded depth.
    # A special 3^4 with a child is followed by terminal 11^2.
    plain = without_bad = general = Q(1)
    for _ in range(100):
        plain, without_bad, general = (1+plain/3,
            max(Q(2), 1+without_bad/2),
            max(Q(2), 1+general/2, 1+without_bad))
        assert plain <= Q(3,2) and without_bad <= 2 and general <= 3
    print("Normalized tree bounds through depth 100: 3/2, 2, 3")
    # Integer checks of the branching bound and unbounded log-cost obstruction.
    c = 0
    for d in range(1, 7):
        for xs in combinations_with_replacement(range(3, 16, 2), d):
            assert sum(xs) <= prod(xs)
            c += 1
    for m in range(2, 61):
        masses = [3**(2*j) for j in range(m, 0, -1)]
        assert masses[0] * 5 > sum(masses)
        assert Q(2*m, sum(range(2,2*m+1,2))) == Q(2,m+1)
    print("Branch multisets:", c, "abstract log-height test through length 60")


if __name__ == "__main__":
    check_stages()
    check_ledger()
    check_forest()
    print("PASS. Finite tests only.")
