"""FM29 finite checks. Python 3.10+, standard library only."""
from itertools import product
from math import isqrt

if not __debug__:
    raise RuntimeError("Run Python without -O.")


def packet_cost(s):
    return max(0, 2**s - 2)


def exhaustive_abstract_canonicalization():
    """Check bad Fermat labels <= modeled D for graphs through 4 by 4."""
    graphs = 0
    decorated = 0
    tight = 0
    for nf in range(1, 5):
        all_f = (1 << nf) - 1
        for nr in range(1, 5):
            for rows in product(range(1 << nf), repeat=nr):
                cover = 0
                singleton_rows = []
                for j, mask in enumerate(rows):
                    cover |= mask
                    if mask.bit_count() == 1:
                        singleton_rows.append(j)
                if cover != all_f:
                    continue
                graphs += 1
                # A singleton row may be canonical or noncanonical.  Multirows
                # cannot be canonical.  We use the least allowed row defect;
                # adding active targets only makes the inequality easier.
                for flags in range(1 << len(singleton_rows)):
                    canonical = [False] * nr
                    for k, j in enumerate(singleton_rows):
                        canonical[j] = bool(flags >> k & 1)
                    good = 0
                    D = 0
                    for j, mask in enumerate(rows):
                        s = mask.bit_count()
                        if s == 0:
                            continue
                        if canonical[j]:
                            good |= mask
                            row_defect = 0
                        elif s == 1:
                            row_defect = 1
                        else:
                            row_defect = packet_cost(s)
                        assert canonical[j] or s <= row_defect
                        D += row_defect
                    bad = (all_f & ~good).bit_count()
                    assert bad <= D
                    decorated += 1
                    if bad == D:
                        tight += 1
    assert tight
    print("covered graphs", graphs, "decorated models", decorated,
          "tight models", tight)


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def order(x, p):
    z = 1
    for d in range(1, p):
        z = z * x % p
        if z == 1:
            return d
    raise AssertionError("order not found")


def geom(x, n):
    return (x**n - 1) // (x - 1)


def canonical_examples():
    examples = [(3, 313, 181, 2), (5, 11, 3221, 1)]
    for f, x, z, e in examples:
        assert all(is_prime(t) for t in (f, x, z))
        assert (x - 1) % (2 * f) == 0
        assert geom(x, f) == f * z**e
        assert valuation(geom(x, f), f) == 1
        assert order(x, z) == f
        assert (z - 1) % (2 * f) == 0
        print(f"G_{f}({x}) = {f} * {z}^{e}; order={order(x, z)}")


def integer_inequalities():
    for s in range(2, 257):
        assert 2**s - 2 >= s
    # If n is an odd multiple of prime f and n != f, f and n are
    # two distinct divisors > 1; the proof uses their exact-order targets.
    for f in (3, 5, 17, 257):
        for k in range(3, 102, 2):
            n = f * k
            if n != f:
                assert f != n and n % f == 0
    print("packet inequalities", 255, "odd multiple checks", 4 * 50)


if __name__ == "__main__":
    integer_inequalities()
    exhaustive_abstract_canonicalization()
    canonical_examples()
    print("PASS finite checks only. No OPN existence or formal verification claim.")
