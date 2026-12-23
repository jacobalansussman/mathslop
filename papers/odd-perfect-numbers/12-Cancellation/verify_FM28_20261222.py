"""FM28 finite checks. Python 3.10+, standard library only."""
from itertools import product as cartesian_product
from math import comb

if not __debug__:
    raise RuntimeError("Run Python without -O.")


def packet_cost(s):
    return max(0, 2**s - 2)


def max_matching(rows, nleft):
    """Rows are bitmasks of left neighbors for right vertices."""
    best = 0
    def visit(j, used, count):
        nonlocal best
        if j == len(rows):
            best = max(best, count)
            return
        visit(j + 1, used, count)
        free = rows[j] & ~used
        while free:
            bit = free & -free
            free -= bit
            visit(j + 1, used | bit, count + 1)
    visit(0, 0, 0)
    return best


def exhaustive_graphs():
    checked = 0
    tight = []
    for nl in range(1, 5):
        allleft = (1 << nl) - 1
        for nr in range(1, 5):
            for rows in cartesian_product(range(1 << nl), repeat=nr):
                cover = 0
                for r in rows:
                    cover |= r
                if cover != allleft:
                    continue
                checked += 1
                cost = sum(packet_cost(r.bit_count()) for r in rows)
                excess = sum(max(0, r.bit_count() - 1) for r in rows)
                pairs = sum(comb(r.bit_count(), 2) for r in rows)
                assert 2 * excess <= cost
                assert pairs <= cost
                matching = max_matching(rows, nl)
                assert nl - matching <= cost // 2
                # Check every Hall cut directly.
                deficiency = 0
                for T in range(1 << nl):
                    neigh = sum(bool(r & T) for r in rows)
                    deficiency = max(deficiency, T.bit_count() - neigh)
                assert deficiency == nl - matching
                assert 2 * deficiency <= cost
                if 2 * deficiency == cost and deficiency:
                    tight.append((nl, nr, rows, cost))
    assert tight
    print("bipartite graphs", checked, "tight positive-defect examples", len(tight))


def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def geom(x, n):
    return n if x == 1 else (x**n - 1) // (x - 1)


def order(x, p):
    z = 1
    for d in range(1, p):
        z = z * x % p
        if z == 1:
            return d
    raise AssertionError


def concrete_row():
    w, n = 31, 15
    factors = {
        3: 1, 5: 1, 11: 1, 331: 1, 2521: 1,
        17351: 1, 327412201: 1,
    }
    G = geom(w, n)
    assert G == integer_product(p**e for p, e in factors.items())
    assert valuation(G, 3) == valuation(n, 3) == 1
    assert valuation(G, 5) == valuation(n, 5) == 1
    by_order = {}
    for p in factors:
        if p in (3, 5):
            assert w % p == 1
            continue
        by_order.setdefault(order(w, p), []).append(p)
    assert {3, 5, 15} <= set(by_order)
    assert n % (3 * 5) == 0 and (w - 1) % (2 * 3 * 5) == 0
    print("G_15(31) active orders", {k: by_order[k] for k in sorted(by_order)})


def integer_product(xs):
    z = 1
    for x in xs:
        z *= x
    return z


def inequalities():
    for s in range(1, 257):
        c = packet_cost(s)
        assert c >= 2*(s-1)
        assert c >= comb(s, 2)
    # Packet products force both exponent and base size.
    fermat = [3, 5, 17, 257, 65537]
    for mask in range(1, 1 << len(fermat)):
        P = integer_product(fermat[i] for i in range(len(fermat)) if mask >> i & 1)
        assert P - 1 >= max(fermat[i]-1 for i in range(len(fermat)) if mask >> i & 1)
        assert 2*P + 1 > P
    print("integer inequalities", 256, "packet products", 2**len(fermat)-1)


if __name__ == "__main__":
    inequalities()
    exhaustive_graphs()
    concrete_row()
    print("PASS finite checks only. No OPN existence or formal verification claim.")

