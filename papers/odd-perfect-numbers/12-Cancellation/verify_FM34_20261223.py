#!/usr/bin/env python3
"""Exact checks for FM34 recursive collision signatures.

The program checks finite algebra and examples.  It neither establishes that
synthetic profiles arise from divisor sums nor proves OPN nonexistence.
"""

from itertools import product
from math import comb
from random import Random


def merge(left: tuple[int, ...], right: tuple[int, ...], h: int) -> tuple[int, ...]:
    """Multiply two coefficient vectors modulo t^(h+1)."""
    out = [0] * (h + 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            if i + j <= h:
                out[i + j] += x * y
    return tuple(out)


def signature(profile: list[int], h: int) -> tuple[int, ...]:
    out = (1,) + (0,) * h
    for e in profile:
        factor = (1, e) + (0,) * (h - 1)
        out = merge(out, factor, h)
    return out


def random_merge_signature(profile: list[int], h: int, rng: Random) -> tuple[int, ...]:
    nodes = [(1, e) + (0,) * (h - 1) for e in profile]
    if not nodes:
        return (1,) + (0,) * h
    while len(nodes) > 1:
        i = rng.randrange(len(nodes))
        a = nodes.pop(i)
        j = rng.randrange(len(nodes))
        b = nodes.pop(j)
        nodes.append(merge(a, b, h))
    return nodes[0]


def positive_parts(total: int, minimum: int = 1):
    if total == 0:
        yield []
        return
    for first in range(minimum, total + 1):
        for rest in positive_parts(total - first, first):
            yield [first] + rest


def check_merge_tree_invariance() -> int:
    rng = Random(20261223)
    checks = 0
    for _ in range(5000):
        profile = [rng.randrange(0, 11) for _ in range(rng.randrange(1, 15))]
        h = rng.randrange(1, 7)
        direct = signature(profile, h)
        for _ in range(3):
            assert random_merge_signature(profile, h, rng) == direct
            checks += 1
    return checks


def check_collision_bounds() -> int:
    checks = 0
    for total in range(1, 21):
        for profile in positive_parts(total):
            sig = signature(profile, min(6, len(profile)))
            e = sig[1]
            p = sig[2] if len(sig) > 2 else 0
            assert e == total
            assert (p > 0) == (len(profile) >= 2)
            if p > 0:
                assert total - 1 <= p <= comb(total, 2)
            for j in range(1, len(sig)):
                assert 0 <= sig[j] <= comb(total, j)
                assert (sig[j] > 0) == (len(profile) >= j)
            checks += 1
    return checks


def check_second_order_merge() -> int:
    checks = 0
    for left in product(range(5), repeat=4):
        for right in product(range(5), repeat=3):
            e1, p1 = signature(list(left), 2)[1:]
            e2, p2 = signature(list(right), 2)[1:]
            e, p = signature(list(left + right), 2)[1:]
            assert e == e1 + e2
            assert p == p1 + p2 + e1 * e2
            checks += 1
    return checks


def check_moment_blindness() -> None:
    assert signature([3], 2) == (1, 3, 0)
    assert signature([1, 2], 2) == (1, 3, 2)
    assert signature([3, 1, 1, 1], 2) == (1, 6, 12)
    assert signature([2, 2, 2], 2) == (1, 6, 12)
    assert signature([3, 1, 1, 1], 3) == (1, 6, 12, 10)
    assert signature([2, 2, 2], 3) == (1, 6, 12, 8)


def check_cut_parity() -> int:
    checks = 0
    for capacity in range(2, 42, 2):
        for e_a in range(capacity + 1):
            e_c = capacity - e_a
            collision = e_a * e_c
            assert (collision % 2 == 1) == (
                e_a % 2 == 1 and e_c % 2 == 1
            )
            assert (e_c % 2 == 0) == (collision % 2 == 0)
            if e_a and e_c:
                assert capacity - 1 <= collision <= capacity**2 // 4
            checks += 1
    return checks


def check_internal_edge_example() -> None:
    # sigma(13^2) = 3 * 61 and 61 can be a label-5 source congruence class.
    assert 13**2 + 13 + 1 == 3 * 61
    assert (61 - 1) % (2 * 3 * 5) == 0
    assert pow(13, (61 - 1) // 2, 61) == 1
    assert pow(13, 3, 61) == 1
    assert 13 % 61 != 1


def main() -> None:
    tree_checks = check_merge_tree_invariance()
    bound_checks = check_collision_bounds()
    merge_checks = check_second_order_merge()
    check_moment_blindness()
    parity_checks = check_cut_parity()
    check_internal_edge_example()

    print("FM34 recursive collision-signature checks: PASS")
    print(f"random merge-tree comparisons: {tree_checks}")
    print(f"exhaustive positive-profile bound checks: {bound_checks}")
    print(f"order-two split/merge checks: {merge_checks}")
    print(f"even-capacity crossing-parity checks: {parity_checks}")
    print("verified blindness profiles: [3] vs [1,2], and [3,1,1,1] vs [2,2,2]")
    print("verified internal-edge example: sigma(13^2)=3*61 and 2*3*5 | 61-1")
    print("scope: exact finite algebra; no realizability, formal, or OPN claim")


if __name__ == "__main__":
    main()
