"""Exact checks for Odd-perfect-squarefree-cancellation-network.md.

Python 3.10+, standard library only.  The default run enumerates every odd
squarefree r <= 10^7.  Ratio comparisons use integers only.
"""

from argparse import ArgumentParser
from math import gcd

from verify_component_valuation import data, make_spf


def check(limit):
    spf = make_spf(limit)
    count = 0
    largest_cancelled = 0
    best_num, best_den = 0, 1
    best = None
    best_largest_cancelled_num, best_largest_cancelled_den = 0, 1
    best_largest_cancelled = None

    for root in range(3, limit + 1, 2):
        factors, m, sigma, _, height, denominator = data(root, spf)
        if any(a != 1 for _, a in factors):
            continue
        count += 1
        primes = [p for p, _ in factors]

        q0 = q1 = q2 = 1
        for p in primes:
            if denominator % (p * p) == 0:
                q0 *= p
            elif denominator % p == 0:
                q1 *= p
            else:
                q2 *= p

        assert denominator == q0 * q0 * q1
        assert height == root
        assert root == q0 * q1 * q2
        assert root * (q0**5 * q1**2) == denominator**3 * q2
        assert q2 <= q0**5 * q1**2

        if root * best_den > best_num * denominator**3:
            best_num, best_den = root, denominator**3
            best = (root, tuple(primes), denominator, q0, q1, q2)

        largest = primes[-1]
        if denominator % largest != 0:
            largest_cancelled += 1
            sources = []
            for p in primes[:-1]:
                component = p * p + p + 1
                if component % largest == 0:
                    assert component % (largest * largest) != 0
                    sources.append(p)
            assert len(sources) == 2
            assert sources[0] + sources[1] + 1 == largest

            if root * best_largest_cancelled_den > (
                best_largest_cancelled_num * denominator**3
            ):
                best_largest_cancelled_num = root
                best_largest_cancelled_den = denominator**3
                best_largest_cancelled = (
                    root,
                    tuple(primes),
                    denominator,
                    tuple(sources),
                )

    print("root limit", limit)
    print("squarefree odd roots", count)
    print("largest-prime cancellation certificates", largest_cancelled)
    print("best", best)
    print("best decimal", format(best_num / best_den, ".15f"))
    print("best with largest prime cancelled", best_largest_cancelled)
    print(
        "largest-cancelled decimal",
        format(
            best_largest_cancelled_num / best_largest_cancelled_den,
            ".15f",
        ),
    )

    if limit == 10_000_000:
        assert count == 4_052_874
        assert largest_cancelled == 122
        assert best == (2379, (3, 13, 61), 61, 1, 61, 39)
        assert best_largest_cancelled == (
            111813,
            (3, 13, 47, 61),
            2209,
            (13, 47),
        )


def check_record_local_maximum():
    # Exact component factorizations stated in the note.
    assert 3 * 3 + 3 + 1 == 13
    assert 13 * 13 + 13 + 1 == 3 * 61
    assert 61 * 61 + 61 + 1 == 3 * 13 * 97
    assert 97 * 97 + 97 + 1 == 3 * 3169

    # No possible new odd prime below 17 supplies 61.
    for p in (5, 7, 11):
        assert (p * p + p + 1) % 61 != 0
    assert 17**5 > 61**3

    # Exact one-deletion ratios, compared with the record 2379/61^3.
    record_num, record_den = 2379, 61**3
    deletion_data = ((793, 793), (183, 11163), (39, 39))
    for root, denominator in deletion_data:
        assert root * record_den < record_num * denominator**3
    print("record one-prime local maximum checks passed")


def main():
    parser = ArgumentParser()
    parser.add_argument("--limit", type=int, default=10_000_000)
    args = parser.parse_args()
    if not 3 <= args.limit <= 10_000_000:
        raise SystemExit("limit must be between 3 and 10000000")
    check(args.limit)
    check_record_local_maximum()


if __name__ == "__main__":
    main()
