"""Exact checks for Odd-perfect-boundary-charging.md."""

from argparse import ArgumentParser

from verify_component_valuation import data, make_spf


def analyse(limit):
    spf = make_spf(limit)
    independent_count = 0
    internal_count = 0
    histogram = {}
    best = [(0, 1, None), (0, 1, None)]
    largest_certificates = 0
    four_cancelled = []

    for root in range(3, limit + 1, 2):
        factors, m, sigma, _, height, denominator = data(root, spf)
        if any(a != 1 for _, a in factors):
            continue
        primes = [p for p, _ in factors]

        s0, s1, s2 = [], [], []
        for p in primes:
            if denominator % (p * p) == 0:
                s0.append(p)
            elif denominator % p == 0:
                s1.append(p)
            else:
                s2.append(p)

        q0 = product(s0)
        q1 = product(s1)
        q2 = product(s2)
        assert denominator == q0 * q0 * q1
        assert height == root
        assert root * q0**5 * q1**2 == denominator**3 * q2
        assert all(p == 3 or p % 3 == 1 for p in s1 + s2)
        assert all(p in s0 for p in primes if p % 3 == 2)

        internal = any(
            (t * t + t + 1) % p == 0
            for t in s2
            for p in s2
            if t != p
        )
        j = int(internal)
        if internal:
            internal_count += 1
        else:
            independent_count += 1
            assert q2 < q0**5 * q1**2

        if root * best[j][1] > best[j][0] * denominator**3:
            best[j] = (
                root,
                denominator**3,
                (root, tuple(primes), denominator, tuple(s2)),
            )

        histogram[len(s2)] = histogram.get(len(s2), 0) + 1
        if len(s2) >= 4:
            four_cancelled.append((root, tuple(primes), denominator, tuple(s2)))

        largest = primes[-1]
        if largest in s2:
            sources = [
                p for p in primes[:-1] if (p * p + p + 1) % largest == 0
            ]
            assert len(sources) == 2
            assert sum(sources) + 1 == largest
            inert = [p for p in sources if p % 3 == 2]
            assert len(inert) == 1
            u = inert[0]
            assert u in s0
            assert largest < u**3 < u**5
            largest_certificates += 1

    print("root limit", limit)
    print("internally independent", independent_count)
    print("with internal S2 edge", internal_count)
    print("S2-size histogram", sorted(histogram.items()))
    print("largest-prime boundary certificates", largest_certificates)
    print("best independent", best[0][2], format(best[0][0] / best[0][1], ".15f"))
    print("best internal", best[1][2], format(best[1][0] / best[1][1], ".15f"))
    print("four-cancelled roots", four_cancelled)

    if limit == 10_000_000:
        assert independent_count == 4_026_775
        assert internal_count == 26_099
        assert histogram == {0: 3_714_456, 1: 312_114, 2: 25_750, 3: 553, 4: 1}
        assert largest_certificates == 122
        assert best[0][2] == (3, (3,), 9, ())
        assert best[1][2] == (2379, (3, 13, 61), 61, (3, 13))
        assert four_cancelled == [
            (6105099, (3, 7, 11, 13, 19, 107), 1385329, (3, 7, 13, 19))
        ]


def product(values):
    answer = 1
    for value in values:
        answer *= value
    return answer


def main():
    parser = ArgumentParser()
    parser.add_argument("--limit", type=int, default=10_000_000)
    args = parser.parse_args()
    if not 3 <= args.limit <= 10_000_000:
        raise SystemExit("limit must be between 3 and 10000000")
    analyse(args.limit)


if __name__ == "__main__":
    main()
