"""Exact checks for Odd-perfect-empty-two-core.md."""

from argparse import ArgumentParser
from itertools import combinations

from verify_component_valuation import data, make_spf


def internal_incoming(vertices):
    incoming = {p: 0 for p in vertices}
    for source in vertices:
        component = source * source + source + 1
        for target in vertices:
            while component % target == 0:
                incoming[target] += 1
                component //= target
    return incoming


def analyse(limit):
    spf = make_spf(limit)
    histogram = {}
    deficient_histogram = {}
    subset_checks = 0
    stable_cores = []
    examples = {}

    for root in range(3, limit + 1, 2):
        factors, m, sigma, _, height, denominator = data(root, spf)
        if any(a != 1 for _, a in factors):
            continue
        primes = [p for p, _ in factors]
        s2 = [p for p in primes if denominator % p != 0]

        for size in range(1, len(s2) + 1):
            for subset_tuple in combinations(s2, size):
                subset_checks += 1
                incoming = internal_incoming(subset_tuple)
                assert min(incoming.values()) <= 1

        current = set(s2)
        layers = []
        depth = 0
        while current:
            incoming = internal_incoming(current)
            following = {p for p, exponent in incoming.items() if exponent >= 2}
            layers.append(tuple(sorted(current - following)))
            depth += 1
            if following == current:
                stable_cores.append(
                    (root, tuple(primes), tuple(sorted(current)), incoming)
                )
                break
            current = following

        histogram[depth] = histogram.get(depth, 0) + 1
        if sigma < 2 * m:
            deficient_histogram[depth] = deficient_histogram.get(depth, 0) + 1
        examples.setdefault(
            depth,
            (root, tuple(primes), denominator, tuple(layers)),
        )

    print("root limit", limit)
    print("peeling histogram", sorted(histogram.items()))
    print("deficient histogram", sorted(deficient_histogram.items()))
    print("subset checks", subset_checks)
    print("stable cores", stable_cores)
    print("first examples", sorted(examples.items()))

    if limit == 10_000_000:
        assert histogram == {0: 3_714_456, 1: 337_851, 2: 567}
        assert deficient_histogram == {0: 3_703_582, 1: 319_550, 2: 383}
        assert subset_checks == 393_250
        assert stable_cores == []
        assert examples[2] == (
            71799,
            (3, 7, 13, 263),
            69169,
            ((7, 13), (3,)),
        )


def main():
    parser = ArgumentParser()
    parser.add_argument("--limit", type=int, default=10_000_000)
    args = parser.parse_args()
    if not 3 <= args.limit <= 10_000_000:
        raise SystemExit("limit must be between 3 and 10000000")
    analyse(args.limit)


if __name__ == "__main__":
    main()
