"""Exact checks for Odd-perfect-core-product-reduction.md."""

from argparse import ArgumentParser

from verify_component_valuation import data, make_spf


def product(values):
    answer = 1
    for value in values:
        answer *= value
    return answer


def analyse(limit):
    spf = make_spf(limit)
    squarefree_count = 0
    deficient_count = 0
    nonempty_core_count = 0
    deficient_nonempty_core_count = 0
    best_core_num, best_core_den = 0, 1
    best_core = None
    best_normalized_num, best_normalized_den = 0, 1
    best_normalized = None

    for root in range(3, limit + 1, 2):
        factors, m, sigma, _, height, denominator = data(root, spf)
        if any(a != 1 for _, a in factors):
            continue
        squarefree_count += 1
        primes = [p for p, _ in factors]
        deficient = sigma < 2 * m
        if deficient:
            deficient_count += 1

        s0 = [p for p in primes if denominator % (p * p) == 0]
        s2 = [p for p in primes if denominator % p != 0]
        core_incoming = {p: 0 for p in s2}
        for source in s2:
            component = source * source + source + 1
            for target in s2:
                while component % target == 0:
                    core_incoming[target] += 1
                    component //= target
        core = [p for p, exponent in core_incoming.items() if exponent >= 2]
        if core:
            nonempty_core_count += 1

        q0 = product(s0)
        core_product = product(core)

        if deficient:
            if core:
                deficient_nonempty_core_count += 1
                if core_product * best_core_den > best_core_num * q0**3:
                    best_core_num, best_core_den = core_product, q0**3
                    best_core = (
                        root,
                        tuple(primes),
                        denominator,
                        tuple(s0),
                        tuple(s2),
                        tuple(core),
                        tuple(sorted(core_incoming.items())),
                    )

            # Theorem (3), cross-multiplied exactly.
            assert height * q0**3 < 2 * core_product * denominator**3

            normalized_num = height * q0**3
            normalized_den = 2 * core_product * denominator**3
            if (
                normalized_num * best_normalized_den
                > best_normalized_num * normalized_den
            ):
                best_normalized_num = normalized_num
                best_normalized_den = normalized_den
                best_normalized = (root, tuple(primes), denominator)

    print("root limit", limit)
    print("squarefree odd roots", squarefree_count)
    print("deficient squarefree roots", deficient_count)
    print("nonempty cores", nonempty_core_count)
    print("deficient nonempty cores", deficient_nonempty_core_count)
    print("best core ratio data", best_core)
    print("best R/Q0^3", format(best_core_num / best_core_den, ".15f"))
    print("largest fraction of theorem bound", best_normalized)
    print(
        "normalized decimal",
        format(best_normalized_num / best_normalized_den, ".15f"),
    )

    if limit == 10_000_000:
        assert squarefree_count == 4_052_874
        assert deficient_count == 4_023_515
        assert nonempty_core_count == 567
        assert deficient_nonempty_core_count == 383
        assert (best_core_num, best_core_den) == (39, 103823)
        assert best_core == (
            111813,
            (3, 13, 47, 61),
            2209,
            (47,),
            (3, 13, 61),
            (3, 13),
            ((3, 2), (13, 2), (61, 1)),
        )
        assert best_normalized == (3, (3,), 9)


def main():
    parser = ArgumentParser()
    parser.add_argument("--limit", type=int, default=10_000_000)
    args = parser.parse_args()
    if not 3 <= args.limit <= 10_000_000:
        raise SystemExit("limit must be between 3 and 10000000")
    analyse(args.limit)


if __name__ == "__main__":
    main()
