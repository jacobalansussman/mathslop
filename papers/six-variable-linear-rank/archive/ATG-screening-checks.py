#!/usr/bin/env python3
"""Research selection checks. Python 3.9+ with no external dependencies.

Run with python3 ATG-screening-checks.py. Optional --show prints graph witnesses.
Part 1 counts test labels and their orbits. It never tests rank feasibility.
Part 2 checks two artificial six-site profiles. No actual six-party tensor
violating the proposed inequality is asserted. All computations use integers.

References
  Dougherty, Freiling and Zeger, https://arxiv.org/abs/0910.0284
  Cohen, https://arxiv.org/abs/2612.33726, Table I and Theorem 1
  Three-by-three.pdf, research draft, Proposition 10 (second profile)
"""
import sys
from itertools import combinations, permutations, product
from math import comb


def check(test, message):
    if not test:
        raise ValueError(message)


def orbits(group):
    """An intersection test is an unordered incomparable pair of subset masks.

    A pair of parallel tests is fixed either when both tests are fixed or
    when the two are interchanged. Burnside averaging counts the orbits.
    """
    tests = [(a, b) for a, b in combinations(range(1, 64), 2)
             if (a & b) not in (a, b)]
    counts = []
    for p in group:
        image = [sum(1 << p[i] for i in range(6) if mask >> i & 1)
                 for mask in range(64)]
        relabel = {t: tuple(sorted(image[x] for x in t)) for t in tests}
        fixed = sum(relabel[t] == t for t in tests)
        swapped = sum(relabel[t] != t and relabel[relabel[t]] == t
                      for t in tests) // 2
        counts.append((sum(image[t] == t for t in range(1, 64)), fixed,
                       comb(fixed, 2) + swapped))
    totals = list(map(sum, zip(*counts)))
    check(all(t % len(group) == 0 for t in totals), "Burnside division")
    return tuple(t // len(group) for t in totals)


def labels():
    groups = {
        "Original": [tuple(range(6))],
        "D6": [tuple((sign*i + t) % 6 for i in range(6))
               for sign in (1, -1) for t in range(6)],
        "S3 x S3": [a+b for a, b in product(permutations(range(3)),
                                          permutations(range(3, 6)))]
    }
    results = {name: orbits(g) for name, g in groups.items()}
    print("Nonempty subsets, one intersection, two distinct parallel intersections")
    for name, counts in results.items():
        print(name, counts)
    check(list(results.values()) == [(63, 1351, 911925), (12, 145, 77364),
                                     (15, 118, 34071)], "Unexpected orbit counts")


SITES = "ABCDEF"
RIGHT = "AD BC EF ABE ABF ACE ACF".split()


def cut(side):
    side = "".join(sorted(side))
    other = "".join(t for t in SITES if t not in side)
    return min([side, other], key=lambda c: (len(c), c))


def screening(side):
    c = cut(side)
    if not c:
        return 0
    return 4 if c == "ABC" else 2 if c in RIGHT else 3


def previous(side):
    c = cut(side)
    return 1 if c in RIGHT[3:] else len(c)


def groupings():
    for pair in combinations(SITES, 2):
        yield ("".join(pair),) + tuple(s for s in SITES if s not in pair)


def five_party_rows():
    # Table I. A row (m, L, R) means m x_L <= sum_{S in R} x_S.
    table = [(1,"A","AE E"), (1,"A","BC DE"), (2,"A","AB AC BC"),
             (2,"A","AB AC AD"), (3,"A","AB AC AD AE"), (3,"A","AB AB BC BD BE"),
             (1,"AB","A B"), (1,"AB","CD E"), (1,"AB","AC BC"),
             (2,"AB","CD CE DE"), (2,"AB","A BC BD BE")]
    rows = set()
    for blocks in groupings():
        family = set()
        for perm in permutations(blocks):
            rename = dict(zip("ABCDE", perm))
            def index(c):
                return cut("".join(rename[i] for i in c))
            for m, left, right in table:
                family.add((m, index(left), tuple(sorted(map(index, right.split())))))
        check(len(family) == 210, "Unexpected five-party orbit size")
        rows.update(family)
    check(len(rows) == 1700, "Unexpected number of merged rows")
    return rows


def parts(n, k):
    if k == 1:
        yield (n,)
    else:
        for j in range(n+1):
            for rest in parts(n-j, k-1):
                yield (j,) + rest


def crossing(edge, side):
    return (edge[0] in side) != (edge[1] in side)


def attain(side, limits, blocks):
    # Edges not crossing the target can be removed without harming any cap.
    edges = [(a, b) for a in blocks if a in side for b in blocks if b not in side]
    masks = {s: [j for j, e in enumerate(edges) if crossing(e, s)] for s in limits}
    for weights in parts(limits[side], len(edges)):
        if all(sum(weights[j] for j in masks[s]) <= v for s, v in limits.items()):
            return [(a,b,w) for (a,b),w in zip(edges, weights) if w]
    return None


def check_graphs(blocks, limits, targets, show):
    best = dict.fromkeys(limits, 0)
    for side in targets:
        graph = attain(side, limits, blocks)
        check(graph is not None, "No integer graph for " + str((blocks, side)))
        for s in limits:
            value = sum(w for u,v,w in graph if (u in s) != (v in s))
            check(value <= limits[s], "Capacity exceeded")
            best[s] = max(best[s], value)
        if show:
            print("blocks", blocks, "target", sorted(side), "edges", graph)
    check(all(best[s] == limits[s] for s in targets), "Missing coordinate maximum")
    return len(targets)


def check_covers(profile):
    # For each proper S construct additive nonnegative dual weights with
    # y(S)=x(S), y(T)<=x(T) for every T subset of S. Units are half-bits.
    # Multiplying and summing proves every ordinary fractional-cover bound.
    def subsets(s):
        return ["".join(t) for k in range(1,len(s)+1) for t in combinations(s,k)]
    for side in subsets(SITES)[:-1]:
        target = 2*profile(side)
        subsets_side = subsets(side)
        feasible = any(all(sum(y[side.index(i)] for i in sub) <= 2*profile(sub)
                           for sub in subsets_side)
                       for y in parts(target, len(side)))
        check(feasible, "No cover dual for " + side)


def test_profile(name, profile, rows, show):
    for m, left, right in rows:
        check(m*profile(left) <= sum(map(profile, right)), "Grouped facet failed")
    count = 0
    for blocks in groupings():
        limits = {frozenset(c): profile("".join(c))
                  for k in (1,2) for c in combinations(blocks,k)}
        count += check_graphs(blocks, limits, list(limits), show)
    check(count == 225, "Incorrect grouping count")
    check_covers(profile)
    left, right = 4*profile("ABC"), sum(map(profile, RIGHT))
    check(left > right, "No separation")
    print(name, len(rows), "distinct grouped rows passed,", count,
          "grouped graph targets attained, 62 cover duals. H sides", left, right)
    if profile is screening:
        caps = {frozenset(cut(s)): profile(s) for k in (1,2,3)
                for s in combinations(SITES,k)}
        targets = [s for s in caps if s != frozenset("ABC")]
        check(len(targets) == 30, "Wrong number of other cuts")
        check_graphs(SITES, caps, targets, show)
        # For any nonnegative graph, summing the seven right cuts counts
        # every ABC|DEF edge four times and the internal edges nonnegatively.
        for a, b in product("ABC", "DEF"):
            check(sum(crossing((a,b), r) for r in RIGHT) == 4, "Edge count")
        print("Six-site graphs can attain all 30 other cuts separately.",
              "ABC would require 16 <= 14, impossible for graph maxima.")


if __name__ == "__main__":
    labels()
    all_rows = five_party_rows()
    test_profile("Screening profile", screening, all_rows, "--show" in sys.argv)
    test_profile("Earlier draft", previous, all_rows, "--show" in sys.argv)
