"""Finite tests for What must survive the next operation? Python 3 standard library."""
from collections import defaultdict
from itertools import accumulate, product, combinations
from math import prod
import json


def require(statement):
    if not statement:
        raise AssertionError("Consistency check failed")


def spectrum(js):
    r = len(js)
    k = r.bit_length() - 1
    require(r == 1 << k and all(0 <= j < r for j in js))

    def spread(i):
        return sum(((i >> a) & 1) * 4**a for a in range(k))

    small = [r*r + 2*spread(i) + spread(j) for i, j in enumerate(js)]
    return tuple(sorted(small + [4*r*r-v for v in small], reverse=True))


def moments(p, order):
    # Fixed grid denominator. Compare the numerators at each order exactly.
    return tuple(sum(x**a for x in p) for a in range(1, order+1))


def costs(r):
    xs = list(product(range(r), repeat=r))
    ps = [spectrum(x) for x in xs]
    labels = [tuple(accumulate(p)) for p in ps]
    require(len(set(labels)) == r**r and all(z[-1] == 4*r**3 for z in labels))
    report = []
    for a in range(1, 2*r+1):
        fibers = defaultdict(list)
        for p, z in zip(ps, labels):
            fibers[moments(p, a)].append(z)
        width = max(map(len, fibers.values()))
        bits = (width-1).bit_length()
        # A decoder knowing the old summary can reuse each local index.
        for old, answers in fibers.items():
            decoder = sorted(answers)
            for i, target in enumerate(decoder):
                require(i < 1 << bits and decoder[i] == target)
            for u, v in combinations(answers, 2):
                # The larger differing partial sum is a separating threshold.
                k = next(k for k in range(2*r) if u[k] != v[k])
                threshold = max(u[k], v[k])
                require((u[k] >= threshold) != (v[k] >= threshold))
        require(width*prod((4*r**3)**b+1 for b in range(2,a+1)) >= r**r)
        report.append(dict(order=a, classes=len(fibers), largest=width, extra_bits=bits))
    return report


def width(a, b):
    out = defaultdict(set)
    for src, dst in zip(a, b):
        out[src].add(dst)
    return max(map(len, out.values()))


def partitions(n):
    def visit(row):
        if len(row) == n:
            yield row
        else:
            for x in range(max(row)+2):
                yield from visit(row+(x,))
    return list(visit((0,)))


def main():
    p, q = spectrum((0,0,2,1)), spectrum((0,1,0,2))
    require(moments(p,3) == moments(q,3) and moments(p,4) != moments(q,4))
    require((sum(p[:2]), sum(q[:2])) == (94,93))
    rows = partitions(4)
    require(len(rows) == 15)
    for a,b,c in product(rows,repeat=3):
        require(width(a,c) <= width(a,b)*width(b,c))
    for a,b,c,d in product(rows,repeat=4):
        require(width(tuple(product(a,c)),tuple(product(b,d))) == width(a,b)*width(c,d))
    return dict(ordered_triples=len(rows)**3, ordered_quadruples=len(rows)**4,
                witness=dict(grid=256,p=p,q=q,top_two=[sum(p[:2]),sum(q[:2])]),
                cases={str(r):costs(r) for r in (2,4)})


if __name__ == "__main__":
    print(json.dumps(main(),indent=2))
