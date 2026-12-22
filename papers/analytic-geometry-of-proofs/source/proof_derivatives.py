"""One point, 255 choices. A self-contained calculation for Jacob Sussman.

Run with Python 3.10+ using only the standard library. The example is the
two-rule grammar in MathSlop Representation Note 12, pp. 13-16.
https://github.com/jacobalansussman/mathslop/tree/75ff82b1e3260989484ed4b85ad94c201a7e8a45/papers/geometry-of-representations/learning

Each internal node independently selects rule 0 or 1. Keep the three active
bits and homogeneous bit. The other six coordinates of the published example
never enter those bits or the readout, so they can be discarded. Every
reachable state has its homogeneous bit set. Thus there are at most eight
reachable states per level. Coefficients can have homogeneous bit zero.

For a set S of rule positions, the mixed difference at the all-zero tree is
the bitwise XOR of outputs obtained by flipping each subset of S. These are
the coefficients of the unique square-free polynomial over F_2 for each
output. Applying the subset XOR transform again reconstructs all values
because each strict subinterval contributes an even number of times.

Each subtree has disjoint variables from its sibling. If their coefficients
for a given pair of subsets are u,v, the joined coefficient is B0(u,v) when
the root variable is absent and B0(u,v) XOR B1(u,v) when it is present.
This follows by expanding B0(x,y) XOR b*(B0(x,y) XOR B1(x,y)).
The recurrence below counts these coefficients exactly, without listing the
whole cube. It assumes freely composable rules as in the original experiment.

The coefficient containing every variable follows the diagonal recurrence
t[0]=8, t[h+1]=B0(t[h],t[h]) XOR B1(t[h],t[h]). In decimal the orbit starts
8,6,3,4,3. The pair 3,4 then repeats forever. Both output bits have full
degree 2**h - 1 at every positive even height. This establishes a separation
between global interaction order and the number of states needed at a node.
It is not a lower bound on ordinary proof length or evaluation time.
"""

from collections import Counter
from functools import cache
from math import comb
import json

MASKS = ((7665, 27904, 65043), (4320, 63496, 11873))


def require(condition):
    if not condition:
        raise ArithmeticError("verification failed")


@cache
def rule(b, x, y):
    """Bilinear rule on the four relevant bits, including formal coefficients."""
    pairs = sum(y << (4*i) for i in range(4) if x & (1 << i))
    return (x & y & 8) | sum(((pairs & mask).bit_count() % 2) << j
                             for j, mask in enumerate(MASKS[b]))


def evaluate(h, bits):
    """Preorder indexing, starting at the low bit. Return the internal state."""
    if h == 0:
        return 8
    split = 1 << (h - 1)
    left = evaluate(h-1, (bits >> 1) & ((1 << (split-1))-1))
    right = evaluate(h-1, bits >> split)
    return rule(bits & 1, left, right)


def subset_xor(values, n):
    a = list(values)
    for j in range(n):
        step = 1 << j
        for s in range(len(a)):
            if s & step:
                a[s] ^= a[s ^ step]
    return a


def join(coefficients):
    counts = Counter()
    for (x, i), nx in coefficients.items():
        for (y, j), ny in coefficients.items():
            u = rule(0, x, y)
            v = u ^ rule(1, x, y)
            counts[u, i+j] += nx*ny
            counts[v, i+j+1] += nx*ny
    return counts


def main():
    coefficients = Counter({(8, 0): 1})
    states = Counter({8: 1})
    orbit = [8]
    rows = []
    for h in range(1, 9):
        m = (1 << h) - 1
        t = orbit[-1]
        orbit.append(rule(0,t,t) ^ rule(1,t,t))
        coefficients = join(coefficients)
        by_order = Counter()
        nonzero = Counter()
        for (value, k), count in coefficients.items():
            by_order[k] += count
            if value & 3:
                nonzero[k] += count
        require(all(by_order[k] == comb(m,k) for k in range(m+1)))
        require(coefficients[orbit[-1], m] == 1)
        if h <= 4:
            values = [evaluate(h, b) for b in range(1 << m)]
            current = subset_xor(values, m)
            require(subset_xor(current, m) == values)
            require(Counter((v,s.bit_count()) for s,v in enumerate(current)) == coefficients)
        # A second calculation propagates whole tree counts, without derivatives.
        out = Counter()
        for x, nx in states.items():
            for y, ny in states.items():
                for b in (0,1):
                    out[rule(b,x,y)] += nx*ny
        states = out
        require(len(states) <= 8 and sum(states.values()) == 1 << m)
        goals = [sum(count for v,count in states.items() if v & 3 == g)
                 for g in range(4)]
        parity = 0
        for g, count in enumerate(goals):
            if count % 2:
                parity ^= g
        require(parity == orbit[-1] & 3)
        rows.append(dict(height=h, variables=m, states=len(states),
                         nonzero_first=nonzero[1], degree=max(nonzero),
                         full_difference=parity, nonzero_coefficients=sum(nonzero.values())))
    require(orbit[:5] == [8,6,3,4,3])
    start = evaluate(8,0) & 3
    positions = [i+1 for i in range(m) if (evaluate(8,1 << i) & 3) != start]
    require(len(positions) == rows[-1]["nonzero_first"] == 13)
    require([x % 2 for x in goals] == [0,1,1,0])
    print(json.dumps(dict(layers=rows, top_orbit=orbit, origin=start,
                          sensitive_positions_one_based=positions,
                          goal_counts=goals), indent=2))


if __name__ == "__main__":
    main()
