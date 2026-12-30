"""Exact finite controls for RETURNS, Section 6. Synthetic flows need not
arise from prime powers. The Euler-product sieve is separate arithmetic."""
from collections import Counter, deque
from fractions import Fraction
from math import gcd, isqrt, lcm, prod
import json


def check(ok):
    if not ok:
        raise ArithmeticError("block return check failed")


def distances(M):
    d = {0: 0}
    parent = {}
    todo = deque([0])
    while todo:
        i = todo.popleft()
        for j, a in enumerate(M[i]):
            if a and j not in d:
                d[j] = d[i]+1
                parent[j] = i
                todo.append(j)
    check(len(d) == len(M))
    return d, parent


def flow(sizes, chord=False):
    # Balanced complete links between consecutive layers. An extra
    # directed triangle breaks periodicity for some of the tests.
    m = sum(sizes)
    M = [[0]*m for _ in range(m)]
    layers = [range(sum(sizes[:i]), sum(sizes[:i+1])) for i in range(len(sizes))]
    links = list(zip(layers, layers[1:]+layers[:1]))
    mass = (m+1)*lcm(*(len(x)*len(y) for x,y in links))
    for x,y in links:
        for i in x:
            for j in y:
                M[i][j] += mass//(len(x)*len(y))
    if chord:
        for i,j in [(0,1), (1,2), (2,0)]:
            M[i][j] += m+2
    # Route one unit from E=0 to each other vertex. B=m and b_j=1.
    _, parent = distances(M)
    for j in range(1,m):
        while j:
            M[parent[j]][j] += 1
            j = parent[j]
    return M


def test(M, steps):
    m = len(M)
    d,_ = distances(M)
    distances(list(zip(*M)))  # also reach the base in the forward graph
    # gcd of edge distance defects equals the period. A defect compares
    # two routes to j. Conversely every closed walk telescopes.
    D = gcd(*(d[i]+1-d[j] for i,row in enumerate(M)
              for j,x in enumerate(row) if x))
    check(1 <= D <= m <= steps)
    target = {}
    for n in range(2,D+1):
        if D % n == 0:
            for phase in range(n):
                mask = sum(1 << i for i in range(m) if d[i] % n == phase)
                check(mask and mask not in target)
                target[mask] = n
    h = list(map(sum, M))
    A = min(x for row in M for x in row if x)
    B = m
    check(A > B and all(M[i][i] == 0 for i in range(m)))
    check(all(sum(col)-h[j]+B*(j == 0) == 1 for j,col in enumerate(zip(*M))))
    # Use a common denominator L per step. Propagate only the mass that
    # has not yet hit the target. The integer vector has scale L**t.
    L = lcm(*h)
    edges = [(i,j,x*(L//h[i])) for i,row in enumerate(M)
             for j,x in enumerate(row) if x]
    actual = {}
    for mask in range(1, (1 << m)-1):
        inside = [i for i in range(m) if mask >> i & 1]
        live = [w if mask >> i & 1 else 0 for i,w in enumerate(h)]
        H = sum(live)
        scale = 1
        paid = 0
        for n in range(1,steps+1):
            nxt = [0]*m
            for i,j,c in edges:
                nxt[j] += live[i]*c
            scale *= L
            hit = sum(nxt[i] for i in inside)
            paid = L*paid + hit
            for i in inside:
                nxt[i] = 0
            check(sum(nxt)+paid == H*scale)
            if hit == H*scale:
                check(mask not in actual)
                actual[mask] = n
            else:
                check(2*(H*scale-hit) >= (A-B)*scale)
            live = nxt
    check(actual == target)
    check(len(actual) == sum(n for n in range(2,D+1) if D % n == 0))
    return D, (1 << m)-2, len(actual)


def cycle_control():
    M = flow([1,1,1])
    weights = list(map(sum,M))
    H = sum(weights[:2])
    first = Counter()
    ordinary = 0
    for i in (0,1):
        state = i
        times = []
        for t in range(1,4):
            state, = [j for j,x in enumerate(M[state]) if x]
            if state in (0,1):
                times.append(t)
        first[times[0]] += Fraction(weights[i], H)
        ordinary += Fraction(weights[i]*(state in (0,1)), H)
    check(ordinary == 1 and set(first) == {1,2} and sum(first.values()) == 1)
    return dict(first={str(k):str(v) for k,v in first.items()},
                ordinary_step_three=str(ordinary))


def euler(limit=100000):
    # Only values at most U are looked up. Record the first failed test.
    sigma = [0]*(limit+1)
    for i in range(1,limit+1):
        for j in range(i,limit+1,i):
            sigma[j] += i
    end = Counter()
    longest = 0
    for U in range(3,limit+1,2):
        if sigma[U] % 4 != 2:
            end["wrong_two_valuation"] += 1
            continue
        V = sigma[U]//2
        if not 1 < V < U:
            end["initial_size"] += 1
            continue
        seen = [U]
        while V < U:
            if V % 2 == 0 or isqrt(V)**2 != V:
                end["not_odd_square"] += 1
                break
            if gcd(prod(seen),V) != 1:
                end["overlap"] += 1
                break
            seen.append(V)
            longest = max(longest, len(seen)-1)
            V = sigma[V]
        else:
            if V == U:
                check(prod(sigma[t] for t in seen) == 2*prod(seen))
                end["closed"] += 1
            else:
                end["overshoot"] += 1
    check(sum(end.values()) == (limit-1)//2)
    return dict(limit=limit, odd_products=sum(end.values()), outcomes=dict(end),
                closed=end["closed"], longest_ordinary_prefix=longest)


def run():
    steps = 16
    cases = [flow([1]*m) for m in range(2,9)]
    cases.extend(flow(d) for d in ([2,1], [2,2], [1,2,3], [1,2,1,2],
                                   [2,1,1,1,2,1], [2,2,2,2]))
    cases.extend(flow([1]*m,True) for m in (4,5,7,8))
    cases.extend(flow([2,1,m-3],True) for m in (5,6,8))
    rows = [test(M,steps) for M in cases]
    periods = Counter(d for d,_,_ in rows)
    check(periods[1] and periods[6])
    num = sum(s for _,s,_ in rows)
    return dict(flows=len(rows), periods={str(k):v for k,v in sorted(periods.items())},
                proper_subsets=num, steps=steps, tests=num*steps,
                deterministic_sets=sum(k for _,_,k in rows),
                three_cycle=cycle_control(), euler=euler())


if __name__ == "__main__":
    print(json.dumps(run(),sort_keys=True,indent=2))
