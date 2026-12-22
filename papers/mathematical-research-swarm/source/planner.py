"""Exact finite planner. No language models or network calls. Python 3.10+."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, combinations, permutations, product
from collections import defaultdict
from math import comb
import json


def minimal(masks):
    unique = set(masks)
    return tuple(sorted(m for m in unique if not any(m != u and (m & u) == u for u in unique)))


def residual(routes, known):
    """A route is a bit mask of named artifacts, conjunctive inside, disjunctive outside."""
    return minimal(m & ~known for m in routes)


def planner(routes, probabilities):
    """Return solve(known_bitmask, wave_sizes) -> (probability, one optimal first batch).
    Assumes each attempt independently provides one checked artifact with fixed probability.
    No discovery, loss, prerequisites or counterexamples in this small model.
    """
    P = tuple(map(F, probabilities))
    routes = minimal(routes)
    if any(p < 0 or p > 1 for p in P) or any(m < 0 or m >= (1 << len(P)) for m in routes):
        raise ValueError('Bad probability or unknown artifact')
    @lru_cache(None)
    def outcomes(batch):
        weights = {0:F(1)}
        for i in batch:
            new = defaultdict(F)
            for m,w in weights.items():
                new[m] += w*(1-P[i])
                new[m|(1<<i)] += w*P[i]
            weights = new
        return tuple((m,w) for m,w in weights.items() if w)
    @lru_cache(None)
    def solve_inner(c, rounds):
        if c == (0,): return F(1), ()
        if not rounds or not c: return F(0), ()
        active = [i for i in range(len(P)) if any(m >> i & 1 for m in c)]
        best, action = F(-1), ()
        for batch in combinations_with_replacement(active, rounds[0]):
            val = sum(w * solve_inner(residual(c, m),rounds[1:])[0] for m,w in outcomes(batch))
            if val > best:
                best, action = val, batch
        return best,action
    def solve(known, wave_sizes):
        if known < 0 or known >= (1<<len(P)) or any(x<1 for x in wave_sizes):
            raise ValueError("Bad known mask or round size")
        return solve_inner(residual(routes,known),tuple(wave_sizes))
    return solve


LABELS = ('12','34','13','24','14','23')
PAIRS = tuple(a+b for a,b in permutations('1234',2))
COVERS = tuple(sum(1<<k for k,(i,j) in enumerate(PAIRS) if i in h and j not in h)
               for h in LABELS)


def coverage(mask):
    c = 0
    for i,z in enumerate(COVERS):
        if mask>>i & 1: c |= z
    return c


ROUTES = minimal(m for m in range(64) if coverage(m)==(1<<12)-1)


def labels(mask):
    return [s for i,s in enumerate(LABELS) if mask>>i&1]


def tests():
    assert ROUTES == (15,51,60)
    assert len({residual(ROUTES,s) for s in range(64)}) == 55
    # Brute-force distinguishability of histories by all 64 possible future outcomes.
    profiles = {tuple(coverage(s|t)==4095 for t in range(64)) for s in range(64)}
    assert len(profiles)==55
    assert all((residual(ROUTES,s)==residual(ROUTES,t)) ==
               all((coverage(s|v)==4095)==(coverage(t|v)==4095) for v in range(64))
               for s in range(64) for t in range(64))
    def orbit(s):
        return tuple(sorted((s&pair).bit_count() for pair in (3,12,48)))
    assert len({orbit(s) for s in range(64)})==10
    plan=planner(ROUTES,[F(1,2)]*6)
    results = {}
    for width in (1,2,4,8):
        val,batch=plan(0,(width,)*(8//width))
        results[width] = dict(value=str(val), fraction_of_256=int(val*256),
                              first_batch=[LABELS[i] for i in batch])
    upper = F(sum(comb(8,k) for k in range(4,9)),256)
    assert plan(0,(1,)*8)[0]==plan(0,(2,)*4)[0]==upper
    # Independent fixed-allocation enumeration via closed-form reliability.
    static = []
    for batch in combinations_with_replacement(range(6),8):
        p = [1-F(1,2)**batch.count(i) for i in range(6)]
        a,b,c=(p[i]*p[i+1] for i in (0,2,4))
        static.append(a*b+a*c+b*c-2*a*b*c)
    assert len(static)==1287 and max(static)==plan(0,(8,))[0]
    # Independent ordered-outcome audit of every width-2 entry, including repeated actions.
    v=[int(coverage(m)==4095) for m in range(64)]
    for r in range(1,5):
        v=[max(sum(v[s|(x<<i)|(y<<j)] for x,y in product((0,1),repeat=2))
               for i,j in product(range(6),repeat=2)) for s in range(64)]
        for s in range(64):
            k=min(m.bit_count() for m in residual(ROUTES,s))
            assert v[s]==sum(comb(2*r,t) for t in range(k,2*r+1))
            assert F(v[s],4**r)==plan(s,(2,)*r)[0]
    # Two equally large partial files with different futures.
    assert plan(7,(1,))[0]==F(1,2) and plan(21,(1,))[0]==0
    assert planner((),[1])(0,(1,))[0]==0 and planner((0,),[1])(0,())[0]==1
    assert planner((3,6),[0,1,1])(0,(2,))[0]==1
    # One all-required route with k artifacts, 2k trials.
    gap={}
    for k in [4,8,16,32]:
        a=F(sum(comb(2*k,t) for t in range(k,2*k+1)),2**(2*k))
        f=F(3,4)**k
        gap[k]=dict(adaptive=float(a),static=float(f),ratio=float(a/f))
    return dict(minimal_routes=[labels(r) for r in ROUTES],continuation_profiles=len(profiles),
                orbit_counts=10, static_allocations=len(static),static_optima=static.count(max(static)),
                widths=results,single_route=gap)


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use Python without -O to run checks')
    print(json.dumps(tests(),indent=2))
