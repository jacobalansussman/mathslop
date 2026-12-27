"""Independent checks for the finite two-spine results. Python 3.10+, standard library."""
from itertools import product, combinations, permutations
from collections import Counter
from math import comb
from fractions import Fraction


def check_local():
    # Enumerate every labeled six-guess word over the seven available colors.
    splits = [(A, tuple(i for i in range(6) if i not in A))
              for A in combinations(range(6), 3)]
    tot = Counter()
    for g in product(range(7), repeat=6):
        masks = [1 << i for i in g]
        s = 0
        for (i,j,k), (u,v,w) in splits:
            a = masks[i] | masks[j] | masks[k]
            b = masks[u] | masks[v] | masks[w]
            s += (7-a.bit_count()) * (7-b.bit_count()) - (7-(a|b).bit_count())
        r = 6 - len(set(g))
        assert s >= 300+12*r
        tot[s] += 1
    print("Six-guess words", sum(tot.values()), "minimum sum", min(tot),
          "words at minimum", tot[min(tot)])
    assert sum(tot.values()) == 7**6 and min(tot) == 300 and tot[300] == 5040


def partitions(n, cap):
    if n == 0:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for p in partitions(n-i, i):
            yield (i,) + p


def check_profiles(n,q):
    # Direct test of individual colorings in each multiplicity orbit.
    # Use all positions for the first block and all ORDERED pairs of legal colors.
    m, h = q-2, n//2
    vals = {}
    for p in partitions(n,n):
        if len(p)>m:
            continue
        g = tuple(i for i,t in enumerate(p) for _ in range(t))
        count = 0
        for A in combinations(range(n),h):
            for a,b in permutations(range(m),2):
                count += all(c != (a if i in A else b) for i,c in enumerate(g))
        vals[p] = Fraction(count,comb(n,h))
    print("n =",n,"q =",q,"profiles",len(vals),"min",min(vals.values()),
          "capacity",2*m)
    assert min(vals.values()) == (m-h)*(m-n+h)-(m-n) > 2*m


def times(x,y):
    # Polynomial basis in GF(2)[t]/(t^3+t+1).
    r = 0
    while y:
        if y&1:
            r ^= x
        y >>= 1
        x <<= 1
        if x&8:
            x ^= 0b1011
    return r


def verify_eight():
    # Each surviving ordered pair must be assigned to its own row or column.
    # Build actual matchings by augmenting paths, without a pseudoforest test.
    edges = tuple(permutations(range(8),2))
    guesses = {e:tuple(e[0]^times(t,e[0]^e[1]) for t in range(2,8)) for e in edges}
    assert all(set(v)==set(range(8))-set(e) for e,v in guesses.items())
    full = (1<<len(edges))-1
    allowed = [[sum(1<<i for i,e in enumerate(edges) if c not in e and guesses[e][j]!=c)
                for c in range(8)] for j in range(6)]
    histogram = Counter()
    for z in product(range(8),repeat=6):
        bits = full
        for j,c in enumerate(z):
            bits &= allowed[j][c]
        histogram[bits.bit_count()] += 1
        owner = [None]*16
        def insert(e,seen):
            x,y = e
            for pos in (x,8+y):
                if pos in seen:
                    continue
                seen.add(pos)
                if owner[pos] is None or insert(owner[pos],seen):
                    owner[pos]=e
                    return True
            return False
        missing = set()
        while bits:
            bit = bits & -bits
            bits -= bit
            e = edges[bit.bit_length()-1]
            missing.add(e)
            assert insert(e,set()), (z,e)
        # Replay every pair requiring rescue, using only the visible row/column.
        for x,y in missing:
            assert owner[x] == (x,y) or owner[8+y] == (x,y)
    assert sum(histogram.values()) == 8**6
    assert sum(k*v for k,v in histogram.items()) == 56*5**6
    print("Eight-color vectors",sum(histogram.values()),"unmatched 0")
    print("Histogram of surviving pairs",dict(sorted(histogram.items())))
    print("Proper colorings",56*6**6,"needing spine rescue",56*5**6)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Please run Python with assertions enabled.")
    check_local()
    for test in [(6,9),(7,10),(8,11),(9,11)]:
        check_profiles(*test)
    verify_eight()
