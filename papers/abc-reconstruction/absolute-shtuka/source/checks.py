"""Small exhaustive checks. Python 3.10+ and the standard library suffice."""
import json
from itertools import product
from math import gcd
from collections import Counter
from functools import lru_cache

def length(s, degree=1):
    """Log base 2^degree, with exactness checks."""
    n = len(s)
    h = n.bit_length() - 1
    assert n == 2**h and h % degree == 0
    return h // degree

def dist(x, y, degree=1):
    return length(x, degree) + length(y, degree) - 2*length(x & y, degree)

def modules(m, degree):
    """Enumerate submodules of R^2 by adjoining all possible cyclic submodules.

    R = Z/m, or (Z/m)[u]/(u^2+u+1). Pair coordinates are stored by basis
    coefficient, so a + ub corresponds to (a1,a2,b1,b2).
    """
    V = list(product(range(m), repeat=2*degree))
    def add(x, y):
        return tuple((a+b) % m for a, b in zip(x,y))
    def mult(a, v):
        if degree == 1:
            return tuple(a[0]*x % m for x in v)
        c, d = a
        x, y, z, w = v
        return ((c*x-d*z)%m, (c*y-d*w)%m, (d*x+(c-d)*z)%m, (d*y+(c-d)*w)%m)
    scalars = list(product(range(m), repeat=degree))
    lines = {frozenset(mult(a,v) for a in scalars) for v in V}
    zero = frozenset([V[0]])
    seen, todo = {zero}, [zero]
    while todo:
        U = todo.pop()
        for L in lines:
            if L <= U:
                continue
            if len(U)*len(L) == len(V)*len(U & L):
                S = frozenset(V)
            else:
                S = frozenset(add(x,y) for x in U for y in L)
            if S not in seen:
                seen.add(S)
                todo.append(S)
    return seen

def extend(X):
    return frozenset(a+b for a in X for b in X)

def conjugate(Y, m):
    # Frobenius fixes Z/m and sends u to u^2 = -1-u.
    return frozenset(((x-z)%m,(y-w)%m,-z%m,-w%m) for x,y,z,w in Y)

def pivots(Y):
    return (frozenset(v[:2] for v in Y),
            frozenset(v[2:] for v in Y if v[:2] == (0,0)))

def quadratic(m):
    small, large = modules(m,1), modules(m,2)
    fixed = {Y for Y in large if conjugate(Y,m) == Y}
    assert fixed == {extend(X) for X in small}
    count = strict = asymmetric = 0
    for Y in large:
        P,Q = pivots(Y)
        assert P in small and Q in small
        assert length(P)+length(Q) == 2*length(Y,2)
        assert conjugate(conjugate(Y,m),m) == Y
        for X in small:
            d = dist(Y,extend(X),2)
            a,b = dist(P,X),dist(Q,X)
            assert a+b <= 2*d
            strict += int(a+b < 2*d)
            asymmetric += int(max(a,b) > d)
            count += 1
    return dict(submodules=len(large),fixed=len(fixed),comparisons=count,
                strict_sum=strict,one_pivot_worse=asymmetric),large

def layers():
    small = modules(8,1)
    @lru_cache(None)
    def slices(U):
        return tuple(frozenset(((x//b)%2,(y//b)%2) for x,y in U
                               if x%b == y%b == 0) for b in (1,2,4))
    pairs = collisions = 0
    for A in small:
        for B in small:
            if A <= B:
                ds = [length(Y)-length(X) for X,Y in zip(slices(A),slices(B))]
                assert min(ds) >= 0 and length(B)-length(A) == sum(ds)
                pairs += 1
            if A != B and slices(A) == slices(B):
                collisions += 1
    a,b = (frozenset((x,k*x%8) for x in range(8)) for k in (0,2))
    assert slices(a) == slices(b) and a != b
    assert dist(a,b)==4 and dist(a, a&b) == 2
    return dict(submodules=len(small),nested_pairs=pairs,
                ordered_distinct_pairs_with_identical_layers=collisions,
                layers_of_horizontal_and_slope_two=[length(x) for x in slices(a)])

def image_counts():
    def val(x):
        return (x & -x).bit_length()-1
    comparisons = 0
    for a,b,c,d in product(range(8),repeat=4):
        det = a*d-b*c
        g = gcd(a,b,c,d)
        smith = ([g] if g else []) + ([abs(det)//g] if det else [])
        last = 0
        for m in range(1,4):
            q = 2**m
            counts = Counter(((a*x+b*y)%q,(c*x+d*y)%q)
                             for x,y in product(range(q),repeat=2))
            assert len(set(counts.values())) == 1
            assert length(counts) == sum(max(0,m-val(v)) for v in smith)
            defect = m*len(smith)-length(counts)
            assert defect-last == sum(val(v)>=m for v in smith)
            last = defect
            comparisons += 1
    return dict(matrices=8**4,depth_comparisons=comparisons)

def main():
    out = {}
    out['F4'], low = quadratic(2)
    out['W2_F4'], high = quadratic(4)
    def down(Y):
        return frozenset(tuple(t%2 for t in v) for v in Y)
    assert {down(Y) for Y in high} == low
    assert all(down(conjugate(Y,4))==conjugate(down(Y),2) for Y in high)
    failures = sum(down(Y&Z) != down(Y)&down(Z) for Y in high for Z in high)
    assert failures > 0
    out['transition'] = dict(ordered_pairs=len(high)**2,meet_failures=failures)
    out['Z_mod_8'] = layers()
    out['two_by_two_images'] = image_counts()
    print(json.dumps(out,indent=2,sort_keys=True))

if __name__ == '__main__':
    main()
