"""Exact lattice, determinant and scalar graph examples. Python 3.10+.
No implementation of the abstract Lean height is assumed. The scalar graph
calculation uses the standard integer lattice and a Euclidean length check.
"""
from itertools import combinations, product
from math import gcd, prod, comb
from random import Random
import json
from ranks import cost


def det(A):
    if not A:
        return 1
    return sum((-1)**i*a*det([row[:i]+row[i+1:] for row in A[1:]])
               for i, a in enumerate(A[0]) if a)


def verify_minors(diagonal, primes, rng):
    n = len(diagonal)
    h = {p:sum(a % p != 0 for a in diagonal) for p in primes}
    A = [[a*int(i == j) for i in range(n)] for j, a in enumerate(diagonal)]
    # Apply unimodular operations independently on the left and right.
    for _ in range(4*n):
        i, j = rng.sample(range(n), 2)
        s = rng.choice([-1, 1])
        A[i] = [a+s*b for a,b in zip(A[i], A[j])]
        A = list(map(list,zip(*A)))
    assert abs(det(A)) == prod(diagonal)
    curve, count = [], 0
    for r in range(1,n+1):
        g = 0
        sets = list(combinations(range(n), r))
        for I, J in product(sets, repeat=2):
            g = gcd(g, det([[A[i][j] for j in J] for i in I]))
            count += 1
        assert g == prod(p**max(0,r-h[p]) for p in primes)
        curve.append(g)
    return dict(diagonal=diagonal, passing=h, divisors=curve, count=count)


def degrees():
    D = 5
    primes = (2,3)
    ds = (0,1)
    rng = Random(1102)
    h = {p:sum(cost(a,p,ds) <= D for a in range(D+1)) for p in primes}
    L = [prod(p for p in primes if a >= h[p]) for a in range(D+1)]
    A = verify_minors(L, primes, rng)
    assert A["divisors"] == [1,1,1,3,18,108]
    # Use function values and every successive difference for the same basis.
    T = [[comb(i,j)*L[j] for j in range(D+1)] for i in range(D+1)]
    assert det(T) == 108
    for j in range(D+1):
        f = [row[j] for row in T]
        for a in range(D+1):
            assert f[0] == (L[j] if a == j else 0)
            f = [y-x for x,y in zip(f,f[1:])]
    # Three S_5 orbit sums of degree <= 5, over the *same* two primes.
    parts = [(3,), (2,2), (1,)]
    C = [prod(p for p in primes if sum(cost(a,p,ds) for a in t)>5) for t in parts]
    assert C == [3,2,1]
    E = verify_minors(C, primes, rng)
    assert E["divisors"] == [1,1,6]
    assert all(prod(t) > 1 for t in combinations(C, 2))
    # (3,2,0), (0,0,1) paired against (1,-1,0), (0,0,1).
    assert det([[3-2,0],[0,1]]) == 1
    tested = [verify_minors([rng.choice((1,2,3,5,6,10,15,30)) for _ in range(n)],
                            (2,3,5), rng) for n in range(2,7) for _ in range(6)]
    return dict(degree_five=A, crossing=E, total_minors=sum(
        row["count"] for row in [A,E]+tested), matrices=len(tested)+2)


def valuation(a,p):
    assert a
    v = 0
    while a%p == 0:
        a //= p
        v += 1
    return v


def graphs():
    checked, examples = 0, []
    for a in (-108, -27, -1, 1, 2, 3, 6, 10, 18, 30, 108):
        for k in (1,2,3,5):
            u = a**k
            product_of_indices = 1
            for p in (2,3,5):
                v = k*valuation(a,p)
                product_of_indices *= p**v
                for n in range(1,6):
                    q = p**n
                    image = {u*x % q for x in range(q)}
                    assert q == len(image)*p**min(v,n)
                    checked += 1
            assert product_of_indices == abs(u)
            # exp(2 h_Eucl) = 1+u^2. Compare to squared height bounds.
            assert u*u <= 1+u*u <= (abs(u)+2)**2
            if a == 108:
                examples.append(dict(k=k, product_of_indices=product_of_indices,
                                     squared_Euclidean_length=1+u*u))
    return dict(projection_images=checked, at_108=examples)


def delays():
    out = []
    for J in range(1,10):
        B = 2**J
        ds = (0,)*J+(1,)
        for D in range(8*B):
            a = cost(D,2,ds)
            assert a == 2*D-D%B
            if D < B:
                assert a == D
        for D in (B-1, B, 6*B-1, 7*B-1, 128*B-1):
            h = sum(cost(a,2,ds) <= D for a in range(D+1))
            q, r = divmod(D+1, 2*B)
            assert h == q*B+min(B,r)
            assert 0 <= 2*h-D-1 <= B
            if J in (1,3,9):
                out.append(dict(jump=J, degree=D, passing=h, cost_bits=D+1-h))
    return out


def omissions():
    checked = 0
    for p, top in [(2, 11), (3, 7), (5, 5)]:
        profiles = [(0,), (0,1), (0,0,3,4), tuple(range(top)),
                    tuple(i//2 for i in range(top))]
        for ds in profiles:
            last = 0
            spots = [i+ds[min(i,len(ds)-1)] for i in range(top)]
            for t in range(1,top+1):
                N = p**t
                h = sum(cost(a,p,ds)<N for a in range(N))
                assert h == p**sum(e<t for e in spots)
                assert h//(p**last) == (p if t-1 in spots else 1)
                last += int(t-1 in spots)
                checked += 1
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    print(json.dumps(dict(determinants=degrees(), graphs=graphs(),
                          binary=delays(), local_counts=omissions()), indent=2))
