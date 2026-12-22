"""Exact finite audits for CN25. Python 3.10+ with the standard library."""
from fractions import Fraction as Q
from math import prod, factorial
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def descent():
    sq = {v*v % 32 for v in range(32)}
    for b in (-1, -5):
        values = {(b*u**4+50*u*u*v*v+(125//b)*v**4) % 32
                  for u, v in product(range(32), repeat=2) if u % 2 or v % 2}
        assert not (values & sq)
        print("Descent class", b, "mod 32:", sorted(values))
    for p, expected in [(3, 2), (11, 16)]:
        assert (16*125**2*(25**2-4*125)) % p != 0
        count = 1 + sum((y*y-x**3+25*x*x-125*x) % p == 0
                        for x, y in product(range(p), repeat=2))
        assert count == expected
        print("Curve points modulo", p, "including infinity:", count)
    # Degree <= 4 identities determined at five distinct s.
    for s in range(5):
        den = s*s-5
        num = 2*s*s-10*s+15
        w = 5*den+s*(num-2*den)
        assert w*w == 5*(num*num+num*den-den*den)
        X = 25-10*s
        assert 25*(num*num-4*den*den) == X**3-25*X**2+125*X
    u, v = 1, 0
    even_u = []
    for j in range(1, 14):
        u, v = 2*u+3*v, u+2*v
        assert u*u-3*v*v == 1
        if u % 2 == 0:
            even_u.append(u//2)
    assert even_u[:3] == [1, 13, 181]
    assert all(y >= 13*x for x,y in zip(even_u, even_u[1:]))
    print("Pell sample:", *even_u)


def v2(x):
    assert x > 0
    return (x & -x).bit_length()-1


def local():
    cases = 0
    for a in range(2, 66, 2):
        for x in range(3, 404, 2):
            g = (x**(a+1)-1)//(x-1)
            assert v2(g-1) == v2(a)+v2(x+1)-1
            assert 2**(2*v2(g-1)) <= 3*g
            assert v2(g-a-1) == v2(a)+v2(x-1)-1
            if (x-1) % (a+1) == 0:
                r = g//(a+1)
                assert r*(a+1) == g and 2**(2*v2(r-1)) < 3*r
                assert 2**(v2(a)+v2(x-1)) < x
            cases += 1
    print("Local valuation and size controls:", cases)
    # A nonempty unshared step and its next active output.
    assert (313**2+313+1)//3 == 181**2
    assert (181**2+181+1)//3 == 10981
    assert 10981**5 > 313**6
    assert 3**5 < 2**8 and Q(9,2)*16 < 2**7


def network():
    # Abstract graded merges, including one with no leaf as direct input.
    # Coordinates of each row give its immediate incoming vertices.
    inputs = [(), (), (), (), (), (), (0,1), (2,3,4,5), (6,7)]
    n = len(inputs)
    assert len({x for row in inputs for x in row}) == sum(map(len, inputs))
    B = [[Q(int(i in row), len(row) or 1) for i in range(n)] for row in inputs]
    assert max(map(sum, B)) == 1 and max(map(sum, zip(*B))) == Q(1,2)
    for k in range(1,n+1):
        residual = [1-sum(row[:k]) for row in B[:k]]
        assert residual == [int(not row) for row in inputs[:k]]
        assert k < 2*sum(residual)
        w = [Q(1)]*k
        for i in reversed(range(k)):
            w[i] += sum(B[j][i]*w[j] for j in range(i+1,k))
        assert all(1 <= t < 2 for t in w)
        assert sum(x*y for x,y in zip(w,residual)) == k
        # Solve D D^T w = residual for these unit coefficients.
        dtw = [w[i]-sum(B[j][i]*w[j] for j in range(k)) for i in range(k)]
        assert dtw == [1]*k
        assert [dtw[i]-sum(B[i][j]*dtw[j] for j in range(k))
                for i in range(k)] == residual
    # Remove one parent of the last merger. The residual is now visible.
    assert 1-B[-1][6] == Q(1,2)
    print("Abstract network: 9 lower cuts, dual readout, area identity and omitted-input test passed")


def sieve():
    small = (3,5,7,11,13,19,23,29,31,37,41,43)
    primes = small+(47,53,59,61,67,71,73,79,83,89,97)
    assert all(all(p % j for j in range(2,p)) for p in primes)
    K = 100000
    scale = 10**12
    density = prod(Q(p-1,p) for p in small)
    assert density < Q(31,100)
    print("Twelve-prime density:", density)
    for f, cap, bound, total in [(17,98,5,146),(257,5,22,20)]:
        assert all(2*f % p for p in primes)
        # No tested divisor can equal a prime candidate. The only
        # candidates <= 97 are 35 and 69.
        assert all(2*f*k+1 in (35,69) for k in range(1,98//(2*f)+1))
        cost = sum((scale+2*f*k-1)//(2*f*k) for k in range(1,K+1)
                   if all((2*f*k+1) % p for p in primes))
        assert Q(cost, scale) < Q(cap,1000)
        assert Q(f**6, 2*K) < sum(Q(bound**j, factorial(j)) for j in range(80))
        upper = Q(cap,1000) + (Q(31,100)*bound+Q(2**12,K))/(2*f)
        assert upper < Q(total,1000)
        print("Label", f, "initial ceiling", Q(cost,scale), "combined ceiling", upper)
    # For larger Fermat labels f=2^d+1, log f < d+1.
    # Sum (6d+7)/2^(d+1) over d=16,32,64,... by term ratios.
    assert Q(6*16+7,2**17)/(1-Q(2,2**16)) < Q(2,1000)
    assert Q(12*1072,17**5)*Q(32,31) < Q(10,1000)
    assert Q(1,306)+Q(3,204) < Q(19,1000)
    assert Q(1,180)*Q(13,12) < Q(7,1000)
    all_cost = Q(146+20+2+10+19+7,1000)
    no17 = all_cost-Q(146,1000)
    assert all_cost < Q(2,9) and no17 < Q(2,33)
    print("Non-Fermat log upper bounds:", all_cost, "without 17:", no17)
    print("All finite checks passed. General proofs and published inputs need separate review.")


if __name__ == "__main__":
    descent()
    local()
    network()
    sieve()
