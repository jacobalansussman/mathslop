"""FR26. Exact auxiliary checks only. Python 3.10+, standard library."""
from fractions import Fraction as F
from math import gcd, isqrt
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O")


def log_bounds(a, b=1, n=130):
    # log(a/b) = 2 atanh(t). All inputs are between 1 and 2.
    assert b < a <= 2*b
    t = F(a-b, a+b)
    p = t
    low = F(0)
    for i in range(n):
        low += 2*p/(2*i+1)
        p *= t*t
    return low, low + 2*p/((2*n+1)*(1-t*t))


def separation():
    # Rational ceilings in the three-log estimate
    assert (F(14,10)*30**6)**2 * 3**9 < (2*10**11)**2
    lo, hi = log_bounds(2)
    assert F(1,2) < lo < hi < 1
    # For u >= 64 evaluate b/(1+log(ub^2)) at b=u*2^(u-1)
    assert 2**63 > 2*10**11 * (1+5*64)
    # For u <= 16 evaluate at b=10^16 with log(10) < 3
    assert 1+4+32*3 < 102 and 2*10**11 * 16 * 102 < 10**16
    for d, p in [(32,641),(64,274177),(128,59649589127497217)]:
        assert 1 < p < (1 << d)+1 and pow(2,d,p) == p-1
    assert 4*10**16 * (2*10**40) < 2**256
    for u in [1,2,4,8,16]:
        f = 2**u + 1
        a, b = log_bounds(f, f-1)
        left, right = u+a/hi, u+b/lo
        # Choose a rational approximant. The following checks, not the
        # continued fraction algorithm, certify the separation.
        pq = ((left+right)/2).limit_denominator(10**40)
        p, q = pq.numerator, pq.denominator
        assert 10**33 < q <= 10**40 and gcd(p,q)==1
        assert max(abs(left-pq),abs(right-pq)) < F(1,q*q)
        assert F(1,q) - F(10**32,q*q) > F(1,2*10**40)
        print("log2", f, "P", p, "Q", q)


def G(x,n):
    return n if x==1 else (x**n-1)//(x-1)


def T(x):
    assert x % 3 == 1
    return G(x,3)//3


def v2(x):
    assert x>0
    return (x & -x).bit_length()-1


def residues():
    # u=2^j for j>=1, repeating jointly mod 6 and mod 3.
    assert {2*i % 6 for i in (2,4)} == {2,4}
    bases = [(1+2**i) % 63 for i in (2,4)]
    pairs = set()
    for f in bases:
        assert gcd(f-1, 63)==1 and pow(f,6,63)==1
        assert all(pow(f,k,7)!=1 for k in range(1,6))
        for k in (1,3,5):
            pairs.add((G(f,k) % 9,G(f,k) % 7))
    assert {b for a,b in pairs if a==7} == {4}
    print("Other Fermat returns (mod 9, mod 7)", sorted(pairs))
    assert pow(3,6,7)==1
    assert {(pow(3,2*k-1,7)+1)*2 % 7 for k in (1,3,5)} == {0,1,5}
    assert T(13)==61 and T(61)==13*97
    assert G(3,5)==11**2 and G(11,3)==7*19
    assert {T(x)%9 for x in (1,4,7)} == {1,7}
    assert {T(x)%4 for x in range(1,13,3) if x%4==3} == {3}
    tm = [(x*x+x+1)*2%5 for x in range(5)]
    assert tm == [2,1,4,1,2]
    assert 4 not in {G(x,3)%5 for x in range(5)}
    assert {x for x,r in enumerate(tm) if r==4}=={2}
    assert {x for x,r in enumerate(tm) if r==2}=={0,4}
    assert {x for x,r in enumerate(tm) if r in {1,4}}=={1,2,3}
    assert all(x*x%5!=2 for x in range(5))
    print("T mod 5",tm,"and T on 1 mod 3 avoids 4 mod 9")
    for n in range(3,202,2):
        r = G(3,n)
        assert r%9 == 4 and r%5 in (1,3)
        assert 4*T(r) == 3**(2*n-1)+1 and T(r)%5==1
        assert isqrt(T(r))**2 != T(r)
        for f in (5,17,257,65537):
            assert G(f,n)%5==(1 if f==5 or n%4==1 else 2)
    count = 0
    for x,n in product(range(3,250,2), range(3,102,2)):
        r=G(x,n)
        assert v2(r-1) == v2(n-1)+v2(x+1)-1
        assert v2(r-n) == v2(x-1)+v2(n-1)-1
        count += 1
    print("Sampled valuation identities",count)


def costs():
    assert F(13,12*180) < F(7,1000)
    assert F(3,102)+F(1,64) < F(46,1000)
    assert F(1,17**2-1) < F(4,1000)
    assert F(1,1092) < F(1,1000)
    assert 35==5*7 and 69==3*23
    # Small cases, one non-Pell path, no 5.
    cases = {
        "no 3": F(4,3)*F(7,6)*F(11,10)*F(13,12)/F(947,1000),
        "Euler pays merger after 3": F(3,2)*F(7,6)*F(13,12)/F(993,1000),
        "no split, large R": F(8,5)*F(7,6)/F(940,1000),
        "split away from 3": F(8,5)*F(11,10)*F(33,32)/F(940,1000),
        "split at 3": F(8,5)*F(11,10)*F(41,40)*F(33,32)/F(943,1000),
    }
    assert all(x<2 for x in cases.values())
    for k,x in cases.items():
        print(k, "upper bound", x)
    # Independently verify cofactor collision, slot defects and path budget.
    def vp(x,p):
        c=0
        while x%p==0:
            c+=1
            x//=p
        return c
    assert [vp(G(x,n),181) for x,n in ((313,3),(59,5))]==[2,1]
    tests = 0
    for D,Q,B,C in product(range(6),repeat=4):
        delta = D+Q+B+C
        for A in range(2*delta):
            for h in range(delta+1):
                w = h+delta-1-A
                if w<0:
                    continue
                assert w+A+1<=2*delta
                assert 2*D+Q+B+A//2+1<=3*delta
                if delta==1 and Q==0 and A%2==0:
                    assert A==0 and h==w
                tests+=1
    print("Finite slack parameter checks",tests)


def feedback():
    # Exact residual test. All three vertices send one slot to each of the
    # other two receivers in a three-vertex example. All columns split.
    # The example represents a matrix, not arithmetic data for N.
    B = [[F(int(i!=j),2) for j in range(3)] for i in range(3)]
    assert all(sum(row)==1 for row in B)
    # Delete all but one outgoing slot at each vertex. The resulting
    # directed cycle is a contraction even though not nilpotent.
    C = [[F(int((i-j)%3==1),2) for j in range(3)] for i in range(3)]
    assert max(map(sum,zip(*C)))==F(1,2)
    assert all(sum(row)==F(1,2) for row in C)
    # A single split column can serve two 2-input rows. Its removal
    # loses precisely two half slots and a rank-one update recovers it.
    A = [[F(0),F(0),F(0)],[F(1,2),F(0),F(0)],[F(1,2),F(0),F(0)]]
    assert max(map(sum,zip(*A)))==1
    assert sum(map(sum,A))==1
    print("Abstract branching and feedback tests passed")


if __name__ == "__main__":
    separation()
    residues()
    costs()
    feedback()
    print("Finite checks passed. Proof arguments and cited theorems require separate review.")
