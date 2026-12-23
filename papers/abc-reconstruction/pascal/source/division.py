"""Exact checks of the division step and the two integer bases.
Python 3.10+, standard library. Lists store coefficients in increasing order.
"""
from math import comb, gcd
from fractions import Fraction
from itertools import product
import json


def multiply(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def division(q,n,r):
    # P=1. The canonical b is the polynomial inverse below the cut.
    C = [comb(n+j-1, j) for j in range(r)]
    b = [q**j*C[j] for j in range(r)]
    # Complementary inverse, holding the order n fixed and varying r.
    def times_one_minus_Y(coef,exponent):
        return [coef*(-1)**i*comb(exponent,i) for i in range(exponent+1)]
    first=multiply(C,times_one_minus_Y(1,n))
    for j in range(n):
        for i,a in enumerate(times_one_minus_Y(comb(r+j-1,j),j)):
            first[r+i]+=a
    assert first == [1]+[0]*(r+n-1)
    N = q**r
    R = [t % N for t in b]
    factors = [comb(n,j)*(-q)**j for j in range(n+1)]
    assert multiply(b, factors)[:r] == [1]+[0]*(r-1)
    numerator = [-a for a in multiply(R, factors)]
    numerator[0] += 1
    assert all(t%N == 0 for t in numerator)
    f = [t//N for t in numerator]
    assert len(f)-1 <= n+r and max(map(abs, f)) <= 1+q**(2*n)
    # Compute Taylor coefficients at 1/q over Q.
    for k in range(n):
        value = sum(Fraction(f[i]*comb(i,k), q**(i-k)) for i in range(k,len(f)))
        assert value == (Fraction(1,N) if k == 0 else 0)
    for j, t in enumerate(R):
        assert t%q**j == 0 and t//q**j == C[j] % q**(r-j)
    if r == 1:
        assert f == [0]+[(-q)**(j-1)*comb(n,j) for j in range(1,n+1)]
    return f


def determinant(A):
    M = [list(map(Fraction,row)) for row in A]
    d = 1
    for i in range(len(M)):
        k = next(k for k in range(i,len(M)) if M[k][i])
        if k != i:
            M[k],M[i] = M[i],M[k]
            d = -d
        v = M[i][i]
        d *= v
        for k in range(i+1,len(M)):
            t = M[k][i]/v
            M[k] = [a-t*b for a,b in zip(M[k],M[i])]
    assert int(d) == d
    return int(d)


def bezout(j):
    a, b = (-2)**(j-1), (-3)**(j-1)
    assert gcd(a,b)==1
    x = pow(a,-1,abs(b)) if abs(b)>1 else 0
    return x, (1-x*a)//b


def check(D):
    rows = []
    for n in range(1,D+2):
        f,g = [division(q,n,1)+[0]*D for q in (2,3)]
        row = [1]
        for j in range(1,D+1):
            x,y = bezout(j)
            row.append(x*f[j]+y*g[j])
        assert row == [comb(n,j) for j in range(D+1)]
        rows.append(row)
    rising = [[comb(n+j-1,j) for j in range(D+1)] for n in range(1,D+2)]
    assert determinant(rows) == determinant(rising) == 1
    return {"D":D, "two_centres_det":1, "inverse_det":1}


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions")
    cases = list(product((2,3,4,5,6,7,10), range(1,13), range(1,10)))
    for c in cases:
        division(*c)
    print(json.dumps(dict(cases=len(cases), bases=[check(d) for d in (1,2,3,5,8,12,24)],
                          n4={q:division(q,4,1) for q in (2,3)}),indent=2))
