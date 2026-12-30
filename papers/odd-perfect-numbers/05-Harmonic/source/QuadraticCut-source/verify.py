"""Finite checks for QuadraticCut.md. Run with python3 -B verify.py.
All synthetic rows are local data. None is asserted to be perfect.
"""
from fractions import Fraction as F
from math import gcd, isqrt


def check(ok):
    if not ok:
        raise AssertionError("verification failed")


def S(a, p):
    return a + 1 if p == 1 else (p ** (a + 1) - 1) // (p - 1)


def factor(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        result[n] = 1
    return result


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def cut():
    count = positive_k = 0
    for p in range(3, 100, 2):
        if not prime(p):
            continue
        for a in (2, 4, 6, 8):
            A = S(a, p)
            for q, exponent in factor(A).items():
                if q <= p or q % 4 != 1 or exponent != 1:
                    continue
                k = factor(q + 1).get(p, 0)
                if k > a:
                    continue
                m = A // q
                C = (q + 1) // (2*p**k)
                # Complete the first two rows to a square synthetically.
                for t in (1, 2, 5):
                    if gcd(t, p*q) > 1:
                        continue
                    W = C*m*t*t
                    s = C*m*t
                    X = s*s
                    N = p**a*q*X
                    R = F(6*N, q**3)
                    check(X == C*m*W and gcd(X, p*q) == 1)
                    check(F(N, q**3) == F((q+1)*m*m*W*p**a, 2*q*p**k*A))
                    check(p**k < 2*m and m*W < R)
                    c = (p-1)*m-1
                    check(c > 0 and c % p**k == 0 and c % p**(k+1) != 0)
                    check(2*(p-1)*p**k*s*s - W*c == W*p**(a+1))
                    check(max(2*(p-1)*p**k, W*c, W) <= 4*p*R)
                    x, y = p**(a+1-k), c//p**k
                    check(gcd(x,y) == 1 and x+y == (p-1)*m*(q+1)//p**k)
                    count += 1
                    positive_k += int(k > 0)
    check(count and positive_k)
    return count, positive_k


def local():
    singles = doubles = lifted = 0
    for x in range(3, 2000, 2):
        if not prime(x):
            continue
        for b in (2, 4, 6, 8):
            A = S(b, x)
            # Only small p are needed for the local identities.
            for p in range(5, 130, 2):
                if A % p or not prime(p):
                    continue
                if A % (p*p):
                    w = A // p
                    for a in (2,4):
                        m = x*x - S(a,p) % (x*x)
                        d = S(a,w) + m*w**a
                        check(d % x == 0)
                        if a == 4:
                            z = d//x + 4 + 3*w + 2*w*w + w**3
                            check(z > 0 and z % x == 0)
                        singles += 1
                elif b == 2:
                    w = A // (p*p)
                    m = x - S(4,p) % x
                    result = (1+w+(1+m)*w*w)**2 - w*(1+w)**2
                    check(result > 0 and result % x == 0)
                    doubles += 1
                    for y in range(1,p):
                        if S(2,y) % p:
                            continue
                        sign = 1 if (x-y) % p == 0 else -1
                        c,rem = divmod((2*x+1)-sign*(2*y+1),2*p)
                        check(rem == 0 and (w-c*c)*p == S(2,y)//p+sign*c*(2*y+1))
                        lifted += 1
    check(singles and doubles and lifted == 2*doubles)
    return singles, doubles, lifted


def inequalities():
    # Hensel counting uses (floor(l/5)+1)^2 > l for l>=50
    # and 4l/5 < l-1. Both follow from these increasing linear gaps.
    for n in (50,51,100,1000):
        check(n > 25 and n > 5 and (n//5+1)**2 > n and 4*n < 5*(n-1))
    for n in (3,5,7):
        residues = {1, n-1}
        for i in range(2, (n-1)//2+1):
            residues.update([i,pow(i,-1,n)])
        check(residues == set(range(1,n)))
    # For either possible maximizer in (11), upper bound the RHS
    # as a linear form in v_x, v_y using the two minimum exponents.
    for b,c,constant,coeff in ((4,6,F(2,3),F(3,2)), (6,6,F(1,2),F(4,3))):
        for d,e in ((b,c),(c,b)):
            check(F(2,d)+F(1,e) <= constant)
            check(max(1+F(2,d), F(1,e)) <= coeff)
    check((1-F(2,3))/F(3,2) == F(2,9))
    check((1-F(1,2))/F(4,3) == F(3,8))
    check(1-F(5,12)+F(3,4)*F(2,9) == F(3,4))
    check(F(3,4)+F(2,7) > 1 and 2-F(4,7) > 0)
    # The three lower bounds in (14) are affine on [0,1/5].
    def B(d,t):
        return (d-2-d*t)/(d+2)
    for t in (F(0), F(1,5)):
        for j,k in ((4,6),(6,4),(6,6)):
            check(5*t/4+B(j,t)+B(k,t) >= F(4,5))
            check(1-t-F(1,j)+B(k,t) >= F(5,6))
        check(F(5,6)-t+F(5,6)*F(2,9) > F(4,5))
    check(F(1,5)+F(3,5)+F(1,5) == 1)
    check(F(1,4)+F(2,9)/4 == F(11,36))
    check(F(5,7)+F(11,36)>1 and F(5,7)+F(3,8)>1)
    check(1/(3+F(1,4)) == F(4,13))
    print("Exact slope, endpoint and order checks passed")


if __name__ == "__main__":
    print("Local square completions, positive k:", *cut())
    print("Single contacts, double contacts, lifts:", *local())
    inequalities()
