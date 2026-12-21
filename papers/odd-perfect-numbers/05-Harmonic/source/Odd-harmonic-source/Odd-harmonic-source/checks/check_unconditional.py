"""Direct sanity check of the explicit constant in Theorem 1.
No symbolic assumptions are used. Inputs include nonsquarefree roots
and multipliers that share primes with the square. Python 3.10+.
"""
from math import gcd, prod, isqrt
from fractions import Fraction


def factors(n):
    out = {}
    p = 3
    while p <= isqrt(n):
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 2
    if n > 1:
        out[n] = 1
    return out


def exhaustive(bound=2501):
    pool = [(x, tuple(factors(x))) for x in range(3, bound+1, 2)]
    total = inside = outside = composite = shared = large = 0
    best = Fraction(0)
    example = None
    for r in range(1, bound+1, 2):
        f = factors(r)
        m = r*r
        sigma = prod(sum(p**i for i in range(2*a+1)) for p,a in f.items())
        top = max(f, default=0)
        for x, primes in pool:
            total += 1
            u = (x+1)*sigma
            u //= gcd(u, m*x)
            y = m*x*u
            if top**4 >= y:
                raise ArithmeticError((r,x,top,u))
            if top > u:
                inside += 1
            for P in primes:
                if m % P == 0:
                    continue
                if sigma % P and P > u:
                    raise ArithmeticError("missing divisor")
                if sigma % P:
                    continue
                if 2*P**3 >= 3*y:
                    raise ArithmeticError((r,x,P,u))
                outside += 1
                large += int(P > u)
                composite += int(x != P)
                shared += int(gcd(x,r)>1)
                ratio = Fraction(P**3, y)
                if ratio > best:
                    best = ratio
                    example = (r,x,P,u)
    if not (outside and composite and shared):
        raise ArithmeticError("missing edge case")
    print("odd roots 1..",bound,"odd multipliers 3..",bound,"pairs",total)
    print("pairs with largest prime of m above U",inside)
    print("external prime tests",outside,"composite x",composite,"noncoprime x,m",shared)
    print("external tests P>U",large)
    print("largest observed P^3/(mxU) among external tests",best)
    print("witness (root,x,P,U)",example)


if __name__ == "__main__":
    exhaustive()
