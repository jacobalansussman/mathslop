"""Finite checks for Two-layer-feedback. Python 3.9+ standard library."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def F(p):
    return p*p+p+1


@lru_cache(None)
def factors(n):
    out = Counter()
    d = 2
    while d*d <= n:
        while n % d == 0:
            n //= d
            out[d] += 1
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] += 1
    return out


def primes(bound):
    flag = bytearray([1])*(bound+1)
    flag[:2] = bytes(2)
    for i in range(2, isqrt(bound)+1):
        if flag[i]:
            flag[i*i::i] = bytes((bound-i*i)//i+1)
    return [p for p in range(3, bound+1, 2) if flag[p]]


def sig(p, e):
    return (p**(e+1)-1)//(p-1)


def I(p, e):
    return Q(sig(p,e), p**e)


def field_product(xs, signs):
    # A + B omega for omega^2 + omega + 1 = 0.
    a, b = 1, 0
    for x, s in zip(xs, signs):
        u, v = (x,-1) if s == 1 else (x+1,1)
        a, b = a*u-b*v, a*v+b*u-b*v
    return a, b


def coherent(xs, hits, signs):
    for q, ij in hits.items():
        if q == 3:
            continue
        i,j = ij
        if pow(xs[i],signs[i],q)*pow(xs[j],signs[j],q) % q != 1:
            return False
    return True


def example(xs, expected, outcome):
    assert all(factors(p) == {p:1} and p%2 for p in xs)
    X = prod(p*p for p in xs)
    W = prod(F(p) for p in xs)
    hits = {}
    for i,p in enumerate(xs):
        for q,e in factors(F(p)).items():
            assert e == 1
            hits.setdefault(q,[]).append(i)
    assert all(len(v)==2 for v in hits.values())
    assert prod(q*q for q in hits) == W and gcd(W,X)==1
    real = []
    good = []
    for tail in product((1,-1),repeat=len(xs)-1):
        signs = (1,)+tail
        a,b = field_product(xs,signs)
        assert a*a-a*b+b*b == W
        if b==0:
            real.append(signs)
        if coherent(xs,hits,signs):
            good.append(signs)
    if expected=='real':
        assert real and good
    else:
        assert not real and not good
    R = X*W
    J = R//gcd(R,W*prod(F(q) for q in hits))
    assert X <= 9*J**4
    lower = Q(W,X)*prod(I(q,2) for q in hits)
    forced = lower
    if 3 in hits:
        force3 = lower*I(3,4)/I(3,2)
        forceall = lower*prod(I(q,4)/I(q,2) for q in hits if q != 3)
        forced = min(force3, forceall)
        if outcome=='feedback':
            assert lower < 2 < forced
    if outcome=='immediate':
        assert lower > 2
    elif outcome=='passes':
        assert forced < 2
    else:
        assert outcome=='feedback'
    # Exact arithmetic decides every comparison. The intervals are for display.
    def interval(y):
        z = (10**9*y.numerator)//y.denominator
        return f'[{z}, {z+1}) / 10^9'
    print(f'{xs}  {expected}, {outcome}')
    print('  targets',sorted(hits),'normalized coherent',len(good),'real',len(real))
    print('  I(R)',interval(lower),'forced lower',interval(forced))
    print('  X',X,'W',W,'D(R)',J)


def check_roots(B):
    P = primes(B)
    count = [0,0,0]
    similar = 0
    maxcase = (Q(0),0)
    def visit(root, sigma, start, split, inert, largest, top):
        nonlocal similar, maxcase
        if root>1:
            R = root**2
            j = R//gcd(R,sigma)
            M = largest
            assert j%(inert*inert)==0 and M<=j
            missing = 0 if j%M else (2 if j%(M*M)==0 else 1)
            count[missing] += 1
            if missing == 0:
                assert M*M <= 25*j and M**4 <= j**3 and 5*M<=j
                maxcase = max(maxcase,(Q(M*M,j),root))
            assert R<=9*j**max(1,2*split)
            # Largest possible square subproduct with <=2 split primes.
            X = (inert*prod(top)*(3 if root%3==0 else 1))**2
            assert X<=9*j**4
            if missing!=1:
                assert X<=5625*j**3
            if split<=3 or (split<=5 and missing!=1):
                assert root<=9375*j**3
            if sigma<2*R:
                assert 3**max(0,split-2)<2*j
                similar += 1
        for i in range(start,len(P)):
            p=P[i]
            if root*p>B:
                break
            visit(root*p, sigma*F(p), i+1, split+(p%3==1),
                  inert*(p if p%3==2 else 1), p,
                  (top+(p,))[-2:] if p%3==1 else top)
    visit(1,1,0,0,1,1,())
    print('Root cutoff',B,'nonempty odd squarefree roots',sum(count),'deficient squares',similar)
    print('Missing copies at maximum 0,1,2:',*count)
    print('Largest observed M^2/J for fully covered M and root giving it:',*maxcase)
    assert min(count)>0


def main():
    check_roots(int(sys.argv[1]) if len(sys.argv)>1 else 250000)
    example((19,29,37,107),'real','immediate')
    example((149,211,269,571),'real','feedback')
    example((23,47,137,1597,12979),'incompatible','feedback')
    example((29,1153,1663,3347,36887),'incompatible','feedback')
    example((7717,8297,18917,24593,40823,46831),'real','feedback')
    example((449,461,12671,47459),'real','passes')
    example((5,29,137,1511,39209),'incompatible','passes')
    print('Independent starting counts of odd primes through the two filters:',
          len(primes(500000)),len(primes(800000)))
    print('All assertions passed. No odd perfect number or formal verification assumed.')


if __name__ == '__main__':
    main()

