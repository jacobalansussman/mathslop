"""Arithmetic checks for ASN4. Python 3.9+, standard library. Do not use -O.
No analytic comparison or external formalization is proved by this program.
"""
from fractions import Fraction as F
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Enable assertions")

CASES = [[6361,3181,53],
         [271177,135589,11299],
         [287257,143629,11969],
         [318841,159421,2657],
         [679033,339517,9431],
         [747673,373837,31153],
         [949513,474757,39563],
         [978217,489109,40759]]

def logbounds(z):
    z = F(z)
    if z > 10:
        j = z.numerator.bit_length()-z.denominator.bit_length()
        if 2**j > z:
            j -= 1
        a,b = logbounds(z/2**j)
        l,h = logbounds(2)
        return a+j*l,b+j*h
    return small_log(z)

def small_log(z):
    """Bound log(z) for z >= 1 by a finite rational series and tail."""
    z = F(z)
    assert z >= 1
    a = (z-1)/(z+1)
    k = 90
    v = sum(2*a**(2*i+1)/(2*i+1) for i in range(k))
    return v, v + 2*a**(2*k+1)/((2*k+1)*(1-a*a))

def upper(z):
    return logbounds(z)[1]

def lower(z):
    return logbounds(z)[0]

def root_floor(z, n, scale=10**12):
    v = int(z*scale**n)
    w = isqrt(v)
    assert n in (2,8)
    if n == 8:
        w = isqrt(isqrt(w))
    assert F(w,scale)**n <= z < F(w+1,scale)**n
    return F(w,scale)

def thresholds():
    T = F(33,10)
    B = 2*upper(T)+2*(T*upper(T)/(T-1)-lower(T-1))-F('4.83')
    c = F('.24')+upper(2)+upper(3)+max(0,upper(6)+B)
    assert 2*c < F('6.3')
    assert lower(5)+2*lower(10)+lower(F(11,10)) > F('6.3')
    assert upper(2)/3+F(1,2**18) < F('.24')
    rho = root_floor(F(3,4),8) + root_floor(F(1,12),8)
    for n, target in [(11,F('.115')), (53,F('.137'))]:
        g = (rho*root_floor(T*(1-F(4,n*n)),2)-2)/(T-1)
        assert g-F(1,3) > target
        print('n >=',n,'coefficient lower bound (rounded down)',int((g-F(1,3))*10**7),'/ 10000000')
    # f'(t) = (rho*sqrt(T)*t/sqrt(t^2-1)-2)/(T-1) is decreasing.
    assert ((rho+F(2,10**12))**2*T*F(16,15)
            < (2+F(2,3)*(T-1))**2)
    print('Rational bounds on local gain, derivative, logarithms and 550 passed.')

def factors(n):
    d = {}
    k = 2
    while k*k <= n:
        if n%k == 0:
            j = 0
            while n%k == 0:
                n //= k
                j += 1
            d[k] = j
        k += 1
    if n > 1:
        d[n] = 1
    return d

def order(a,p):
    assert a%p
    t = p-1
    for k in factors(p-1):
        while t%k == 0 and pow(a,t//k,p) == 1:
            t //= k
    assert pow(a,t,p) == 1
    return t

def arithmetic():
    print('Q y d ord_y(d) ord_y((y-1)/d) sp((y-1)/d) k with conditional product > 10^k')
    counts = [0,0]
    for Q,y,d in CASES:
        assert all(factors(p)=={p:1} for p in (Q,y,d))
        assert Q == 2*y-1 and Q%8 == 1 and d >= 53
        assert order(y,Q) == d and pow(y,d,Q*Q) != 1
        assert (y-1)%d == 0 and max(factors(y-1)) == d
        assert (y-1)%(d*d) and d*lower(y) > 54
        r = (y-1)//d
        assert r in (12,36,60) and order(r,y)%d == 0
        b = order(d,y)
        counts[b%2] += 1
        assert (b%2==1) == (Q == 679033)
        l = prod(p for p,e in factors(r).items() if e==1)
        L = F(137,1000)*d*lower(y) - upper(550*Q*l)
        U = F(137,1000)*d*upper(y) - lower(550*Q*l)
        # For large z, use range-reduced bounds instead of the raw series.
        k = L//upper(10)
        assert k >= 0 and U < (k+1)*lower(10)
        print(Q,y,d,b,order(r,y),l,k)
    assert counts == [7,1]
    print('Verified all eight arithmetic inputs and the 7 + 1 order split.')

def smoke():
    # A prime-length layer at y = 1 mod d. Every primitive u in the
    # layer is 1 mod d. A pure return would need length k | y-1, k = 1 mod d.
    tested = 0
    for y in range(7,111,2):
        if factors(y)!={y:1}:
            continue
        d = max(factors(y-1))
        if d == 2 or d > 13:
            continue
        assert not any(k%d == 1 for k in factors(y-1) if k>2)
        n = (y**d-1)//(y-1)
        assert n%d == 0 and (n//d)%d
        for u in range(3,2001,2):
            if n%u == 0 and u!=d and factors(u)=={u:1}:
                assert order(y,u)==d and (u-1)%d==0
                tested += 1
    print('Small prime-layer tests',tested)
    assert tested > 0
    # Count active prime-index layers together, including repeated valuations.
    rows = [(x,n) for x in (3,5,7,11,13,17,19) for n in (3,5,7,9,15)]
    columns, primitive, blocks = {}, {}, {}
    for x,n in rows:
        S = (x**n-1)//(x-1)
        for q,m in factors(S).items():
            columns[q] = columns.get(q,0)+m-factors(n).get(q,0)
            if x%q != 1:
                t = order(x,q)
                primitive[q] = primitive.get(q,0)+factors(x**t-1)[q]
        for ell in factors(n):
            for q,m in factors((x**ell-1)//(x-1)).items():
                if q!=ell:
                    assert order(x,q)==ell
                    blocks[q] = blocks.get(q,0)+m
    assert {q:c for q,c in columns.items() if c} == primitive
    assert all(m<=columns[q] for q,m in blocks.items())
    print('Lift subtraction and overlapping prime layers tested on',len(rows),'rows.')

if __name__ == '__main__':
    thresholds()
    arithmetic()
    smoke()
    print('All finite checks passed.')
