"""Exact checks for Odd-perfect-denominators.pdf. Python 3.9+, standard library.

Run python3 check_odd_denominator.py with assertions enabled. No solver, network,
randomness or external data is needed. The integer table is a proof witness.
The coefficient search used floating-point optimization, but this verification
only compares integers and rational numbers. It proves a restricted bound with
no limit on exponents. It does not prove the proposed bound for all odd n.
"""
import sys
from fractions import Fraction
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Please rerun without -O.")

def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))

def valuation(n,p):
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def sigma(p,a):
    return (p**(a+1)-1)//(p-1)

def data(f):
    assert all(prime(p) and a > 0 for p,a in f.items())
    n = prod(p**a for p,a in f.items())
    s = prod(sigma(p,a) for p,a in f.items())
    return n,s,prod(f),n//gcd(n,s)

def elementary_checks():
    # One counterexample to the subset-of-divisors proposal.
    f = {3:2, 7:2, 11:2, 19:2, 37:1}
    n,s,r,d = data(f)
    divs = [1]
    for p,a in f.items():
        divs = [z*p**j for z in divs for j in range(a+1)]
    omit = {19,54131,393129,917301}
    assert len(divs)==len(set(divs))==162 and sum(divs)==s
    assert set(divs) > omit and 1 not in omit and n not in omit
    assert n==712742877 and s==1426850334 and r==162393
    assert sum(z for z in divs if z<n and z not in omit)==n
    assert n**5 > len(divs)**5 * r**6
    for p,a in f.items():
        assert s//sigma(p,a)*sigma(p,a-1) < 2*(n//p)
    print('Subset counterexample',n,'excess',s-2*n,'omitted',sorted(omit))

    # Removing the condition on the power of 2 can break the unit constant.
    f = {5:7, 7:11, 13:5, 19:3, 31:3, 37:5, 43:3, 61:2, 67:2,
         73:1, 79:2, 97:1, 137:2, 139:1, 157:1, 181:5, 313:2}
    n,s,r,d = data(f)
    assert s < 2*n and s%4 == 0 and 631*r*d**3 < n < 633*r*d**3
    print('Unrestricted cubic example',n,'rad',r,'denominator',d,'v2',valuation(s,2))
    # A square in place of the cube fails even with the power-of-two condition.
    n,s,r,d = data({3:2,7:2,13:2,61:2,97:1})
    assert n==26900273673 and Fraction(s,n)==Fraction(114,61)
    assert d==61 and s%4==2 and n > r*d**2 and n <= r*d**3
    print('Square-exponent example',n,'rad',r,'denominator',d)
    # Check the size contradictions, including an alternative via a multiple.
    for c,b in [(10**16,1411),(10**17,1497)]:
        assert 2**234*c**260 < 10**(3*b)
    assert 13*6*57 > 2*9*5*49
    assert 2**78*7**234 < 10**222
    print('All arithmetic checks passed.')

# w_p = NUMERATORS[i]/1000 for the i-th odd prime <= 1000, in ascending order.
NUMERATORS = [
    9117, 125000, 35949, 391116, 125979, 3761374, 538008, 6548305, 9639437, 819410,
    7667707, 688044, 44855948, 92143159, 18510642, 63056112, 23559324, 25433468,
    12121967, 854253, 51860888, 24319785, 23483628, 7922110, 9607370, 1051886,
    1225043000, 105778606, 744093031, 613416, 1778786, 179610332, 2613335917,
    3307949000, 498308, 1328607, 854995011, 4657463000, 5177717000, 5735339000,
    574028227, 298821639, 1763009, 79333053, 18056954, 1233962737, 36177811,
    11697083000, 3081288705, 12649337000, 1596065, 6260536, 4169994, 16974593000,
    18191447000, 19465109000, 1794685, 293449996, 1591867093, 170859992, 25153757000,
    832231242, 2285731, 30664297000, 31855013000, 2375666, 1134426791, 41781923000,
    14999347, 167594610, 46268279000, 13245019, 7486803683, 34355272233, 56181887000,
    58863869000, 73864832, 54538635, 18648993, 1102955, 889409439, 5395171867, 5501794,
    84604519000, 5118678, 15597550, 22975945, 32878400182, 30461036, 101847563000,
    109902239000, 56432944, 80731452, 42778022784, 127263527000, 131872229000,
    10888808806, 6255129, 6242679, 11163981942, 172808693000, 178453547000,
    184220009000, 313201608, 845539876, 202262003000, 208527857000, 2947958, 66960547,
    5289186, 29230225, 5555623, 237176659000, 5132351947, 263374721000, 6814806,
    28255511, 278445077000, 3324279, 6158569, 18792855, 234597738, 318611987000,
    24828649, 9768189, 18283839, 371694959000, 85252957, 5516637, 3344417, 4846447,
    6372685, 87007234, 10214477, 7754075, 461889917000, 14498716429, 506261573000,
    529475129000, 6403277335, 553387661000, 8780995467, 3421956, 4200960002,
    590589719000, 620650477000, 629422793000, 207877408, 642735647000, 674526133000,
    127258974, 9337870, 697864103000, 746142643000, 24512982, 132116305788,
    801765089000, 8992645, 1453154919, 17444534221, 6105095339, 351141381, 915498611000,
    932574833000, 949862087000, 38893430832, 991026973000
]

def local_table(p,P):
    # For q != p put d = ord_q(p) and k = a+1.
    # If d does not divide k, the q-valuation of sigma(p^a) is zero.
    # Otherwise LTE gives c + v_q(k) with c=0 for d=1 and
    # c=v_q(p^d-1) for d>1. The prime q is odd.
    orders = []
    K = 1
    for q in P:
        if q == p:
            continue
        d,x = 1,p%q
        while x != 1:
            d += 1
            x = x*p%q
        assert (q-1)%d==0
        c = 0 if d==1 else valuation(p**d-1,q)
        orders.append((q,d,c))
        K *= q**(3*c)
    # For all a >= A the local factor is at most K*(a+1)^3/(p*2^a).
    # This upper bound decreases for a>=4. Index k runs through 1,...,A.
    A = 4
    while K*(A+1)**3 > p*2**A:
        A += 1
    factors = [[] for _ in range(A+1)]
    for q,d,c in orders:
        for k in range(d,A+1,d):
            factors[k].extend([q]*(c+valuation(k,q)))
    return A,factors

def verify(direct=False):
    P = [p for p in range(3,1001,2) if prime(p)]
    assert len(P)==len(NUMERATORS)==167
    W = dict(zip(P,NUMERATORS))
    assert all(2000*p <= W[p] <= 1000*p**3 for p in P)
    radical = prod(P)
    total = exceptional = Fraction(1)
    checked = evaluated = largest_A = 0
    for p in P:
        A,factors = local_table(p,P)
        largest_A = max(largest_A,A)
        even = odd = Fraction(1)
        s = 1
        for a in range(1,A):
            if direct:
                s = p*s+1
                assert (s%4 != 0) == (a%2==0 or p%4==a%4==1)
            # With 4 not dividing sigma(n), at most one exponent is odd.
            # In that case p and a are both 1 modulo 4.
            if a%2 and not (p%4==a%4==1):
                continue
            checked += 1
            F = factors[a+1]
            if direct:
                z = prod(F)
                assert s%z == 0 and gcd(s//z,radical)==1
            # A cheap rigorous upper bound avoids large fractions in easy cases.
            if prod(F)**3 <= p*2**a:
                continue
            evaluated += 1
            num = p**(a-1)*1000**a*prod(W[q] for q in F)
            den = W[p]**a*1000**len(F)
            t = Fraction(num,den)
            if a%2:
                odd = max(odd,t)
            else:
                even = max(even,t)
        total *= even
        exceptional = max(exceptional,odd/even)
    B = total*exceptional
    print('Primes',len(P),'max A',largest_A,'admissible cases',checked,'fraction tests',evaluated)
    print('Ceiling of product bound',-(-B.numerator//B.denominator))
    assert B <= 8733132667968069 < 10**16
    if direct:
        print("Direct recurrence and gcd checks passed.")
    print('Verified m <= 10^16 rad(m) D(m)^3 if m is odd, P(m)<=1000, 4 does not divide sigma(m).')

if __name__=='__main__':
    elementary_checks()
    verify('--direct' in sys.argv)
