"""Exact finite checks for MovingPlaces.md. Python 3.10+, standard library.
Run with assertions enabled. This does not verify any asymptotic estimate,
replay an external theorem or assume an example of an odd perfect number.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm, prod

if not __debug__:
    raise RuntimeError("Use Python without -O")

@lru_cache(None)
def factors(n):
    assert n > 0
    f = Counter()
    p = 2
    while p*p <= n:
        while n % p == 0:
            f[p] += 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        f[n] += 1
    return f

def val(n,p):
    assert n > 0
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v

@lru_cache(None)
def order(x,q):
    assert x % q
    return next(j for j in range(1,q) if pow(x,j,q) == 1)

def geometric(x,n):
    return (pow(x,n)-1)//(x-1)

def odd_factors(n):
    return [p for p in factors(n) if p != 2]

def multiplicity(F):
    cnt = Counter(l for q in F for l in odd_factors(q-1))
    return max([1,*cnt.values()])

def root_tests():
    count = 0
    for M in range(3,800,2):
        for n in range(2,32):
            roots = [x for x in range(M) if pow(x,n,M) == 1]
            assert len(roots) <= n**len(factors(M))
            for q,e in factors(M).items():
                for x,y in combinations({x % q**e for x in roots},2):
                    if (x-y)%q == 0:
                        assert val(abs(x-y),q) >= max(1,e-val(n,q))
            count += 1
    print("odd modulus and length pairs:",count)

def rows():
    primes = [p for p in range(3,180,2) if factors(p)=={p:1}]
    lists = [primes,primes[::3],primes[1::4],
             [q for q in primes if (q-1)%3]]
    tested = active = 0
    for F in lists:
        m = multiplicity(F)
        for x in primes:
            for n in range(3,151,2):
                s = geometric(x,n)
                orders = []
                simple = 1
                distinct = 1
                selected = 1
                for q in F:
                    v = val(s,q)
                    if not v:
                        continue
                    active += 1
                    r = order(x,q)
                    assert n%r == (q-1)%r == 0
                    assert v == val(x**r-1,q)+val(n,q)-val(x-1,q)
                    M = q**max(0,v-val(n,q))
                    assert pow(x,q-1,M) == 1%M
                    if r==1:
                        simple *= q**v
                    else:
                        orders.append(r)
                        assert gcd(n,q-1)>1
                    distinct *= q
                    selected *= q**v
                assert n%simple == 0
                assert prod(orders) <= n**m
                assert len(orders) <= m*len(factors(n))
                assert sum(r*r>n for r in orders) <= 2*m
                assert (x**n-1)%selected == 0
                # Radical upper bound used before the abc input, on
                # small rows for which trial division is inexpensive.
                if x<20 and n<=9:
                    assert prod(factors((x**n-1)*x)) * selected <= x*x*s*distinct
                tested += 1
    print("ordinary rows, positive entries:",tested,active)

def pairs():
    tests = 0
    primes = [p for p in range(3,150,2) if factors(p)=={p:1}]
    for q in primes:
        for M in [q,q*q,q**3]:
            roots = [x for x in primes if x<M and pow(x,q-1,M)==1]
            for x,y in combinations(roots,2):
                if x*y>=M:
                    continue
                r,s = order(x,q),order(y,q)
                assert pow(x,r,M)==pow(y,s,M)==1
                vals = set()
                for i,j in product(range(10),repeat=2):
                    v = x**i*y**j
                    if v<M:
                        assert v not in vals
                        assert pow(v,lcm(r,s),M)==1
                        vals.add(v)
                assert len(vals)*gcd(r,s)<=r*s
                tests += 1
    assert tests>0
    print("distinct-base product tests:",tests)

def trimming():
    tests = 0
    # Worst closed band count on an exact integer multiset, delta=1/b.
    for b in [9,10,20]:
        for u in combinations_with_replacement([1,2,9,81,83,900,10000,330000],9):
            K = max(sum(j<=x<=b*b*j for x in u) for j in u)
            assert b*sum(u[:-K])<=3*sum(u)
            tests += 1
    print("geometric tail tests:",tests)

def transfers():
    tests = supply = 0
    # Exact multiplicative version before the excess is discarded.
    for bases in [(3,5,7,13),(3,7,11,19),(5,13,31,61),(7,13,19,37)]:
        for E in bases:
            for powers in product([2,4,6,8],repeat=3):
                for b in (1,3,5):
                    a = {**dict(zip([x for x in bases if x!=E],powers)), E:b}
                    s = {x:geometric(x,a[x]+1) for x in bases}
                    N = prod(x**a[x] for x in bases)
                    D = N//gcd(N,prod(s.values()))
                    for B in (3,5,9):
                        w = {q:min([B]+odd_factors(q-1))-1 for q in bases}
                        F = [q for q in bases if a[q] >= 4 or q==E]
                        demand = prod(q**(a[q]*w[q]) for q in F)
                        actual = capacity = 1
                        for x in bases:
                            rank = B-1 if x==E else min(B-1,a[x])
                            for q in F:
                                v = val(s[x],q)
                                if v>0:
                                    supply += 1
                                    if x!=E and (x-1)%q:
                                        assert w[q]<=rank
                                    if x!=E and (x-1)%q==0:
                                        assert v==val(a[x]+1,q)
                                actual *= q**(v*w[q])
                                capacity *= q**(v*rank)
                            if x!=E:
                                capacity *= (a[x]+1)**(B-1)
                        assert (actual*D**(B-1))%demand==0
                        assert capacity >= actual
                        tests += 1
    print("weighted demand tests, positive contributions:",tests,supply)

if __name__ == "__main__":
    root_tests()
    rows()
    pairs()
    trimming()
    transfers()
