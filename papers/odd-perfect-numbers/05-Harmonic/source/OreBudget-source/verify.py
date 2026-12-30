"""Finite arithmetic checks for OreBudget.md. Python 3.10+, standard library.
No search for perfect numbers, no test of an unspecified asymptotic error.
"""
from collections import Counter
from math import gcd, prod
from fractions import Fraction as Q

def factors(n):
    bag = Counter()
    t = 2
    while t*t <= n:
        while n % t == 0:
            n //= t
            bag[t] += 1
        t += 1 if t == 2 else 2
    if n > 1:
        bag[n] += 1
    return bag

def val(n, p):
    assert n > 0
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a

def order(x, p):
    assert x % p
    return next(r for r in range(1,p) if pow(x,r,p) == 1)

def lift(x, a, q):
    n = a+1
    s = (x**n-1)//(x-1)
    if s % q:
        return 1
    r = order(x,q)
    assert n % r == 0 and (q-1) % r == 0
    j = val(x**r-1,q)
    assert val(x**(q-1)-1,q) == j
    assert val(s,q) == j+val(n,q)-val(x-1,q)
    return q**j

primes = [x for x in range(3,180,2) if factors(x) == {x:1}]
roots = {}
for x in primes:
    for a in range(1,54):
        for q in [3,5,7,11,13,19,31,37]:
            power = lift(x,a,q)
            if power > 1:
                roots.setdefault((q,power),set()).add(x%power)
for (q,power), rr in roots.items():
    assert len(rr) <= q-1
    assert len({r%q for r in rr}) == len(rr)
print('Local root and length checks OK:', len(roots), 'prime powers')

# Exercise allocations in two opposite orders. Multiplication in
# positive integers corresponds to addition of the log outputs.
classes = Counter()
test_numbers = list(range(3, 60000, 2))
test_numbers += [3**2*11**2*7**4*2801, 3**4*5**2*11**2*13,
                 7**2*11**2*13**2*19, 3**2*29**2*13, 3**2*13**2*61,
                 3**2*5**4*13*17**2*31**2]
for n in test_numbers:
    fac = factors(n)
    odd = [p for p,a in fac.items() if a%2]
    if len(odd) != 1:
        continue
    E = odd[0]
    rows = {p:(p**(a+1)-1)//(p-1) for p,a in fac.items()}
    sigma = prod(rows.values())
    D = n//gcd(n,sigma)
    if fac[E] == 1:
        parents = [p for p,s in rows.items() if s%E == 0]
        classes[min(2,len(parents))] += 1
        assert all(p != E and fac[p]%2 == 0 for p in parents)
        if not parents:
            assert D%E == 0
    for F in [{3},{3,5,7,13},{7,11,19,31,37}]:
        W = prod(q**fac[q] for q in F)
        DF = prod(q**val(D,q) for q in F)
        for order_rows in [list(rows), list(reversed(rows))]:
            free = W
            used = {}
            for x in order_rows:
                used[x] = gcd(free,rows[x])
                free //= used[x]
                assert rows[x]%used[x] == 0
            assert free == DF and prod(used.values())*DF == W
            if fac[E] == 1 and E not in F:
                for p in parents:
                    if p in F:
                        Uprime = used[E] // p**val(used[E],p)
                        assert W%(p**fac[p]*Uprime) == 0
                        U = prod(q**val(E+1,q) for q in F-{p})
                        assert (E+1)//used[E] >= U//Uprime
                    else:
                        C = prod(q**val((rows[p]//E)*(E+1),q) for q in F)
                        assert C%(used[p]*used[E]) == 0
assert all(classes[j] for j in range(3))
print('Exponent-one cases, grouped by 0, 1, or multiple suppliers:', dict(classes))

# These checks apply to any rho between 0 and 1. Test exact rational
# values bracketing the two constants in the proof.
for rho in [Q(1,8), Q(13,100), Q(7,50)]:
    lam = 3-rho
    for W in range(15):
        for Z in range(15):
            assert 2*min(W,Z)-Z-rho*W <= (lam-2)*Z
            for B in range(15):
                assert min(B,2*min(W,Z)-Z)-rho*W <= (lam-2)*min(B,Z)
                for loss in range(min(W,B)+1):
                    assert rho*B-2*loss <= rho*(B-loss)
print('Retention and convex combination checks OK')
