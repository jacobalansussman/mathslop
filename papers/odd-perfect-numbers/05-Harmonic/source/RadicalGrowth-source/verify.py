"""Finite checks for RadicalGrowth.md, Python 3.10+, standard library only.
These test identities, not the asymptotic bounds from linear forms in logarithms.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, prod

def factors(n):
    assert n > 0
    out = Counter()
    d = 2
    while d*d <= n:
        while n%d == 0:
            n //= d
            out[d] += 1
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] += 1
    return out

def vp(n,p):
    assert n > 0
    a = 0
    while n%p == 0:
        n //= p
        a += 1
    return a

def height_terms(n):
    f = factors(n)
    return f, {p:(p**(a+1)-1)//(p-1) for p,a in f.items()}

def sigma(n):
    return prod(height_terms(n)[1].values())

def prefix(n, f, s, T):
    I = Q(prod(s.values()),n)
    ev = [(p,Q(p,p-1)) for p in T]
    ev += [(p**(a+1),1-Q(1,p**(a+1))) for p,a in f.items()]
    ev.sort()
    k, M = len(f), len(ev)
    base = prod(p for p in f if p not in T)
    B = prod((Q(p,p-1) for p in f if p not in T), start=Q(1))
    D = 2*M*(k+1)*I.denominator*base
    past = 1
    for val, multiplier in ev:
        assert B != I
        assert B.denominator <= base*past
        assert abs(I-B)*base*past*I.denominator >= 1
        assert abs(I-B)*val <= 2*M*(k+1)
        assert val <= D*past
        past *= val
        B *= multiplier
    assert B == I and past >= n
    for j,(val,_) in enumerate(reversed(ev)):
        # H <= 2^j (D + M u_(M-j)) after exponentiating.
        if j <= 6:
            assert n <= (D*val**M)**(2**j)
    return M

def accounting(n,f,s,reverse):
    left = n
    rows = {}
    for p in sorted(f,reverse=reverse):
        r = gcd(left,s[p])
        left //= r
        rows[p] = factors(r)
        assert rows[p][p] == 0
    I = Q(prod(s.values()),n)
    assert left == I.denominator
    assert prod(s[p]//prod(q**e for q,e in row.items())
                for p,row in rows.items()) == I.numerator
    for q in f:
        assert sum(row[q] for row in rows.values()) <= f[q]
    for q in f:
        for p,row in rows.items():
            z = p**(f[p]+1)
            m = q**row[q]
            A = (z-1)//m
            assert A >= p-1 and Q(A*m,z) == 1-Q(1,z)
    return rows

def pack(q, bases, exponent):
    mod = q**exponent
    assert all(pow(p,q-1,mod)==1 for p in bases)
    choices = [1]
    for p in bases:
        new = []
        for old in choices:
            while old < mod:
                new.append(old)
                old *= p
        choices = new
    assert len(set(choices)) == len(choices) <= q-1
    assert all(pow(a,q-1,mod)==1 for a in choices)
    return len(choices)

def test_contacts():
    primes = [p for p in range(3,400,2) if factors(p)=={p:1}]
    count = 0
    for q in primes[:30]:
        levels = {}
        for p in primes:
            if p==q:
                continue
            d = next(d for d in range(1,q) if pow(p,d,q)==1)
            assert (q-1)%d == 0
            b = d*q if d==1 else d
            s = (p**b-1)//(p-1)
            e = vp(s,q)
            j = vp(p**(q-1)-1,q)
            assert e == j+vp(b,q)-vp(p-1,q)
            assert q**e <= p**d * q**vp(b,q)
            for level in range(1,j+1):
                levels.setdefault(level,[]).append(p)
        for level,bases in levels.items():
            count += pack(q,bases,level)
    return count

def cancellation():
    # Two target columns, several overlapping nonzero rows. Find a
    # collision between coefficient vectors and replay the cancellation.
    T = (3,7)
    ps = (13,19,31,37,43,61,67,73,79)
    powers = {p:p**6 for p in ps}
    rows = {p:[vp((z-1)//(p-1),q) for q in T] for p,z in powers.items()}
    assert all(sum(row[j] for row in rows.values())>1 for j in range(len(T)))
    seen = {}
    count = 0
    for coeff in product((0,1), repeat=len(ps)):
        key = tuple(sum(c*rows[p][j] for p,c in zip(ps,coeff))
                    for j in range(len(T)))
        if key not in seen:
            seen[key] = coeff
            continue
        vec = [x-y for x,y in zip(coeff,seen[key])]
        assert any(vec)
        assert all(sum(c*rows[p][j] for c,p in zip(vec,ps))==0
                   for j in range(len(T)))
        stripped = {p:(z-1)//prod(q**e for q,e in zip(T,rows[p]))
                    for p,z in powers.items()}
        direct = prod(Q(powers[p]-1,powers[p])**c for c,p in zip(vec,ps))
        reduced = prod(Q(stripped[p],powers[p])**c for c,p in zip(vec,ps))
        assert direct == reduced != 1
        count += 1
    assert count > 0
    return count

def main():
    inputs = list(range(3,20002,2))
    inputs += [3**60*5**4*7**3*13**8, 5**6*31**4*37**2,
               3**4*7**4*11**2*2801, 13**7*19**3*37**2*97**2]
    cumul = tests = 0
    for n in inputs:
        fac, sums = height_terms(n)
        for rev in (True,False):
            accounting(n,fac,sums,rev)
        for length in range(len(fac)+1):
            for T in combinations(fac,length):
                cumul += prefix(n,fac,sums,T)
                tests += 1
    print('Trimming in both orders OK, odd inputs:', len(inputs))
    print('Deletion sets:', tests, 'proper prefixes:', cumul)
    print('Distinct products in lifting checks:',test_contacts())
    print('Nonzero combinations after cancellation:',cancellation())
    assert Q(1,3)+Q(1,8) == Q(11,24)
    assert Q(3,4)-Q(11,24) == Q(7,24)
    assert Q(2,3)**2/2/6 == Q(1,27)
    for t in range(1000):
        assert 12*(t+1)>9*t
    print('Exact leading coefficient and deletion exponents OK')

if __name__ == '__main__':
    main()
