"""Exact finite tests for the two exceptional-payment notes. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions are required.")


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def primes_up_to(n):
    return [x for x in range(2, n + 1) if prime(x)]


def factors(n):
    out = set()
    d = 2
    while d*d <= n:
        if n % d == 0:
            out.add(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.add(n)
    return out


def root_group(q, m):
    assert prime(q) and prime(m) and (q - 1) % m == 0
    H = {h for h in range(1,q) if pow(h,m,q) == 1}
    assert len(H) == m
    return H


def buckets(q, m, K):
    n = (q-1)//m
    inv = pow(m, -1, q)
    H = root_group(q,m)
    count = Counter()
    sets = {}
    for j in range(0,m,K):
        residues = set(range(j,min(j+K,m)))
        enlarged = {(x+i)%m for x in residues for i in range(K)}
        count.update(enlarged)
        sets[j] = set()
        for h in H:
            if h%m not in residues:
                continue
            t = h//m
            assert 0 <= t < n
            assert inv*h % q == (t-n*(h%m))%q
            for i in range(K):
                p = h+i*q
                assert p%m in enlarged
                if h != 1 and prime(p):
                    sets[j].add(p)
                    assert pow(p,m,q)==1 and p%q!=1
    assert len(count)==m and max(count.values())<=3
    return sets


def check_lines():
    blocks = 0
    for q in primes_up_to(360):
        for m in sorted(factors(q-1) - {2}):
            for K in range(1, min(18,m)):
                buckets(q,m,K)
                blocks += 1
    print("Prime, order, interval triples checked:",blocks)
    m,q,K,h = 67,1609,22,619
    line = [h+t*q for t in (0,6,12,18)]
    assert all(prime(p) and pow(p,m,q)==1 and p%q!=1 for p in line)
    assert set(line) <= buckets(q,m,K)[(h%m)//K*K]
    incoming = [factors(p-1)-set(primes_up_to(K)) for p in line]
    assert incoming == [{103},{107},{41},{29}]
    assert all(not (x&y) for x,y in combinations(incoming,2))
    print("Prime progression:",line,"  step:",6*q)
    print("Large prime divisors of p-1:",[min(x) for x in incoming])
    # Use several target primes at the same length. Reconstruct q and t from tq.
    targets = [p for p in primes_up_to(6000) if (p-1)%m==0]
    by_label = {}
    for v in targets:
        assert v>K
        for t in range(1,K):
            assert t*v not in by_label
            by_label[t*v]=(t,v)
    print("Distinct factored differences tested:",len(by_label))


def check_cosets():
    W = 2*3*5
    freq = [F(j,b) for b in (11,13,17,19,23) for j in range(1,6)]
    assert len(set(freq))==25
    checked=collisions=0
    for q in primes_up_to(700):
        if q<97:
            continue
        for m in factors(q-1):
            if m not in (3,5,7,11,13):
                continue
            H = root_group(q,m)
            def residue(f):
                return f.numerator*pow(f.denominator*W,-1,q)%q
            orbits = {}
            for f in freq:
                a = residue(f)
                orb = {(a*h)%q for h in H}
                # Equality of the exponents as multisets proves equality
                # of the Fourier coefficients without rounding complex values.
                for g in H:
                    assert orb=={(a*g*h)%q for h in H}
                orbits[f] = orb|{-x%q for x in orb}
            for f,g in combinations(freq,2):
                ratio = f/g
                u,v = ratio.numerator,ratio.denominator
                col = bool(orbits[f]&orbits[g])
                assert col == ((u**(2*m)-v**(2*m)) % q==0)
                collisions += int(col)
                checked += 1
    print("Signed coset tests:",checked," collisions correctly detected:",collisions)


def cfz_forms(k):
    for j in range(k):
        for choices in product((0,1),repeat=k-1):
            vec = [0]*(2*k)
            bits = iter(choices)
            for i in range(k):
                if i!=j:
                    vec[2*i+next(bits)] = j-i
            yield tuple(vec)


def check_local_factors():
    # Local singletons and pairs in the varying-step majorant.
    forms_checks=0
    for k in range(3,7):
        forms=list(cfz_forms(k))
        assert len(forms)==k*2**(k-1)
        for v,w in combinations(forms,2):
            assert any(v[i]*w[j]!=v[j]*w[i] for i,j in combinations(range(2*k),2))
            forms_checks+=1
    print("Nonproportional coefficient pairs tested:",forms_checks)
    W,q=30,1609
    cnt=0
    for l in (7,11,13,17,19):
        for c0 in (1,7,619,1031):
            assert gcd(c0,W)==1
            for s,t in ((0,1),(1,-2),(3,5)):
                rows=[((W*q*(a+s*b-31)+c0)%l,
                       (W*q*(a+t*b+62)+c0)%l)
                      for a,b in product(range(l),repeat=2)]
                assert sum(x==0 for x,y in rows)==l
                assert sum(x==y==0 for x,y in rows)==1
                cnt+=1
    print("Affine local-density examples:",cnt)


def check_disjoint_tensors():
    # Coordinates are tuples of predecessor labels. Check integer Gram entries.
    rows = [(2,3), (5,7,11), (13,17), (19,23,29), (31,37)]
    paid = set()
    for indices in combinations(range(len(rows)),3):
        vec = Counter()
        for perm in permutations(indices):
            vec.update(product(*(rows[i] for i in perm)))
        assert not paid.intersection(vec)
        assert sum(x*x for x in vec.values())==6*prod(len(rows[i]) for i in indices)
        paid.update(vec)
    print("Orthogonal symmetric triples, total occupied coordinates:",len(paid))


def check_tensor():
    # All three-term progression differences in a small set of primes.
    A=primes_up_to(80)
    witness={}
    for a,b in combinations(A,2):
        if 2*b-a in A:
            witness[b-a]=a
    B=2*max(A)+1
    s=3
    def pack(t):
        return sum(a*B**i for i,a in enumerate(t))
    diffs=set()
    for d in product(witness,repeat=s):
        u=tuple(witness[t] for t in d)
        diff=pack(d)
        assert diff not in diffs
        diffs.add(diff)
        for i in range(3):
            digits=[a+i*t for a,t in zip(u,d)]
            assert all(x in A for x in digits) and pack(digits)==pack(u)+i*diff
    assert len(diffs)==len(witness)**s
    print("Threefold product:",len(A)**s,"points and at least",len(diffs),"differences")


def margins():
    assert F(105,1000)/F(78,10) > F(1,80)
    assert 4*F(19,10) + 2 < 10
    assert 2*F(9,10)+4+F(19,10)<10
    assert 2*F(11,10)-2 > F(19,100)
    assert F(11,10)-F(99,100)>F(105,1000)
    print("Rational exponent margins passed.")


if __name__=='__main__':
    check_lines()
    check_cosets()
    check_local_factors()
    check_disjoint_tensors()
    check_tensor()
    margins()
    print("Finite tests passed. They do not establish the asymptotic estimates or arithmetic Kakeya.")
