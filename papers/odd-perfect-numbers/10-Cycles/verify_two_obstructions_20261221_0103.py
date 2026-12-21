"""Exact checks for the two obstructions note. Python 3.9+, no external packages."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Run without -O and without PYTHONOPTIMIZE")

def B(p):
    return p*p+p+1

def I(p, a):
    return F(p**(a+1)-1, p**a*(p-1))

@lru_cache(None)
def certified(n):
    # False may mean we elected to ignore a large residual cofactor.
    if n == 2:
        return True
    return (3 <= n <= 5*10**12 and n % 2 == 1
            and all(n % d for d in range(3, isqrt(n)+1, 2)))

PRIMES = tuple(p for p in range(2, 10001) if certified(p))
assert len(PRIMES) == 1229

@lru_cache(None)
def factors(n):
    """A certified subfactorization. The cached counters are never modified."""
    assert n > 0
    original = n
    ans = Counter()
    for p in PRIMES:
        if p*p > n:
            break
        while n % p == 0:
            ans[p] += 1
            n //= p
    if n % 147739 == 0:  # a helpful factor of B(990151)
        ans[147739] += 1
        n //= 147739
    if certified(n):
        ans[n] += 1
    assert all(certified(p) for p in ans)
    assert original % prod(p**a for p, a in ans.items()) == 0
    return ans

from collections import defaultdict
from itertools import product

def limit(p):
    return F(p,p-1)

def tail_five():
    # Sum over exponent vectors for 7,13,19,31,37 except the all-zero vector.
    T = 50000
    minima = (7,13,19,31,37)
    assert tuple(p for p in PRIMES if p%3 == 1)[:5] == minima
    def box(i, n):
        if n > T*T:
            # Geometric bound for all remaining coordinates.
            z = F(T+1,T*isqrt(n))
            for p in minima[i:]:
                u = F(1000,isqrt(10**6*p))
                assert u*u*p >= 1 and u < 1
                z /= 1-u
            return z
        if i == 5:
            return F(1,T)
        return box(i+1,n) + box(i,n*minima[i])
    error = box(0,1)-F(1,T)
    print("A. tail",float(error))
    assert error < F(26,1000)

def no_three():
    tail_five()
    T = 50000
    target = 2*(1-F(26,1000))
    primes = [p for p in range(5,T+1,2) if certified(p)]
    req, sources = {}, defaultdict(set)
    for p in primes:
        if p%3 != 2:
            continue
        fs = factors(B(p))
        # Here full support is essential. Complete a composite residual if needed.
        rest = B(p)//prod(l**a for l,a in fs.items())
        supp = set(fs)
        for l in primes:
            if rest == 1: break
            if rest%l == 0:
                supp.add(l)
                while rest%l == 0: rest //= l
        if rest > 1:
            assert certified(rest)
            supp.add(rest)
        n = B(p)
        for l in supp:
            assert l%3 == 1 and n%l == 0
            while n%l == 0: n //= l
        assert n == 1
        req[p] = supp
        sources[max(supp)].add(p)
    universe = set(primes) | set(sources)
    cap = F(101,100)
    assert limit(T) < cap
    weight = {l:limit(l)*prod(I(p,2) for p in sources[l]) for l in universe}
    order = sorted((l for l in universe if weight[l]>cap),key=lambda l:(-weight[l],l))
    survivors = []
    def visit(K,i):
        free = 5-len(K)
        O = set().union(*(sources[l] for l in K))-K
        value = prod(limit(l) for l in K)*prod(I(p,2) for p in O)
        if free:
            # Also covers smaller sets and arbitrary bases outside the universe.
            assert value*cap**free < target
            for j in range(i,len(order)):
                l = order[j]
                if value*weight[l]**free < target: break
                visit(K|{l},j+1)
            return
        special = [l for l in K if l%12==1]
        if not special: return
        O = {p for p in O if req[p]<=K}
        val = prod(limit(l) for l in K)*prod(I(p,2) for p in O)
        if val < target: return
        assert special == [13] and 11 in O and val/I(11,2)<target
        survivors.append(tuple(sorted(K)))
    visit(set(),0)
    print("A. weights above 1.01",len(order),"surviving lists",sorted(survivors))
    expected = [{7,13,19,31,t} for t in (307,17,79,67,23,29)]
    expected += [{5,7,13,19,t} for t in (307,17)]
    assert sorted(survivors)==sorted(tuple(sorted(k)) for k in expected)
    witness = {5:(71,5113),13:(30941,157),31:(17351,1063),
               23:(3937230404603,463),67:(89,8011)}
    for K in expected:
        for p in K:
            order11 = next(i for i in range(1,11) if pow(p,i,11)==1)
            if order11%2 == 0 and p != 13: continue
            d = 11 if order11==1 else 5
            assert order11==1 or order11%d==0
            u,v = witness[p]
            assert certified(u) and certified(v) and u not in K and v not in K
            assert sum(p**i for i in range(d))%u==0
            assert B(u)%v==0 and v%3==1
    print("A. 11 cannot be supplied in any surviving list")

def branches(j,D=1,seed=None,q=0,s=0):
    # Zero means unseen. D=1 omits denominator data.
    X=3**j
    def visit(C,O,q,s):
        if C[3]>j or any(C[p]>2 for p in O): return
        if D!=1 and s and q:
            low=I(s,2)*I(q,5 if q<=X else 1)*prod(I(v,2) for v in O)
            if low>F(2*X,D): return
        R=set(C)-O-{3,q,s}
        if not R:
            yield q,s
            return
        p=min(R)
        if p*p>X and C[p]<=2:
            yield from visit(C+factors(B(p)),O|{p},q,s)
        if not q and p%4==1:
            yield from visit(C+factors((p+1)//2),O,p,s)
        if not s:
            yield from visit(C,O,q,p)
    C=factors(D)
    if q==5 and s==11: C=C+factors(5*3221)  # forced for j through 14
    if q: C=C+factors((q+1)//2)
    if seed:
        assert seed*seed>X and seed not in (s,q)
        yield from visit(C+factors(B(seed)),{seed},q,s)
    else:
        yield from visit(C,set(),q,s)

def tail(j,T,one):
    y=F(2,5)
    if one:
        return F(3*j+9,T)+F(T+2,T)*y**10/(1-y)
    return F(3*j+54,T)+F(T+2,T)*y**10*(11-10*y)/(1-y)**2

def large_lengths():
    for s in (7,13,17):
        assert pow(5,(s-1)//2,s)==s-1 or any(pow(5,k,s)==s-1 for k in range(1,s))
    assert pow(5,5,11)==1 and 5%11!=1
    assert sum(5**i for i in range(5))==11*71
    assert sum(11**i for i in range(5))==5*3221
    assert certified(3221) and 3221 < 3**8
    for j in range(2,17,2):
        X=3**j
        for a in range(1,20):
            if a%2==0 or a%4==1:
                assert not X < 5**a < F(3*X,2)
        assert 5**20 > 2*X
    assert limit(7)*limit(13)/(1-tail(16,3**8,False))<F(4,3)
    assert limit(5)*limit(19)/(1-tail(16,3**8,True))<F(4,3)
    assert limit(5)*limit(17)/(1-tail(18,3**9,True))<F(4,3)

def small_lengths(j):
    T,X=5000,3**j
    G=defaultdict(set)
    for p in PRIMES:
        if p>T: break
        if p*p<=X: continue
        for pair in branches(j,seed=p):
            G[pair].add(p)
    # -1 is an unlisted prime at least 101. A fixed D role stays exact.
    Q={q for q,s in G if q}|{p for p in PRIMES if 5<=p<100 and p%4==1}|{-1}
    S={s for q,s in G if s}|{p for p in PRIMES if 5<=p<100}|{-1}
    if j<=6:
        rows=[(d,q,s) for d in range(X+1,(3*X+1)//2) if d%2 and d%3
              for q,s in branches(j,d)]
    else: rows=[(1,0,0)]
    cases=refined=0
    worst=F(0)
    for d,a,b in rows:
        for q,s in product([a] if a else Q,[b] if b else S):
            if q==s and q!=-1:continue
            if q==5 and s!=-1 and s%5!=1:continue
            if s==5 and q!=-1 and q%5 not in (1,4):continue
            if 0<q<1000 and s!=-1 and any(l!=3 and l!=s and l*l<=X for l in factors((q+1)//2)):continue
            cases+=1
            V=(G[0,0]|G.get((q,0),set())|G.get((0,s),set())|G.get((q,s),set()))-{q,s}
            t=tail(j,T,5 in (q,s))
            assert t<1
            upper=limit(101 if q==-1 else q)*limit(101 if s==-1 else s)/(1-t)
            ratio=upper*(F(d,2*X) if d>1 else F(3,4))
            val=ratio*prod(I(p,2) for p in V)
            if val>=1:
                refined+=1
                assert q>0 and s>0, (j,d,q,s,float(val))
                if not list(branches(j,d,None,q,s)):continue
                V={p for p in V if list(branches(j,d,p,q,s))}
                val=ratio*prod(I(p,2) for p in V)
            assert val<1,(j,d,q,s,float(val),sorted(V)[:15])
            worst=max(val,worst)
    print("B.",j,len(rows),cases,refined,float(worst))

if __name__=="__main__":
    assert certified(131) and certified(17293) and B(131)==17293
    assert sum(61**i for i in range(5))%131==0
    assert B(3)==13 and B(13)==3*61
    no_three()
    large_lengths()
    for j in range(2,16,2):small_lengths(j)
