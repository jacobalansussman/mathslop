"""LS19. Python 3.10+ standard library. Do not disable assertions."""
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError("Enable assertions")
from math import isqrt, gcd
from functools import lru_cache
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def v(n):
    return (n&-n).bit_length()-1
M=55440
def mods(m):
    return [i for i in range(3,6001,2) if m%(i-1)==0 and prime(i)]
base=mods(M)
extra=[p for p in mods(M*13) if p not in base]
@lru_cache(500)
def vals(p,L):
    # All residues allowed, even nonprime bases.
    return {1,L%p}|{(pow(i,L,p)-1)*pow(i-1,-1,p)%p for i in range(2,p)}
def sieve(r,L):
    C=[1]
    m=2
    for p in base+extra:
        if p==r:continue
        d=p-1
        t=m*d//gcd(m,d)
        V=vals(p,L)
        C=[b for a in C for b in range(a,t,m) if pow(r,b%d,p) in V]
        if not C: return False
        m=t
    return True
def labels(r):
    return [L for L in range(3,r,2) if (r-1)%L==0 and prime(L) and v(L-1)<=v(r-1)]
def leaves(r):
    return [L for L in labels(r) if (r%3!=2 or L%3==2) and sieve(r,L)]

# Alternate implementation. Different prime generation, polynomial evaluation,
# and fixed-width masks for costs c modulo 720720. Positive bases may reduce to zero.
N=720720
primes=[]
for n in range(2,10000):
    if all(n%p for p in primes if p*p<=n):
        primes.append(n)
assert len(primes)==1229
tests=[p for p in primes if 2<p<=6000 and N%(p-1)==0]
assert set(tests)==set(base+extra)
allbits=(1<<N)-1
repeat={p:allbits//((1<<(p-1))-1) for p in tests}
@lru_cache(500)
def sums(p,L):
    def geom(x,n):
        if n==1:return x,1
        b,s=geom(x,n//2)
        a,t=b*b%p,(1+b)*s%p
        if n%2:return a*x%p,(t+a)%p
        return a,t
    return {geom(x,L)[1] for x in range(p)}
def alternate(r,L):
    mask=2*(allbits//3)
    for p in tests:
        if r==p:continue
        good=sums(p,L)
        y=1
        bits=0
        for j in range(p-1):
            if y in good: bits|=1<<j
            y=y*r%p
        assert y==1
        mask &= bits*repeat[p]
        if not mask:return False
    return bool(mask)

def run():
    survivors={}
    pairs=[]
    checked=0
    for r in primes[1:]:
        A=leaves(r)
        B=[]
        for d in primes[1:]:
            if d>=r:break
            if (r-1)%d:continue
            if (d-1) % (2*((r-1)&-(r-1))) == 0:continue
            if r%3==2 and all(sum(pow(x,j,3) for j in range(d))%3!=2 for x in range(3)):continue
            checked+=1
            if alternate(r,d): B.append(d)
        assert A==B,(r,A,B)
        if not A:continue
        survivors[r]=A
        # Even if the parent length is composite its label divides r-1.
        for L in primes[1:]:
            if L>max(A):break
            if (r-1)%L:continue
            for D in A:
                if D%L==1:
                    pairs.append((r,L,D))
    print("odd roots",len(primes)-1,"pairs tested after filters",checked)
    print("nonexceptional leaf candidates",survivors)
    print("possible bottom links",pairs)
    assert pairs==[(43,3,7),(127,3,7),(547,3,7),(1093,3,7),(5021,5,251)]
    assert all(r>=13 or r==7 for r in survivors)
    assert all(len(ds)==1 or (r==43 and ds==[3,7]) for r,ds in survivors.items())
    for r,L,D in pairs:
        assert v(r-1)<=2 and D-1>=3*(L-1)
        assert [d for d in survivors[r] if d%L==1]==[D]
        print("higher labels",r,labels(r))
        for T in labels(r):
            if T==L:continue # children = 1 mod L
            assert all(pow(z,D-1,T)!=L%T for z in range(T))
    assert 2*3**4-1==7*23
    # For a starting prime >=m and second >=B, use tail <=1/(B-2).
    def line(m,B):
        return Q(m,m-1)*Q(B-2,B-3)
    def parents(m,B):
        return 1/(1-(Q(1,m-1)+Q(1,B-2))/m**2)
    bounds=[Q(7,6)*Q(17,16)*line(5,25),
            Q(13,12)*Q(17,16)*line(3,13),
            Q(43,42)*Q(17,16)*line(5,25)**2*parents(5,25),
            Q(1093,1092)*Q(17,16)*line(3,1093)*parents(3,1093)]
    assert all(1<b<2 for b in bounds)
    print("abundancy upper bounds",bounds)
    # Controls for the local and adjacent tests.
    assert (5**3-1)//4==31 and (3**3-1)//2==13
    assert 83 in labels(167) and not sieve(167,83)
    print("PASS. Conditional on the paper's deductions and cited theorems.")
if __name__=="__main__":
    run()
