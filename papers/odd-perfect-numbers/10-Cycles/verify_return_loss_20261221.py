"""Integer and rational checks for Return-loss-2026-12-21.md. Python 3.10+."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from collections import Counter
from math import prod,gcd
if not __debug__:
    raise SystemExit('Run with assertions enabled.')

@lru_cache(None)
def fac(n):
    f = Counter()
    d = 2
    while d*d<=n:
        while n%d==0:
            n //= d
            f[d] += 1
        d = 3 if d==2 else d+2
    if n>1:
        f[n]+=1
    return f

def prime(q):
    return q>=2 and fac(q)=={q:1}

def S(p,k):
    return (p**k-1)//(p-1)

def val(n,p):
    assert n>0
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v

def geom_mod(r,k,m):
    # Geometric sum reduced without division in the residue ring.
    return ((pow(r,k,m*(r-1))-1)%(m*(r-1)))//(r-1)

def cyclotomic(p,d):
    u = p**d-1
    for e in range(1,d):
        if d%e==0:
            u //= cyclotomic(p,e)
    return u

def returns():
    count = tests = 0
    for p in range(3,102,2):
        if not prime(p):
            continue
        for d in [3,5,7,15]:
            # For d=15 restrict trial division to small bases.
            if d==15 and p>37:
                continue
            m=cyclotomic(p,d)
            assert m%(p*p)==(1-(-1)**len(fac(d))*p)%(p*p)
            v=fac(m)
            good=[r for r,e in v.items() if e%p and pow(r,p-1,p*p)!=1]
            assert good
            count+=1
            for r in good:
                for k in [2,3,5,7,9,15,2*p,p*p,3*p]:
                    j=val(k,p)
                    assert geom_mod(r,k,p**(2+j))!=0
            if not prime(d):
                continue
            for L in range(1,45):
                if L%p==0:
                    continue
                b=prod(r**e for r,e in v.items() if pow(r,L,p*p)!=1)
                assert (pow(b,L,p*p)-1-L*p)%(p*p)==0
                assert b**L>p*p
                tests+=1
    # Check each of the three layers separately under the period-15 test.
    for p in range(3,60,2):
        if not prime(p):
            continue
        for d in (3,5,15):
            m=cyclotomic(p,d)
            b=prod(r**e for r,e in fac(m).items() if geom_mod(r,15,p*p)!=0)
            if d==15:
                assert b**30>p**3
            else:
                assert b**15>p**2
    print("nonlifting layers",count,"period bounds",tests)
    # Real examples with a double return, even when the period is coprime to p.
    for p,d,r,k,b in [(29,7,88009573,7,7),(11,13,3158528101,5,1093)]:
        assert prime(p) and prime(d) and prime(r) and prime(b)
        assert S(p,d)==b*r
        assert geom_mod(r,k,p*p)==0 and geom_mod(r,k,p**3)!=0
        assert pow(b,k,p*p)!=1 and pow(r,k,p*p)==1 and b**k>p*p
    # Each use of the prime-3 exception needs the factor 3 in length 9.
    assert S(3,3)==13 and geom_mod(13,9,9)==0 and pow(13,2,9)!=1
    print("two coprime-period double returns, one length exception")

def towers():
    direct=modular=0
    for p in range(5,150,2):
        if not prime(p):
            continue
        for ell in fac(p-1):
            if ell==2:
                continue
            w=val(ell**(p-1)-1,p)
            assert w>0
            seen=set()
            for i in range(1,9):
                h=ell**(i-1)
                if h<=w:
                    continue
                u=p**(w+1)
                r=geom_mod(pow(p,h,ell*u),ell,ell*u)
                assert r%ell==0
                assert pow(r//ell,p-1,u)==pow(ell,-(p-1),u)
                assert pow(r//ell,p-1,u)!=1
                modular+=1
                if h*(ell-1)*p.bit_length()>46:
                    continue
                x=S(p**h,ell)
                assert val(x,ell)==1
                witnesses=[r for r in fac(x//ell) if pow(r,p-1,u)!=1]
                assert witnesses
                for r in witnesses:
                    assert r not in seen and pow(p,ell*h,r)==1 and pow(p,h,r)!=1
                    seen.add(r)
                direct+=1
    print("tower checks",modular,"including direct primitive witnesses",direct)

def count_test():
    # Absent targets have length one and return nothing.
    primes=[3,5,7,11,13,19,29,37]
    rows=0
    for a in product(*([[0,2,4,8,14]]*4+[[0,2,4,8]]*4)):
        targets=dict((p,e+1) for p,e in zip(primes,a) if e)
        if not targets:
            continue
        lhs=1
        for p,k in targets.items():
            h=2**(len(fac(k))-1)
            f=fac(S(p,k))
            weak=sum(1 for r in f if geom_mod(r,targets.get(r,1),p*p))
            lhs*=p**max(0,h-weak)
        assert prod(targets.values())%lhs==0
        # Check the actual capacity with all suppliers pooled by target.
        covered=1
        for r,j in targets.items():
            g=gcd(j,15)
            if g>1:
                received=sum(fac(S(p,k)).get(r,0) for p,k in targets.items()
                             if geom_mod(r,g,p*p)==0)
                covered*=r**min(received,g-1)
        assert covered**40 < prod(S(p,k) for p,k in targets.items())**39
        rows+=1
    # Nonempty captured part in a two-prime example. The grid alone is sparse.
    p,r=11,3158528101
    assert S(p,13)%r==0 and geom_mod(r,5,p*p)==0
    assert r**40 < (S(p,13)*S(r,5))**39
    print("valuation and capped capacity checks",rows,"plus one explicit nonempty case")

# The log inequalities are verified by raising e to rational bounds.
@lru_cache(None)
def exp_bounds(x):
    assert x>=0 and x<=4
    v=F(1)
    s=F(1)
    for i in range(1,32):
        v=v*x/i
        s+=v
    return s, s+(v*x/32)/(1-x/33)

def log_lt(y,c):
    return y<exp_bounds(c)[0] if c>=0 else y*exp_bounds(-c)[1]<1

def log_gt(y,c):
    return y>exp_bounds(c)[1] if c>=0 else y*exp_bounds(-c)[0]>1

D={3:84,13:105,61:70,97:32} # hundredths
NEXT={3:13,13:61,61:97}
def bias(p):
    return -D[p] if p in D else 15*int(p%3==2)

def small():
    assert log_lt(F(3,2),F(41,100))
    assert log_lt(F(5,4),F(25,100))
    assert log_gt(F(2),F(65,100))
    assert log_lt(F(3),F(84,100)+F(11,40))
    for p in D:
        assert log_gt(F(p),F(D[p],100))
        if p!=3:
            assert log_gt(F(p),F(2*D[p],100))
        u=S(p,3)
        if p in NEXT:
            assert u%NEXT[p]==0
        gross=84*val(u,3)-2*D[p]+2*D.get(NEXT.get(p),0)
        assert log_lt(F(u,p*p),F(gross-5,100))
    print("rational log bounds and all four discounted squares passed")

def testrow(a):
    # Direct pairing by total valuations after reserving one special copy.
    odd=[p for p,e in a.items() if e%2]
    if len(odd)>1 or not a:
        return None
    sp=odd[0] if odd else None
    if sp and (sp%4!=1 or a[sp]%4!=1):
        return None
    out=Counter()
    t=j=major=regular=bad=0
    for p,e in a.items():
        f=fac(S(p,e+1))
        out.update(f)
        if p in D and e==2:
            continue
        t+=sum(v for q,v in f.items() if q>2 and q%3==2)
        j+=f[3]
        major+=e*int(p%3==2)
        regular+=1
        bad+=D.get(p,0)*e+16*int(p==3)
    if sp:
        if not out[sp]:
            return None
        out[sp]-=1
        if sp in D:
            bad+=D[sp]
    deficit=15*(t-major-5*j+2*regular-4*len(odd))+bad
    u=prod(p**(2*(e//2)) for p,e in a.items())
    v=prod(q**(2*(e//2)) for q,e in out.items() if q>2)
    h=sum(2*(e//2)*bias(p) for p,e in a.items())
    h-=sum(2*(e//2)*bias(q) for q,e in out.items() if q>2)
    # Need log(u/v) > (5*omega - deficit - h)/100.
    c=F(5*len(a)-deficit-h,100)
    # Range reduction keeps the exponential series short.
    m=1+abs(c.numerator)//(3*c.denominator)
    lo,hi=exp_bounds(abs(c)/m)
    assert (F(u,v)>hi**m if c>=0 else F(u,v)*lo**m>1), (a,c)
    return deficit,sp

def grid():
    count=inclass=special=mixed=0
    ps=[3,5,7,11,13,37,61,97]
    options=[[0,2,4,8],[0,1,2,4,5,8],[0,2,8,14],[0,2,4,14],
             [0,1,2,5],[0,1,2,5],[0,1,2],[0,1,2]]
    for es in product(*options):
        data=testrow({p:e for p,e in zip(ps,es) if e})
        if data is None:
            continue
        deficit,sp=data
        count+=1
        if deficit<=0:
            inclass+=1
            special+=int(sp is not None)
            mixed+=int(max(es)>=4)
    for a in [{7:8,11:14,37:5},{3:2,13:2,61:2,97:2},{5:8,7:14,11:14,2801:1}]:
        assert testrow(a)[0]<=0
    print("log checks",count,"nonpositive deficit",inclass,
          "with special",special,"with high powers",mixed)

if __name__=='__main__':
    small()
    returns()
    towers()
    count_test()
    grid()
