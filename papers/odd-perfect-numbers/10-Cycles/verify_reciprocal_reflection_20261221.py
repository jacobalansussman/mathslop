"""Exact control cases only. Standard Python 3.10+, run without -O."""
from fractions import Fraction as F
from itertools import combinations,product
from math import gcd,isqrt,prod
from functools import lru_cache
if not __debug__:
    raise RuntimeError("Please enable assertions")

def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def val(n,p):
    assert n>0
    t=0
    while n%p==0:
        n//=p
        t+=1
    return t
def sigma(p,a):
    return (p**(a+1)-1)//(p-1)
@lru_cache(None)
def odd_square_divs(x):
    """All odd divisors of x^2."""
    while x%2==0:
        x//=2
    out=[1]
    d=3
    while d*d<=x:
        e=val(x,d)
        if e:
            x//=d**e
            out=[a*d**j for a in out for j in range(2*e+1)]
        d+=2
    if x!=1:
        out=[a*x**j for a in out for j in range(3)]
    return out

def descent():
    hits=[]
    tests=0
    for x in range(2,600):
        for y in range(x+1,1100):
            if (x-1)**2%y or (y-1)**2%x:
                continue
            i,j=x,y
            while i>1:
                k=(i-1)**2//j
                assert k*j==(i-1)**2 and 1<=k<i and (k-1)**2%i==0
                assert (isqrt(k)**2==k)==(isqrt(j)**2==j)
                i,j=k,i
            assert isqrt(x)**2==x or isqrt(y)**2==y
            tests+=1
    for x in range(3,5000,2):
        for y in odd_square_divs(x-1):
            if y>x and (y-1)**2%x==0:
                hits.append((x,y))
                X,Y=gcd(x,y-1),gcd(y,x-1)
                u,v=X*X//x,Y*Y//y
                i,j=x//X,y//Y
                k=(x+y-1)//(X*Y)
                assert u*i*i+v*j*j-k*u*v*i*j==1
                assert (i*(k*v*j-i)*u==v*j*j-1)
                assert (j*(k*u*i-j)*v==u*i*i-1)
                assert min(u,v)==1 and (X*X==x or Y*Y==y)
                assert isqrt(x)**2==x or isqrt(y)**2==y
    print("descent pairs (including evens)",tests)
    print("odd mutual examples, smaller below 5000",sorted(hits))
    rows=candidates=0
    for p in range(3,102,2):
        if not prime(p): continue
        for n in range(1,22):
            U=p**n
            if U>10**8: break
            rows+=1
            r=n//2+1
            for v in odd_square_divs(U-1):
                if v==1: continue
                candidates+=1
                assert (v-1)%(p**r)!=0
    print("strict precision: rows",rows,"odd nonunit divisors of squared outputs",candidates)
    assert 13*757==sum(3**i for i in range(9)) and prime(757)
    assert (45-1)%11==0 and 120**2%45==0
    # The sign quotient separates all odd divisors of p^n-1.
    pairs=0
    for u in range(3,5001,2):
        f=u
        d=1
        for p in range(3,isqrt(u)+1,2):
            if f%p==0:
                e=val(f,p)
                f//=p**e
                d*=p**((e+1)//2)
        if f>1: d*=f
        D=[x for x in odd_square_divs(u-1) if (u-1)%x==0]
        assert d**2%u==0
        assert len(set(min(x%d,(-x)%d) for x in D))==len(D)
        pairs+=len(D)*(len(D)-1)//2
    print("signed divisor pairs",pairs)
    # Three-way obstruction to an unrestricted extension.
    cyc=(1587,139,48373)
    assert cyc==(3*23**2,139,13*61**2)
    assert all(prime(q) for q in (3,23,139,13,61))
    assert all(isqrt(x)**2!=x for x in cyc)
    assert all(gcd(x,y)==1 and (y-1)**2%x==0 for x,y in zip(cyc,cyc[1:]+cyc[:1]))
    print("nonsquare directed triangle",cyc)

def weighted():
    primes=[p for p in range(3,600,2) if prime(p)]
    rows=[]
    for p in primes:
        for a in range(1,65):
            if p**a>10**36: break
            S=sigma(p,a)
            if S%4: rows.append((p,a,S))
    count=mutual=majority=0
    for (p,a,S),(q,b,T) in combinations(rows,2):
        if p==q or S*T%4==0:continue
        count+=1
        if S%q or T%p: continue
        mutual+=1
        t,j=min(a,val(T,p)),min(b,val(S,q))
        assert 2*t<=a or 2*j<=b
        majority+=int(2*t>a or 2*j>b)
        assert 3*t*j<=a*j+b*t
        # 7 u v (H+K) < 5(uH+vK), cleared as integer powers.
        assert p**(7*t*j*a)*q**(7*t*j*b)<(p**t*q**j)**(5*a*b)
        for h,k,v,w,A,B in [(p,a,q,b,S,T),(q,b,p,a,T,S)]:
            if k%4==1 and 2*val(B,h)>k:
                assert 4*val(A,v)<=w
    print("eligible component pairs",count,"mutual",mutual,"with strict majority",majority)
    for a in range(1,201):
        for t in range(1,a+1):
            u=F(t,a)
            if a>=4 and u>F(7,8):
                assert 3*t>=2*a+2
                z=F(5,4)-u/2
                assert u*(F(1,2)+z)/(u+z)<=F(5,7)
    for b in range(1,201):
        for j in range(1,b//2+1):
            v=F(j,b)
            d=b+1-2*j
            if v>F(3,8):assert d<=j
            if j>=2 and v>F(2,5):assert 3*d<=2*j
            if j>=2 and v>F(3,7):assert 2*d<=j
    print("parameter boundary checks through 200 passed")

def mul(z,w):
    a,b=z
    c,d=w
    return (a*c-b*d,a*d+b*c-b*d)
def norm(z):
    a,b=z
    return a*a-a*b+b*b
def eisenstein():
    total=0
    for a in range(-100,101,4):
        if a==0: continue
        z=(1,0)
        for k in range(1,152):
            z=mul(z,(a,1))
            if k<5 or k%2==0 or k%3==0: continue
            assert norm(z)==norm((a,1))**k
            base=1 if k%3==1 else -1
            assert z[1]%4==base%4 and abs(z[1])!=1
            e=val(abs(a),2)
            expected=e if k%3==2 else 2*e+val(k-1,2)-1
            assert val(abs(z[1]-base),2)==expected
            total+=1
    print("Eisenstein coefficient valuation checks",total)
    assert 18**2+18+1==7**3
    for p in range(3,300,2):
        if not prime(p): continue
        for t in range(1,10):
            x=p**t
            f=x*x+x+1
            for q in range(5,450,4):
                if prime(q) and f%q==0:
                    assert val(f,q)==1 or q**val(f,q)!=f
    print("Euler exceptional-power controls passed")
if __name__=='__main__':
    descent()
    weighted()
    eisenstein()
