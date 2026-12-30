"""Finite tests of the diagonal chart formulas. Python 3.11+, standard library."""
from math import isqrt, gcd, prod, log, exp, sqrt, fsum, ceil, floor
from random import Random
from functools import lru_cache
from pathlib import Path
import csv

def factors(x):
    result={}
    p=2
    while p*p<=x:
        while x%p==0:
            result[p]=1+result.get(p,0)
            x//=p
        p=3 if p==2 else p+2
    if x>1:
        result[x]=result.get(x,0)+1
    return result

def rows(y):
    return [(p**(a+1)-1)//(p-1) for p,a in factors(y).items()]

def radical(x):
    return prod(factors(x))

def overlap(y):
    ss=rows(y)
    t=prod(ss)
    g=gcd(y,t)
    a,d=t//g,y//g
    assert a*d==prod(q**abs(factors(y).get(q,0)-factors(t).get(q,0))
                     for q in set(factors(y))|set(factors(t)))
    counter={}
    for s in ss:
        for q in factors(s):
            counter[q]=counter.get(q,0)+1
    repeated=prod(q**(v-1) for q,v in counter.items())
    assert prod(radical(s) for s in ss)==repeated*radical(t)
    assert a*radical(y)>=radical(t)

Q=2**64

def small_log(a,b):
    # For 1<=a/b<=2, use 24 terms in 2 atanh(z). The scaled tail is below 1.
    assert b<=a<=2*b
    assert 2*Q*9<8*49*3**49
    return sum((2*Q*(a-b)**j)//(j*(a+b)**j) for j in range(1,49,2))

@lru_cache(None)
def log_pair(x):
    b=x.bit_length()-1
    low=b*small_log(2,1)+small_log(x,1<<b)
    return low,low+(b+1)*25

@lru_cache(None)
def window(n):
    x=exp(log(n)**2)
    limit=floor(x*exp(0.5))
    # Verify the floating endpoints using log comparisons with integer bounds.
    lo,hi=log_pair(n)
    lower=ceil(x)
    assert log_pair(lower-1)[1]*Q<lo**2 and hi**2<log_pair(lower)[0]*Q
    assert log_pair(limit)[1]*Q<lo**2+Q*Q//2
    assert hi**2+Q*Q//2<log_pair(limit+1)[0]*Q
    sieve=bytearray([1])*(limit+1)
    for p in range(2,isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((limit-p*p)//p+1)
    return [r for r in range(max(5,ceil(x)),limit+1) if sieve[r]]

def symbol(d,r):
    a=pow(d,(r-1)//2,r)
    return a-r if a>1 else a

def rigorous(y,t,labels,samples):
    # Exact lower bound for E and upper bound for the Gram off-diagonal row norm.
    u,v=factors(y),factors(t)
    intervals=[]
    for q,j in labels:
        sign=int(j<=u.get(q,0))-int(j<=v.get(q,0))
        a,b=log_pair(q)
        x=sign*isqrt(a*Q)
        yy=sign*(isqrt(b*Q)+1)
        intervals.append((min(x,yy),max(x,yy)))
    weights=[(log_pair(r)[0]//r,(log_pair(r)[1]+r-1)//r) for r,_,_ in samples]
    low=sum(a for a,b in weights)
    high=sum(b for a,b in weights)
    assert low>0
    error=high-low
    energies=0
    m=len(labels)
    N=[[0]*m for _ in range(m)]
    for (_,_,x),(w,_) in zip(samples,weights):
        lower=sum(a if x[i]==1 else -b for i,(a,b) in enumerate(intervals))
        upper=sum(b if x[i]==1 else -a for i,(a,b) in enumerate(intervals))
        energies+=w*max(0,lower,-upper)**2
        for i in range(m):
            assert abs(x[i])==1
            for j in range(i):
                N[i][j]+=w*x[i]*x[j]
                N[j][i]=N[i][j]
    mu=max(sum(map(abs,row))+(m-1)*error for row in N)
    b_hi=log_pair(t)[1]-log_pair(y)[0]
    h_hi=log_pair(y)[1]
    assert b_hi>0
    # E >= energies/(high*Q^2), epsilon<=mu/low, b<=b_hi/Q.
    return (energies*low)**2>((low+mu)*high*Q)**2*(b_hi*b_hi+4*b_hi*h_hi)

def score(y,t,n):
    # Directly compute the chart coefficients for the tagged quadratic characters.
    rng=Random(y+t+n)
    P=radical(6*y*t)
    u,v=factors(y),factors(t)
    labels=[(q,j) for q in sorted(set(u)|set(v))
            for j in range(1,1+max(u.get(q,0),v.get(q,0)))]
    bound=ceil(exp(4*log(n)**2))
    tags=[1+P*rng.randint(1,bound) for _ in labels]
    assert all(gcd(c,P)==1 for c in tags)
    ds=[q*c for (q,j),c in zip(labels,tags)]
    z=[sqrt(log(q))*(int(j<=u.get(q,0))-int(j<=v.get(q,0))) for q,j in labels]
    chosen=P*prod(tags)
    samples=[]
    for r in window(n):
        if chosen%r:
            samples.append((r,log(r)/r,[symbol(d,r) for d in ds]))
    total=fsum(w for _,w,_ in samples)
    assert samples
    m=len(labels)
    gram=[[0.0]*m for _ in range(m)]
    for i in range(m):
        gram[i][i]=1
        for j in range(i):
            assert isqrt(ds[i]*ds[j])**2!=ds[i]*ds[j]
            for r,_,x in samples[:25]:
                assert x[i]*x[j]==symbol(ds[i]*ds[j],r)
            plus=fsum(w for _,w,x in samples if x[i]==x[j])/total
            minus=fsum(w for _,w,x in samples if x[i]!=x[j])/total
            assert abs(plus+minus-1)<1e-12
            coeff=(-2*plus,-2*minus)
            gram[i][j]=gram[j][i]=(coeff[1]-coeff[0])/2
    eps=max(fsum(map(abs,row))-1 for row in gram)
    L=log(y*t//gcd(y,t)**2)
    E=fsum(w*fsum(zj*xj for zj,xj in zip(z,x))**2 for _,w,x in samples)/total
    assert abs(E-fsum(z[i]*z[j]*gram[i][j] for i in range(m) for j in range(m)))<1e-10
    assert abs(E-L)<=eps*L+1e-10
    b=log(t/y)
    threshold=sqrt(b*b+4*b*log(y))
    cert=E>(1+eps)*threshold
    if n==26:
        assert cert and rigorous(y,t,labels,samples)
    if cert:
        assert L>threshold
    return len(samples),m,round(eps,5),cert

def affine_rank(e):
    # Matrices on 1,zeta,...,zeta^(phi-1) with zeta^phi=-1.
    m=2**e
    phi=m//2
    prime=65537
    pivots={}
    for b in range(1,m,2):
        for a in range(phi):
            row=[0]*(phi*phi)
            for j in range(phi):
                t=(a+b*j)%m
                row[phi*j+t%phi]=1 if t<phi else -1
            for i in range(len(row)):
                if row[i]%prime==0:
                    continue
                if i in pivots:
                    row=[(x-row[i]*y)%prime for x,y in zip(row,pivots[i])]
                else:
                    inverse=pow(row[i],-1,prime)
                    pivots[i]=[(x*inverse)%prime for x in row]
                    break
    assert len(pivots)==phi**2
    return len(pivots)

if __name__=="__main__":
    print("Affine algebra ranks at 2, 4, 8, 16, 32",*[affine_rank(k) for k in range(1,6)])
    for x in range(3,4002,2):
        overlap(x*x)
    print("Odd squares, exact multiplicity and overlap identities",2000)
    print("Diagonal chart checks (Y, T, window count, labels, row error, exceeds threshold)")
    for p in (3,21,39,2379):
        y=p*p
        t=prod(rows(y))
        result=score(y,t,31)
        print(y,t,*result)
    y=3**32
    for t in (5**22,11*3**30):
        result=score(y,t,31)
        assert y<t<2*y and result[-1]==(t==5**22)
        print(y,t,*result)


    cases=Path(__file__).resolve().parents[1]/"learning"/"leaves.csv"
    if cases.exists():
        summary=[]
        with cases.open() as fh:
            for row in csv.DictReader(fh):
                y,a,d=(int(row[k]) for k in ("Y","A","D"))
                t=prod(rows(y))
                assert t*d==y*a and gcd(a,d)==1 and gcd(a,y)==1
                result=score(y,t,26)
                summary.append(result)
        print("Inverse search leaves, exact Gram passes at n=26, largest observed row error",
              len(summary),sum(result[-1] for result in summary),max(result[-2] for result in summary))
        assert summary and all(result[-1] for result in summary)
