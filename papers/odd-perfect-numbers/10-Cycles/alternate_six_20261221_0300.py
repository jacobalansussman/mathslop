"""Exact finite checks, CPython 3.10+, standard library. Use assertions."""
from fractions import Fraction as F
from functools import cache
from math import prod, isqrt
from collections import Counter, defaultdict
from itertools import combinations
from bisect import bisect_right

if not __debug__:
    raise RuntimeError('assertions required')

T, H = 1250000, 10**11
CAP, LIGHT = F(10015,10000), F(100001,100000)
GOAL = F(1984,1000)
stats=Counter()

def B(p):
    return p*p+p+1

@cache
def I(p,a=2):
    return F(p**(a+1)-1, p**a*(p-1))

@cache
def L(p):
    return F(p,p-1)

def primes(n):
    ok=bytearray([1])*(n+1)
    for p in range(2,n+1):
        if ok[p]:
            yield p
            for x in range(2*p,n+1,p):
                ok[x]=0

P=list(primes(T))
assert P[:2]==[2,3]
Pset=set(P)
bases=tuple(p for p in P if p%3==1)[:6]
assert bases==(7,13,19,31,37,43)

def tail(t):
    # Sum upper bounds in units of 10^-18. Truncate at first product > t^2.
    unit=10**18
    def box(i,n):
        if n>t*t:
            num,den=(t+1)*unit,t*isqrt(n)
            for r in bases[i:]:
                u=isqrt(r*10**8)
                num*=u
                den*=u-10000
            return (num+den-1)//den
        if i==6:
            return unit//t
        return box(i+1,n)+box(i,n*bases[i])
    assert unit%t==0
    return F(box(0,1),unit)

def support():
    # Factor B(p) through T by a sieve of roots. At most one prime >T remains.
    rem={p:B(p) for p in P if p>3 and p%3==2}
    req={p:set() for p in rem}
    for r in P:
        if r%3!=1:continue
        b=2
        while pow(b,(r-1)//3,r)==1:
            b+=1
        x=pow(b,(r-1)//3,r)
        y=r-1-x
        assert 0<x<r and 0<y<r and x!=y and B(x)%r==B(y)%r==0
        for a in (x,y):
            for p in range(a,T+1,r):
                if p in rem:
                    assert rem[p]%r==0
                    req[p].add(r)
                    while rem[p]%r==0:rem[p]//=r
    for p,x in rem.items():
        assert B(p)<(T+1)**2
        if x!=1:
            assert x>T and x%3==1
            req[p].add(x)
        assert req[p]
        k=B(p)
        for r in req[p]:
            assert k%r==0
            while k%r==0:k//=r
        assert k==1
    return req

req=support()
group=defaultdict(set)
for p,S in req.items():group[max(S)].add(p)
U=set(P[2:])|set(group)
weight={r:L(r)*prod(I(p) for p in group[r]) for r in U}
order=sorted((r for r in U if weight[r]>CAP),key=lambda r:(-weight[r],r))
light=[r for r in sorted(U) if weight[r]<=CAP and (r<=750000 or weight[r]>LIGHT)]
assert L(T)<LIGHT

def heavy(J,i,O,lim):
    f=6-len(J)
    v=lim*prod(I(p) for p in O)
    if v*CAP**f>=GOAL:
        assert f<=1
        yield J,O
    if f:
        for j in range(i,len(order)):
            r=order[j]
            if v*weight[r]**f<GOAL:break
            yield from heavy(J|{r},j+1,(O|group[r])-(J|{r}),lim*L(r))

def smooth(A):
    xs=[1]
    for p in sorted(A):
        if p%3!=1:continue
        old=xs[:]
        for n in old:
            while n*p<=B(H):
                n*=p
                xs.append(n)
    return sorted(xs)

def source(n):
    p=isqrt(n)
    if p%6==5 and B(p)==n:return p
    return 0

def middle(xs,z):
    # All p>T involving the extra prime z. Ignore primality of p for upper bounds.
    if z%3!=1:return []
    out=[]
    h=z
    while h<=B(H):
        for j in range(bisect_right(xs,B(T)//h),bisect_right(xs,B(H)//h)):
            p=source(xs[j]*h)
            if p:out.append(p)
        h*=z
    return out

# Incomplete factorizations only give necessary conditions.
trial=P[:310]
extra=(20051,33461,85191721,195739,34261,427001,73659281,39449441,30941,17351)
assert all(x>1 and all(x%d for d in range(2,isqrt(x)+1)) for x in extra)
@cache
def factors(p,d):
    n=(p**d-1)//(p-1)
    ans=set()
    for r in trial+list(extra):
        if n%r==0:
            ans.add(r)
            while n%r==0:n//=r
        if n==1:break
    if n in Pset:ans.add(n)
    elif 1<n<=10**10 and all(n%r for r in P if r*r<=n):ans.add(n)
    assert all(r<=10**10 for r in ans)
    return ans-{2}

def allowed(x,K):
    if x in K:return True
    if x%3!=2:return False
    n=B(x)
    for r in K:
        while n%r==0:n//=r
    return n==1

def compatible(K,p,d):
    return all(allowed(x,K) for x in factors(p,d))

def supply(K,q,t):
    # t is 2 modulo 3, necessarily of even exponent at least two.
    src=[]
    for p in K:
        if p==t:continue
        d=next(i for i in range(1,t) if pow(p,i,t)==1)
        if d==1:d=t
        if d%2==0 and (p!=q or d%4==0):continue
        if all(compatible(K,p,r) for r in P[1:11] if d%r==0):
            src.append(p)
    if not src:return False
    if src==[q] and (q+1)%t==0 and (q+1)%(t*t)!=0:
        return compatible(K,q,t)
    return True

def bounds(K,q,O,cost):
    # q=0 means the special prime is outside K. O here lists genuine candidate
    # primes through T. All intermediate possible sources are charged in cost.
    low=1
    for p in K-{q}:
        a=4
        if len(K)==6 and p==7 and not compatible(K,7,5):a=6
        low*=I(p,a)
    hi=prod(L(p) for p in K-{q})
    for e in ([1,5] if q else [0]):
        bottom=low*(I(q,e) if q else 1)
        top=hi*(I(q,1) if e==1 else L(q) if q else 1)
        if bottom>2:continue
        for j in range(len(O)+1):
            for A in combinations(O,j):
                if e==1 and prod(B(p) for p in A)%(q*q)==0:continue
                x=prod(I(p) for p in A)
                if bottom*x<=2 and top*x>=2*(1-cost-F(1,10**6)):
                    yield e,A

def check_fixed(K,V,xs=None,z=None):
    O={p for p in V if req[p]<=K}
    maxI=prod(L(p) for p in K)*prod(I(p) for p in O)
    if maxI<GOAL:return
    needed=[t for t in (5,11,17,23,29) if t in K or (t in O and maxI<GOAL*I(t))]
    for q in sorted(K):
        if q%12!=1 or not compatible(K,q,2):continue
        if not all(supply(K,q,t) for t in needed):continue
        stats['after_supply']+=1
        if z is None:
            mid=[source(n) for n in smooth(K) if n>B(T) and source(n)]
        else:
            mid=middle(xs,z)
        cost=F(2,10**6)+sum(F(1,p) for p in mid)
        for e,A in bounds(K,q,O,cost):
            stats['remaining']+=1
            if stats['remaining']<=12:print('remaining',sorted(K),q,e,A,mid,flush=True)

def main():
    a,b=tail(T),tail(H)
    print('tail upper bounds',a,b,flush=True)
    assert a<F(7,1000) and b<F(2,10**6)
    assert sum(F(12**i,1) / prod(range(1,i+1)) for i in range(22))>100000
    assert F(2,10**6)+2*(F(1,T)+F(12,750000))+LIGHT-1<=F(6,10**5)
    nodes=list(heavy(set(),0,set(),F(1)))
    print('heavy bases, finite light bases, node sizes',len(order),len(light),Counter(len(J) for J,O in nodes),flush=True)
    for J,O in nodes:
        if len(J)==6:
            check_fixed(J,O)
            continue
        assert len(J)==5 and max(J)<750000 and 7 in J and 2801 not in J
        xs=smooth(J)
        assert not any(source(n) for n in xs if n>B(T))
        A={p for p in O if req[p]<=J}
        assert max(A)<750000
        print('partial',sorted(J),'small',sorted(A),flush=True)
        # Check missing z or a light z>750000 with weight <= LIGHT.
        # Do not assume 7^4 impossible from J alone when z may absorb a factor.
        for q in [0]+[p for p in J if p%12==1]:
            assert not list(bounds(J,q,A,F(6,10**5)))
        for z in light:
            assert z not in J
            check_fixed(J|{z},(O|group[z])-{z},xs,z)
    print(stats)
    assert not stats['remaining']

if __name__=='__main__':main()
