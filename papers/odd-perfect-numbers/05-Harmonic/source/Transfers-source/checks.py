"""Finite tests for Transfers.tex. Plain Python 3, run with assertions."""
from itertools import combinations, product
from fractions import Fraction as Q
from math import lcm, prod
from random import Random
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

def primes_below(n):
    return [p for p in range(2,n) if all(p%d for d in range(2,1+int(p**.5)))]

def geom(p,a):
    return (p**(a+1)-1)//(p-1)

def val(n,p):
    assert n!=0
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v

# Order and lifting cases from pages 1, 14 and 23.
P=primes_below(200)[1:]
tests=0
for q,p in product(P,P):
    if p==q:
        continue
    d=next((r for r in P if (q-1)%r==0),None)
    for a in range(2,52,2):
        v=val(geom(p,a),q)
        if p%q==1:
            assert v==val(a+1,q)
        elif v:
            order=next(k for k in range(1,q) if pow(p,k,q)==1)
            assert order>1 and (q-1)%order==0 and (a+1)%order==0
            assert d and a>=d-1
        if not d:
            assert v<=val(a+1,q)
        tests+=1
print("Order and lifting tests",tests)

# Page 12. Product packing with integer inequalities.
tests=0
for q in primes_below(2200)[2:]:
    pool=[p for p in P if p**3<q]
    for p,r in combinations(pool,2):
        def limit(p):
            i=0
            while p**(3*(i+1))<=q:
                i+=1
            return i
        def order(p):
            return next(j for j in range(1,q) if pow(p,j,q)==1)
        m=lcm(order(p),order(r))
        a,b=limit(p),limit(r)
        Z={p**i*r**j for i in range(a+1) for j in range(b+1)}
        assert max(Z)<q and len(Z)==(a+1)*(b+1)<=m
        assert all(pow(z,m,q)==1 for z in Z)
        tests+=1
print("Product sets in the group of units",tests)

# Page 13. Rounding to a coarser modulus preserves divisibility.
rng=Random(35029)
for _ in range(5000):
    t=rng.sample(P,rng.randrange(1,9))
    e=[rng.randrange(15) for q in t]
    w=[rng.randrange(1,120) for q in t]   # stand-ins for log q
    step=Q(rng.randrange(1,500),len(t))
    f=[-(-(a*h//step)*step//h) for a,h in zip(e,w)]
    assert prod(q**a for q,a in zip(t,e))%prod(q**a for q,a in zip(t,f))==0
    assert 0<=sum((x-y)*z for x,y,z in zip(e,f,w))<len(t)*step
print("Modulus rounding tests",5000)

# Pages 18-20. Trim and complete arbitrary nonnegative rational flows.
for _ in range(500):
    n=rng.randrange(2,9)
    w=[Q(rng.randrange(1,40)) for i in range(n)]
    E=[[Q(rng.randrange(20)) for i in w] for j in w]
    C=[r[:] for r in E]
    for _axis in range(2):
        for i,r in enumerate(C):
            f=min(1,w[i]/sum(r)) if sum(r) else 1
            C[i]=[f*z for z in r]
        C=[list(row) for row in zip(*C)]
    a=[u-sum(r) for u,r in zip(w,C)]
    b=[u-sum(r) for u,r in zip(w,zip(*C))]
    assert min(a+b)>=0 and sum(a)==sum(b)
    assert all(x<=y for r,s in zip(C,E) for x,y in zip(r,s))
    D=[[z+(u*v/sum(a) if sum(a) else 0) for z,v in zip(r,b)]
       for u,r in zip(a,C)]
    assert list(map(sum,D))==w==list(map(sum,zip(*D)))
print("Stationary completions",500)
nwalk=0
for M in range(1,9):
    for visit in product((0,1),repeat=M):
        for cut in product((0,1),repeat=M-1):
            pairs=sum(visit[i]*visit[j] for i,j in combinations(range(M),2)
                      if not any(cut[i:j]))
            assert sum(visit)<=1+sum(cut)+pairs
            nwalk+=1
print("Marked walk inequalities",nwalk)

# Page 23. Check the signed Gauss-norm argument at every breakpoint.
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def compose(g,a):
    r=[1]
    for _ in range(a):
        r=mul(r,g)
        r[0]+=1
    return r

def points(f):
    return [(j,-val(x,2)) for j,x in enumerate(f) if x]

def lognorm(pts,s):
    return max(a+j*s for j,a in pts)

count=0
for g in ([c,b,d] for c in (1,3,5,7,-3) for b in range(-2,4) for d in (1,2,4,-3)):
    for a in range(1,7):
        f=compose(g,a)
        G,F=points(g),points(f)
        slopes=sorted({Q(y-x,i-j) for W in (F,G)
                       for (i,x),(j,y) in combinations(W,2)})
        samples=[min(slopes)-1]+slopes+[max(slopes)+1]
        Z=points(mul(f,g))
        delta=[]
        for s in samples:
            assert lognorm(Z,s)==lognorm(F,s)+lognorm(G,s)
            delta.append(lognorm(F,s)-a*lognorm(G,s))
        assert delta==sorted(delta) and delta[-1]==0
        assert (delta[0]<0)==bool(a%2)
        if a%2:
            assert max((y-x)/(t-s) for x,y,s,t in zip(delta,delta[1:],samples,samples[1:]))>=1
        count+=1
print("Gauss-norm polynomials with all slope breakpoints",count)
print("All finite checks passed. No asymptotic or geometric theorem is certified.")
