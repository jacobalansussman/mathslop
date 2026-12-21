"""Python 3.10+, exact arithmetic. Run without -O."""
from math import isqrt, prod, gcd, lcm
from fractions import Fraction as F
from itertools import product
if not __debug__:
    raise RuntimeError("Assertions required")

def prime(x):
    return x>=2 and all(x%d for d in range(2,isqrt(x)+1))

def sigma(p,a):
    return (p**(a+1)-1)//(p-1)

def powers(p,lo,hi,C):
    x=p
    a=1
    while x<hi:
        if x*C>lo:
            yield x,sigma(p,a)
        a+=1
        x*=p

def proof():
    # Finite portion of the B^8 bound. B is the cycle product of missing slots.
    exceptions=[]
    count=0
    for B in range(3,256,2):
        bases=[p for p in range(3,B+1,2) if prime(p) and B%p==0]
        if len(bases)!=1:
            continue
        p=bases[0]
        for C in range(B+1,2*B+1):
            if C%4==0:
                continue
            g=C*(p-1)-B*p
            if g<=0:
                continue
            for q in range(3,8*B,2):
                if p==q or q*g>=2*C*(p-1) or not prime(q):
                    continue
                count+=1
                d=C*(p-1)*(q-1)-B*p*q
                if d<=0:
                    continue
                # allow equality in this upper bound, even though it is strict
                rmax=C*(p-1)*(q-1)//d
                hi=C*B*p*q*rmax
                if rmax>q and hi>B**8:
                    exceptions.append((B,C,p,q,rmax,hi))
    print("prefixes checked",count,"surviving envelopes",exceptions)
    assert exceptions==[(3,5,3,11,100,49500),(3,5,3,13,40,23400),
                        (3,5,3,17,22,16830),(3,5,3,19,20,17100)]
    tested=0
    for B,C,p,q,rmax,hi in exceptions:
        for r in range(q+1,rmax+1):
            if not prime(r) or r==p:
                continue
            lists=[list(powers(z,B**8,hi,C)) for z in (p,q,r)]
            for triple in product(*lists):
                tested+=1
                x,S=zip(*triple)
                assert B*prod(S)!=C*prod(x)
    print("enlarged box triples",tested,"abundancy matches 0")

def val(n,p):
    t=0
    while n%p==0:
        n//=p
        t+=1
    return t

def check_graph(data):
    p,a=zip(*data)
    V=range(len(p))
    x=[z**b for z,b in data]
    S=[sigma(z,b) for z,b in data]
    assert prod(S)<2*prod(x) and prod(S)%4
    P=[[F(0) for _ in V] for i in V]
    for i in V:
        left=a[i]
        for j in V:
            t=min(left,val(S[j],p[i]))
            P[i][j]=F(t,a[i])
            left-=t
    # Exact sign of a rational linear combination of log x_i.
    def nonneg(y):
        D=lcm(*(v.denominator for v in y))
        ex=[int(v*D) for v in y]
        return prod(z**max(0,e) for z,e in zip(x,ex))>=prod(z**max(0,-e) for z,e in zip(x,ex))
    def mul(A,B):
        return [[sum(A[i][k]*B[k][j] for k in V) for j in V] for i in V]
    W=P
    for k in range(2,7):
        W=mul(W,P)
        diag=[W[i][i] for i in V]
        mass=[F(0) for i in V]
        miss=[F(0) for i in V]
        rot=[F(0) for i in V]
        for w in product(V,repeat=k):
            links=list(zip(w,w[1:]+w[:1]))
            prob=prod(P[i][j] for i,j in links)
            if not prob:
                continue
            i,j=links[0]
            mass[i]+=prob
            miss[i]+=prob*(1-P[i][j])
            for u,v in links:
                rot[u]+=prob*(1-P[u][v])/k
        assert mass==diag and rot==miss
        assert all(miss[i]<=sum(P[i][j]*(1-diag[j]) for j in V) for i in V)
        if k==3:
            assert nonneg([24*miss[i]-mass[i] for i in V])
            assert nonneg([30-31*mass[i] for i in V])
            print(data,"diag(P^3)",list(map(str,mass)))
proof()
for m in ([(3,2),(13,2),(61,2)],[(3,4),(11,2),(7,2)],
          [(3,2),(7,2),(13,1)],[(3,2),(7,2),(13,2),(19,2)]):
    check_graph(m)
print("All assertions passed.")

