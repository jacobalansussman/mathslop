"""Local and finite checks for Odd-perfect-collective-overlap.md. Python 3.10+.
No assumed height theorem is checked. Uses only integer and rational arithmetic.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd,prod

def check(ok):
    if not ok:
        raise ArithmeticError("failed check")

@lru_cache(None)
def factor(n):
    f={}
    p=2
    while p*p<=n:
        if n%p==0:
            a=0
            while n%p==0:
                n//=p
                a+=1
            f[p]=a
        p=3 if p==2 else p+2
    if n>1:
        f[n]=1
    return f

def F(p):return p*p+p+1
def sig(p,a):return (p**(a+1)-1)//(p-1)
def oddker(f):return prod(q for q,e in f.items() if e%2)
def floor_log2(n):return n.bit_length()-1

def check_deletions(A,fac,h,P):
    # Pair at a target once and for all. Track each deletion separately.
    lost=Counter()
    marked=Counter()
    distinct=1
    for q,a in A.items():
        j=min(a//2,h[q]//2)
        if not j:continue
        distinct*=q
        suppliers=[p for p in A if fac[p].get(q,0)%2]
        for i in range(j):
            triple=(q,*suppliers[2*i:2*i+2])
            check(len(set(triple))==3)
            for r in triple:
                lost[r]=lost.get(r,1)*q
                if not i:marked[r]=marked.get(r,1)*q
    check(prod(lost.values())==P**3)
    check(prod(marked.values())==distinct**3)
    for r in A:
        # Recompute the paired product after removing the full component r.
        j={q:min(a//2,(h[q]-fac[r].get(q,0)%2)//2)
           for q,a in A.items() if q!=r}
        new=prod(q**v for q,v in j.items())
        rad=prod(q for q,v in j.items() if v)
        check(new*lost.get(r,1)%P==0)
        check(rad*marked.get(r,1)%distinct==0)

def check_paths(parent,root,fac):
    check(len(parent)<=sum(f.get(3,0) for f in fac.values()))
    for q,p in parent.items():
        check(q%3==1 and fac[q].get(3)==1)
        union={p,q}|set(factor(p-1))|set(factor(q-1))|set(fac[p])|set(fac[q])
        check(prod(union)*q<=p*p*q*q*prod(fac[p])*prod(fac[q]))
    for a,b in [(1,3),(1,2),(2,3),(3,4),(9,10)]:
        groups={}
        for q,p in parent.items():
            if q**b>=p**a:continue
            r=q
            j=0
            while r in parent:
                j+=int(r**b<parent[r]**a)
                r=parent[r]
            check(j>0 and q**(b**j)<r**(a**j))
            groups[j]=groups.get(j,1)*q
        check(all(w*w<=2*root*root for w in groups.values()))

def check_one(A,show=False):
    n=prod(p**a for p,a in A.items())
    fs={p:sig(p,a) for p,a in A.items()}
    sig_n=prod(fs.values())
    if sig_n>2*n or sig_n%4==0:return None
    g=gcd(n,sig_n)
    U,D=sig_n//g,n//g
    lam=prod(p for p,a in A.items() if a%2)
    fac={p:factor(f) for p,f in fs.items()}
    K={p:oddker(f) for p,f in fac.items()}
    h=Counter(q for vals in fac.values() for q,v in vals.items() if v%2)
    P=prod(p**min(a//2,h[p]//2) for p,a in A.items())
    Z=2*prod(q for q in A if P%q==0 or D%q==0 or U%q==0)
    # Include outside primes even when all the occurrences are even.
    outside={q for f in fac.values() for q in f if q>2 and q not in A}
    Z*=prod(outside)
    check(Z==prod({2}|set(factor(D))|set(factor(U))|set(factor(P))) if n<10**12 else True)
    check_deletions(A,fac,h,P)
    check((lam*U*D*P*P)%prod(K.values())==0 and g%(P*P)==0)
    check(all((Z*lam)%v==0 for v in K.values()))
    if lam>1 and Z%lam:
        check(h[lam]==1)
    W=prod(f for p,f in fs.items() if A[p]!=2)
    parent={}
    for q,a in A.items():
        if a!=2 or Z%q==0:continue
        sources=[(p,f[q]) for p,f in fac.items() if q in f]
        check(len(sources)==1 and sources[0][1]==2)
        p=sources[0][0]
        if A[p]==2:
            check(p*p>2*q*q)
            parent[q]=p
    levels=Counter()
    children=Counter(parent.values())
    for q,a in A.items():
        if a!=2:continue
        r=q;depth=0
        while r in parent:
            check(parent[r]>r)
            r=parent[r]
            depth+=1
        levels[depth]=levels.get(depth,1)*q
    root=levels.get(0,1)
    check_paths(parent,root,fac)
    Y4=prod(p**a for p,a in A.items() if a>=4)
    T=2*Z*Y4
    v3=sum(f.get(3,0) for f in fac.values())
    check(lam<=2*T*T and root**2<=T**4 and 2*root**2<=T**5)
    check(n<=T**(8+5*min(v3,floor_log2(T**4))))
    check(Z*Z*W%(root*root)==0)
    for j,R in levels.items():
        check(R*R<=2*root*root)
        if j>0:
            lhs=prod(fs[q] for q in A if A[q]==2 and levels[j-1]%q==0)
            check(lhs%(R*R)==0)
    if max(A.values())<=2:
        check(2*lam<=3*Z*Z)
        check(max(p for p in A if A[p]==2) <= 2*Z if 2 in A.values() else True)
        # The integer exponent below is no larger than that in (1).
        check(n<=(2*Z)**(6+8*floor_log2(2*Z)))
    if show:print("example",A,"U,D,P,Z",U,D,P,Z,"pure arrows",parent)
    return len(parent),max(levels,default=0),max(children.values(),default=0),P>1

def constants():
    e=Q(1,1000)
    check(Q(1,2)-Q(5,2)*e>Q(2,5))
    check(Q(1,2)-Q(3,2)*3*e>Q(4,9))
    eta=Q(1,24)
    check(Q(1,2)-2*eta==Q(5,12))
    check((4*Q(5,2)+2)*Q(9,4)==27)
    for i in range(-24,25):
        if not i:continue
        s=Q(i,4)
        r=(s-3/s-2)/4
        check(16*F(r)==(s+3/s)**2)
        check((r==0)==(s in [3,-1]))
    # Numerical check of parity inequality and root extraction.
    count=0
    for a in range(17):
        for v in range(30):
            for h in range(v%2,v+1,2):
                j=min(a//2,h//2)
                check(h<=2*j+abs(v-a)+a%2)
                if v==a and j==0:check(h==a%2)
                count+=1
    print("local parity patterns",count)

if __name__=="__main__":
    constants()
    count=paired=edges=depth=fan=0
    for aa in product((0,1,2,4,5,6),repeat=6):
        A={p:a for p,a in zip([3,5,7,13,19,31],aa) if a}
        if not A or sum(a%2 for a in aa)>1:continue
        out=check_one(A)
        if out is None:continue
        count+=1
        e,d,f,b=out
        paired+=b
        edges+=e
        depth=max(d,depth)
        fan=max(f,fan)
    print("eligible",count,"with pairs",paired,"arrows",edges,"max depth",depth,"max children",fan)
    count=paired=edges=depth=fan=0
    for aa in product((0,2,4),(0,1,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)):
        A={p:a for p,a in zip([3,5,7,13,19,67,45589,686117],aa) if a}
        if not A:continue
        out=check_one(A)
        if out is None:continue
        count+=1
        e,d,f,b=out
        paired+=b
        edges+=e
        depth=max(d,depth)
        fan=max(f,fan)
    print("second grid eligible",count,"with pairs",paired,"arrows",edges,"max depth",depth,"max children",fan)
    # Prescribed chains use primes small enough to verify by trial division.
    for A in [[7,67,45589,3720275077],[7,67,13,686117]]:
        check(all(factor(p)=={p:1} for p in A))
        e,d,f,_=check_one({p:2 for p in A},True)
        check(e==3 and (d,f) in [(3,1),(2,2)])
        for p in A:
            for q in A:
                if F(p)%(q*q):continue
                c=F(p)//(q*q)
                check(4*c*q*q-3==(2*p+1)**2)
    print("all checks passed")
