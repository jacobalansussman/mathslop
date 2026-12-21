"""Test of the arithmetic in Pell-transfers-2026-12-21.md.
Python 3.10+ standard library. No height bounds or Lean proofs are tested.
"""
from itertools import product
from math import gcd, prod
from functools import cache
from fractions import Fraction
from collections import Counter

def check(condition):
    if not condition:
        raise ValueError("arithmetic check failed")

@cache
def fac(z):
    n=z
    out={}
    d=2
    while d*d<=n:
        if n%d==0:
            a=0
            while n%d==0:
                a+=1
                n//=d
            out[d]=a
        d=3 if d==2 else d+2
    if n>1:
        out[n]=1
    check(prod(p**a for p,a in out.items())==z)
    return out

def F(x):return x*x+x+1
def sig(p,a):return (p**(a+1)-1)//(p-1)
def radical(n):return prod(fac(n))
def K(n):return prod(p for p,a in fac(n).items() if a%2)
def simple(n):return prod(p for p,a in fac(n).items() if a==1)
def delta(c):return 16*c*c+12*c+9

def fermat_check():
    count=0
    for p in [3,5,17,257,65537]:
        check(fac(p)=={p:1} and fac(p-1).keys()=={2})
        for a in range(2,22,2):
            for r in [3,5,17,257,65537]:
                check(sig(p,a)%r!=0)
                count+=1
    print("Fermat-base exclusions tested",count)

def local():
    n=0
    for m,b,f in product(range(20),range(20),range(2)):
        if m*b:continue
        e=1+(m%2 or b%2)
        most=1 if m else f*(1+(b>0))
        for r in range(most+1):
            check(2*(2*(e-1)+r)<=e*(2*f+2*(m>0)+(m%2)+2*(b>0)))
            n+=1
    print("local ramification and contact cases",n)
    # Verify the collision and noncollision contact upper bounds in residue fields.
    n=0
    for l in range(7,200):
        if l%3!=1 or fac(l)!={l:1}:continue
        for z in range(l):
            if F(z)%l:continue
            buckets={}
            for t in range(l):
                buckets.setdefault(t*t%l,[]).append(t)
            for s in range(l):
                roots=buckets.get((4*s*s*z*z-3)%l,[])
                if not roots:continue
                a1=(2*s*z+roots[0])%l
                a2=(2*s*z-roots[0])%l
                check(a1*a2%l==3)
                for u in (a1,a2):
                    check((u*u-4*s*z*u+3)%l==0)
                    if s:
                        y=(u*u+3)*pow(4*u*s,-1,l)%l
                        check(y==z)
                    else:check(a1!=a2)
                    n+=1
    print("finite-field boundary contacts",n)
    count=0
    for a in range(15):
        for v in range(18):
            for h in range(v%2,v+1,2):
                for t in range(h+1):
                    e=min(a//2,h//2,t)
                    check(t<=2*e+abs(a-v)+a%2)
                    if a==v==2 and h:check(h==2)
                    count+=1
    print("pair-cap cases",count)

# Pell states X+y*sqrt(12), X=2x+1.
def mul(a,b,l):
    x,y=a
    u,v=b
    return (x*u+12*y*v)%l,(x*v+y*u)%l

def state(j,l):
    z=(3,1)
    w=(7,2)
    while j:
        if j%2:z=mul(z,w,l)
        j//=2
        w=mul(w,w,l)
    return z

def lift():
    z=(1,0)
    for _ in range(16):z=mul(z,(7,2),961)
    check(z==(1,713) and state(10,31)==(24,5))
    j=10
    for k in range(1,65):
        l=31**k
        X,y=state(j,l)
        check(F(y)%l==0 and (X*X-12*y*y+3)%l==0)
        period=16*l//31
        vals=[F(state(j+t*period,31*l)[1])%(31*l)//l for t in range(31)]
        check(vals==[(vals[0]+27*t)%31 for t in range(31)])
        if k in [1,2,4,8,16,32,64]:print("Pell lift k",k,"index",j)
        j+=period*vals.index(0)
    X,y=3,1
    for i in range(101):
        x=(X-1)//2
        check(F(x)==3*y*y and y%2 and x%2==1-i%2)
        X,y=7*X+24*y,2*X+7*y
    print("Pell levels checked exactly",101)

def integer_transfers():
    # All x in [2,50000], composite y allowed. Test algebraic identities.
    count=primes=0
    best=None
    for x in range(2,50001):
        ys=[1]
        for p,a in fac(F(x)).items():
            if a>=2:
                ys=[y*p**e for e in range(a//2+1) for y in ys]
        for y in ys:
            if y==1:continue
            count+=1
            c=F(x)//(y*y)
            check((2*x+1)**2+3==4*c*y*y)
            check(K(c)==K(F(x)) and radical(c)**2<=c*K(c))
            check(delta(c)==(4*c+3)**2-12*c)
            if fac(x)=={x:1} and fac(y)=={y:1}:
                primes+=1
                waste=F(y)//radical(F(y))
                row=(Fraction(waste,K(c)**2*c*c),x,y,c,waste)
                if best is None or row>best:best=row
    print("square transfers through x=50000",count,"prime pairs",primes)
    print("largest finite ratio (waste / (K(c)^2 c^2)), x,y,c,waste",best)
    fac.cache_clear()

def graph(A,show=False):
    n=prod(p**a for p,a in A.items())
    f={p:sig(p,a) for p,a in A.items()}
    S=prod(f.values())
    if S>2*n or S%4==0 or n<=1:return
    g=gcd(n,S)
    D,U=n//g,S//g
    lam=prod(p for p,a in A.items() if a%2)
    Q=P=1
    V={p:fac(x) for p,x in f.items()}
    ns={p for p in A if A[p]!=2}
    for p in A:
        check(radical(f[p])**2<=f[p]*simple(f[p]))
    for q,a in A.items():
        h=sum(v.get(q,0)%2 for v in V.values())
        t=sum(V[p].get(q,0)==1 for p in ns)
        j=min(a//2,h//2)
        P*=q**j
        Q*=q**(j if a==2 else min(j,t))
    check(P%Q==0 and g%(Q*Q)==0)
    check((U*D*Q*Q*lam)%prod(simple(f[p]) for p in ns)==0)
    parent={}
    roots=1
    for q,a in A.items():
        if a!=2:continue
        if (D*Q)%q==0:
            roots*=q
            continue
        suppliers=[p for p in A if f[p]%(q*q)==0]
        check(suppliers)
        p=max(suppliers,key=lambda t:(t in ns,t))
        if p in ns:
            roots*=q
        else:
            parent[q]=p
            check(p>q)
    check((D*Q)**2*prod(f[p] for p in ns)%(roots*roots)==0)
    branch=1
    for p in set(A)-ns:
        children=sorted(q for q,r in parent.items() if r==p)
        branch*=prod(children[:-1])
        check(prod(children)**2<=p*p and F(p)%prod(children)**2==0)
    # Exact rational version of the sum using the defects on largest edges.
    # g_p=p/prod(children), internal product equals all bases / roots.
    C={p:prod(q for q,r in parent.items() if r==p) for p in set(A)-ns}
    base=prod(C)
    check(prod(C.values())*roots==base)
    defect=Fraction(1)
    for p in set(parent.values()):
        q=max(q for q in parent if parent[q]==p)
        check((F(q)//radical(F(q)))%C[q]==0)
        defect*=max(1,Fraction(C[q]*q**4*C[p]**4,p**8))
    check(base<=roots**10*branch**5*defect)
    if lam>2*D*Q and A[lam]==1:
        sup=[p for p in A if f[p]%lam==0]
        check(len(sup)==1)
        p=sup[0]
        d=f[p]//lam
        check((U*D*Q**2)%(prod(simple(f[t]) for t in ns if t!=p)*(simple(d) if p in ns else 1))==0)
        big=max([1]+[r**A[r] for r in ns if r not in (p,lam)])
        from math import isqrt
        T=max(2*D*Q, isqrt(2*big)+1,2*(A[p]+2))
        check(p<=2*T*T)
        t=fac(lam+1).get(p,0)
        u=p**(A[p]+1-t)
        v=((p-1)*d-1)//p**t
        w=(p-1)*d*(lam+1)//p**t
        check(u+v==w and v>0 and gcd(u,v)==1)
    if show:print("example",A,"P,Q",P,Q,"U,D",U,D,"arrows",parent,"side product",branch)
    return (P>Q,Q>1,bool(parent),branch>1)
def grids():
    total=Counter()
    for bases,options in [
        ([3,5,7,11,13,19],[(0,1,2,4,5,6)]*6),
        ([3,7,11,23,37,53,67,13,686117,45589],[(0,2,4)]*2+[(0,2)]*8),
    ]:
        for exps in product(*options):
            if sum(a%2 for a in exps)>1:continue
            a={p:e for p,e in zip(bases,exps) if e}
            t=graph(a)
            if t is None:continue
            total["eligible"]+=1
            for key,value in zip(["P>Q","Q>1","arrow","branch"],t):
                total[key]+=value
    print("grid totals, possible overlap",dict(total))
    for A in ({7:4,11:2,23:2,37:2,53:2},{686117:2,67:2,13:2,7:2},
              {7:2,67:2,45589:2,3720275077:2},{313:2,181:2}):
        check(all(fac(p)=={p:1} for p in A))
        check(graph(A,True) is not None)
if __name__=="__main__":
    fermat_check()
    local()
    lift()
    integer_transfers()
    grids()
    print("all finite tests passed")
