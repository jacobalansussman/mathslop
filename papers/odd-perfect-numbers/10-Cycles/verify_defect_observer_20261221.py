"""Exact observer tests. Standard Python 3.10+. Run with assertions enabled."""
from fractions import Fraction as F
from math import comb, isqrt, prod, factorial
from itertools import product

if not __debug__:
    raise RuntimeError("Do not disable assertions")

M=1000003
assert all(M%i for i in range(2,isqrt(M)+1))

def red(x):
    return (x.numerator * pow(x.denominator,-1,M)) % M

def insert(table,v):
    v=list(v)
    for i in range(len(v)):
        p=v[i]
        if p:
            if i not in table:
                u=pow(p,-1,M)
                table[i]=[(x*u)%M for x in v]
                return table[i]
            v=[(a-p*b)%M for a,b in zip(v,table[i])]
    return None

def val(n,p):
    a=0
    while n%p==0:
        a+=1
        n//=p
    return a

def series(p,a,n):
    # F(z)=sum p^j exp(jz/a) / sigma(p^a), g(z)=z-log F(z).
    S=(p**(a+1)-1)//(p-1)
    f=[F(sum(p**j*j**k for j in range(a+1)),a**k*factorial(k)*S)
       for k in range(n+1)]
    # F'=F*(log F)'.
    L=[F(0)]
    for k in range(1,n+1):
        L.append(f[k]-sum((t*L[t]*f[k-t] for t in range(1,k)),F(0))/k)
    g=[F(int(k==1))-L[k] for k in range(n+1)]
    assert 0<g[1]<1 and g[2]<0
    return g

def pullbacks(data,n):
    s=len(data)
    p,a=zip(*data)
    sig=[(x**(t+1)-1)//(x-1) for x,t in data]
    full=prod(sig)==2*prod(x**t for x,t in data)
    # Reserve the external factor 2 at the odd donor in even controls.
    alloc=sig.copy()
    if full and 2 in p:
        assert p[0]==2 and alloc[1]%2==0
        alloc[1]//=2
    P=[[F(val(alloc[j],p[i]),a[i]) for j in range(s)] for i in range(s)]
    assert all(sum(row)<=1 for row in P)
    assert (all(sum(row)==1 for row in P)) == full
    g=[series(x,t,n) for x,t in data]
    J=[[P[i][j]-(1-g[j][1])*int(i==j) for i in range(s)] for j in range(s)]
    piv={}
    for row in J:
        insert(piv,list(map(red,row)))
    assert len(piv)==s  # certifies full rational rank for these examples
    basis=sorted((b for b in product(range(n+1),repeat=s) if 0<sum(b)<=n),key=sum)
    ix={b:i for i,b in enumerate(basis)}
    D=len(basis)
    assert D==comb(s+n,n)-1
    def mono(i,k=1):
        return tuple(k*int(j==i) for j in range(s))
    def mul(a,b):
        out={}
        for x,v in a.items():
            for y,w in b.items():
                z=tuple(r+t for r,t in zip(x,y))
                if sum(z)<=n:
                    out[z]=(out.get(z,0)+v*w)%M
        return {x:v for x,v in out.items() if v}
    H=[0]*D
    operators=[]
    for j in range(s):
        # T_j replaces z_j by g_j(z_j)+sum_i P_ij z_i.
        phi={mono(j,k):red(g[j][k]) for k in range(1,n+1)}
        for b,v in phi.items():
            H[ix[b]]=v
        for i in range(s):
            if P[i][j]:
                phi[mono(i)]=red(P[i][j])
        powers=[{(0,)*s:1}]
        for k in range(n):
            powers.append(mul(powers[-1],phi))
        cols=[]
        for b in basis:
            rest=tuple(x if i!=j else 0 for i,x in enumerate(b))
            col=mul({rest:1},powers[b[j]])
            cols.append([(ix[x],v) for x,v in col.items()])
        operators.append(cols)
    def image(A,v):
        out=[0]*D
        for a,col in zip(v,A):
            if a:
                for b,c in col:
                    out[b]+=a*c
        return [x%M for x in out]
    table={}
    todo=[insert(table,H)]
    growth=[]
    while todo:
        growth.append(len(table))
        nxt=[]
        for v in todo:
            for op in operators:
                q=insert(table,image(op,v))
                if q is not None:
                    nxt.append(q)
        todo=nxt
    assert len(table)==D
    # Independent check of the spectral filter in Section 4.
    u=red(g[0][1])
    def factor(v,r):
        return [(x-r*y)%M for x,y in zip(image(operators[0],v),v)]
    v=factor(H,1)
    for _ in range(n-1):
        v=factor(v,u)
    for j in range(2,n+1):
        for _ in range(n):
            v=factor(v,pow(u,j,M))
    assert any(v) and all(sum(b)==n or not x for b,x in zip(basis,v))
    print("m",prod(x**t for x,t in data),"degree",n,"rank",len(table),"by depth",growth)

for data in ([(2,1),(3,1)],[(2,2),(7,1)],[(2,4),(31,1)],[(3,2),(13,2),(61,2)]):
    for n in (2,3,4,5,6):
        pullbacks(data,n)

# First separating order of the two blocks in the earlier note.
d=F(5917,69741)
h0=F(-135390007093,37689641070669)
h1=F(-47375152789,37689641070669)
S={(F(1),F(0))}
for k in range(1,13):
    S={(d*x,d*y+h*x*x) for x,y in S for h in (h0,h1)}
    assert len(S)==2**k
    # substitution on z,z^2 has entries x,0,y,x^2 in column order
    T={}
    for x,y in S:
        insert(T,list(map(red,(x,y,0,x*x))))
    assert len(T)==2 and len(set(x for x,y in S))==1
print("routes at depth 12",len(S),"span 2")
print("All checks passed. Full modular rank here certifies full rational rank.")

