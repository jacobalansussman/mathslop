"""Independent integer checks for Expansion.tex. Python 3.9+, no packages."""
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

# Polynomials have their constant coefficient first.
def polyadd(f,g):
    z=[0]*max(len(f),len(g))
    for h in (f,g):
        for i,x in enumerate(h): z[i]+=x
    while len(z)>1 and not z[-1]: z.pop()
    return z

def neg(f): return [-c for c in f]
def pm(f,g):
    z=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g): z[i+j]+=x*y
    return z

q=[[0,1],[-1,1],[1,-1,1]]
p=[1]
for _ in range(7): p=pm(p,[0,-1,1])
q.append(polyadd([1],pm(p,q[2])))
projectors=[[1,-1],[0,1]]
for f in q[2:]:
    projectors=[pm(g,f) for g in projectors]+[polyadd([1],neg(f))]
assert max(map(len,projectors))<=20
offset=[0,1,2,4]
deg=[len(f)-1 for f in q]
assert deg==[1,1,2,16]

# Sparse integral matrices, with two coordinates per index for the data.
def unit(i,j,V=((1,0),(0,1))):
    return {(2*i+r,2*j+s):V[r][s] for r in range(2) for s in range(2) if V[r][s]}
def add(*aa):
    out={}
    for a in aa:
        for e,c in a.items(): out[e]=out.get(e,0)+c
    return {e:v for e,v in out.items() if v}
def scale(n,a): return {e:n*v for e,v in a.items() if n*v}
def mul(a,b):
    rows={}
    for (i,j),c in b.items(): rows.setdefault(i,[]).append((j,c))
    z={}
    for (i,k),c in a.items():
        for j,d in rows.get(k,[]): z[i,j]=z.get((i,j),0)+c*d
    return {e:v for e,v in z.items() if v}
def chain(*aa):
    a=aa[0]
    for b in aa[1:]: a=mul(a,b)
    return a

I=add(*(unit(i,i) for i in range(20)))
L={}
for a,n,f in zip(offset,deg,q):
    L=add(L,*(unit(a+i+1,a+i) for i in range(n-1)),
          *(scale(-f[i],unit(a+i,a+n-1)) for i in range(n)))
def ev(f,M=L,one=I):
    u={}
    for c in f[::-1]: u=add(mul(u,M),scale(c,one))
    return u
Q=list(map(ev,projectors))
for P,a,n in zip(Q,offset,deg):
    assert P==add(*(unit(i,i) for i in range(a,a+n)))
assert add(*Q)==I

# First covector times a suitable integer polynomial gives any covector.
vp=[]
for a,n,f in zip(offset,deg,q):
    basis=[[1]]+[None]*(n-1)
    if n>1:
        assert f[0]==1
        basis[n-1]=[0,-1]
        for k in range(n-1,1,-1):
            basis[k-1]=polyadd([0]+basis[k],[0,-f[k]])
    for j,g in enumerate(basis):
        assert mul(unit(0,a),ev(g))==unit(0,a+j)
        vp.append(ev(g))
pows=[I]
for i in range(15): pows.append(mul(L,pows[-1]))
block=[k for k,n in enumerate(deg) for i in range(n)]
edges={(0,1),(1,0),(0,2),(2,0),(1,2),(2,1),(0,3),(3,0)}
def walk(i,j,odd):
    for l in ([1,3] if odd else [2,4]):
        for mid in product(range(4),repeat=l-1):
            r=(i,*mid,j)
            if all(e in edges for e in zip(r,r[1:])): return r
    raise ValueError((i,j,odd))
walks={(i,j,False):walk(i,j,False) for i,j in product(range(4),repeat=2)}
walks.update({(1,j,True):walk(1,j,True) for j in range(4)})
assert len(walks)==20
print("Projectors",len(Q),"covectors",len(vp),"walks",len(walks))
def comm(a,b): return add(mul(a,b),scale(-1,mul(b,a)))
def factors(A,B):
    proj=[ev(f,add(A,B)) for f in projectors]
    return {(i,j):mul(proj[i],comm(A,proj[j])) for i in range(4) for j in range(4) if i!=j}
def decode(A,B):
    assert add(A,B)==L
    C=factors(A,B)
    paths={}
    for key,path in walks.items():
        paths[key]=chain(*(C[e] for e in zip(path,path[1:])))
    def E(i,j,odd=False):
        x,y=block[i],block[j]
        M=chain(pows[i-offset[x]],paths[x,y,odd],vp[j])
        z=-1 if odd and C[0,1]==scale(-1,unit(0,1)) else 1
        assert M==scale(z,unit(i,j))
        return M
    return [add(*(chain(E(i,4+j),C[3,1],E(1,i,True)) for i in range(20))) for j in range(16)]
rng=Random(250710709)
data=[[[rng.randint(-9,9) for _ in range(2)] for _ in range(2)] for j in range(16)]
assert comm(unit(0,0,data[0]),unit(0,0,data[1]))
A=add(*(unit(offset[i],offset[j]) for i,j in edges),*(unit(j+4,1,v) for j,v in enumerate(data)))
B=add(L,scale(-1,A))
for r in [0,7]:
    a=add(A,scale(r,I))
    b=add(B,scale(-r,I))
    for inputs in [(a,b),(b,a)]:
        assert decode(*inputs)==[add(*(unit(i,i,v) for i in range(20))) for v in data]
print("Recovered all 16 noncommuting payloads in both orders and at both central shifts")
for trial in range(5):
    a,b=[{(i,j):rng.randrange(4) for i,j in product(range(4),repeat=2)} for _ in range(2)]
    ident={(i,i):1 for i in range(4)}
    a1=[ev(f,add(a,b),ident) for f in projectors]
    for i,j in product(range(4),repeat=2):
        assert not mul(a1[i],comm(add(a,b),a1[j]))
        assert mul(a1[i],comm(a,a1[j]))==scale(-1,mul(a1[i],comm(b,a1[j])))
print("Commutator antisymmetry tested off the projector locus")

# Exact integer coefficient vectors. Independent variables for 1, g, start
# and each pad. The equations therefore hold also with matrix substitutions.
def vec(i): return [int(j==i) for j in range(32)]
def plus(*vv): return [sum(t) for t in zip(*vv)]
def minus(a,b): return plus(a,neg(b))
m=31
labels=[None]*(2*m)
for j,x in [(2,0),(8,1),(15,0),(21,1)]: labels[j]=vec(x);labels[j+m]=vec(-1)
idx=3
for j in range(m):
    if labels[j] is None:
        labels[j]=labels[j+m]=vec(idx)
        idx+=1
left=[]
cur=vec(2)
for j,c in enumerate(labels):
    if j%2==0:
        left.append(cur);cur=minus(cur,c)
    else:
        cur=plus(cur,c);left.append(cur)
assert cur==vec(2)
r=[minus(left[j],left[j+m]) for j in range(m)]
d2,d8=minus(r[2],labels[2]),minus(r[8],labels[8])
g=minus(r[3],d2)
assert g==labels[3]
for j in range(3,7):
    delta=minus(r[j+1],r[j])
    g=plus(g,neg(delta) if j%2 else delta)
    assert g==labels[j+1]
assert plus(g,neg(d8),r[7])==vec(1)
assert all(labels[j]!=labels[(j+1)%(2*m)] for j in range(2*m))
print("Opposite-edge recovery exact over the integers, cycle length",2*m)
cc=2*19*4+2*2+19*4
# Q_i[A,Q_j] costs 76 + 2*(2+76).
assert cc==232
mu=4*cc+30*4
payload=20*(2*mu+cc)
assert (mu,payload,14*payload,14*payload*56)==(1048,46560,651840,36503040)
print("Costs",cc,mu,payload,14*payload,14*payload*56)
