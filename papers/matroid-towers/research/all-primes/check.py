"""Integer checks for All-Primes.tex. Python 3.9+ with assertions enabled.
No incidence-existence, Higman embedding or matroid transfer check is claimed.
"""
from itertools import product
from collections import Counter
if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def plus(*parts):
    c=Counter()
    for part in parts: c.update(part)
    return {x:t for x,t in c.items() if t}
def scale(t,u):
    return {x:t*v for x,v in u.items() if t*v}

def check(l):
    # Elements of (C_l^2 x C_l) semidirect Hom(C_l^2,C_l).
    # Last two coordinates act on first three by a shear.
    pairs=list(product(range(l),repeat=2))
    def mul(x,y):
        a,b,c,u,v=x
        d,e,f,s,t=y
        return ((a+d)%l,(b+e)%l,(c+f+u*d+v*e)%l,(u+s)%l,(v+t)%l)
    def times(a,b):
        c=Counter()
        for x,r in a.items():
            for y,s in b.items(): c[mul(x,y)]+=r*s
        return {x:t for x,t in c.items() if t}
    def shear(i,j):
        return {(0,0,0,i%l,j%l):1}
    one=shear(0,0)
    den=l**3
    # All e and R quantities are scaled by den.
    zsum={(0,0,c,0,0):1 for c in range(l)}
    allsum={(a,b,c,0,0):1 for a,b in pairs for c in range(l)}
    E=plus(scale(den,one),scale(-l*l,zsum))
    R={k:plus(scale(l,{(a,b,(k[0]*a+k[1]*b)%l,0,0):1
                        for a,b in pairs}),scale(-1,allsum)) for k in pairs}
    R0=R[0,0]
    assert times(E,E)==scale(den,E)
    assert plus(*(R[k] for k in pairs))==E
    row={}
    col={}
    for i,j in pairs:
        U=shear(i,j)
        inv=shear(-i,-j)
        assert times(U,inv)==one
        assert times(times(U,R0),inv)==R[i,j]
        assert times(E,R[i,j])==scale(den,R[i,j])
        assert times(R[i,j],E)==scale(den,R[i,j])
        row[i,j]=times(U,R0)
        col[i,j]=times(R0,inv)
    # Translation invariance reduces distinct pairs to differences for large l.
    tested=0
    for k in pairs if l<=3 else [(0,0)]:
        for h in pairs:
            assert times(R[k],R[h])==(scale(den,R[k]) if k==h else {})
            assert times(times(col[k],E),row[h])==(scale(den**2,R0) if k==h else {})
            tested+=1
    # The reverse product gives e. This tests the sharp equality case r = L.
    assert plus(*(times(row[k],col[k]) for k in pairs))==scale(den,E)
    print("ell",l,"conjugates",len(pairs),"ordered block tests",tested,
          "abelian regular e rank",den-l*l,"abelian regular R rank",l-1)

for ell in (2,3,5): check(ell)

# Small degree-four incidence arithmetic over F_2. K5 has one edge for each
# pair, weight 1 at each vertex. Only the counting identities are used.
# The girth hypothesis fails and the vertex groups need not embed.
vertices=range(5)
edges=[(i,j) for i in vertices for j in vertices if i<j]
assert all(sum(i in f for f in edges)==4 for i in vertices)
assert all(len(f)%2==0 for f in edges) and len(vertices)%2==1
# Formal identity contributions for order-three edge generators.
weight=Counter()
for i in vertices:
    weight['identity']+=1
    for f in edges:
        if i in f:
            for a in (1,2): weight[f,a]+=1
assert {k for k,v in weight.items() if v%2}=={'identity'}
print("Formal cancellation checked on K5 with girth condition omitted")

# Check the word identity on genuinely noncommuting matrices at distinct
# characteristics. No global presentation or incidence relation is imposed.
def word(p,l):
    n=l+1
    def perm(seq):
        return [[int(seq[j]==i) for j in range(n)] for i in range(n)]
    def prod(A,B):
        return [[sum(x*y for x,y in zip(r,c))%p for c in zip(*B)] for r in A]
    def add(A,B,coeff=1):
        return [[(x+coeff*y)%p for x,y in zip(r,s)] for r,s in zip(A,B)]
    I=perm(list(range(n)))
    z=perm([*range(1,l),0,l])
    t=perm([l,*range(1,l),0])
    assert prod(t,t)==I and prod(t,z)!=prod(z,t)
    E=add(I,[[pow(l,-1,p) if i<l and j<l else int(i==j==l)
              for j in range(n)] for i in range(n)],-1)
    assert prod(E,E)==E
    a=prod(add(I,z,-1),E)
    assert a==add(I,z,-1)
    h=prod(prod(z,t),prod(z,t))
    assert h!=I
    assert add(I,h,-1)==add(a,prod(prod(z,t),prod(a,t)))
for p,l in [(2,3),(3,5),(5,19),(7,13),(11,43)]: word(p,l)
print("Two-term word identity checked in characteristics 2, 3, 5, 7, 11")
