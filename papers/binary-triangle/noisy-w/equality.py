"""Necessary zero conditions for sharpness at the quintic construction.
Pure Python 3.9+. No numerical linear algebra or data files required.
"""
from collections import defaultdict, Counter
from itertools import permutations, product, combinations_with_replacement
from math import isqrt
from functools import lru_cache

def check(ok):
    if not ok:raise ValueError("check failed")

# Irreducibility over Q via reduction mod 31. Polynomial vectors in increasing order.
P=(-1215,162,2700,846,-525,80)
def rem(a,b):
    a=list(a)
    while len(a)>=len(b):
        f=a[-1]*pow(b[-1],-1,31)%31
        for i,r in enumerate(reversed(b)):a[-1-i]=(a[-1-i]-f*r)%31
        a.pop()
    while a and a[-1]==0:a.pop()
    return a
# No irreducible factor of degree one or two implies irreducible for a quintic.
check(P[-1]%31!=0)
for d in (1,2):
    for c in product(range(31),repeat=d):check(rem(P,c+(1,)))

L=10007
check(all(L%i for i in range(2,isqrt(L)+1)))
def inv(t):return pow(t,-1,L)
x=6975
d=619
check(sum(a*x**i for i,a in enumerate(P))%L==0)
p=(3-x)*inv(6)%L
u=(1-x)*inv(8*p)%L
w=(1-2*u)%L
M=(1-p-u)*inv(w)%L
H=((1-x)*inv(8)+x*inv(3))*inv(w)%L
a=(p+H)*inv(2*M)%L
check((a*a-H)%L==0 and (d*d-p+H)%L==0)
eta=(M-a)*inv(1-a-d)%L
masses=[[a,d,(1-a-d)%L]]*2+[[u,u,w*eta%L,w*eta%L,w*(1-2*eta)%L]]
sets=[range(len(z)) for z in masses]
check(all(sum(v)%L==1 for v in masses))
# Labels of Z are 01, 10, B-flag, C-flag and neither.
def edge(i,j,k,l):
    if i>j:return edge(j,i,l,k)
    if (i,j)==(0,1):return int(k==l and k<2)
    if l<2:return l if i==0 else 1-l
    return int(k==1 or (k==2 and l!=2+i))
def plane(i,j,I,J):
    return sum(edge(i,j,k,l)<<(3*s+t) for s,k in enumerate(I) for t,l in enumerate(J))
def points():
    for i,j,k in permutations(range(3)):
        for I,J in product(product(sets[i],repeat=3),product(sets[j],repeat=3)):
            r=plane(i,j,I,J)
            q=[0]*64
            active=set()
            for l,m in enumerate(masses[k]):
                c=sum(edge(i,k,h,l)<<z for z,h in enumerate(I))
                c+=sum(edge(j,k,h,l)<<(z+3) for z,h in enumerate(J))
                q[c]=(q[c]+m)%L
                active.add(c)
            yield r,active,tuple(q)
def rank(rows):
    basis={}
    for row in sorted(rows):
        y=list(row)
        for j in range(64):
            if y[j]==0:continue
            if j not in basis:
                z=inv(y[j])
                basis[j]=[t*z%L for t in y]
                break
            y=[(t-y[j]*b)%L for t,b in zip(y,basis[j])]
    return len(basis)

# Canonical triple of planes, taking all six source orders and all copy orders.
perms=list(permutations(range(3)))
@lru_cache(None)
def moved(r,p,q):
    return sum(((r>>(3*p[i]+q[j]))&1)<<(3*i+j) for i in range(3) for j in range(3))
def orbit(z):
    best=1<<27
    for i,j,k in perms:
        A,B,C=[plane(s,t,z[s],z[t]) for s,t in ((i,j),(i,k),(j,k))]
        for p,q in product(perms,repeat=2):
            r=moved(A,p,q)
            if best!=(1<<27) and r>best%512:continue
            for h in perms:
                val=r+512*moved(B,p,h)+512**2*moved(C,q,h)
                if (r,val)<(best%512,best) or best==1<<27:best=val
    return best
def main():
    rows=defaultdict(set)
    for r,active,q in points():
        for c in active:rows[r,c].add(q)
    hist=Counter(rank(q) for q in rows.values())
    print("Active (plane,pin) blocks",len(rows))
    print("Ranks modulo",L,sorted(hist.items()))
    print("Sum of rank lower bounds",sum(t*n for t,n in hist.items()))
    forms=set()
    for z in product(*(combinations_with_replacement(s,3) for s in sets)):
        forms.add(orbit(z))
    print("Array orbits with forced equality",len(forms))
if __name__=='__main__':main()
