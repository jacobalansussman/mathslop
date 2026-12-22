"""Full-union coefficient blocks, exact ranks, and the separating central coefficient."""
from itertools import combinations,product
from math import comb
from symmetry import check
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ
import json

def weak(total,n):
    if n==1:
        yield (total,)
    else:
        for v in range(total+1):
            for a in weak(total-v,n-1):
                yield (v,)+a
def columns(k,l):
    n=2*k-l;ids=set(range(n))
    for I in combinations(range(n),l):
        available=sorted(ids-set(I))
        for P in combinations(available,k-l):
            if not P or P[0]==available[0]:yield I,P
def rank(k,l,p):
    n=2*k-l
    parts=list(columns(k,l));width=len(parts)
    if n>2*p:return [l,0,width,0]
    X={}
    for ri,b in enumerate(weak(2*p-n,n)):
        row={}
        for i,(I,P) in enumerate(parts):
            a=p-len(P)-sum(b[j] for j in P)
            B=l+sum(b[j] for j in I)
            if 0<=a<=B:row[i]=comb(B,a)
        X[ri]=row
    rank=DomainMatrix.from_dod(X,(len(X),width),ZZ).rank()
    return [l,len(X),width,rank]
def central(b,h):
    return sum((-1)**i*comb(2*h,i)*comb(2*b-2*h,b-i)
               for i in range(max(0,2*h-b),min(2*h,b)+1))
def tests():
    tot=0
    for b in range(51):
        for h in range(b+1):
            check((-1)**h*central(b,h)>0)
            tot+=1
    result=[]
    for k in [2,3,4]:
        for p in [(3*k+1)//2-1,(3*k+1)//2]:
            mat=[rank(k,l,p) for l in range(k+1)]
            check((all(r==c for l,m,c,r in mat))==(2*p>=3*k))
            result.append(dict(k=k,p=p,blocks=mat))
    return dict(ranks=result,central_coefficients=tot)
if __name__=='__main__':print(json.dumps(tests(),indent=2))
