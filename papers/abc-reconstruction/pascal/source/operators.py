"""Exact generic ranks over F_p(t), and Specializations over F_p.
No large field is approximated by samples. Standard library only.
"""
from random import Random
from functools import lru_cache
from itertools import combinations, product
from descent import rank
import json


def add(a,b,p,scale=1):
    c=[0]*max(len(a),len(b))
    for i,x in enumerate(a):
        c[i]=x
    for i,x in enumerate(b):
        c[i]=(c[i]+scale*x)%p
    while c and not c[-1]:
        c.pop()
    return tuple(c)


def mul(a,b,p):
    w=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            w[i+j]=(w[i+j]+x*y)%p
    return add(w,(),p)


def generic(A,p):
    # Find the rank by exact signed expansions of minors.
    @lru_cache(None)
    def det(I,J):
        if not I:
            return (1,)
        h=()
        for i,j in enumerate(J):
            a=A[I[0]][j]
            if a:
                h=add(h,mul(a,det(I[1:],J[:i]+J[i+1:]),p),p,(-1)**i)
        return h
    for k in range(min(len(A),len(A[0])),0,-1):
        S=list(combinations(range(len(A)),k))
        T=list(combinations(range(len(A[0])),k))
        if any(det(I,J) for I in S for J in T):
            return k
    return 0


def pencil(p,q,r):
    # Multiplication by the missing root on q-dimensional companion blocks.
    A=[[() for j in range(r)] for i in range(r)]
    for a in range(0,r-q+1,q):
        for i in range(a,a+q-1):
            A[i+1][i]=(1,)
        A[a][a+q-1]=(0,)*q+(1,)
    for i in range(r):
        A[i][i]=add(A[i][i],(0,1),p,-1)
    return A


def test():
    rng=Random(471)
    sharp=0
    pencils=0
    for p,q in ((2,2),(2,4),(3,3),(5,5)):
        for r in range(1,8):
            A=pencil(p,q,r)
            assert generic(A,p)==r-r//q
            sharp+=1
            for _ in range(3):
                # Full matrix A(t^q) with a rank-k reference B.
                k=rng.randint(1,r)
                B=[[int(i==j and i<k) for j in range(r)] for i in range(r)]
                F=[[add((rng.randrange(p),)+(0,)*(q-1)+(rng.randrange(p),),
                        (0,B[i][j]),p,-1) for j in range(r)] for i in range(r)]
                assert generic(F,p)>=k-k//q
                pencils+=1
    return sharp,pencils


def subspaces():
    # G has column generators (I,F). Compare arbitrary U=(X,Y) over k(t^p).
    # rank(G+U)=r+rank(Y-FX), rank(dG)=rank(F prime).
    rng=Random(855)
    cases=0
    for p in (2,3,5):
        for r in (1,2,3):
            for m in range(1,2*r+1):
                for _ in range(3):
                    def make(i):
                        return add((rng.randrange(p),)+(0,)*(i-1)+(rng.randrange(p),),(),p)
                    X=[[make(p) for j in range(m)] for i in range(r)]
                    Y=[[make(p) for j in range(m)] for i in range(r)]
                    F=[[make(1) for j in range(r)] for i in range(r)]
                    diff=[[add([k*c for k,c in enumerate(v) if k],(),p) for v in row] for row in F]
                    Z=[row[:] for row in Y]
                    for i,j,k in product(range(r),range(m),range(r)):
                        Z[i][j]=add(Z[i][j],mul(F[i][k],X[k][j],p),p,-1)
                    dist=r+2*generic(Z,p)-generic(X+Y,p)
                    assert dist>=generic(diff,p)
                    cases+=1
    return cases


def samples():
    # For M=0 compare constant matrices with tI on the full prime field.
    # Count nullities using repeated eigenvalues and non-diagonal entries.
    cases=0
    equality=0
    for p in (2,3,5,7,11):
        for r in range(1,10):
            for shift in range(3):
                C=[[(int(i==j)*(i%p)+int(i==j+1)*shift)%p
                    for j in range(r)] for i in range(r)]
                total=sum(rank([[x-t*int(i==j) for j,x in enumerate(row)]
                                for i,row in enumerate(C)],p) for t in range(p))
                assert total>=r*(p-1)
                cases+=1
                equality+=int(total==r*(p-1))
    return dict(cases=cases,equality=equality)


def shift():
    # (1-aT)^(p^j)=1-a^(p^j)T^(p^j), in a truncated Toeplitz representation.
    from math import comb
    tested=0
    for p in (2,3,5):
        for j in (1,2):
            m=p**j
            for L in (m, m+1,2*m,3*m):
                B=[[comb(m,i-k)*(-1)**(i-k) if i>k else 0
                    for k in range(L)] for i in range(L)]
                assert rank(B,p)==max(0,L-m)
                tested+=1
    return tested


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions")
    sharp,random=test()
    print(json.dumps(dict(sharp_companions=sharp, random_pencils=random,
                          specializations=samples(),shift=shift(),subspaces=subspaces()),indent=2))
