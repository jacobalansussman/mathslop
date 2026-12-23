"""Check the central rank calculation in the top-plus-fixed model over Q."""
from itertools import product
from math import comb
from sympy import Matrix, eye, zeros, kronecker_product as kron
import json

# Columns in a reflection eigenbasis. The invariant form is diag(1,3).
R = Matrix([[-1,-3],[1,-1]])/2
assert R**3==eye(2) and R.det()==1
Q = Matrix([[1,0],[0,3]])
assert R.T*Q*R==Q


def tensor(A,n):
    M=Matrix([[1]])
    for j in range(n):
        M=kron(M,A)
    return M


def one_copy(n):
    # Level types 0 (absent), 1 (tilted), 2 (plain).
    D=2**n
    r=n//2
    C=comb(n-1,r)
    sizes=[comb(n,k) for k in range(n+1)]
    def size(v): return sum(s for k,s in enumerate(sizes) if v[k]==1)
    def rank(a,b):
        rows=[i for i,u in enumerate([a,b]) if u!=2]
        cols=[i for i,u in enumerate([a,b]) if u!=0]
        return (R-eye(2)).extract(rows,cols).rank()
    costs={(a,b):rank(a,b) for a,b in product(range(3),repeat=2)}
    assert all(c >= (a==1)+(b==1) for (a,b),c in costs.items())
    if n<=5:
        full=tensor(R,n)-eye(D)
        first=kron(R-eye(2),eye(D//2))
    dims=central=direct=survive=0
    for v in product(range(3),repeat=n+1):
        if sum(a*b for a,b in zip(v,sizes))!=D: continue
        dims+=1
        w=size(v)
        c_ok=(v[r]+v[r+1]==2 and costs[v[r],v[r+1]]==int(v[r]>0)+int(v[r+1]>0))
        edge=sum(comb(n-1,j)*costs[v[j],v[j+1]] for j in range(n))
        if n<=5:
            rows=[i for i in range(D) if v[i.bit_count()]!=2]
            cols=[i for i in range(D) if v[i.bit_count()]!=0]
            assert first.extract(rows,cols).to_DM().rank()==edge
            if full.extract(rows,cols).to_DM().rank()==len(cols):
                direct+=1
                assert c_ok
        if not c_ok: continue
        central+=1
        assert 4*n*(edge-C)>=(3*n-1)*w
        if D*edge==C*(D+w):
            assert w==0
            survive+=1
    assert survive==2
    result=dict(n=n,half_rank=dims,central_test=central,neighbor_survivors=survive)
    if n<=5: result["full_opposite_rank"]=direct
    return result


def wedge(n):
    r=n//2
    a=Matrix([0,1,-1,0])
    embed=kron(eye(2),tensor(a,r))
    assert tensor(R,n)*embed==embed*R
    return n


if __name__=="__main__":
    print(json.dumps(dict(flags=[one_copy(n) for n in (3,5,7,9)],
                          wedges=[wedge(n) for n in (3,5,7)]),indent=2))
