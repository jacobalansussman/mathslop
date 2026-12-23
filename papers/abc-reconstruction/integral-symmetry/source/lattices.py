"""Two independent computations of the orbit comparison. Python 3.10+, SymPy 1.14."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import prod
import json
from sympy import Matrix, eye, zeros, kronecker_product as kron, ZZ
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_decomp

A,B,C = range(3)
vectors = [Matrix([1,0]),Matrix([0,1]),Matrix([1,1])]
coeff = Matrix([[1,0,1],[0,1,0],[1,1,0],[1,-1,0]])


def tensor(items):
    it = iter(items)
    x = next(it)
    for v in it:
        x = kron(x,v)
    return x


@lru_cache(None)
def frame(w):
    return tensor(Matrix.hstack(vectors[i],vectors[j]) for i,j in w)


@lru_cache(None)
def common(*words):
    n = len(words[0])
    bases = []
    for site in zip(*words):
        a = sorted(set(site))
        if len(a)==1:
            a.append(B if a[0]==A else A)
        assert len(a)==2
        bases.append(tuple(a))
    labels = [int(''.join(str(pair.index(x)) for x,pair in zip(w,bases)),2)
              for w in words]
    take = [i for i in range(2**n)
            if all(2*(i^w).bit_count()<n for w in labels)]
    return frame(tuple(bases))[:,take]


def orbit(m,b,c):
    for a,x,y in permutations([A,B,C]):
        for i,j in product(range(2),repeat=2):
            yield tuple((d,)*m+(i^s,)*b+(j^t,)*c
                        for d,s,t in ((a,0,0),(a,1,1),(x,0,1),(y,1,0)))


def pivots(H,p):
    rows = [[int(x)%p for x in row] for row in H.tolist()]
    k=0
    out=[]
    for j in range(H.cols):
        z = next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if z is None:
            continue
        rows[k],rows[z]=rows[z],rows[k]
        rows[k]=[v*pow(rows[k][j],-1,p)%p for v in rows[k]]
        for i,r in enumerate(rows):
            if i!=k and r[j]:
                rows[i]=[(v-r[j]*w)%p for v,w in zip(r,rows[k])]
        out.append(j)
        k+=1
    return out,rows[:k]


def rank(H,p):
    return len(pivots(H,p)[0])


def basis(H,p):
    # Full lattice of x with Hx = 0 modulo p.
    piv,R=pivots(H,p)
    L=eye(H.cols)
    for j,row in zip(piv,R):
        L[j,j]=p
        for i in range(H.cols):
            if i not in piv:
                L[j,i]=-row[i]
    assert (H*L).applyfunc(lambda x:int(x)%p).is_zero_matrix
    return L


def dual(n,d):
    return kron(tensor([Matrix([[0,1],[-1,0]])]*n),eye(d))


def formula(words,H,p,d=1):
    # Independent covolume change in the theorem.
    def cost(U):
        return rank(H*kron(U,eye(d)),p)
    X,Y,Z,T=words
    K=Matrix.hstack(common(X,Y,Z),common(X,Y,T))
    # K3 is the perpendicular of K2 under the tensor pairing.
    annihilator=kron(K,eye(d)).T*dual(len(X),d)
    k3cost=rank(H.col_join(annihilator),p)-annihilator.rows
    return (sum(cost(common(w)) for w in words)
            -cost(K)-k3cost-rank(H,p))


def direct(words,L,d=1):
    # In the chosen lattice, project to each initial quotient using
    # self-annihilation. Convert the projected lattice to a basis by HNF.
    J=dual(len(words[0]),d)
    maps=[]
    for w in words:
        M=kron(common(w),eye(d)).T*J*L
        Q=hermite_normal_form(M).inv()*M
        assert all(v.is_Integer for v in Q)
        maps.append(Q)
    cols=[Matrix.vstack(*(coeff[j,i]*maps[j] for j in range(4)))
          for i in range(3)]
    # Recompute the free quotient after each step by Smith decomposition.
    indices=[]
    while cols:
        D,S,T=smith_normal_decomp(cols.pop(0),domain=ZZ)
        vals=[abs(int(z)) for z in D.diagonal() if z]
        indices.append(prod(vals))
        cols=[(S*M)[len(vals):,:] for M in cols]
    assert D.rows==len(vals)
    return indices


def repair():
    # m=3, b=c=1. On each equal-control word require that the two
    # components in the B,C decomposition separately have even B^3
    # coefficient in A,B coordinates. No other sector is modified.
    T=frame(((B,C),)*3)
    H=zeros(4,32)
    for j in (0,1):
        for side in (0,1):
            line=Matrix([[int((k.bit_count()>=2)==bool(side)) for k in range(8)]])*T.inv()
            for i,x in enumerate(line):
                H[2*j+side,4*i+3*j]=x
    assert rank(H,2)==4
    return H


def redistribution():
    H=repair()
    L=basis(H,2)
    orbits=list(orbit(3,1,1))
    natural=direct(orbits[0],eye(32))
    assert prod(natural)==64
    costs=[]
    for w in orbits:
        path=direct(w,L)
        exponent=formula(w,H,2)
        assert prod(path)==2**(6+exponent)
        costs.append(prod(path))
    assert costs[0]==16 and prod(costs)>=64**24
    return dict(paths=len(costs),standard=natural,adapted_first=costs[0],
                index_histogram=dict(sorted(Counter(costs).items())),
                total_excess_bits=sum(t.bit_length()-1-6 for t in costs))


def mixed():
    # Nonproduct, G-stable lattice on V tensor V* for n=3.
    H=Matrix([[int(i==j) for i in range(8) for j in range(8)]])
    p=5
    for site,g in product(range(3),(Matrix([[0,-1],[1,-1]]),Matrix([[0,1],[1,0]]))):
        t=tensor(g if i==site else eye(2) for i in range(3))
        assert H*kron(t,t.inv().T)==H
    w=next(orbit(1,1,1))
    assert prod(direct(w,eye(8)))==1
    assert formula(w,H,p,8)==1
    vals=direct(w,basis(H,p),8)
    assert prod(vals)==5
    return dict(prime=5,sites=3,multiplicity=8,generators=6,indices=vals)


if __name__=='__main__':
    print(json.dumps(dict(orbit=redistribution(),trace=mixed()),indent=2))
