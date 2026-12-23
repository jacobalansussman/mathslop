"""Small p-adic comparisons by direct integer normal forms. Requires SymPy 1.14."""
from itertools import permutations, product
from math import prod
from random import Random
import json
from sympy import Matrix, eye, diag, ZZ, kronecker_product as kron
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_decomp


def tens(items):
    seq=iter(items)
    result=next(seq)
    for y in seq:
        result=kron(result,y)
    return result


vecs = [Matrix([1,0]), Matrix([0,1]), Matrix([1,1])]
plane = Matrix([[0,1],[-1,0]])
columns=Matrix([[1,0,1],[0,1,0],[1,1,0],[1,-1,0]])


def majority(word):
    bases = (Matrix.hstack(vecs[i],vecs[int(i==0)]) for i in word)
    return tens(bases)[:,[i for i in range(2**len(word))
                           if 2*i.bit_count()<len(word)]]


def valuation(z):
    a=abs(int(z))
    assert a
    return (a&-a).bit_length()-1


def path(planes,L,J):
    # Each initial plane is its own annihilator. Its dual pairing matrix
    # defines the quotient after using a basis of the image lattice.
    Q=[]
    for P in planes:
        m=P.T*J*L
        q=hermite_normal_form(m).inv()*m
        assert all(v.is_Integer for v in q)
        Q.append(q)
    maps=[Matrix.vstack(*(columns[i,j]*Q[i] for i in range(4))) for j in range(3)]
    lengths=[]
    while maps:
        M=maps.pop(0)
        D,S,_=smith_normal_decomp(M,domain=ZZ)
        vals=[valuation(z) for z in D.diagonal() if z]
        lengths.append((sum(vals),max(vals,default=0)))
        maps=[(S*other)[len(vals):,:] for other in maps]
    assert D.rows==len(vals)
    return lengths


def words(n):
    for a,b,c in permutations(range(3)):
        for i,j in product(range(2),repeat=2):
            yield [(x,)*(n-2)+(i^s,j^t)
                   for x,s,t in [(a,0,0),(a,1,1),(b,0,1),(c,1,0)]]


def case(n,seed,all_paths):
    rng=Random(seed)
    D=2**n
    J=tens([plane]*n)
    U=eye(D)
    for _ in range(D//2):
        i,j=rng.sample(range(D),2)
        U[:,i]=U[:,i]+rng.choice([-1,1])*U[:,j]
    exps=[rng.randrange(5) for _ in range(D)]
    exps[0],exps[-1]=0,4
    # L lies in the standard lattice and contains 2^4 times it.
    L=U*diag(*(2**v for v in exps))
    B=16*eye(D)
    assert all(v.is_Integer for v in L.inv()*B)
    # Add a two-dimensional quotient. L is exactly the restricted lattice.
    full=diag(L,eye(2))
    full[:D,D:]=Matrix(D,2,[rng.randrange(-1,2) for _ in range(2*D)])
    subset=list(words(n))
    if not all_paths:subset=subset[:1]
    count=0
    largest_drop=0
    totals=[]
    for j,word in enumerate(subset):
        P=list(map(majority,word))
        ref=path(P,eye(D),J)
        b=sum(v[0] for v in ref)
        large=[diag(x,vecs[y]) for x,y in zip(P,[0,0,1,2])]
        outer=path(large,full,diag(J,plane))
        for h in (1,2,4):
            cut=U*diag(*(2**max(v,4-h) for v in exps))
            tail=sum(v<4-h for v in exps)
            inner=path(P,cut,J)
            for i,((x,e),(y,_)) in enumerate(zip(inner,outer),1):
                assert e<=b+h
                assert y>=x-(b+h)*((4+i)*2+5*tail)
                count+=1
            if h==4:
                drop=sum(x[0] for x in inner)-sum(y[0] for y in outer)
                largest_drop=max(largest_drop,drop)
            if j==0:
                totals.append(dict(h=h,tail=tail,
                    clipped=[v[0] for v in inner],ambient=[v[0] for v in outer]))
    K=sum(4-v for v in exps)
    assert sum(2**j*sum(v<4-2**j for v in exps) for j in range(5))<=2*K
    return dict(n=n,seed=seed,paths=len(subset),step_tests=count,
                reference_length=b,product_defect=K,
                largest_total_drop=largest_drop,first_path=totals)


if __name__=="__main__":
    print(json.dumps([case(3,41,True),case(5,73,False)],indent=2))
