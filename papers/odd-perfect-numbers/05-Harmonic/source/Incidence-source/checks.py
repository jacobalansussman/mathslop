"""Reproduce the worked examples and finite tests with assertions enabled."""
from itertools import product, permutations
from math import gcd, prod
import sys
import sympy as sp
from incidence import (Z, accepts, blocks, det_mod_two_quotient, forced_cells, from_number, geom,
                       multiplication, solve, verify_matrices)
if not __debug__:
    sys.exit("Run with assertions enabled.")


def arithmetic(nmax=50000):
    tau=[0]*(nmax+1)
    sigma=[0]*(nmax+1)
    for i in range(1,nmax+1):
        for n in range(i,nmax+1,i):
            tau[n]+=1
            sigma[n]+=i
    harmonic=[]
    perfect=[]
    for n in range(2,nmax+1):
        x,a,c,M=from_number(n)
        assert prod(c)==sigma[n]//gcd(n,sigma[n])
        assert prod(e+1 for e in a)==tau[n]
        for i,p in enumerate(x):
            assert geom(p,a[i])==c[i]*prod(q**v for q,v in zip(x,M[i]))
        ok=(n*tau[n])%sigma[n]==0
        assert accepts(x,a,c,M,'harmonic')==ok
        assert accepts(x,a,c,M,'restricted')==(ok and n%2==1 and tau[n]%4==2)
        assert accepts(x,a,c,M,'perfect')==(sigma[n]==2*n)
        assert accepts(x,a,c,M,'odd-perfect')==(n%2==1 and sigma[n]==2*n)
        if ok:
            assert x in solve(a,c,M,'harmonic')
            harmonic.append(n)
        if sigma[n]==2*n:
            assert x in solve(a,c,M,'perfect')
            perfect.append(n)
    print("Direct checks from 2 through",nmax)
    print("Harmonic recovered:",harmonic)
    print("Perfect recovered:",perfect)
    for n in [140,548985177,26900273673,198585576189]:
        x,a,c,M=from_number(n)
        C=prod(c)
        t=prod(e+1 for e in a)
        assert C==int(sp.divisor_sigma(n))//gcd(n,int(sp.divisor_sigma(n)))
        assert (n==140)==accepts(x,a,c,M,'harmonic')
        print(n,"labels",x,"c",c,"U",C,"tau",t)
    # Greedy ties matter. Give the two copies of 2 in 140 to the last row.
    assert not accepts((2,5,7),(2,1,1),(1,6,2),((0,0,1),(0,0,0),(2,0,0)),'harmonic')
    assert not accepts((3,3),(2,2),(13,13),((0,0),(0,0)),'harmonic')
    assert not accepts((3,7,11,13,22021),(2,2,2,2,1),(1,1,1,1,2),((0,)*5,)*5,'odd-perfect')


def examples():
    _,a,c,M=from_number(28)
    A=multiplication(a,c,M)
    verify_matrices(a,c,M,A)
    assert A[0]==sp.Matrix([[0,2],[1,1]]) and A[1]==sp.Matrix([[3,4],[2,5]])
    print("28 matrices",*(X.tolist() for X in A))
    a,c,M=(1,2,2),(2,1,1),((0,1,1),(1,0,1),(0,1,0))
    A=multiplication(a,c,M)
    verify_matrices(a,c,M,A)
    f=Z**3-Z**2-Z-3
    assert sp.expand(A[2].charpoly(Z).as_expr()-(Z+1)*f)==0
    assert sp.discriminant(f,Z)==-304
    assert all(f.subs(Z,r)%5 for r in range(5))
    assert solve(a,c,M,'odd-perfect')==[]
    print("Rank four characteristic polynomial:",sp.factor(A[2].charpoly(Z).as_expr()))
    print("Cubic residues mod 5:",[int(f.subs(Z,r))%5 for r in range(5)])
    assert solve((1,1,1),(1,1,2),((0,1,1),(1,0,0),(0,0,0)),'harmonic')==[]
    try:
        multiplication((1,1),(1,1),((0,1),(1,0)))
    except ValueError as exc:
        assert 'resonant' in str(exc)
    else:
        raise AssertionError("did not reject resonance")


def small_tables():
    # Every strongly connected three-variable capacity diagram for a_i in {1,2}.
    counts=[0,0]
    sizes=0
    for a in product((1,2),repeat=3):
        choices=[]
        for j in range(3):
            choices.append([v for v in product(range(a[j]+1),repeat=3)
                            if v[j]==0 and sum(v)<=a[j]])
        for cols in product(*choices):
            M=tuple(zip(*cols))
            if len(list(blocks(M)))>1:
                continue
            balanced=tuple(map(sum,cols))==a
            c=(2,1,1) if balanced else (1,2,3)
            X=multiplication(a,c,M)
            verify_matrices(a,c,M,X)
            assert X==multiplication(a,c,M,reverse=True)
            assert all(v.is_Integer for T in X for v in T.todok().values())
            counts[int(balanced)]+=1
            sizes+=prod(a)
    for c in [(3,2),(5,1),(7,13)]:
        a=(2,3)
        M=((0,3),(2,0))
        X=multiplication(a,c,M)
        assert X==multiplication(a,c,M,reverse=True)
        verify_matrices(a,c,M,X)
    print("Strong three-variable blocks, deficient and full:",*counts)
    print("Sum of checked ranks:",sizes)
    print("Additional rational coefficient tests: 3")


def family(m=5,u=0,v=0,r=0):
    assert m>=5 and m%2==1 and min(u,v,r)>=0
    a,b=2+4*u,4+4*v
    d=(1,m+1+2*r)+(a,)*m+(b,)*m
    c=(2,)+(1,)*(2*m+1)
    N=2*m+2
    M=[[0]*N for _ in range(N)]
    M[1][0]=1
    M[0][1]=1+2*r
    f=[2,3,1]+[(i+1)%m for i in range(3,m)]
    assert sorted(f)==list(range(m))
    for i in range(m):
        M[0][2+m+i]=1
        M[2+i][1]=1
        M[2+i][2+m+i]=b-3
        M[2+i][2+m+f[i]]=2
        M[2+m+i][2+i]=a-1
        M[2+m+i][2+(i+1)%m]=1
    cells=[[0],[1],list(range(2,m+2)),list(range(m+2,N))]
    return d,c,tuple(map(tuple,M)),cells


def partitions(n):
    if n==0:
        yield []
        return
    for P in partitions(n-1):
        yield P+[[n-1]]
        for j in range(len(P)):
            yield P[:j]+[P[j]+[n-1]]+P[j+1:]


def search_test():
    # Compare the automatic partition to all 15 partitions for each of
    # the 4^4 one-successor-or-none diagrams and two exponent settings.
    checked=0
    for targets in product(*[[t for t in range(-1,4) if t!=i] for i in range(4)]):
        M=tuple(tuple(int(j==t) for j in range(4)) for t in targets)
        for a in [(4,)*4,(6,)*4]:
            c=(1,)*4
            cells=forced_cells(a,c,M)
            assert det_mod_two_quotient(a,c,M,cells)==1
            for P in partitions(4):
                try:
                    passes=det_mod_two_quotient(a,c,M,P)
                except ValueError as err:
                    assert str(err)=='not equitable'
                    continue
                if passes:
                    assert all(any(set(B)<=set(C) for C in cells) for B in P)
            checked+=1
    assert checked==512
    print("Automatic partition test:",checked,"patterns checked against every partition.")


def symmetry():
    count=0
    for m,u,v,r in product((5,7,9,11),range(3),range(3),range(2)):
        d,c,M,cells=family(m,u,v,r)
        assert tuple(map(sum,zip(*M)))==d and len(list(blocks(M)))==1
        assert forced_cells(d,c,M)==cells
        assert det_mod_two_quotient(d,c,M,cells)==1
        J=sp.Matrix(len(d),len(d),lambda i,j:(d[i]*(d[i]+1)//2 if i==j else 0)-c[i]*M[i][j])
        assert all(int(n)%2==0 for n in J*sp.Matrix([0,0]+[1]*(2*m)))
        count+=1
    d,c,M,cells=family()
    aut=0
    for s,t in product(permutations(range(5)),repeat=2):
        if all(M[2+i][7+j]==M[2+s[i]][7+t[j]] and M[7+j][2+i]==M[7+t[j]][2+s[i]]
               for i,j in product(range(5),repeat=2)):
            aut+=1
    assert aut==1
    print("Quotient tests:",count,"full Jacobian singular modulo 2 in all cases.")
    print("Base family automorphisms among 14400 cell permutations:",aut)


if __name__=='__main__':
    examples()
    symmetry()
    search_test()
    small_tables()
    arithmetic()
    print("Checks passed. No general nonexistence conclusion.")
