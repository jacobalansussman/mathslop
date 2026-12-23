"""Exact small tests of the integral three-space argument. Needs SymPy 1.14."""
from itertools import combinations,product
from math import comb,prod
import json
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form
from checks import flag


def ballot(i,m):
    return all(p+1>=2*j for j,p in enumerate((p for p in range(m) if i>>p&1),1))


def matrix(rows,cols):
    return Matrix(len(rows),len(cols),lambda i,j:int((rows[i]&cols[j])==cols[j]))


def profile(A):
    D=smith_normal_form(A,domain=ZZ)
    vals=[abs(int(t)) for t in D.diagonal() if t]
    return len(vals),prod(vals)


def basis():
    checks=0
    for m in range(9):
        for k in range(m+1):
            rows=[i for i in range(1<<m) if i.bit_count()==k]
            cols=[i for i in range(1<<m) if i.bit_count()<=min(k,m-k) and ballot(i,m)]
            assert len(rows)==len(cols)
            assert abs(matrix(rows,cols).det(method='domain-ge'))==1
            checks+=1
    return checks


def intervals():
    checks=0
    for m in range(6):
        for l in range(m+1):
            for h in range(l,m+1):
                rows=[i for i in range(1<<m) if l<=i.bit_count()<=h]
                for t in range(m+1):
                    cols=[i for i in range(1<<m) if i.bit_count()<=t]
                    rank=0
                    for j in range(m//2+1):
                        count=comb(m,j)-(comb(m,j-1) if j else 0)
                        nr=max(0,min(h,m-j)-max(l,j)+1)
                        nc=max(0,min(t,m-j)-j+1)
                        rank+=count*min(nr,nc)
                    assert profile(matrix(rows,cols))==(rank,1)
                    checks+=1
    return checks


def triples():
    words=[''.join(w) for w in product('abc',repeat=3)]
    count=0
    for group in combinations(words,3):
        M=Matrix.hstack(*(flag(w,0) for w in group))
        assert profile(M)[1]==1
        count+=1
    return count


if __name__=='__main__':
    print(json.dumps(dict(ballot_bases=basis(),layer_intervals=intervals(),
                          triples_three_factors=triples()),indent=2))
