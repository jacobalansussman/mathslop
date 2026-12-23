"""Finite cross-checks independent of the large-certificate computation.
Python 3.10+ and SymPy 1.14. All equalities here are exact.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod
from functools import lru_cache
import json
from sympy import ZZ, Matrix, eye, diag, kronecker_product
from sympy.matrices.normalforms import smith_normal_form

A,B,C = 'a','b','c'
frames = {A:eye(2),B:Matrix([[0,1],[1,0]]),C:Matrix([[1,0],[1,1]])}
columns = Matrix([[1,0,0],[0,1,0],[1,1,1],[1,-1,1]])


@lru_cache(None)
def flag(word,excess):
    """Use an adapted tensor basis, taking a strict majority with the given excess."""
    m=len(word)
    change=frames[word[0]]
    for letter in word[1:]:
        change=kronecker_product(change,frames[letter])
    return change[:,[i for i in range(2**m) if m-2*i.bit_count()+excess>0]]


def direct(words,excesses):
    """Smith factors of the actual prefix maps with the four initial spaces.
    A torsion-free first quotient makes the second prefix torsion exactly I_2.
    """
    d=2**len(words[0])
    init=diag(*(flag(w,t) for w,t in zip(words,excesses)))
    assert init.shape == (4*d,2*d)
    prefix=init
    check=[]
    for v in columns.columnspace():
        prefix=prefix.row_join(kronecker_product(v,eye(d)))
        D=smith_normal_form(prefix,domain=ZZ)
        fac=[abs(int(t)) for t in D.diagonal() if t]
        check.append((len(fac),prod(fac)))
    assert check[0]==(3*d,1) and check[2]==(4*d,1)
    return 4*d-check[1][0],check[1][1]


def f(m,k):
    return sum(comb(m,i) for i in range(max(0,min(m+1,k))))


def prediction(m,y,z):
    assert (m+y+z)%2==1
    r=f(m,(m+1-abs(y)-abs(z))//2)
    h=f(m,(m+1-abs(y+z))//2)
    index=F(2**r)
    if y*z>0:
        y,z=abs(y),abs(z)
        for j in range((m+1-y-z)//2):
            g=(m-1-y-z)//2-j
            index*=F(comb(g+y+z,y),comb(g+y,y))**comb(m,j)
    assert index.denominator==1
    return h-r,index.numerator


def sectors():
    count=0
    for m in (1,2,3,4,5):
        end = 4 if m<5 else 2
        for y,z in product(range(-end,end+1),repeat=2):
            if (m+y+z)%2==0:
                continue
            measured=direct([A*m,A*m,B*m,C*m],[y+z,-y-z,y-z,z-y])
            assert measured==prediction(m,y,z),(m,y,z,measured,prediction(m,y,z))
            count+=1
    return count


def whole():
    out=[]
    for m,b,c in [(1,1,1),(3,1,1),(1,2,2),(2,1,2),(1,1,3)]:
        # No sector decomposition on the direct side.
        words=[A*m+A*b+A*c,A*m+B*b+B*c,B*m+A*b+B*c,C*m+B*b+A*c]
        actual=direct(words,[0]*4)
        defect=0
        ind=1
        for i,j in product(range(b+1),range(c+1)):
            mult=comb(b,i)*comb(c,j)
            t,q=prediction(m,b-2*i,c-2*j)
            defect+=mult*t
            ind*=q**mult
        assert actual==(defect,ind)
        out.append(dict(blocks=[m,b,c],rank_gain_three=defect,middle_index=ind))
    return out


def determinant_tests():
    checks=0
    # Compare raw Boolean intervals with exact binomial products.
    for m in range(3,8):
        for y in range(1,m):
            for z in range(1,m-y+1):
                if (m+y+z)%2==0:
                    continue
                H=(m+1+y+z)//2
                L=(m+1-y+z)//2
                cols=[s for s in range(2**m) if L<=s.bit_count()<H]
                rows=[s for s in range(2**m) if m+1-H<=s.bit_count()<m+1-L]
                det=abs(int(Matrix([[int(t&s==t) for s in cols] for t in rows]).det(method="domain-ge")))
                q=f(m,m+1-H)
                assert det*(1<<q)==prediction(m,y,z)[1]
                checks+=1
    return checks


def powers():
    checks=0
    for a,b,c in product(range(1,9),repeat=3):
        number=F(1)
        for u in range(a):
            number*=F(factorial(u+b+c)*factorial(u), factorial(u+b)*factorial(u+c))
        assert number.denominator==1
        for q in range(2,17):
            total=sum((u+b+c)//q+u//q-(u+b)//q-(u+c)//q for u in range(a))
            assert total>=0
            checks+=1
    return checks


if __name__=='__main__':
    print(json.dumps(dict(sector_checks=sectors(),whole_tensor_checks=whole(),
        raw_incidence_determinants=determinant_tests(),floor_blocks=powers()),indent=2))
