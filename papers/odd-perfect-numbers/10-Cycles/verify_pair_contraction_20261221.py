"""Recheck the finite rows and inequalities, then stress the universal argument.
Uses only Python 3.10+ standard library. All comparisons are exact.
"""
from math import isqrt, prod
from collections import Counter
from itertools import combinations
from fractions import Fraction as Q
assert __debug__
C=Q(24,25)
SCALE=10**12

def root(n, up=False):
    return Q(isqrt(n*SCALE**2)+int(up),SCALE)

def F(p): return p*p+p+1

def factors(n):
    d=Counter()
    i=2
    while i*i<=n:
        while n%i==0:
            d[i]+=1
            n//=i
        i+=1 if i==2 else 2
    if n>1: d[n]+=1
    return d

def W(p, up=False):
    if p==3: return Q(1,2)
    if p%3==1: return root(p,up)-2
    return p/C

def row(p):
    assert p%6==1 and p>1
    A=factors(F(p)//3)
    assert all(q%6==1 for q in A)
    cost=sum(m*min(1,Q(2*p+1,6*q))*W(q,True) for q,m in A.items())
    margin=C*W(p)-Q(1,4)-cost
    assert margin>0, (p,A,margin)
    return margin

def proof_constants():
    # The row target is > 1.66 X - 2.22 for X >= 4.
    assert C*root(3)>Q(166,100)
    assert C*Q(1,2)/(4*3)+2*C+Q(1,4)<Q(222,100)
    assert 3+Q(1,4*4**4)<Q(301,100)
    assert 1+1/root(3)<Q(158,100)
    assert (Q(166,100)-Q(158,100))*4>Q(22,100)
    assert (Q(166,100)-Q(14,10))*4>Q(22,100)
    assert root(7,True)-2<Q(65,100)
    assert Q(301,700)<Q(656,1000)**2
    assert Q(301,4900)<Q(25,100)**2
    assert ((Q(65,100)*2)/Q(4,10))**4 < Q(7**3*100,301)
    assert Q(3,2)**4<7
    assert all(F(p)%13 for p in range(7,39,6))
    for p in range(7,49,6):
        m=row(p)
        print('small B row',p,'margin exceeds',m.numerator*SCALE//m.denominator,'/ 10^12')
    print('constant and small row checks passed')

def independent(S):
    # Directly multiply the divisor sums and factor their product through
    # the union of local supports. No choice of supplier pairs is used.
    assert len(S)==len(set(S))
    Y=prod(F(p) for p in S)
    A=set(q for p in S for q in facts[p])
    left=0
    new=[]
    for q in A:
        while Y%(q*q)==0:
            left+=W(q,True)
            new.append(q)
            Y//=q*q
        if Y%q==0:Y//=q
    assert Y==1
    right=sum(W(p) for p in S)
    assert left < C*right
    return left/right,new

def tests():
    margins=[(row(p),p) for p in range(7,20001,6)]
    print('split rows tested including composites',len(margins),'least margin at',min(margins)[1])
    small=[3,5,7,11,13,17,19,23,31,37,43,61,67,79]
    best=Q(0)
    count=0
    for j in range(1,len(small)+1):
        for S in combinations(small,j):
            z,_=independent(S)
            count+=1
            if z>best:best=z; record=S
    print('nonempty subsets',count,'max upper ratio below',1+int(best*10**6),'/ 10^6 at',record)
    for kind,S in [('mixed and composite',list(range(3,1001,2))),
                   ('split',list(range(7,2001,6))),
                   ('repeated target',[7,13,19,31,37,43,61,67,79,109,163])]:
        z,J=independent(S)
        print(kind,'inputs',len(S),'pairs',len(J),'distinct outputs',len(set(J)),
              'upper ratio below',1+int(z*10**6),'/ 10^6')
    # Unweighted extension to arbitrary exponents fails with the same W.
    assert sum(3**j for j in range(5))==11**2 and W(11)>2*W(3)
    # A literal multiset version of the stated theorem fails.
    assert F(7)==3*19 and W(3)+W(19)>2*W(7,True)
    X,y=3,1
    for _ in range(40):
        X,y=7*X+24*y,2*X+7*y
        x=(X-1)//2
        assert F(x)==3*y*y
        if _%2==1:assert x%6==1
    print('two excluded extensions and 40 Pell steps checked')

def sig(p,a):return (p**(a+1)-1)//(p-1)
def residual_grid():
    from itertools import product
    count=0
    primes=[3,5,7,11,13,19]
    for aa in product([0,1,2,4,5,8],repeat=len(primes)):
        if not any(aa): continue
        data=[(p,a) for p,a in zip(primes,aa) if a]
        s=prod(sig(p,a) for p,a in data)
        if s%4==0:continue
        from math import gcd
        n=prod(p**a for p,a in data)
        D=n//gcd(n,s)
        B=prod(F(p) for p,a in data if (a+1)%3==0)
        assert s%B==0
        extra=D*(s//B)
        rhs=0
        for p,a in data:
            v=0
            while extra%p==0:
                extra//=p
                v+=1
            rhs+=W(p,True)*(v//2 if p%3==2 else v)
        lhs=sum(W(p)*(a//2-C*int((a+1)%3==0)) for p,a in data)
        assert lhs<=rhs
        count+=1
    print('mixed exponent grid',count,'residual inequalities checked')

if __name__=='__main__':
    proof_constants()
    facts={p:factors(F(p)) for p in range(3,2001,2)}
    tests()
    residual_grid()
