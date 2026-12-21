"""Exact checks for Odd-perfect-forced-components.md. Python 3.9 or later."""
from pathlib import Path
from math import prod, isqrt
from fractions import Fraction as Q
if not __debug__:raise RuntimeError("enable assertions")
root=Path(__file__).resolve().parent

def primes():
    n=10**6
    s=bytearray([1])*(n+1)
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=bytes(1+(n-p*p)//p)
    P={i for i in range(2,n+1) if s[i]}
    start=len(P)
    with open(root/'orders.txt') as rows:
        for line in rows:
            p,a,*fac=map(int,line.split())
            assert p>n and p not in P and 1<a<p
            assert pow(a,p-1,p)==1
            r=p-1
            for q in fac:
                assert q in P and r%q==0 and pow(a,(p-1)//q,p)!=1
                while r%q==0:r//=q
            assert r==1
            P.add(p)
    print('Orders verified',len(P)-start,flush=True)
    return P

def hits(S,q):
    h=0
    for p in S:
        v=p*p+p+1
        while v%q==0:h+=1;v//=q
    return h

def tree(P):
    S={7}
    with open(root/'tree.txt') as rows:
        for line in rows:
            p,q=map(int,line.split())
            assert p in S and q not in S and q in P
            assert q%3==1 and (p*p+p+1)%q==0
            S.add(q)
    assert len(S)==147147 and 13 in S and min(S-{7})==13
    print('Tree vertices',len(S))
    T=sorted(S-{7,13})
    # Use downward fixed-point multiplication instead of a giant rational.
    B=10**16
    z=B
    for p in T:z+=z//p
    print('Squarefree ratio after removing 7 and 13, lower bound times 10^16',z)
    assert z>2018*B//1000
    V=[hits(S,q) for q in [7,13,19,31,37,43,61]]
    print('Incoming counts for 7,13,19,31,37,43,61',V)
    assert V[0]==61302 and 3**10-1<V[0]<=3**11-1==177146
    print('Smallest permitted exponent of 7',3**11-1)

def exp_bounds(t):
    t=Q(t)
    assert 0<t<=24
    x=s=Q(1)
    for i in range(1,101):
        x*=t/i
        s+=x
    return s,s+x

def analytic():
    # Bounds validated by an exp series through degree 100.
    def below(t,c):assert exp_bounds(t)[1]<c,(t,c)
    def above(t,c):assert exp_bounds(t)[0]>c,(t,c)
    below('11.8',147147)
    below('2.3',10)
    above('2.51',Q(9,2)*exp_bounds(1)[1])
    below('.693',2)
    above('1.96',Q(1,1)/Q('.142'))
    above(3,20)
    above(Q(10,3),Q(1)/Q(".036"))
    above('2.31',10)
    assert 147147>50**3
    rows=[
      (Q(1,3),20,500,6,'1','1.254','0'),
      (Q(1,2),18,3600,8,'.620','.848','.155'),
      (Q(5,9),18,6900,8,'.535','.742','.235'),
      (Q(3,5),18,11000,9,'.472','.665','.289'),
      (Q(5,8),18,15000,9,'.439','.625','.322'),
      (Q(2,3),18,25000,10,'.385','.560','.349')]
    for j,(a,t,b,L,M1,M2,c) in enumerate(rows):
        assert a<=Q(2,3)
        above(a*Q('11.8'),Q(b,10))
        below(L,b)
        if j:above(c,prod(Q(p,p-1) for p in [7,13,19,31,37][:j]))
        above(M1,Q(7,6)*t/(a*t+Q('2.3')))
        above(M2,Q(7,6)/a)
        d=isqrt(b)
        for M,v in [(Q(M1),Q('.142')),(Q(M2),Q('.036') if t==20 else Q('.05'))]:
            if j==0 and M==Q(M2):
                above(Q(20,3),750)
                below(8,7500)
                L,b,d=8,7500,85
            est=Q(c)+Q('.50228')*M+Q('.00456')/L+Q('5.4')/(d*L)+Q(1,b-1)+v
            print('j',j,'upper bound rounded up in millionths',1+10**6*est.numerator//est.denominator)
            assert est<Q('.693')
    assert Q('2.31')+Q(2,3)*Q('11.8')<Q('11.8')
    assert 1-Q('2.51')/Q('11.8')-Q(10,6*50)-Q(16*3,147147*11)>Q('.75')
    assert Q('.50228')+Q('1.8')/22<Q('.59')
    assert Q(1,4)/Q('5.9')>Q(1,24)
    print("Constant checks passed")
if __name__=='__main__':
    tree(primes())
    analytic()
