"""Exact checks accompanying Prime networks and the cost of shared residues.
Python 3.10+ standard library. Run without -O. No factoring of unknown inputs.
The finite checks in Sections 2 and 3 are exhaustive. The encoding examples
are regression tests, not substitutes for the general polynomial proof.
"""
from math import prod, isqrt, comb, lcm
from fractions import Fraction as F
from itertools import product
from collections import Counter
if not __debug__:
    raise SystemExit("run without -O")
CAP = 3**9
def primes(end):
    return [p for p in range(3,end+1,2)
            if all(p%d for d in range(3,isqrt(p)+1,2))]
def rep(p,n):return (p**n-1)//(p-1)
def abundance(a):
    return prod(F(rep(p,n+1),p**n) for p,n in a.items())
def square(x):return isqrt(x)**2==x
def q_square(x,q):return x%q==0 and square(x//q)
def profiles(m,lo=3,budget=CAP):
    # Any remaining m pairs cost at least q**m if q is their least target.
    if not m:
        yield ()
        return
    for q in P:
        if q<lo:continue
        if q**m>budget:break
        for count in range(1,m+1):
            cost=q**(2*count-1)
            if cost>budget:break
            for other in profiles(m-count,q+2,budget//cost):
                yield ((q,count),)+other
def B(prof):return prod(q**(2*r-1) for q,r in prof)
def odd_hits_filter():
    assert abundance({3:2,5:1,7:2})==F(494,245)>2
    assert abundance({3:4,5:2,11:2})==F(4123,2025)>2
    assert abundance({3:4,7:2,11:2,19:2})==F(127,63)>2
    assert rep(3,5)==11**2 and rep(11,3)==7*19
    assert not list(profiles(6))
    four=list(profiles(4)); five=list(profiles(5))
    assert min(map(B,four))==945
    assert max(q for b in four for q,_ in b)==181
    # If 3^4 occurs, 11 has an incoming 2 and total at least 4.
    # Remove a pair if necessary, always retaining a pair at 11 if it exists.
    for b in four:
        z=dict(b)
        if (11 if 11 in z else 121)*B(b)<=CAP:
            assert {3,5,11}<=z.keys()
    allowed=sorted((B(b),b) for b in five
                   if abundance({q:2*r for q,r in b})<2)
    assert allowed==[(10935,((3,4),(5,1))), (15309,((3,4),(7,1))),
                     (18711,((3,3),(7,1),(11,1))), (19683,((3,5),))]
    assert all(3*c>CAP for c,_ in allowed)
    print("4-pair profiles:",len(four)," 5-pair profiles:",len(five))
    print("5-pair survivors:",allowed)
    assert pow(3,3,7)==6 and pow(3,2,5)==4 and pow(7,5,11)==10
    ps=[p for p in P if p%12==1][:10]
    upper=F(3,2)*F(13,12)*prod(F(p,p-1) for p in ps)
    assert ps==[13,37,61,73,97,109,157,181,193,229] and upper<F(1944,1000)
    print("single-target bound:",upper, float(upper))
def small_arrows():
    A=primes(187); free=[]; arrows=[]
    for p in A:
        for r in A:
            M=rep(p,r)//(r if (p-1)%r==0 else 1)
            if square(M):free.append((p,r))
            for q in A:
                if q_square(M,q):arrows.append((p,r,q))
    assert free==[(3,5)]
    assert arrows==[(3,3,13),(5,3,31),(7,3,19),(13,3,61),(19,3,127),
                    (67,3,31),(79,3,43)]
    for n in (15,25):
        u=rep(3,n)
        assert not square(u) and not any(q_square(u,q) for q in A)
    for p,r,q in arrows:
        assert r==3
        T=rep(p**3,3)//(3 if p%3==1 else 1)
        assert not square(T) and T%q!=0 and T%3!=0
    print("square exceptions:",free,"candidate arrows:",arrows)
    assert 3*13**5>CAP and 5*31**5>CAP and 5**7>CAP
def floor_log(D,p):
    n=0
    while p**(n+1)<=D:n+=1
    return n
def code_tests():
    tested=0
    for q in (3,5,7):
        for l in range(1,5):
            for widths in product(range(1,4),repeat=l):
                w=sorted(widths);a=sum(w)
                if q**a>7500:continue
                for D in sorted({1,q-1,q,q+1,q*q-1,q*q,q**(a-w[-1])}):
                    k=floor_log(D,q)
                    off=[min(k,sum(w[:i])) for i in range(l)]
                    image=Counter(tuple(comb(x,q**t)%q**b for b,t in zip(w,off))
                                  for x in range(q**a))
                    f=q**max(0,a-w[-1]-k)
                    assert len(image)*f==q**a and set(image.values())=={f}
                    tested+=1
    print("polynomial profiles tested:",tested)
    # Descartes's formal example, with the composite last base treated as a label.
    assert 22021==19**2*61
    s=[13,57,133,183,11011]
    assert s==[rep(p,3) for p in (3,7,11,13)]+[rep(22021,2)//2]
    n=(3*7*11*13)**2*22021
    assert prod(s)==n and n//lcm(*s)==5187
    print("Descartes control:",n,"overlap",n//lcm(*s))
    for h in range(1,10):
        expected=F(2*h,3)-F(3,2)+F(2,3)**h+F(1,2)*F(1,3)**h
        assert expected>=F(h-1,3)
    print("all checks passed")
if __name__=='__main__':
    P=primes(CAP)
    odd_hits_filter()
    small_arrows()
    code_tests()
