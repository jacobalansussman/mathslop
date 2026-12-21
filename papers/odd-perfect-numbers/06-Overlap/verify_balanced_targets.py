"""Local checks for the balanced-target note. Standard Python 3, no external inputs."""
from fractions import Fraction as Q
from math import gcd,isqrt,prod

def check(ok):
    if not ok: raise ArithmeticError("failed")
def f(x,a):
    if x==1:return a+1
    return (x**(a+1)-1)//(x-1)
def primes(n):
    return [x for x in range(3,n+1,2) if all(x%i for i in range(3,isqrt(x)+1,2))]
C=2**50
check(max(16**5,54**2*8, Q(3,2)**7*36, 6**5*24**8,Q(3,2)**5*3**4)<C)
check(2*50+18<3*41)
check(8**41*20**44<10**96 and 8*20**2<10**16)
check(8**205*9**214<10**396 and 32*9**3<10**22)
check(Q(24,44)==Q(6,11) and Q(108,214)==Q(54,107))
check(2+Q(5,18)==Q(41,18))
delta=Q(1,1001)
check(Q(1,4)-10*delta>0)
check(Q(1,28)-10*delta>0)
check(Q(1,2)-22*delta>0)
check(12*Q(1,6)-Q(5,3)-26*delta>0 and Q(1,6)>2*delta)
check(Q(1,4)-Q(5,4)*delta>Q(1,5))
check(Q(3,4)+Q(2,7)>1+10*delta)
check(Q(1,3)+Q(1,2)+Q(2,7)>1)
for a in range(6,10002,2):
    t=(a-1)//3
    margin=Q(a,2)-2-t-2*(a+1)*delta
    if a<=10: margin+=Q(1,2)
    check(margin>0)
print('constant and exponent checks passed')
P=primes(1000)
lifts=tests=0
for r in P:
    for m in range(1,3*r):
        z=(1-r)*m
        if f(z,2)%r:continue
        j=f(m,2)//r
        check(f(m,2)%r==0 and (f(z,2)//r-j-m-2)%r==0)
        tests+=1
        if f(z,2)%r**3==0:
            check(4*m>=r)
            lifts+=1
print('lift tests',tests,'full cubic congruences',lifts)
# Include genuine solutions in all lift tests via Hensel lifting.
lifts=0
for r in P:
    if r%3!=1:continue
    for m0 in range(1,r):
        if f(m0,2)%r: continue
        m=m0
        for power in (r,r*r):
            z=m*(1-r)
            m+=power*((-f(z,2)//power)*pow((2*z+1)*(1-r),-1,r)%r)
        check(f((1-r)*m,2)%r**3==0 and 4*m>=r)
        lifts+=1
print('Hensel examples',lifts)
n=0
for p in P[:50]:
    for a in range(2,46,2):
        for t in range(2,a//2+1):
            if 3*t<a:continue
            L=a+1-2*t
            if L<t:continue
            for x in range(1,p):
                for sign in (+1,-1):
                    if sign==-1 and x==1:continue
                    check((p**L-x*x)%(x*p**t+sign)!=0)
                    n+=1
print('excluded congruence patterns',n)
# Direct domain check independent of the analytic assumptions.
def check_m(factors):
    m=prod(p**a for p,a in factors)
    s=prod(f(p,a) for p,a in factors)
    if s>=2*m or s%4==0:return (0,0)
    g=gcd(m,s)
    U,D=s//g,m//g
    n=twice=0
    for p,a in factors:
        if a!=2 or (D*U)%p==0:continue
        A=m//(p*p)
        E=s//f(p,2)//p**2
        check(E*D*f(p,2)==U*A)
        check(p**5<=C*(D*E)**9)
        check(p**82<8**41*(m*D)**18)
        n+=1
        if sum(f(r,b)%p==0 for r,b in factors)==2:twice+=1
    return n,twice
n=twice=0
for p in P[:30]:
    suppliers=[(r,b) for r in P[:70] for b in (1,2,4,5,6,8,10,12) if f(r,b)%p==0]
    for i,(r,b) in enumerate(suppliers):
        for t in [[],*[[z] for z in suppliers[:i] if z[0]!=r]]:
            N,T=check_m([(p,2),(r,b)]+t)
            n+=N
            twice+=T
check(n>twice>0)
print('actual deficient square targets',n,'with two suppliers',twice)
