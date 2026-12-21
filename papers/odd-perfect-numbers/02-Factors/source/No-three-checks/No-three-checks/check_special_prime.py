#!/usr/bin/env python3
"""Exact finite arithmetic for Odd-perfect-special-prime.pdf.
Run with Python 3. Uses the standard library. No external data files.
The prime progression estimates and the large sieve are mathematical inputs.
"""
from array import array
from fractions import Fraction as Q
from functools import lru_cache

X = 4_000_000
D = 10**15                 # fixed point scale
U = 1000                   # scale of log grid and shifts

B = {3: 3605, 5: 3886}
K = {3: Q('3.209'), 5: Q('10.853')}
J = {3: Q('543.89'), 5: Q('280.18')}
C = {3: Q('0.24850'), 5: Q('0.12244')}
delta = Q(399, 200)
Y = 10**8
def require(ok, label):
    if not ok:
        raise ArithmeticError(label)

def up(n,d):
    return (n+d-1)//d

def ceilscale(z):
    return up(z.numerator*D, z.denominator)

def show(n):
    return '%d.%015d' % divmod(n,D)

def mantissa(n,m):
    # D times a lower bound for ln(n/m) on [1,2]. Powers of z lose
    # at most 9/8 units each, by contraction z^2<=1/9. Each term
    # loses <4 units. The tail is <1 unit. 100 units suffice in all.
    a,b = n-m,n+m
    t = D*a//b
    aa,bb = a*a,b*b
    s = 0
    for i in range(1,31,2):
        s += (2*t)//i
        t = t*aa//bb
    return s

L2 = mantissa(2,1)

def logs(n):
    k = n.bit_length()-1
    lo = k*L2+mantissa(n,1<<k)
    return lo,lo+100*(k+1)

def preliminary():
    require(2*D*9 < 31*3**31*8, 'log tail')
    require(69314*D < 100000*L2 and 10000*(L2+100)<6932*D,'ln 2')

    require(logs(X)[1]*100000<1520181*D,'log X')
    require((Q('2.052818')+max(2*Q('1.798158'),4*Q('1.412480')))/2000
            +Q('1.610')/X < Q('.005'),'theta, low')
    require(Q('.000213')+Q('.004560')+Q('1.610')/10**10<Q('.005'),'theta, high')
    require(50*Q('16.202')/X<Q('.001'),'prime sum tail')
def factors():
    # Largest prime divisor. The earlier implementation used least divisors.
    f = array('I',[0])*(X+1)
    for p in range(2,X+1):
        if f[p]==0:
            for k in range(p,X+1,p):
                f[k]=p
    return f

@lru_cache(None)
def power(x):
    """floor(D*(x/U)^(-199/200)); all final comparisons are exact."""
    t = D**200*U**199
    a = x**199
    y = int(D*(x/U)**(-.995))
    while y**200*a > t:
        y-=1
    while (y+1)**200*a <= t:
        y+=1
    require(y**200*a<=t<(y+1)**200*a, 'power bracketing')
    return y

def constants(j,f):
    b=Q(B[j],U)
    c=C[j]
    omit=8-j
    weights=array('Q',[0])*(X+1)
    weights[1]=D
    G=D
    I=L=gap=0
    # Check the denominator in short consecutive intervals by monotonicity.
    start=894
    tested=0
    for n in range(2,X+1):
        p=f[n]
        rho=0 if p==omit else 2 if p==j else j if p%j==1 else 1
        if p==n:
            lo,hi=logs(n)
            gap=max(gap,399*hi-200*L)
            L+=rho*lo//p
        m=n//p
        if m%p:
            weights[n]=rho*weights[m]//(p-rho)
        # Lower log(n/(n-1)) using the atanh series.
        r=2*n-1
        I+=2*G//r
        if n<=5000:
            t=r*r*r
            for a in (3,5,7,9,11):
                I+=2*G//(a*t)
                t*=r*r
        G+=weights[n]
        if n==start and n<X:
            length=1 if n<2000 else max(1,n//500)
            stop=min(X,n+length,10000 if n<10000 else X)
            mult=103 if n<10000 else 100
            # G(n)*mult/100 >= c (log(stop)+b)^delta
            # Round the argument up to a multiple of 1/100000.
            arg=up(logs(stop)[1]*100000,D)+100*B[j]
            require((G*mult*c.denominator)**200*100000**399 >=
                    (D*100*c.numerator)**200*arg**399,('short',j,n,stop))
            start=stop
            tested+=1
    gap=max(gap,399*logs(X)[1]-200*L+2*D)
    print('j',j,'gap <=',show(up(gap,200)),'I >=',show(I),
          'short intervals',tested,flush=True)
    require(start==X and gap<=200*D*b and I>=D*J[j],('inputs',j))
    require(((1+delta)*J[j]/c)**200>(Q('15.20181')+b)**599,'normalization')
    require((K[j]*c*omit)**200>2**399,'K')

def evaluate():
    bound=Q(0)
    # Contributions of zero hits and root hits start only at u>=Y.
    for j in (3,5):
        m=8-j
        require(Y>=25*m*894**2,'minimum level')
        lo,hi=logs(Y)
        a=(lo-logs(25*m)[1])*U//D+2*B[j]
        b=up((hi-logs(25*m)[0])*U,D)+2*B[j]
        end=up(2*logs(10000)[1]*U,D)+2*B[j]
        base=Q(26,25)*K[j]/(delta-1)
        full=base*Q(power(a)+1,D)
        short=base*Q(3,100)*Q(power(a)+1-power(end),D)
        subtract=K[j]*(1-Q(m,Y))*Q(power(b+U)*U,(b+U)*D)
        val=(full+short-subtract)/(1-Q(5,Y))+Q(2,5*m*Y)
        print('j',j,'start',a,b,'finish',end,'core <=',show(ceilscale(val)))
        bound+=val
    lower=Q(69314,100000)-Q(1,Y-1)-Q(1,Y)-bound
    print('core <=',show(ceilscale(bound)),'external >',show(int(lower*D)))
    require(lower>Q(272,10000),'reciprocal mass')
    require((272*Y//10000)*16==43520000,'decimal digits')

if __name__=='__main__':
    preliminary()
    evaluate()
    f=factors()
    for j in (3,5): constants(j,f)
    print('PASS: finite arithmetic only.')
