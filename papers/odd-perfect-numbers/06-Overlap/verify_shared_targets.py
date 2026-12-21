#!/usr/bin/env python3
"""Exact arithmetic for Odd-perfect-shared-targets.md. Python 3, no packages.
The long-range result uses saved sieve outputs, not regenerated here.
The shorter estimate ignores those outputs. All displays round outwards.
"""
from fractions import Fraction as F
from math import gcd, factorial

def check(ok):
    if not ok:
        raise ArithmeticError("failed comparison")

def upper(x):
    return f'{-((-x*10**12)//1)}/10^12'

def exp_bounds(x,n=120):
    check(n+2>x>0)
    low=sum(F(x**i,factorial(i)) for i in range(n+1))
    return low,low+F(x**(n+1),factorial(n+1))/(1-F(x,n+2))

def wheel(step,last,w,offset):
    scale=10**9
    take=[gcd(i,w)==1 for i in range(w)]*2
    check(last<w)
    weights=[0 if step*i+offset==0 else (scale-1)//(step*i+offset)+1
             for i in range(last+1)]
    # All cyclic translates. Dropping any restrictions at zero is safe.
    return max((sum(v for i,v in enumerate(weights) if take[s+i]),s)
               for s in range(w))

Y=10**8
T=360_000_000_000
A=99
# Polynomial/dyadic estimate uses 2^(-1/3)<4/5.
check(2*4**3>5**3)
log2_lower=2*sum(F(1,(2*k+1)*3**(2*k+1)) for k in range(7))
check(log2_lower-F(2,Y)-F(1,Y-1)>F('.69314'))
check(exp_bounds(7)[1]<1100)
# log(99/7)+1+1/198 < 3.655
L=F('3.655')
check(exp_bounds(L-1-F(1,198))[0]>F(A,7))
z=F(5*10**9)/exp_bounds(33)[0]
tail=120*z/(1-z)
check(0<z<1 and tail<F('.003'))
print('kernel tail <=',upper(tail))
for args,expected in [((6,550,5005,0),(822472382,4720)),
                      ((2,2750,15015,0),(2208811077,57)),
                      ((2,2750,15015,1),(2840068458,58))]:
    value=wheel(*args)
    print('wheel',args,value)
    check(value==expected)
B3=F('.823')+L
B5=F('2.209')+F(3,2)*L
C=F('2.841')+F(3,2)*L
# Translate the BT denominator q-1 to q even for q as small as Y+1.
check(F(822472382,10**9)+L*(1+F(1,Y))<B3)
check(F(2208811077,10**9)+F(3,2)*L*(1+F(1,Y))<B5)
check(F(2840068458,10**9)+F(3,2)*L*(1+F(1,Y))<C)
check(B3+1<C)
# Self-contained small count (requires only the stated mathematical inputs).
check((4*2_000_000+12)*C/Y+tail<F('.69314'))
print('without prior enumeration <=',upper((4*2_000_000+12)*C/Y+tail))

# Inputs from Special-prime-extended.zip, expected/squares.log and progressions.log
scale=180_000_000_000_000_000
n11=164607596
nother=183843953+183820182+183845075
s11=F(750867814735604,scale)
sother=F(865176352531182+864787260898439+864567655487256,scale)
sall=s11+sother+F(4614758636287725,scale)
check(s11<F('.004172') and sother<F('.014415') and sall<F('.044224'))
check(F(4*n11+2*nother,T)<F('.005'))
check(12*C/Y<F('.000002'))
H=4_100_000_000
check(H+n11+nother+2<5*10**9)
fixed=(F('.044224')+F('.003')+F('.000002')+F('.005')
       +4*B5*F('.004172')+2*B3*F('.014415'))
check(fixed<F('.309683'))
print('fixed subtotal <=',upper(fixed))
for h,margin in [(H,F('.004')),(4*10**9,F('.013'))]:
    cost=fixed+4*C*h/T
    print('budget',h,'upper',upper(cost))
    check(cost+margin<F('.69314'))
check(F('.013')*T==4_680_000_000)
# At most 3 losses per chosen target in a list of deletions.
check(3*(H+1)<125*(H+1-4*10**9))
# D/x < 1+1/(Y-1) < e^(1/(Y-1)).
E=2*10**9
check(F(E,Y-1)<21 and exp_bounds(21)[1]<10**10)
check(F(H+1-125-1,2)>E+4 and Y**4>10**30)
print('all checks passed')
