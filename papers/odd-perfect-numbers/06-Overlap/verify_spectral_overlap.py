"""Arithmetic checks only. No external theorems are checked here."""
from fractions import Fraction as F
from math import factorial, prod
from itertools import product

def check(x):
    if not x: raise ArithmeticError("verification failure")

def exp_upper(x,n=24):
    # From term n+1 onwards the successive ratios are at most x/(n+2).
    check(0 < x < n+2)
    return sum(x**i/factorial(i) for i in range(n+1))+x**(n+1)/factorial(n+1)/(1-x/(n+2))

# Pineda Montoya Thm B(a), second estimate, specialized to p^n-1.
t=F(1,4096)
check(F('2.5068')*t/(1-t)+2*t<F('.002'))
check(F('.5068')/F('5.5068')>F('.092'))
check(F('101.002')/F('5.5068')<F('18.35'))
s=F('.092')-F(1,20)
check(exp_upper(F('2.3'))<10)
check(s*22>1-F('.092') and s*192*F('2.3')>F('18.35'))
check(3**(426-22)>=10**192 and (10**8)**(46-22)>=10**192)
# Exponent of q in the product of simple parts is at most h.
# v=v_q(sigma(m)), a=v_q(m), h=# odd hits, z=# selected simple hits.
count=0
for a,v in product(range(26),repeat=2):
    for h in range(v%2,v+1,2):
        for z in range(h+1):
            pairs=min(z,h//2,a//2)
            check(z<=2*pairs+abs(v-a)+a%2)
            # Removing a source at an odd target if z>0 pays the parity term.
            check(z-int(a%2==1 and z>0)<=2*pairs+abs(v-a))
            count+=1
print("local patterns checked",count)
# Check the effective-abc substitution. Write K>=e and L>=10^6(k+1) log K.
e=F(1,10**5)
for multiplier,denominator in ((296,300),(392,400)):
    coefficient=F(multiplier,denominator)+(2*multiplier+30)*e
    # E <= 2eL + k log K. Delta <= eL + 2 log K.
    # All remaining constants bounded by (multiplier*(k+1)+260)*log K.
    check(coefficient+F(multiplier+260,10**6)<1)
print("effective cutoff and explicit exponents passed")
# Small checks on actual divisor sums. No huge powers are factored.
def sp(x):
    ans=1
    q=2
    while q*q<=x:
        v=0
        while x%q==0:
            x//=q
            v+=1
        if v==1:ans*=q
        q+=1
    return ans*x
ncheck=0
for p in [3,5,7,11,13,17,19,23,29,31,37,41,43,47]:
    for a in (2,4,6,8):
        f=sum(p**i for i in range(a+1))
        check(sp(p**(a+1)-1)<p*sp(f))
        ncheck+=1
print("simple-part division checks",ncheck)
