"""Exact numerical checks of the fifth-power reduction. No test assumes a perfect input."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

def check(ok):
    if not ok:
        raise ArithmeticError("comparison failed")

# If the smallest prime of the triple is >=5, its product is bounded
# by that for 5,7,11. With least 3 and next >=7 use 3,7,11.
# Otherwise treat 3,5, and a third prime >=17 by 3,5,17.
limit=F(255,128)
for triple in [(5,7,11),(3,7,11),(3,5,17)]:
    check(prod(F(p,p-1) for p in triple)<=limit)
check(limit*F(4097,4096)**9<2)
for t in [7,11,13]:
    triple=(3,5,t)
    for pi in triple:
        if pi%4!=1:
            continue
        u=prod(F(p,p-1) for p in triple)
        check(pi**5>=1000 and u*F(999,1000)**3>2)
        z=u*F(pi*pi-1,pi*pi)
        check(z<=limit or z*F(999,1000)**2>2)
        print('triple',triple,'special',pi,'limit at exponent one',z)

# Coefficient of log(x_i) in each deletion bound, including the 1/2
# from the full nonspecial product. For a retained small base include
# a further 1/2 and lose log(4096).
weights=[F(17,105)]*3+[F(3,35)]*6
check(sum(weights)==1)
for i in range(9):
    coeff=sum(weights[j]*(F(1,2)-F(11,2)*(i==j)+F(1,2)*(i<3 and j!=i))
              for j in range(9))
    check(coeff==F(1,35))
cost=sum(weights[j]*(3-int(j<3)) for j in range(9))
check(cost==F(88,35))
check(F(1,2)-F(11,2*12)==F(1,24)>F(1,35))
check(F(1,2)-F(11,16)==-F(3,16))
s=F(8,253)
check((1-s)/35-s*F(3,16)==s*F(11,16)==F(1,46))
check(cost*(1-s)==F(56,23))
check((F(3,2)**231)*4096**112<10**460)
check(F(3,2)**175*4096**88<10**(10*35))
check(1500>46*(22+10))
check(1500*(F(1,46)-F(1,70))>10)
check(F(2,3)**5*10**375>1000**6*10**22)
# The small-component case even exceeds the A^(1/35) baseline.
check(749*(F(1,2)-F(1,35))>18)
print("Equalized powers, special-prime interpolation and final constant passed.")
