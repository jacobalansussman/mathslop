"""Exact linear implications in Odd-perfect-radical.pdf. Standard Python only.

A relation M >> R between monomials is recorded as log M - log R >= 0
with additive constants suppressed. Only nonnegative combinations and
positive rescalings are used. Thus each conclusion allows a fixed implied
constant. This checks the size comparisons after the indicated arithmetic
and case assumptions, not those number-theoretic assumptions themselves.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd,lcm
class Form(tuple):
    def __add__(a,b): return Form(i+j for i,j in zip(a,b))
    def __sub__(a,b): return Form(i-j for i,j in zip(a,b))
    def __neg__(a): return Form(-i for i in a)
    def __mul__(a,b): return Form(i*b for i in a)
    __rmul__=__mul__
    def __truediv__(a,b): return a*F(1,b)
def norm(t):
    d=lcm(*(v.denominator for v in t))
    n=[int(v*d) for v in t]
    h=gcd(*n) or 1
    return Form(v//h for v in n)
names='pxyztrwluq'
p,x,y,z,t,r,w,l,u,q=[Form(int(a==b) for a in names) for b in names]
K=F(15,7)
h=(2*K+3)/4  # cost coefficient per unit log of a fourth power
H=(4*K+5)/6  # minimum coefficient for powers of degree at least 6
assert h==F(51,28) and H==F(95,42)
testcount=0
def verify(name,base,cost):
    # Append J < K log q. Homogeneity permits setting log q = 1.
    # Record a strict inequality by a True flag. Eliminate one variable at
    # a time and check that 0 > 0 or a stronger contradiction is derived.
    global testcount
    rows={norm(a):False for a in base}
    rows[norm(K*q-cost)]=True
    cols=set(range(len(names)-1))
    while cols:
        def score(c):
            return sum(A[c]>0 for A in rows)*sum(A[c]<0 for A in rows)
        i=min(cols,key=score);cols.remove(i)
        out={A:s for A,s in rows.items() if A[i]==0}
        pos=[(A,s) for A,s in rows.items() if A[i]>0]
        neg=[(A,s) for A,s in rows.items() if A[i]<0]
        for (A,s),(B,v) in product(pos,neg):
            Z=norm(A*(-B[i])+B*A[i])
            out[Z]=out.get(Z,False) or s or v
        rows=out
    # For the weak hypotheses alone the remaining constant cannot be
    # negative. A strict zero is sufficient for the endpoint case.
    if not any(A[-1]<0 or (A[-1]==0 and flag) for A,flag in rows.items()):
        raise ArithmeticError(name)
    testcount+=1

def minimum(name,base,cost,*alternatives):
    for j,a in enumerate(alternatives):
        verify(name+' / min '+str(j),base+[w-a],cost+w)

B=[2*p-q]
verify('mutual supply',B+[p-q],5*p/2)
# One square y supplies p twice.
D=B+[y-p]
verify('double, higher twice',D,p+y+2*h*y)
verify('double, high and square, e>=6',D,p+y+(H+F(1,2))*y)
verify('double, fourth and square, q to r',D+[15*r-2*q],p+y+4*h*r+y/2)
verify('double, fourth and square, q not to r',D+[4*r-y,2*w-q],p+y+4*h*r+w)
verify('double, double, from q',D+[z-y,7*z-4*q],p+y+2*z)
verify('double, double, from p',D+[z-y,2*p-q-z],p+y+z)
verify('double, double, outside',D+[z-y],p+y+5*z/2)
A=D+[z-y,2*t-y,z-t,w-t]
for j,extra in enumerate([2*p-q-z,2*y-2*p-z,2*t-y-z]):
    verify('double, split, internal '+str(j),A+[extra],p+y+z+t+w)
minimum('double, split, outside',A,p+y+z+t,z,z/2+t)
# Two squares y > x supply p.
A=B+[y-p,2*x-p,y-x]
verify('split, higher, q to y',A+[x+y-q],p+x+y+h*y)
verify('split, higher, x to y',A+[2*x-p-y],p+x+y+h*y)
verify('split, higher, extra outside',A,p+x+y+(h+F(1,2))*y)
C=A+[2*x-p-y]
verify('x feeds y, q too',C,p+y+5*x/2)
minimum('x feeds y, z too, outside',C+[2*z-y],p+y+x+z,x,x/2+z)
minimum('x feeds y, z too, internal',C+[2*z-y,2*z-x-y],p+y+x+z,x,z)
minimum('neither x nor q, split',A+[z-y,2*t-y,z-t],p+y+x+z+t,x,t)
C=A+[z-y]
verify('neither x nor q, double, p',C+[2*p-q-z],p+y+x+z)
minimum('neither x nor q, double, x',C+[2*x-p-z],p+y+x+z,x,z)
minimum('neither x nor q, double, outside',C,p+y+x+z,z,z/2+x)
C=A+[x+y-q,2*z-y]
# y also receives from z, and q supplies y.
# First z >= x (hence W >= x) or z < x but x still unfinished, so W >= x.
C1=C+[w-x]
verify('large x',C1+[7*x-2*q],p+y+x+z+w)
C2=C1+[2*q-7*x]
verify('small x with p to z',C2+[2*p-q-z],p+y+x+z+w)
verify('small x with y to z',C2+[z-y],p+y+x+z+w)
# x to z and q to z are excluded for small x by the size comparisons.
verify('exclude x to z when x small',C2,K*q+p-2*x+z-2*q/7)
verify('exclude q to z when x small',C2,K*q+y+z-q-q/14)
minimum('small x outside z',C2,p+y+x+z,z,z/2+x)
# Otherwise z < x and either it supplies x or y supplies x twice.
C=C+[x-z,w-z]
verify('q feeds y, z feeds x',C+[2*z-y-x],p+y+x+z+w)
E=C+[2*y-p-2*x]
verify('q to z and y twice to x',E+[7*p-6*y],p+y+x+z+w)
verify('p to z and y twice to x',E+[2*p-q-z],p+y+x+z+w)
verify('x to z and y twice to x',E+[2*x-p-z],p+y+x+z+w)
verify('y to z and y twice to x',E+[z-y],p+y+x+z+w)
verify('outside to z twice, y twice to x',E+[2*w-3*z],p+y+x+z+w)
# A higher power supplies q or both copies of p.
verify('direct e>=6',[l-q],H*l)
verify('direct e=4',[4*r-q,2*w-q],4*h*r+w)
verify('direct e=4, r divides q+1',[3*r-q],4*h*r)
verify('higher twice to p',B,p+2*h*p)
C=B+[2*x-p,l-p]
verify('r to x with q',C+[l-p-x,3*x-q],p+x+h*l)
verify('r to x twice',C+[l-p-2*x],p+x+h*l)
verify('r to x with outside',C+[l-p-x,2*w-x],p+x+h*l+w)
for case in [[2*w-x,3*x-q],[w-x]]:
    verify('higher e>=8',C+case,p+x+(6*K+7)*l/8+w)
    verify('p to r',C+case+[6*r-q],p+x+4*h*r+w)
    verify('higher e=6, q to r',C+case+[11*r-q],p+x+6*H*r+w)
verify('higher e=6, q to neither',C+[2*w-q],p+x+H*l+w)
# Mixed fourth power or sixth power. u denotes log(F(p)/q).
C=B+[2*x-p,4*r-p,2*w-x]
J=p+x+4*h*r+w
verify('r from q but x not, low v',C+[7*r-q,2*w-q+2*r],J)
verify('r from q but x not, high v',C+[6*r-q,w-x],J)
verify('neither x nor r from q',C+[2*w-q],J)
# k ~ x^3/q and z ~ x^4 p/q^2 on page 8.
C+=[3*x-q,4*x+p-2*q]
for alt in [5*x+2*p-3*q,2*p-3*x]:
    verify('px^(3/2)',C+[alt],p+3*x/2+(K-F(12,11))*q)
    verify('sixth, q to x',C+[alt],p+x+H*p+w)
    verify('r squared from q',C+[alt,6*r-q],J)
    verify('r once from q, one outside',C+[alt,7*r-q,2*w-x-r],J)
    verify('r once from q, three from x',C+[alt,7*r-q,2*x-p-3*r],J)
    for ell in (0,1):
        verify('x from q only, ell='+str(ell),
               C+[alt,2*w-q+x,2*w-x-(4-ell)*r,2*x-p-ell*r],J)
# ell 2, branch II. In I take k,z as on page 8 with auxiliary y.
E=C+[2*w-x-2*r,2*x-p-2*r]
verify('ell 2 II',E+[2*p-3*x],J)
E+=[5*x+2*p-3*q]
verify('ell 2 I-a',E+[6*x+3*p-4*q],J)
verify('ell 2 I-b',E+[3*p-4*x],J)
# ell >= 3, resultant yields 15*x+32*r >= 8*p+7*q
verify('ell >= 3',C+[2*w-q+x,15*x+32*r-8*p-7*q],J)
if (K+1)/(2*K+1)!=F(22,37):raise ArithmeticError('conversion')
print(testcount,'rational linear implications passed. Exponent',(K+1)/(2*K+1))
