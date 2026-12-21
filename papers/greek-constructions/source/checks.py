"""Reproducible checks for Greek-constructions.pdf. Python >=3.10.
The rational certificates are independent of any special-function package.
Pass --exact to run just those certificates. Optional numerical checks require
mpmath and numpy. No network access or external data are needed.
"""
from fractions import Fraction as F
from math import comb
from sys import argv

N = 84
# On a uniform [-1,1]^3 let R = X^2+Y^2+Z^2. Compute E(R^n) exactly.
mom = [F(1)] + [F(0)]*N
for _ in range(3):
    mom = [sum(comb(n, j)*mom[n-j]/(2*j+1) for j in range(n+1)) for n in range(N+1)]
assert mom[:3] == [1, 1, F(19,15)]
def bounds(x, k):
    q = 3*x*x
    assert 0 < q < 1 and k in (-1,1)
    z = -k*x*x
    mid = 8*x**3*sum((n+1)*mom[n]*z**n for n in range(N+1))
    err = 8*x**3*q**(N+1)*((N+2)-(N+1)*q)/(1-q)**2
    return mid-err, mid+err

cases = [(-1,F(6,5),346219422562),(1,F(13,10),284729763416)]
for k,c,b in cases:
    for i in (0,1):
        x = F(b+i,10**12)
        lo,hi = bounds(c*x,k)
        l,h = bounds(x,k)
        a,d=lo-2*h,hi-2*l
        positive = (k==1) == (i==0)
        assert (a>0 if positive else d<0)
        print(f"k={k:+d}, c={c}, x={float(x):.12f}, sign={'+' if positive else '-'}, "
              f"residual approximately {float((a+d)/2):+.5e}, bound width {float(d-a):.2e}")
print("All four signs certified by exact fractions.")
if '--exact' in argv:
    raise SystemExit
import numpy as np
import mpmath as m
m.mp.dps = 42

def L(x,k):
    return (m.atan if k==1 else m.atanh)(x/m.sqrt(1+2*k*x*x))
def B(x,k):
    return x/((1+k*x*x)*m.sqrt(1+2*k*x*x))
def dV(x,k):
    return 24*B(x,k)*L(x,k)
def V(x,k):
    return m.quad(lambda u:dV(u,k),[0,x])
# Independent volume calculation by three-dimensional tensor-product quadrature.
a,w=np.polynomial.legendre.leggauss(46)
r=a[:,None,None]**2+a[None,:,None]**2+a[None,None,:]**2
weights=w[:,None,None]*w[None,:,None]*w[None,None,:]
def direct(x,k):
    return x**3*np.sum(weights/(1+k*x*x*r)**2)

for k,c,b in cases:
    c=m.mpf(c.numerator)/c.denominator
    root=m.findroot(lambda x: V(c*x,k)-2*V(x,k),(m.mpf(b)/10**12,m.mpf(b+1)/10**12))
    assert b < root*10**12 < b+1
    print(f"k={k:+d}, x={m.nstr(root,31)}, y={m.nstr(root*c,31)}")
    for x in [root,root*c,m.mpf('0.1'),m.mpf('0.42')]:
        assert abs(direct(float(x),k)/float(V(x,k))-1)<5e-13
        assert abs(m.diff(lambda z:L(z,k),x)*(1+3*k*x*x)*m.sqrt(1+2*k*x*x)-1)<m.mpf('1e-35')
    # Test the two strict monotonicities. They run in opposite directions.
    xs=[m.mpf(j)/40 for j in range(1,23 if k==-1 else 81)]
    ex=[]; el=[]
    for x in xs:
        v=V(x,k)
        ex.append(x*dV(x,k)/v)
        el.append(L(x,k)*dV(x,k)*(1+3*k*x*x)*m.sqrt(1+2*k*x*x)/v)
    assert all(k*(a-b)>0 for a,b in zip(ex,ex[1:]))
    assert all(k*(b-a)>0 for a,b in zip(el,el[1:]))
    print("Independent 3D integration, derivative and sampled monotonicities agree.")
print("All checks passed. The general proofs are in the paper.")
