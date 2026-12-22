"""Two nonlinear separations and smooth approach to the area bound."""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import betainc
from scipy.stats import binom
import sympy as sp
from area import bound
import json

def jet(m):
    x,s,z=sp.symbols('x s z')
    H=(2+3*s-s**3)/4
    G=x+(1-z)*H*(-2*x**(m+1)/(m+1)+x**(2*m+1)/(2*m+1))
    assert sp.diff(G,s).subs(s,-1)==sp.diff(G,s).subs(s,1)==0
    assert sp.simplify(sp.diff(G,x).subs(s,1)-z-(1-z)*(1-x**m)**2)==0
    for j in [-1,1]:
        assert min(sum(p) for p in sp.Poly((G-x).subs(s,s+j),x,s).monoms())>=m+1
    return m
def delay(m,n):
    z=4.**(-n)
    def output(x):
        return x+(1-z)*(-2*x**(m+1)/(m+1)+x**(2*m+1)/(2*m+1))
    stop=brentq(lambda x: output(x)-2,1,4)
    # Split around the narrow minimum to resolve its width.
    step=np.sqrt(z)/m
    nodes=sorted(set([0.,1.,stop]+[1+sign*step*2**i for sign in (-1,1) for i in range(n+6)
                                   if 0<1+sign*step*2**i<stop]))
    def dt(x):return 1/((3-output(x))*(z+(1-z)*(1-x**m)**2))
    return sum(quad(dt,a,b)[0] for a,b in zip(nodes,nodes[1:]))
def deep(n,fast):
    h=2.**(-n)
    b,c=(h*h,1.) if fast else (h,h)
    assert b*c==h*h
    def bc(x):return np.hypot(x,b)*np.hypot(x,c)
    stop=brentq(lambda x:x*bc(x)-.5,0,1)
    # x=b sinh(v) cancels the smaller factor in the denominator.
    def dt(v):
        x=b*np.sinh(v)
        return 1/((1-x*bc(x))*np.hypot(x,c))
    return quad(dt,0,np.arcsinh(stop/b))[0]
def smooth(D,n):
    # Unit-normalized time convention W=1. Rescaling all slopes
    # to contractions changes both areas by the same factor.
    rho=np.exp(-D);R=(1+D)*rho
    Y=np.sqrt(1-R**2)
    k=np.arange(n+1)
    u=D-(1+D)*k/n
    g=np.zeros(n+1)
    us=u[u>1e-10]
    g[u>1e-10]=(np.expm1(2*us)-us)/np.sqrt(np.expm1(2*us)-2*us-us*us)
    g*=Y*(n+1)/(R*g.sum())
    def ratio(t):
        row=binom.pmf(k,n,t)@g
        x=R*(1-t)
        y=R/(n+1)*(betainc(n-k+1,k+1,1-t)@g)
        return R*(x*x+y*y)/(x+row*y)
    area=quad(ratio,0,1,epsabs=1e-11,points=[D/(1+D)],limit=200)[0]
    gain=R**2/(2*area)
    assert gain<=bound(D)+1e-9
    return gain
if __name__=='__main__':
    out={'symbolic_jet_orders':[jet(m) for m in (1,2,3,4,8,12,20)],
         'deep_slow_fast':{str(n):[round(deep(n,f),6) for f in (False,True)] for n in (2,4,8,12,16)},
         'order4_slow_fast':{str(n):[round(delay(4,n),6),round(np.log(3),6)] for n in (2,4,8,12,16)},
         'smooth_gain_D2':{str(n):round(smooth(2,n),7) for n in (4,16,64,256,1024)}}
    print(json.dumps(out,indent=2))
