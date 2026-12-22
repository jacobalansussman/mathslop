"""Double-check the diagonal allocation and the planar equality example."""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
import json

def bound(D):
    return (1+D)**2/(1+2*D)
def limit(m):
    if m>=1:return 1.
    return bound(brentq(lambda z: (1+z)*np.exp(-z)-m,0,1000))
def diagonal(D,n):
    h=D/n
    x=np.exp(-2*h*np.arange(n+1))
    d=x**2
    s=np.r_[0,1/(x[1:]+x[:-1]),1/x[-1]]
    v=np.diff(s)
    assert min(v)>0
    target=x*np.sqrt(v)
    R=v@x; W=np.sqrt(v.sum())
    assert np.allclose((target@target, R, W),(1,1+n*np.tanh(h),np.exp(D)))
    # Independently integrate every piece of the allocation curve.
    z=0.
    for j in range(n+1):
        hi=d[j]; lo=0 if j==n else d[j+1]
        aa=v[:j+1].sum()
        bb=v[j+1:]@d[j+1:]
        z+=aa*aa*(hi-lo)/2
        if lo:z+=aa*bb*np.log(hi/lo)/2
    analytic=.5*(1+n*(np.tanh(h)+h/np.cosh(h)**2))
    assert np.isclose(z,analytic)
    assert R**2/(2*z)<=limit(R/W)+1e-9
    # Direct kernel calculation for optimal fixed mixture.
    pi=v*x/R
    assert np.isclose(.5*np.sum(target**2/(pi/v)),R**2/2)
    for lam in np.geomspace(d[-1]*.6,1,27):
        times=v/2*np.maximum(0,np.log(d/lam))
        residual=target*np.exp(-times/v)
        H=residual**2/v
        assert np.allclose(H,np.minimum(d,lam))
        assert np.isclose(residual@residual,v@np.minimum(d,lam))
    return R/W, R**2/(2*z),limit(R/W)
def planar(D):
    # Compute q via u=ln(q/rho), using power series where cancellation matters.
    rho=np.exp(-D)
    def g(u):
        if u<1e-5:return (1+4*u/3)
        return (np.expm1(2*u)-u)/np.sqrt(np.expm1(2*u)-2*u-u*u)
    # A conservative bound for the norm on the entire compact path.
    W=1+2*np.exp(2*D)
    C=W*rho; R=C*(1+D)
    for u in np.linspace(.0001,D,501):
        q=rho*np.exp(u)
        x=rho*(1+u); y=rho*np.sqrt(np.expm1(2*u)-2*u-u*u)
        a=np.array([1.,g(u)])/W
        assert np.linalg.norm(a)<1
        assert abs(np.hypot(x,y)-q)<1e-10
        assert np.isclose(a@np.array([x,y]),q*q/C)
        assert np.allclose(a*C,[rho,(q*q-rho*x)/y])
    assert np.isclose(quad(lambda u:rho*g(u),0,D)[0], np.sqrt(1-((1+D)*rho)**2))
    # dt/du = q^2 / ||A^* r||^2.
    def integrand(u):
        q=rho*np.exp(u)
        if u<0: alpha=q/W
        else: alpha=rho*(1+u+g(u)*np.sqrt(np.expm1(2*u)-2*u-u*u))/W
        return q**4/alpha**2
    area=quad(integrand,-40,0)[0]+quad(integrand,0,D)[0]
    assert np.isclose(R**2/(2*area),bound(D))
    return [round(x,9) for x in [R/W,R**2/(2*area)]]
if __name__=='__main__':
    out={'planar_margin_gain':{str(D):planar(D) for D in [1,2,4,8]},
         'diagonal_margin_gain_bound_D4':{str(n):[round(float(x),9) for x in diagonal(4,n)] for n in [1,2,4,8,16,64,256,1024]}}
    print(json.dumps(out,indent=2))
