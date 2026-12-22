"""Direct flow vs the scale determined by initialization. Numerical diagnostics only."""
import numpy as np
from scipy.integrate import solve_ivp,quad
from scipy.optimize import brentq
import json

def stat(block):
    b=np.array(sorted(block))
    return b[0],np.prod(b[1:]),1/np.linalg.norm(1/b[1:])
def scale(branches,eps=.5):
    b,B,w=np.array([stat(row) for row in branches]).T
    l=(np.arcsinh(w/b)/B).min()
    def g(s):return np.sum(b*b*B*np.sinh(2*B*s))/2
    s=l if g(l)<1-eps else brentq(lambda s:g(s)-(1-eps),0,l)
    return s

def simulate(branches,eps=.5):
    S=scale(branches,eps)
    b=[np.array(sorted(block)) for block in branches]
    # Use the exact invariants of the original flow, then integrate in physical time.
    def factors(x):
        return np.array([np.prod(np.hypot(a,block)) for a,block in zip(x,b)])
    def step(t,x):
        v=factors(x)
        return (1-np.dot(x,v))*v
    def stop(t,x):return np.dot(x,factors(x))-(1-eps)
    stop.terminal=True
    res=solve_ivp(step,(0,3.1*S/eps),np.zeros(len(b)),method='DOP853',
                  events=stop,rtol=1e-10,atol=1e-14)
    assert res.success and len(res.t_events[0])==1
    T=res.t_events[0][0]
    assert S/np.e<=T<=3*S/eps
    return T/S

def example():
    results={}
    for n in (2,4,8,12,16):
        a=2.**(-n)
        rows=[[[a,a]],[[a*a,1.]]]
        results[str(n)]=[[round(float(scale(bs)),6),round(float(scale(bs)*simulate(bs)),5)] for bs in rows]
    rng=np.random.default_rng(20261222)
    ratios=[]
    for j in range(72):
        width=rng.integers(1,10)
        rows=[2.**(-rng.random(rng.integers(2,11))*1.9) for _ in range(width)]
        ratios.append(simulate(rows))
    # The dimensionless tail bound on independent grids of widths and depths.
    checks=0
    for length in [2,3,5,10,20,100]:
        for b0 in [1.,.25,1/16,1/256]:
            for a in [np.full(length,b0),np.geomspace(b0,1,length)]:
                b,B,w=stat(a)
                def g(t):
                    return np.exp(-.5*np.log1p((b*np.sinh(t)/a[1:])**2).sum())
                I=quad(g,0,65,epsabs=1e-11)[0]
                assert I<=3*np.arcsinh(w/b)
                checks+=1
    return {'single_paths_scale_time':results,'multi_path_trials':len(ratios),
            'min_max_time_over_scale':[round(float(f(ratios)),5) for f in (min,max)],
            'truncated_tail_integral_checks':checks}
if __name__=='__main__':print(json.dumps(example(),indent=2))
