"""Checks and one simple route-aware, untrained comparator. Python + the router environment."""
import json
import router as R
import numpy as np
from planner import ROUTES, residual, labels
from itertools import permutations, product
from fractions import Fraction as F


def best_route(ps):
    # Score the state after this wave by the easiest remaining route, assuming
    # exactly one fresh independent attempt per missing leaf of that route.
    # This heuristic ignores future round counts, and can overvalue long routes.
    proxy=np.array([np.maximum.reduce([np.prod(ps[:,[i for i in range(6) if m>>i & 1]],axis=1)
                  for m in residual(ROUTES,s)]) for s in range(64)]).T
    scores=R.value(proxy,R.transitions(ps))
    return R.policy_eval(ps,np.repeat(scores[:,None,:,:],R.ROUNDS,axis=1))


def symmetry_check():
    ps=np.array([[.8,.4,.2,.6,.8,.2]])
    # Acting simultaneously on rates, histories and two-worker batches preserves every feature.
    a=R.features(ps,'linked')
    q,v=R.oracle(ps)
    cnt=0
    for order in permutations((0,1,2)):
        for bits in product((0,1),repeat=3):
            perm=[2*t+((k%2)^bits[t]) for k,t in enumerate([i for i in order for _ in range(2)])]
            indices=[sum(((s>>i)&1)<<j for j,i in enumerate(perm)) for s in range(64)]
            act=[R.BATCHES.index(tuple(sorted((perm.index(i),perm.index(j))))) for i,j in R.BATCHES]
            z=R.features(ps[:,perm],'linked')
            b,bv=R.oracle(ps[:,perm])
            assert np.array_equal(a,z[:,:,indices][:,:,:,act])
            assert np.allclose(q,b[:,:,indices][:,:,:,act],atol=1e-12,rtol=0)
            cnt+=1
    h=np.full((1,6),.5)
    x=R.features(h,'erased')
    y=R.features(h,'linked')
    # With 12,34,13 known, duplicate the needed 24 or redundant 14.
    i,j=R.BATCHES.index((3,3)),R.BATCHES.index((4,4))
    assert np.array_equal(x[0,0,7,i],x[0,0,7,j])
    assert not np.array_equal(y[0,0,7,i],y[0,0,7,j])
    assert R.oracle(h)[0][0,0,7,i]-R.oracle(h)[0][0,0,7,j]==.75
    return cnt


def switching():
    # D = diag(1,4). M = [[a,b],[b,c]]. J = D**2 - (DM+MD)/2.
    d=(F(1),F(4))
    def det(t):
        a,b,c=t
        return a*c-b*b
    def psd(t):
        return t[0]>=0 and t[2]>=0 and det(t)>=0
    def j(t):
        a,b,c=t
        return (1-a,-5*b/2,16-4*c)
    good=(F(1,2),F(1,4),F(3))
    bad=(F(1,2),F(-1,2),F(7,2))
    for a,b,c in (good,bad):
        assert a>0 and b!=0 and det((a,b,c))>0 and psd((1-a,-b,4-c))
    assert psd(j(good)) and not psd(j(bad))
    a,b,c=j(bad)
    assert 4*a-4*b+c==-1
    assert F(3,4)**2+F(1,4)**2-F(3,4)==-F(1,8)
    return dict(good_determinant=str(det(j(good))),bad_determinant=str(det(j(bad))),
                pulse_derivative='-1',singular_pair_derivative='-1/8')


def profile():
    # ATG Note 46, numerical test at s=9. Check the handoff threshold, not realizability.
    alpha=nu=F(18,25)
    beta=gamma=F(8,25)
    m=2
    h=1-m*nu/3
    n=F(2,m)-nu/2
    lmb=h/n
    d=alpha+(beta*gamma-h)/n
    R=F(187,192)
    t=F(23,8)-beta
    e=F(9,10)
    slack=lmb*(R-(1-e)/9)+d*t-e
    assert (lmb,d,t)==(F(13,16),F(27,400),F(511,200))
    assert slack==F(315509,5760000) and slack/lmb==F(315509,4680000)
    return dict(slack=str(slack),R_threshold=str(slack/lmb),required_strict_R_bound=str(R-slack/lmb))


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use Python without -O')
    with open('router-results.json') as f: results=json.load(f)
    P=np.array(results['test_rates_times_five'])/5.
    base=best_route(P)
    assert np.all(base<=R.oracle(P)[1]+1e-12)
    print(json.dumps(dict(untrained_route_mean=float(base.mean()),symmetries=symmetry_check(),
                          switching=switching(),s9=profile()),indent=2))
