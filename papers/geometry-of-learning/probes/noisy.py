"""Noisy queries with an unknown response power. The truth is used only by the sensor
and the final checks. The discovery pass uses raw values and random changes of inputs."""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[key]='1'
import json, numpy as np
from itertools import combinations,combinations_with_replacement
from random import Random
from math import sqrt
from scipy import linalg

def check(cond):
    if not cond:raise ArithmeticError("check failed")
def sig(x):
    return float("%.4g"%x)
def plant():
    v=Random(2142).sample(range(256),14)
    def key(a,b):
        return tuple(sorted(tuple(sorted(v[i] for i in row)) for row in (a,b)))
    return {key(*ab):w for ab,w in [
        (((0,1,2,3),(4,5,6,7)),sqrt(29)),(((0,2,4,6),(1,3,5,7)),-sqrt(29)),
        (((0,1,2,3),(3,4,5,6)),-sqrt(5)),(((0,1,2,3),(2,3,4,5)),sqrt(43)),
        (((0,1,2,3),(1,2,3,4)),-sqrt(11)),(((8,9,10,11),(10,11,12,13)),sqrt(31)),
        (((8,9,12,13),(8,9,10,11)),-sqrt(2))]}
def sensor(truth,p,delta):
    ab=np.array(list(truth))
    w=np.array(list(truth.values()))
    idx=np.arange(1)
    def read(x):
        values=(x[:,ab].mean(axis=3)**p).prod(axis=2) @ w
        # Nearly full-scale deterministic errors. Reserve a small numerical margin.
        i=idx[0]+np.arange(len(x))
        noise=np.where((i*37%101)<50,1.,-1.)*.99*delta
        idx[0]+=len(x)
        return values+noise
    return read,idx
def search(n,A,ask,delta,T,rng):
    counters=[0,0];cases=[0,0];best=0;point=None
    def test(*blocks):
        nonlocal best,point
        b=len(blocks)
        signs=np.array([(-1)**i.bit_count() for i in range(2**b)])
        cases[b-1]+=1
        # Sample two different letters for each vertex, then swap whole blocks.
        x=rng.integers(0,len(A),(T,n))
        y=(x+rng.integers(1,len(A),(T,n)))%len(A)
        for a in range(0,T,4):
            xa=x[a:a+4]
            v=np.repeat(xa[:,None,:],len(signs),axis=1)
            for mask in range(1,len(signs)):
                for j,block in enumerate(blocks):
                    if mask>>j&1:v[:,mask,block]=y[a:a+4,block]
            z=np.array(A)[v.reshape(-1,n)]
            scores=ask(z)
            counters[b-1]+=len(scores)
            mx=int(np.abs(scores).argmax())
            if abs(scores[mx])>abs(best):best,point=float(scores[mx]),z[mx].copy()
            if np.max(np.abs(scores.reshape(-1,len(signs))@signs))/len(signs)>1.001*delta:return True
        return False
    def visit(S):
        if not test(S):return []
        if len(S)==1:return S
        h=len(S)//2
        return visit(S[:h])+visit(S[h:])
    vertices=visit(list(range(n)))
    edges={pair for pair in combinations(vertices,2) if test([pair[0]],[pair[1]])}
    return vertices,edges,point,best,dict(calls=counters,tests=cases)
def clique(S,edges):
    return all(p in edges for p in combinations(sorted(S),2))
def bank(vertices,edges,k):
    rows=[a for a in combinations(vertices,k) if clique(a,edges)]
    return [ab for ab in combinations_with_replacement(rows,2) if clique(set(ab[0]+ab[1]),edges)]
def scale_test(point,best,powers,ask,delta):
    levels=np.arange(1,128)/128
    d=np.array([[t**(2*p) for p in powers] for t in levels])
    j=int(np.min(-np.diff(d,axis=1),axis=1).argmax())
    y=ask(np.array([point*levels[j]]))[0]
    gap=np.abs(y-best*d[j])
    admissible=[p for p,err,a in zip(powers,gap,d[j]) if err<=(1+a)*delta+1e-13]
    check(len(admissible)==1)
    return admissible[0],dict(scale=float(levels[j]),witness=sig(best),gaps=[sig(e) for e in gap],power=admissible[0])
def design(Z,p,cols):
    members=sorted({a for ab in cols for a in ab})
    m={a:i for i,a in enumerate(members)}
    a,b=np.array([[m[A],m[B]] for A,B in cols]).T
    W=Z[:,np.array(members)].mean(axis=2)**p
    return (W[:,a]*W[:,b]).T.copy()
def fit(Z,p,cols,ask,delta):
    Xt=design(Z,p,cols)
    d,m=Xt.shape
    G=Xt@Xt.T
    L=linalg.cho_solve(linalg.cho_factor(G,overwrite_a=True),Xt)
    y=ask(Z)
    coefs=L@y
    norm=lambda a:float(np.linalg.norm(a,np.inf))
    residual=norm(L@Xt.T-np.eye(d))
    A=norm(L)
    X=norm(Xt.T)
    err=(m+8)*2**-52
    # Conservative roundoff allowance under standard binary64 dot products.
    R=2*residual+4*err*A*X
    check(R<1.)
    bound=(R*norm(coefs)+2*A*delta+4*err*A*norm(y))/(1-R)
    return coefs,dict(samples=m,dual_norm=sig(A),row_sum=sig(X),defect=sig(residual),
                    padded_defect=sig(R),max_error_bound=sig(bound),max_observation=sig(norm(y)))
def run():
    cfg=json.load(open("selectprobe.json"))
    n=256;delta=2.**-26;T=24
    truth=plant()
    ask,idx=sensor(truth,8,delta)
    A=cfg['chosen'];k=cfg['k']
    rng=np.random.default_rng(93465)
    V,E,x0,y0,stats=search(n,A,ask,delta,T,rng)
    p,info=scale_test(x0,y0,cfg['powers'],ask,delta)
    cols=bank(V,E,k)
    Z=rng.choice(A,(4800,n))
    coefs,solve=fit(Z,p,cols,ask,delta)
    check(solve['max_error_bound']<.5)
    fullV=sorted({i for ab in truth for a in ab for i in a})
    fullE={e for a,b in truth for e in combinations(sorted(set(a+b)),2)}
    check(fullV==V and fullE==E)
    expected=np.array([truth.get(ab,0.) for ab in cols])
    found={ab:float(c) for ab,c in zip(cols,coefs) if abs(c)>.5}
    check(set(found)==set(truth))
    error=max(abs(coefs-expected))
    check(error<solve['max_error_bound'])
    return dict(n=n,alphabet=A,delta=delta,trials=T,vertices=V,edges=len(E),search=stats,
           power_test=info,candidates=len(cols),fit=solve,recovered=len(found),total=int(idx[0]),
           max_error=sig(error),effects=[[list(a),list(b),round(truth[a,b],9),round(c,9)] for (a,b),c in found.items()])
if __name__=='__main__':print(json.dumps(run(),indent=2))
