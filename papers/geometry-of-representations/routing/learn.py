"""Small discovery experiment at a single dual price. Not used by the verifier."""
from itertools import permutations
import json
import numpy as np
from scipy.optimize import linprog
from scipy.special import rel_entr,softmax

pairs=list(permutations(range(4),2))
A,Y=np.array(pairs).T
g=np.array([1,0,3,2,4,5,6,7,8,9])
swap=[pairs.index((int(a)^int(a<2),int(y)^int(y<2))) for a,y in pairs]
price=31/256
k=1-price
def projection(x):
    return (x+x[swap][:,g])/2

def score_and_cost(pi,prior):
    joint=prior[:,None]*pi
    def normalized(x):
        x=np.maximum(x,1e-16)
        return x/x.sum(-1,keepdims=True)
    mu=normalized(joint.sum(0))
    nu=normalized(np.array([joint[A==i].sum(0) for i in range(4)]))
    v=normalized(np.array([joint[Y==i].sum(0) for i in range(4)]).T)
    score=price*np.log(mu)+k*np.log(nu[A])+k*np.log(v.T[Y])
    loss=price*rel_entr(pi,mu).sum(1)+k*rel_entr(pi,nu[A]).sum(1)-k*(pi*np.log(v.T[Y])).sum(1)
    return score,loss/np.log(2)

def solve(cols):
    n=len(cols)
    ans=linprog(np.r_[np.zeros(n),1.],A_ub=np.c_[np.array(cols).T,-np.ones(12)],
                b_ub=np.zeros(12),A_eq=[np.r_[np.ones(n),0]],b_eq=[1],bounds=(0,None))
    if not ans.success: raise ArithmeticError(ans.message)
    p=-ans.ineqlin.marginals
    p=np.maximum((p+p[swap])/2,1e-9)
    return ans.fun,p/p.sum(),ans.x[:-1]

def trial(mode,rounds=60):
    rng=np.random.default_rng(241)
    u=np.ones(12)
    h=np.log2(3)
    cols=[u*(2-2*price),u*(h+price*(2-h)),u*(h+price*(2-h))]
    # Use only the structural mask, no fitted probabilities or reference tables.
    mask=np.ones((12,10),bool)
    for i,(a,y) in enumerate(pairs):
        mask[i,:4]=False
        if a<2 or y<2:
            orient=a if a<2 else 1-y
            mask[i,orient]=mask[i,3-orient]=True
    out={}
    for j in range(rounds+1):
        val,p,w=solve(cols)
        if j in (0,10,30,rounds):out[str(j)]=round(float(val),7)
        if j==rounds:break
        p=.5*p+.5*p[[pairs.index((a^int(a>1),y^int(y>1))) for a,y in pairs]]
        if mode=='uniform':p=np.ones(12)/12
        elif mode=='damped':p=.5*p+.5/12
        raw=projection(np.exp(rng.normal(size=(12,10))*2)*mask)
        pi=raw/raw.sum(1,keepdims=True)
        for i in range(130):
            score,_=score_and_cost(pi,p)
            pi=projection(softmax(np.where(mask,score,-np.inf),axis=1))
        _,row=score_and_cost(pi,p)
        cols.append(row)
    return out
if __name__=='__main__':
    print(json.dumps({m:trial(m) for m in ['uniform','raw','damped']},indent=2))
