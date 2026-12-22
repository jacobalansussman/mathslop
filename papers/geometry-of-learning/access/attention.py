"""Train one attention head on a finite formal proof language. No external data."""
import numpy as np
from fractions import Fraction as F
import json
K,M,B=12,6,256
N=2**K
def checker(public,perm,proof):
    # Axiom at (j,0,0), one of two labelled rules for each following position.
    if len(proof)!=K*M:return False
    for j in range(K):
        state=0
        for a in proof[j*M:(j+1)*M]:
            if a not in (0,1):return False
            state^=a
        if state!=int(public[perm[j]]):return False
    return True
def train(seed=241222):
    rng=np.random.default_rng(seed)
    perm=rng.permutation(K)
    train=rng.choice(N,128,replace=False)
    valid=np.setdiff1d(np.arange(N),train)
    bits=(np.arange(N)[:,None]>>np.arange(K))&1
    # Each final decision receives a query ID, the K public signs and
    # the running sign. Hidden routing is used only to produce labels.
    X=2.*bits-1
    labels=(bits[train][:,perm,None]^np.arange(2))
    W=.03*rng.normal(size=(K,K))
    U=rng.normal(size=(3,12))*.6
    v=rng.normal(size=(12,))*.4
    params=[W,U,v]
    first=[np.zeros_like(x) for x in params]; second=[x.copy() for x in first]
    def forward(rows):
        V=np.exp(W-W.max(axis=1,keepdims=True));V/=V.sum(axis=1,keepdims=True)
        read=X[rows]@V.T
        z=np.stack(np.broadcast_arrays(read[...,None],np.array([-1.,1.]),1.),axis=-1)
        h=np.tanh(z@U)
        p=1/(1+np.exp(-(h@v)))
        return V,z,h,p
    for it in range(1,501):
        V,z,h,p=forward(train)
        err=(p-labels)/p.size
        gv=h.reshape(-1,12).T@err.ravel()
        d=err[...,None]*v*(1-h*h)
        gU=z.reshape(-1,3).T@d.reshape(-1,12)
        gV=((d@U[0]).sum(axis=-1)).T@X[train]
        gW=V*(gV-(gV*V).sum(1,keepdims=True))
        for j,g in enumerate((gW,gU,gv)):
            first[j]=.9*first[j]+.1*g
            second[j]=.999*second[j]+.001*g*g
            params[j]-=.05*(first[j]/(1-.9**it))/(np.sqrt(second[j]/(1-.999**it))+1e-8)
    V,z,h,p=forward(np.arange(N))
    good=(bits[:,perm,None]^np.arange(2))
    correct=np.where(good,p,1-p)
    probs=np.clip(np.rint(B*p),1,B-1).astype(int)
    c=np.where(good,probs,B-probs)
    return bits,perm,train,valid,probs,c,W,U,v
def search(public,perm,prob,cut=4):
    # Merged probability numerators and a *single* real prefix per key.
    # The checker may report failure only at the end of a block.
    pool={0:(1,())};den=1;expanded=0;peak=0
    for j in range(K):
        for t in range(M):
            last=t==M-1
            base=B if last else 2
            dst={}
            for state,(mass,w) in pool.items():
                expanded+=1
                one=int(prob[j,state]) if last else 1
                for a,weight in [(0,base-one),(1,one)]:
                    target=state^a
                    if last:
                        if target!=public[perm[j]]:continue
                        target=0
                    old,record=dst.get(target,(0,None))
                    dst[target]=(old+weight*mass,record if record is not None else w+(a,))
            den*=base
            pool={z:item for z,item in dst.items() if cut*item[0]>=den}
            peak=max(peak,len(pool))
    if not pool:return 0,den,expanded,peak
    num,w=pool[0]
    assert checker(public,perm,w)
    return num,den,expanded,peak

def test():
    bits,perm,tr,te,p,c,W,U,v=train()
    assert np.all(c==255)
    expected=F(255,256)**K
    assert np.array_equal(W.argmax(1),perm)
    assert len(te)==3968 and not np.intersect1d(tr,te).size
    mx=0;peak=0
    for i in np.r_[te,tr]:
        n,d,vis,width=search(bits[i],perm,p[i])
        assert F(n,d)==expected
        mx=max(mx,vis);peak=max(peak,width)
    assert mx==132 and peak==2
    out={'goals':N,'train':len(tr),'held_out_verified':len(te),
         'positions':K*M,'learned_routing':W.argmax(1).tolist(),
         'min_quantized_correct_numerator':int(c.min()),'denominator':B,
         'sampling_mass':str(expected),'sampling_decimal':round(float(expected),10),
         'no_running_bit_mass':str(F(1,2**K)),
         'best_single_proof':str(expected/(2**(K*(M-1)))),
         'expanded_per_goal':mx,'max_retained_layer_width':peak}
    # Frozen routing is wrong after cycling the association of labels to slots.
    # Only constant bit vectors are unchanged. This is a control on all goals.
    alt=np.roll(perm,1)
    survived=sum(search(bits[i],alt,p[i])[0]>0 for i in range(N))
    assert survived==2
    out['rerouted_passes_all_goals']=survived
    for seed in range(241223,241230):
        _,route,_,held,_,vals,A,_,_=train(seed)
        assert np.array_equal(A.argmax(1),route)
        assert np.all(vals[held]==255)
    out['replicated_seeds_held_out_final_probs']=8
    print(json.dumps(out,indent=2))
if __name__=='__main__':test()
