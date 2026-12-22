"""Distill the optimal two-worker policy. All probabilities are synthetic.
Run 'python3 router.py'. No external data, no LLM and no model downloads."""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[key]='1'
from itertools import combinations_with_replacement as cwr
import json
from fractions import Fraction
import numpy as np
from sklearn.neural_network import MLPRegressor
from planner import ROUTES, coverage, planner

STATES=np.arange(64)
DONE=np.array([coverage(s)==4095 for s in STATES])
BATCHES=list(cwr(range(6),2))
I,J=np.array(BATCHES).T
SUCC=np.array([STATES[:,None] | (x<<I) | (y<<J) for x,y in [(0,0),(0,1),(1,0),(1,1)]])
COVER=np.array([coverage(m).bit_count() for m in STATES])
LEGAL=((STATES[:,None] >> I & 1)==0) & ((STATES[:,None] >> J & 1)==0)
NAMES=['erased','linked']
ROUNDS=4


def transitions(ps):
    a,b=ps[:,I],ps[:,J]
    return np.stack([(1-a)*(1-b),(1-a)*b,a*(1-b),a*b],axis=1)


def value(v,prob):
    return sum(v[:,s] * prob[:,k,None,:] for k,s in enumerate(SUCC))


def oracle(ps):
    prob=transitions(ps)
    v=np.broadcast_to(DONE.astype(float),(len(ps),64))
    ys=[]
    for r in range(ROUNDS):
        q=value(v,prob)
        v=q.max(axis=-1)
        ys.append(q-v[:,:,None])
    return np.stack(ys,axis=1), v[:,0]


def policy_eval(ps,scores):
    prob=transitions(ps)
    v=np.broadcast_to(DONE.astype(float),(len(ps),64))
    for r in range(ROUNDS):
        z=np.where(LEGAL,scores[:,r],-np.inf)
        # Terminal states self-loop, whatever the decision. Uniform tie break.
        z=np.where(DONE[None,:,None],0,z)
        w=z>=z.max(axis=2,keepdims=True)-1e-11
        v=(value(v,prob)*w).sum(axis=2)/w.sum(axis=2)
    return v[:,0]


def greedy(ps):
    marginal=value(np.broadcast_to(COVER,(len(ps),64)),transitions(ps))
    return policy_eval(ps,np.repeat(marginal[:,None,:,:],ROUNDS,axis=1))


def features(ps,kind):
    # One exactly comparable 19-number vector per (environment, horizon, state, action).
    # p is hidden after completion. Selected multiplicity precedes status and p.
    n=np.arange(6)
    count=(I[:,None]==n).astype(int)+(J[:,None]==n).astype(int)
    known=STATES[:,None]>>n & 1
    t=np.stack(np.broadcast_arrays(count[None,None,:,:]/2,known[None,:,None,:],
                     ps[:,None,None,:]*(1-known[None,:,None,:])),axis=-1)
    def sortrows(a):
        keys=np.moveaxis(a,-1,0)
        order=np.lexsort(keys[::-1],axis=-1)[...,::-1]
        return np.take_along_axis(a,order[...,None],axis=-2)
    if kind=='linked':
        t=sortrows(t.reshape(*t.shape[:3],3,2,3))
        t=sortrows(t.reshape(*t.shape[:3],3,6))
    elif kind=='erased':
        t=sortrows(t)
    else:
        raise ValueError(kind)
    t=t.reshape(len(ps),64,len(BATCHES),18)
    return np.stack([np.concatenate((t,np.full((*t.shape[:-1],1),(r+1)/ROUNDS)),axis=-1)
                     for r in range(ROUNDS)],axis=1)


def evaluate():
    # One representative per unordered triple of unordered pairs of rates.
    pairs=list(cwr((1,2,3,4),2))
    rates=np.array([sum(g,()) for g in cwr(pairs,3)])
    rng=np.random.default_rng(20261222)
    order=rng.permutation(len(rates))
    train,test=rates[order[55:]]/5.,rates[order[:55]]/5.
    assert len(train)==165 and len(test)==55
    tr_y,_=oracle(train)
    test_q,optimal=oracle(test)
    assert np.allclose(optimal,policy_eval(test,test_q),rtol=0,atol=1e-12)
    for z in (0,17,43):
        plan=planner(ROUTES,[Fraction(int(round(v*5)),5) for v in test[z]])
        assert abs(float(plan(0,(2,)*4)[0])-optimal[z])<1e-12
    valid=np.broadcast_to(LEGAL & ~DONE[:,None],tr_y.shape)
    train_y=tr_y[valid]*5.
    out=dict(training_orbits=len(train),held_out_orbits=len(test),training_rows=len(train_y),
             test_rates_times_five=np.rint(5*test).astype(int).tolist(),
             optimum=float(optimal.mean()),greedy=float(greedy(test).mean()),results={})
    print('baseline',out['optimum'],out['greedy'],flush=True)
    for kind in NAMES:
        X=features(train,kind)[valid]
        Xtest=features(test,kind)
        vals=[]
        for seed in (11,29,47):
            model=MLPRegressor(hidden_layer_sizes=(48,32),activation='relu',
                batch_size=512, learning_rate_init=0.002,max_iter=60,
                n_iter_no_change=8,tol=1e-6,random_state=seed,shuffle=True)
            model.fit(X,train_y)
            z=model.predict(Xtest.reshape(-1,19)).reshape(test_q.shape)
            v=policy_eval(test,z)
            assert (v<=optimal+1e-12).all()
            vals.append(dict(seed=seed,epochs=model.n_iter_,mean=float(v.mean()),
                             worst_regret=float((optimal-v).max())))
            print(kind,vals[-1],flush=True)
        out['results'][kind]={'seeds':vals,'mean':float(np.mean([z['mean'] for z in vals]))}
    with open('router-results.json','w') as f:
        json.dump(out,f,indent=2)
        f.write('\n')


if __name__=='__main__':
    evaluate()
