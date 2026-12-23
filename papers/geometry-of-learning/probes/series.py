"""Repeated blinded tasks with nested supports, cancellations and alternative powers."""
from noisy import *
def tasks():
    cfg=json.load(open("selectprobe.json"));k=cfg['k'];A=cfg['chosen']
    results=[]
    for i in range(36):
        seed=20261222+13*i
        rng=np.random.default_rng(seed)
        p=cfg['powers'][i%3]
        n=64;delta=2.**-26
        S=sorted(map(int,rng.choice(n,size=6,replace=False)))
        C=[c for c in combinations_with_replacement(combinations(S,k),2)
           if len(set(c[0]+c[1]))==6]
        truth={C[0]:sqrt(3),C[-1]:-sqrt(3)}
        for u in [4,5,6]:
            extra=[c for c in combinations_with_replacement(combinations(S,k),2)
                   if len(set(c[0]+c[1]))==u and c not in truth]
            for j in rng.choice(len(extra),2,replace=False):
                truth[extra[j]]=float(rng.choice([-1,1])*rng.uniform(1.05,3.9))
        ask,idx=sensor(truth,p,delta)
        V,E,x0,y0,stats=search(n,A,ask,delta,24,rng)
        check(V==S and len(E)==15)
        q,info=scale_test(x0,y0,cfg['powers'],ask,delta)
        check(q==p)
        cols=bank(V,E,k)
        coef,fitinfo=fit(rng.choice(A,(800,n)),q,cols,ask,delta)
        error=max(abs(w-truth.get(c,0)) for w,c in zip(coef,cols))
        check(set(truth)=={ab for w,ab in zip(coef,cols) if abs(w)>.5})
        check(error<fitinfo['max_error_bound']<.5)
        results.append([p,int(idx[0]),sig(error),fitinfo['max_error_bound']])
    return dict(order=['p','calls','max_error','error_bound'],trials=results,
                tasks=len(results),support_checks=len(results)*120,nonzero=len(results)*8)
if __name__=='__main__':print(json.dumps(tasks(),indent=2))
