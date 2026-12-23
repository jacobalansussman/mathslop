"""Apply a local linear readout to one nested interaction. Inject worst-direction error."""
from noisy import *
from localproof import clipped
from itertools import product
def run():
    A=json.load(open('selectprobe.json'))['chosen'];p=8;k=4
    truth=plant();target=next(ab for ab in truth if len(set(ab[0]+ab[1]))==5)
    U=sorted(set(target[0]+target[1]));u=len(U)
    a,b=target
    key=tuple(sorted(tuple(U.index(i) for i in row) for row in target))
    cols=clipped(u,k)
    j=cols.index(key)
    W=np.array(list(product(A,repeat=u+1)))
    def feature(a):
        return ((W[:,a].sum(axis=1)+(k-len(a))*W[:,-1])/k)**p
    X=np.stack([feature(c)*feature(d) for c,d in cols],axis=1)
    def center(v):
        x=v.reshape((4,)*(u+1)+(-1,))
        for i in range(u):x=x-x.mean(axis=i,keepdims=True)
        return x.reshape(len(v),-1)
    F=center(X)
    dual=np.linalg.pinv(F)[j]
    dual=center(dual).ravel()
    Z=np.broadcast_to(W[:,-1,None],(len(W),256)).copy()
    Z[:,U]=W[:,:u]
    y=design(Z,p,list(truth)).T@np.array(list(truth.values()))
    delta=2.**-26
    bound=np.linalg.norm(dual,1)*delta
    error=abs(dual@(y+delta*np.sign(dual))-truth[target])
    check(abs(error-bound)<1e-8 and error<delta*10**6)
    solo=truth[target]*X[:,j]
    return dict(inputs=len(y),column=j,union=U,effect=sig(truth[target]),
                interference=sig(max(abs(y-solo))),dual_norm=sig(bound/delta),
                error=sig(error),predicted=sig(bound))
if __name__=='__main__':print(json.dumps(run(),indent=2))
