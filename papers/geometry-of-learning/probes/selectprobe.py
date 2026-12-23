"""Score small alphabets by the worst full-interaction gain of a local column."""
from itertools import combinations,combinations_with_replacement

import numpy as np
import json


def columns(u,k):
    return [(a,b) for a,b in combinations_with_replacement(combinations(range(u),k),2) if len(set(a+b))==u]
def table(u,k,p,z):
    grid=np.ix_(*([np.array(z,dtype=float)]*u))
    def feature(a,b):
        x=((sum(grid[i] for i in a)*sum(grid[i] for i in b))/(k*k))**p
        for j in range(u):x=x-x.mean(axis=j,keepdims=True)
        return x.ravel()
    X=np.stack([feature(a,b) for a,b in columns(u,k)])
    G=X@X.T/X.shape[1]
    e=np.linalg.eigvalsh(G)
    rank=int((e>1e-12*e[-1]).sum()) if e[-1]>0 else 0
    return rank,len(G),float(max(0,e[0]))**.5
def design(k,possible,bank):
    rows=[]
    for z in bank:
        data=[[table(u,k,p,z) for u in range(k,2*k+1)] for p in possible]
        score=min((d if r==m else 0.)*2**(-u/2) for row in data for u,(r,m,d) in enumerate(row,k))
        rows.append(dict(alphabet=z,score=float('%.6g'%score),
             ranks=[[v[0] for v in row] for row in data],
             gains=[[float('%.6g'%v[2]) if v[0]==v[1] else 0 for v in row] for row in data]))
    return dict(k=k,powers=possible,candidates=rows,chosen=max(rows,key=lambda x:x['score'])['alphabet'])
if __name__=='__main__':
    bank=[[-1,1],[-1,0,1],[-1,-.5,.5,1],[-1,-.75,0,1],[-1,-.5,0,1],[-1,-.25,0,1],[-1,-.75,.25,1],[-1,-.75,.5,1],[-1,-.875,.125,1],[-1,0,.75,1],[-1,-.875,-.5,1],[-1,-.75,-.5,1]]
    print(json.dumps(design(4,[6,8,10],bank),indent=2))
