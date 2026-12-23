"""Integer Gram certificate by permutation symmetry and integer congruence."""
import numpy as np, json
from selectprobe import columns

def check(v):
    if not v:raise ArithmeticError('certificate failed')
def pd(A):
    # Find an approximate coordinate change, then verify by integer arithmetic.
    # Strict positive diagonal dominance of B^T A B proves B nonsingular and A positive.
    X=np.array(A,dtype=object)
    if not np.array_equal(X.T,X):return False
    d,Q=np.linalg.eigh(X.astype(float))
    B=np.array([[int(round(x*2**46)) for x in row] for row in Q],dtype=object)
    M=B.T@X@B
    return bool(np.all(2*np.diag(M)>np.abs(M).sum(axis=1)))
def cert(u,k,p,alphabet):
    cols=columns(u,k)
    levels=[round(4*x) for x in alphabet];check(all(z==x*4 for z,x in zip(levels,alphabet)))
    m=len(levels)
    g=np.ix_(*([np.array(levels,dtype=np.int64)]*u))
    def raw(a,b):
        return (sum(g[i] for i in a)*sum(g[j] for j in b)).astype(object)**p
    first=raw(*cols[0])
    for i in range(u):first=m*first-first.sum(axis=i,keepdims=True)
    row=[int((first*raw(*pair)).sum()) for pair in cols]
    def roles(pair):
        a,b=map(set,pair)
        return sorted(a&b)+sorted(a-b)+sorted(b-a)
    idx={c:i for i,c in enumerate(cols)}
    X=[]
    for target in cols:
        pi=dict(zip(roles(target),roles(cols[0])))
        def perm(pair):return tuple(sorted(tuple(sorted(pi[i] for i in a)) for a in pair))
        X.append([row[idx[perm(pair)]] for pair in cols])
    size=len(cols)
    check(X==list(map(list,zip(*X))))
    # Centering gives factor m^u. A second factor averages over the grid.
    den=m**(2*u)*(4*k)**(4*p)
    # Certify that the smallest singular value, divided by sqrt(2^u),
    # exceeds 4.9e-8 by a strict positive definiteness test.
    Y=[[v*10**18-(49**2*2**u*den if i==j else 0) for j,v in enumerate(row)] for i,row in enumerate(X)]
    check(pd(Y))
    return [u,size,True]
if __name__=='__main__':
    d=json.load(open('selectprobe.json'))
    r={str(p):[cert(u,4,p,d['chosen']) for u in range(4,9)] for p in d['powers']}
    print(json.dumps(dict(alphabet=d['chosen'],lower_bound='49/1000000000',blocks=r),indent=2))
