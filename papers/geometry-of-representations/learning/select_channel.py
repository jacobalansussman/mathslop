"""Select a mixture for four integer class counts. Certify the result over Q.

Run with no arguments for the uniform law, or give the four nonnegative
counts in the order shown by --help. Channel ids 0,1,2 are constant,A,Y.
Id j>=3 points at heads[j-3] in certificate.json.gz.
"""
import argparse,json,gzip
from pathlib import Path
from scipy.optimize import linprog
import numpy as np
from check import cost,norm,H,dec,require,target

def select(counts):
    require(len(counts)==4)
    p=norm(counts)
    data=json.loads(gzip.decompress(Path(__file__).with_name('certificate.json.gz').read_bytes()))
    routes=[[(0,1,2)]*8,[(2,1,H)]*8,[(2,1+H,0)]*8]
    routes.extend(cost(q) for q in data['heads'])
    vectors=[]
    for route in routes:
        h,b,v=[sum(pi*t for pi,t in zip(p,vals)) for vals in zip(*route[:4])]
        g=sum(pi*r[0] for pi,r in zip(p,route[4:]))
        vectors.append([h,g,b,h+v-1,g+v-1,b+v-1])
    n=len(routes)
    M=np.array(vectors,dtype=float)
    sol=linprog(np.r_[np.zeros(n),1.0], A_ub=np.c_[M.T,-np.ones(6)], b_ub=np.zeros(6),
                A_eq=[np.r_[np.ones(n),0]], b_eq=[1.0], bounds=(0,None),
                options=dict(primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10))
    require(sol.success,sol.message)
    ticks=[max(0,int(round(x*10**13))) for x in sol.x[:-1]]
    weights=norm(ticks)
    upper=[sum(v*w for v,w in zip(col,weights)) for col in zip(*vectors)]
    require(max(upper)<target,'This numerical candidate failed the rational check.')
    return dict(counts=counts,mixture=[[i,t] for i,t in enumerate(ticks) if t],
                certified_upper=dec(max(upper)))
if __name__=='__main__':
    parser=argparse.ArgumentParser(description='Class order (A,D) moved/moved, moved/fixed, fixed/moved, fixed/fixed')
    parser.add_argument('counts',nargs='*',type=int)
    args=parser.parse_args()
    print(json.dumps(select(args.counts or [8,16,16,8]),indent=2))
