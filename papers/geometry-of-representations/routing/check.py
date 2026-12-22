"""Exact verifier for the two bounds in Note 11. Only Python standard library."""
from directed import F, log_up, require, dec
from lower import lower
from pathlib import Path
from itertools import product,permutations
import gzip,json

H=log_up(F(3))
target=F(161384,100000)
pairs=list(permutations(range(4),2))
swap=(1,0,2,3)
g=(1,0,3,2,4,5,6,7,8,9)

def norm(row):
    require(all(type(x)==int and x>=0 for x in row) and sum(row)>0)
    return tuple(F(x,sum(row)) for x in row)

def KL(p,r):
    return sum(x*log_up(x/y) for x,y in zip(p,r) if x)

def cost(data):
    pi,mu,nu,v=[[norm(t) for t in row] for row in data]
    require(len(pi)==12 and len(mu)==1 and len(nu)==4 and len(v)==10)
    require(all(len(t)==10 for t in pi+mu+nu) and all(len(t)==4 for t in v))
    res=[]
    for i,(a,y) in enumerate(pairs):
        p=pi[i]
        j=pairs.index((swap[a],swap[y]))
        require(tuple(p[b] for b in g)==pi[j])
        require(all(g[b]==b or not p[b] or not p[g[b]] for b in range(10)))
        h=KL(p,mu[0])
        b=1+KL(p,nu[a])
        l=sum(w*log_up(1/v[s][y]) for s,w in enumerate(p) if w)
        res.append((h,b,l))
    return res

def upper():
    obj=json.loads(gzip.decompress(Path(__file__).with_name('certificate.json.gz').read_bytes()))
    basic=[(0,1,2),(2,1,H),(2,1+H,0)]
    costs=[[q]*12 for q in basic]+[cost(row) for row in obj['heads']]
    # Outside the rectangle the constant label or direct A / Y suffices.
    require(2-F(2,5)<target and H+(2-H)/5-H/25<target and H<2)
    def recipe(w):
        ids=[j for j,z in w]
        require(all(type(j)==int and 0<=j<len(costs) for j in ids))
        pr=norm([z for j,z in w])
        return [[sum(p*costs[j][i][l] for j,p in zip(ids,pr)) for l in range(3)] for i in range(12)]
    cells=set()
    best=F(0)
    tests=0
    for i,j,d,recipes in obj['cells']:
        require(all(type(t)==int and t>=0 for t in (i,j,d)))
        n=2**d
        require(i<n and j<2*n and len(recipes)==4 and (i,j,d) not in cells)
        cells.add((i,j,d))
        tables=[recipe(w) for w in recipes]
        points=[]
        for a,b in product(range(2),repeat=2):
            u=F(i+a,5*n)
            t=F(j+b,25*n)-F(1,25)
            points.append((u+t,u-t))
        def eval_at(s,t,x):
            h,b,v=tables[s][x]
            a,c=points[t]
            return a*h+(1-a)*b+(1-c)*(v-1)
        for s in range(4):
            for t in range(s+1):
                for x in range(12):
                    val=(eval_at(s,t,x)+eval_at(t,s,x))/2
                    require(val<target,(i,j,d,s,t,x,val))
                    best=max(best,val)
                    tests+=1
    # Prefix-free dyadic rectangles, with exactly the full area.
    for i,j,d in cells:
        require(all((i>>s,j>>s,d-s) not in cells for s in range(1,d+1)))
    require(sum(F(1,4**d) for i,j,d in cells)==2)
    return dict(channels=len(costs)-3,direct=len(basic),cells=len(cells),
                max_depth=max(t[2] for t in cells),pair_checks=tests,upper=dec(best))

if __name__=='__main__':
    u=upper()
    lo=lower()
    require(F(lo['restricted_lower'])>F('1.61383975'))
    print(json.dumps(dict(upper=u,lower=lo),indent=2))
