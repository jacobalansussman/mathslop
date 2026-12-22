"""Rational certificate for the full-trace construction, Note 12."""
from directed import F, log_up, require, dec
from pathlib import Path
from itertools import product, permutations
import gzip,json

H=log_up(F(3))
target=F(1606832,1000000)
bit=range(2)
def flip(a,t):
    return a^int(t and a<2)
traces=[(a,b,c,flip(y,b*c)) for a,y in permutations(range(4),2)
        for b,c in product(bit,repeat=2)]
def kind(t):
    a,b,c,d=t
    return 2*int(a>=2)+int(d>=2)
def symmetry():
    for t in traces:
        a,b,c,d=t
        images=[]
        for i,j,r,f in product(bit,repeat=4):
            alpha=flip(a,(j*b)^r)^int(f and a>=2)
            delta=flip(d,(i*c)^(i*j)^r)^int(f and d>=2)
            images.append((alpha,b^i,c^j,delta))
        for q in traces:
            k=kind(t)
            require(images.count(q)==(16//[8,16,16,8][k] if kind(q)==k else 0))

def norm(row):
    require(all(type(x)==int and x>=0 for x in row) and sum(row)>0)
    return tuple(F(x,sum(row)) for x in row)
def cost(data):
    sizes,weights,offsets,mu,nu,rho,v=data
    require(all(type(j)==int and j>=1 for j in sizes))
    n=len(sizes)
    d=sum(sizes)
    require(len(weights)==len(offsets)==48)
    pi=[norm(row) for row in weights]
    require(all(len(row)==n for row in offsets+pi))
    require(len(mu)==len(rho)==2 and len(nu)==len(v)==8)
    require(all(len(row)==d for row in mu+nu+rho+v))
    mu,nu,rho=[[norm(row) for row in mat] for mat in (mu,nu,rho)]
    # Row 2D+C, column (W,right orientation). Normalize over D.
    last=[[norm([v[2*y+c][i] for y in range(4)]) for i in range(d)] for c in bit]
    res=[[F(0)]*4 for _ in range(4)]
    counts=[0]*4
    for t,s,p in zip(traces,offsets,pi):
        a,b,c,y=t
        k=kind(t)
        counts[k]+=1
        at=0
        for z,o,w in zip(sizes,s,p):
            require(type(o)==int and 0<=o<z)
            i=at+o
            j=at+(o+b*c)%z
            at+=z
            if not w:continue
            vals=[log_up(w/mu[b][i]),log_up(w/rho[c][j]),
                  1+log_up(w/nu[2*a+b][i]),log_up(1/last[c][j][y])]
            for l in range(4):
                res[k][l]+=w*vals[l]
    return [[row[side]/cnt,row[2]/cnt,row[3]/cnt]
            for side in bit for row,cnt in zip(res,counts)]

def upper():
    obj=json.loads(gzip.decompress(Path(__file__).with_name('certificate.json.gz').read_bytes()))
    basic=[(0,1,2),(2,1,H),(2,1+H,0)]
    costs=[[q]*8 for q in basic]+[cost(row) for row in obj['heads']]
    # Outside the rectangle the constant label or direct A / Y suffices.
    require(2-F(2,5)<target and H+(2-H)/5-H/25<target and H<2)
    def recipe(w):
        ids=[j for j,z in w]
        require(all(type(j)==int and 0<=j<len(costs) for j in ids))
        pr=norm([z for j,z in w])
        return [[sum(p*costs[j][i][l] for j,p in zip(ids,pr)) for l in range(3)] for i in range(8)]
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
                for x in range(8):
                    val=(eval_at(s,t,x)+eval_at(t,s,x))/2
                    require(val<target,(i,j,d,s,t,x,val))
                    best=max(best,val)
                    tests+=1
    # Prefix-free dyadic rectangles, with exactly the full area.
    for i,j,d in cells:
        require(all((i>>s,j>>s,d-s) not in cells for s in range(1,d+1)))
    require(sum(F(1,4**d) for i,j,d in cells)==2)
    return dict(channels=len(costs)-3,direct=len(basic),cells=len(cells),
                max_depth=max(t[2] for t in cells),checks=tests,upper=dec(best))


if __name__=="__main__":
    symmetry()
    print(json.dumps(upper(),indent=2))
