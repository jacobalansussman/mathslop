"""Check the lower bound for the adaptive single-letter orbit family only."""
from directed import F, log_up, power_up, require, dec
from itertools import combinations
from functools import lru_cache
import json

u=F(31,256)
k=1-u
x,y,z=[F(q,10**9) for q in (919936341,844258612,877076730)]

@lru_cache(None)
def negative_power(mu):
    return power_up(u*log_up(1/mu))

def check(M):
    d=len(M)
    count=depth=0
    def verify(V,h):
        nonlocal count,depth
        # Tangents to p^k at the centroid dominate the concave powers.
        mu=[sum(q)/d for q in zip(*V)]
        coeff=[negative_power(t) for t in mu]
        for p in V:
            tangent=[(u*b+k*a)*m for b,a,m in zip(mu,p,coeff)]
            total=F(0)
            for col in zip(*M):
                L=sum(a*b for a,b in zip(tangent,col))
                total+=power_up(log_up(L)/u)
                if total>1:break
            if total>1:break
        else:
            count+=1
            depth=max(h,depth)
            return
        require(h<80,('not certified',h,V))
        i,j=max(combinations(range(d),2),key=lambda ij:sum((a-b)**2 for a,b in zip(V[ij[0]],V[ij[1]])))
        mid=tuple((a+b)/2 for a,b in zip(V[i],V[j]))
        for t in (i,j):
            verify(V[:t]+[mid]+V[t+1:],h+1)
    verify([tuple(F(int(a==b)) for a in range(d)) for b in range(d)],0)
    return dict(leaves=count,max_depth=depth)

def lower():
    c=power_up(u)
    paired=check([[x,c*y],[c*y,0]])
    fixed=check([[c*c*x/2,c*y,c*y],[c*y,0,z],[c*y,z,0]])
    # Choose an explicit law with rational row group masses. Each row uses
    # weights proportional to the three allowed edge weights.
    p=F(534151,1000000)
    # Use a fixed rational law near the numerical maximizer.
    val=-p*log_up(1/(x+2*y))-(1-p)*log_up(1/(z+2*y))+u*(1-p*log_up(p)-(1-p)*log_up(1-p))
    return dict(paired=paired,fixed=fixed,restricted_lower=dec(val,False))
if __name__=='__main__':print(json.dumps(lower(),indent=2))
