"""Exact checks for the two projection modes and the prism example."""
from fractions import Fraction as F
from itertools import combinations,permutations
from directed import require
import json

def modes():
    X=list(permutations(range(4),2))
    k=F(225,256)
    a=(1,1,-1,-1)
    def mean(h,I):
        return F(sum(h[t] for t in I),len(I))
    out=[]
    for sign in (-1,1):
        h={(x,y):a[x]+sign*a[y] for x,y in X}
        lam=k*(1-sign*F(1,3))
        for x,y in X:
            projected=k*(mean(h,[t for t in X if t[0]==x])+mean(h,[t for t in X if t[1]==y]))
            require(mean(h,X)==0 and projected==lam*h[x,y])
        out.append(str(lam))
    return out

def prism():
    V=set(range(6))
    edges={frozenset(p) for p in combinations(V,2) if p[0]//3==p[1]//3 or p[0]%3==p[1]%3}
    G={(x,e) for e in edges for x in e}
    require(len(G)==18 and all(sum(v in e for e in edges)==3 for v in V))
    require(all(len(e)==2 for e in edges))
    require(all(len(e&f)<2 for e,f in combinations(edges,2)))
    automorphisms=[p for p in permutations(range(6)) if {frozenset(p[i] for i in e) for e in edges}==edges]
    images={frozenset((p[x],frozenset(p[i] for i in e)) for p in automorphisms) for x,e in G}
    require(len(images)==2 and set.union(*[set(z) for z in images])==G)
    a=max(F(sum(v in t and w in t for t in edges),3) for v,w in combinations(V,2))
    b=max(F(len(e&f),2) for e,f in combinations(edges,2))
    require(a==F(1,3) and b==F(1,2))
    return dict(tuples=len(G),automorphisms=len(automorphisms),orbits=sorted(map(len,images)),
                fractions=[str(a),str(b)])

def transitions():
    # From the slope formula in Theorem 8. All inequalities here are exact.
    out=[]
    for delta in [F(1,4),F(1,100),F(1,1000),F(1,10000)]:
        q=F(3,4)+delta
        h=F(3,4)/q
        g=lambda t:q*t+(t*t-1)/4
        require(F(3,4)<=h<1 and g(h)>0)
        # Integral of f over [h,1]
        val=q*(1-h**3)/6-F(3,16)*(1-h*h)
        # exp(-v) >= 1-v >= 1-2(1-h)/h, and exp(-v)<=1.
        lo=val*(1-2*(1-h)/h)/(2*(1+q)*delta**2)
        hi=val/(2*(h+g(h))*delta**2)
        require(0<lo<hi)
        out.append(dict(q=str(q),lower=(lo*10**6).__floor__(),upper=(hi*10**6).__ceil__()))
    require(F(1,2)*F(1,2)/F(7,4)*F(2,3)==F(2,21))
    return out

if __name__=='__main__': 
    print(json.dumps(dict(modes=modes(),prism=prism(),scaled_gain_millionths=transitions()),indent=2))
