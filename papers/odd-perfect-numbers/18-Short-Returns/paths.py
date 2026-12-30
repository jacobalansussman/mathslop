"""Controls on the original ten induced square networks, local paths,
and weighted test networks. Missing copies are lost, never self-loops."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
# Same inputs as 14-Global-Incompatibility/language.py.
GRAPHS=[
    (13,61),
    (43,307,631),
    (31,331,5233),
    (7,19,31,127,331,5233,5419),
    (7,19,31,127,331,5233,5419,42073),
    (103,109,139,181,499,571,3571),
    (7,19,31,127,139,181,313,331,499,5419),
    (7,19,31,37,127,331,1009,5419),
    (7,19,109,127,139,181,313,499,5419),
    (7,19,37,127,139,181,313,499,1009,5419)]

def prime(x):
    return x>1 and all(x%j for j in range(2,isqrt(x)+1))

def val(x,p):
    assert x and p>1
    j=0
    while x%p==0:
        x//=p
        j+=1
    return j

def rows(exp):
    assert all(prime(x) and a>0 for x,a in exp.items())
    out={p:sum(p**j for j in range(a+1)) for p,a in exp.items()}
    P={p:{x:F(val(z,p),a) for x,z in out.items() if z%p==0}
       for p,a in exp.items()}
    assert all(sum(r.values())<=1 for r in P.values())
    return P

def times(P,p,D,L,covered):
    # Explicitly enumerate each path without a prior hit. A flat
    # path expansion and the backward recursion must agree.
    prob=[F(0)]*(D+1)
    todo=[(x,1,w) for x,w in P[p].items() if x in covered]
    while todo:
        i,t,w=todo.pop()
        if i==p:
            prob[t]+=w
        elif t<D:
            for j,a in P[i].items():
                if a*L>=1:todo.append((j,t+1,w*a))
    return prob

def cumulative(P,p,D,L,covered):
    g=[{v:F(v==p) for v in P}]
    for t in range(1,D):
        g.append({v:F(1) if v==p else sum((a*g[t-1][w] for w,a in P[v].items()
                                              if L*a>=1),F(0)) for v in P})
    opt=sum((a*g[-1][x] for x,a in P[p].items() if x in covered),F(0))
    return opt,g

def induced():
    graphs=[]
    for vertices in GRAPHS:graphs.append({v:2 for v in vertices})
    # Local arithmetic assignments from 05-Harmonic/QuarterGap and
    # 17-Stationarity/Learning. No assumption of global consistency.
    graphs.extend([{3:4,2801:1,7:4,11:2},{3:4,5:1,11:4},{3:2,1277:1,13:318}])
    results=[]
    for exp in graphs:
        P=rows(exp)
        for p in P:
            for L in (2,4,10,318):
                opt,g=cumulative(P,p,9,L,set(P))
                counts=times(P,p,9,L,set(P))
                assert sum(counts)==opt
                if exp.get(2801) and p==3 and L>=4:
                    # Includes a two-step shortcut, tested separately.
                    assert P[3][2801]*P[2801][7]*P[7][11]*P[11][3]==F(1,16)
                results.append((len(exp),p,L,str(opt),[i for i,c in enumerate(counts) if c]))
    return dict(tests=len(results),multiple=sum(len(u[-1])>1 for u in results),
                max=str(max(F(u[-2]) for u in results)),cases=results)

def levels():
    # Superpose distinct directed cycles with a common root. One rare
    # diversion makes an otherwise certain return fail on one branch.
    counts=inside=small=0
    for D,L,width in product(range(3,8),range(2,6),range(3,10)):
        p=0
        b={}
        def edge(x,y,m):
            row=b.setdefault(x,{})
            row[y]=row.get(y,0)+m
        total=10**(3*D)
        for branch in range(1,width+1):
            n=2+((branch-1)%(D-1))
            path=[0]+[branch*100+i for i in range(1,n)]+[0]
            for x,y in zip(path,path[1:]):edge(x,y,total*branch)
        # Tiny extra cycle through 101 can exit the chosen duration.
        rare=[0,101]+list(range(5000,5000+D))+[0]
        for x,y in zip(rare,rare[1:]):edge(x,y,1)
        h={x:sum(row.values()) for x,row in b.items()}
        for x in h:assert sum(row.get(x,0) for row in b.values())==h[x]
        P={x:{y:F(m,h[x]) for y,m in row.items()} for x,row in b.items()}
        opt,g=cumulative(P,p,D,L,set(P))
        assert sum(times(P,p,D,L,set(P)))==opt<1
        t0=F(1,10**D)
        eta=t0*L**(D-2)
        assert eta<F(1,2)
        level={}
        for t in range(1,D):
            for x in P:
                if x!=p and g[t][x]>=1-t0*L**(D-1-t):level.setdefault(x,t)
        for x,t in level.items():
            smallmass=0
            for y,w in P[x].items():
                if L*w>=1:
                    assert y==p or level[y]<t
                else:smallmass+=w
            assert smallmass<=eta
            small+=bool(smallmass)
        U=set(level)|{p}
        J=sum(m for x in U for y,m in b[x].items() if y not in U)
        assert sum(h[x] for x in level)<=4*D*h[p]
        assert J<=h[p]*(1-opt)/t0+eta*sum(h[x] for x in level)
        # All possible single-seed choices, checking the residual cut.
        for x in level:
            S={p,x}
            for i in range(D):
                S|={y for v in S-{p} for y,w in P[v].items() if L*w>=1}
            assert S<=U and len(S)<=1+sum(L**i for i in range(level[x]))
            JS=sum(m for v in S for y,m in b[v].items() if y not in S)
            assert JS<=J+sum(h[y] for y in U-S)
            inside+=1
        counts+=1
    assert small>0
    return counts,inside,small

def infinite_start():
    # First-stage congruences for the untuned 13,7 construction.
    # This is an admissible local progression, not the infinite induction.
    from math import prod
    step=4*3*5*7*11
    hits=[]
    for i in range(1,1000):
        t=i*step-1
        if not prime(t) or val(1+t+t*t,13)!=1:continue
        n=(t-1)//2
        if any(n%q==0 for q in [2,3,5,7,11,13]):continue
        assert pow(7,n,t)==1
        # Uniform over admissible e>t^3, length 3e at t.
        # u=v_t(G_n(7))< t/2, so b*c < (2/(t-3))/(6*t^2).
        assert F(2,t-3)*F(1,6*t*t)<F(27,t**3)
        hits.append(t)
    assert hits
    return len(hits),min(hits)
