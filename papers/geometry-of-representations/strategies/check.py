"""Reproduce the finite checks using Python 3.10+ standard library."""
from collections import Counter
from itertools import product, combinations_with_replacement
import json
from random import Random
from strategies import Graph, require, bits
from planes import add, plane, make_trace, offset, all_traces, encode, step, bounds

def strategies_test():
    traces=[(a,b,c,a^b^c) for a,b,c in product(range(2),repeat=3)]
    g=Graph(traces)
    sizes=[len(r) for r in g.rows]
    reduced=g.compress()
    require(sizes==[1,225,225,1] and reduced==[1,28,25,1])
    intervals=list(combinations_with_replacement(range(4),2))
    weights=[{ij:1} for ij in intervals]
    rng=Random(34517)
    weights+=[{ij:rng.randrange(7) for ij in intervals} for _ in range(10)]
    for w in weights:
        val,_=g.solve(w)
        require(val==g.solve(w,False)[0]==g.brute(w))
    value,path=g.solve({(0,3):1})
    require(bits(value,g.total)==2)
    count=0
    for m in (2,3,4,5,6):
        for _ in range(12):
            x=tuple(dict.fromkeys(tuple(rng.randrange(3) for j in range(m+1)) for t in range(4)))
            g=Graph(x,[rng.randint(1,8) for t in x])
            w={ij:rng.randint(0,4) for ij in combinations_with_replacement(range(m+1),2)}
            v,r=g.solve(w)
            require(v==g.solve(w,False)[0]==g.brute(w))
            count+=1
    return dict(width=sizes,classes=reduced,prices=len(weights),paths_per_price=sizes[1]*sizes[2],
                full_interval_optimum=bits(value,len(traces)),one_path=path,weighted_instances=count)

def buffer_test():
    # The deadline calculation for successive packets of small integer widths.
    count=0
    for m in range(1,5):
        for b in product(range(3),repeat=m):
            for r in product(range(3),repeat=m):
                pending=0
                for i in reversed(range(m)):
                    pending=max(0,pending+b[i]-r[i])
                    require(pending==max(sum(b[i:j])-sum(r[i:j]) for j in range(i,m+1)))
                count+=1
    return count

def check_decoder(p,traces,curved):
    label,packets=encode(p,traces,curved)
    old=tuple(t[0] for t in traces)
    for i,u in enumerate(packets):
        old,label=step(p,curved,i,len(packets)-1,old,label,u)
        require(old==tuple(t[i+1] for t in traces))
    require(not label)

def projection_test():
    cases=[]
    for p,s in ((3,1),(3,2),(3,3),(5,1)):
        counts=[]
        for curved in (False,True):
            counts=[Counter() for _ in range(s+2)]
            for t in all_traces(p,s,curved):
                for j,row in enumerate(counts):
                    row[t[:j]+t[j+1:]]+=1
                # On the diagonal every trace is tested in all three roles.
                check_decoder(p,(t,)*3,curved)
            require(all(len(row)==p**(2*(s+1)) and set(row.values())=={p} for row in counts))
        cases.append(dict(prime=p,middle_stages=s,both_families=2*p**(2*s+3)))
    rng=Random(7293)
    blocks=0
    for p in (3,5,17,101):
        for s in (1,2,3,6,10,30):
            for curved in (False,True):
                for _ in range(25):
                    n=3*rng.randint(1,6)
                    t=tuple(make_trace(p,tuple((rng.randrange(p),rng.randrange(p))
                            for j in range(s+1)),rng.randrange(p),curved) for _ in range(n))
                    check_decoder(p,t,curved)
                    blocks+=1
    return dict(exhaustive=cases,total=sum(r['both_families'] for r in cases),independent_blocks=blocks)

def tensor_test():
    # Use integer f=g^2 to avoid any numerical tolerance in the cubic bound.
    rng=Random(854)
    checked=0
    for p in (3,5,7,11,17):
        v=plane(p)
        index={a:i for i,a in enumerate(v)}
        rows=[[index[add(p,a,offset(p,t,True))] for t in range(p)] for a in v]
        seen=Counter(tuple(sorted((i,j))) for row in rows for i,j in combinations_with_replacement(row,2) if i!=j)
        require(max(seen.values())==1)
        for _ in range(50):
            g=[rng.randrange(10) for a in v]
            u=sum(k**3 for k in g)
            total=sum(sum(g[i]**2 for i in row)**3 for row in rows)
            require(max(0,total-p*u*u)**3<=27*p*p*u**6)
            checked+=1
        if p==3:
            for g in product(range(3),repeat=9):
                u=sum(k**3 for k in g)
                total=sum(sum(g[i]**2 for i in row)**3 for row in rows)
                require(max(0,total-p*u*u)**3<=27*p*p*u**6)
                checked+=1
            # Check the two-copy bilinear inequality on random subsets.
            for _ in range(500):
                S={i for i in product(range(9),repeat=2) if rng.randrange(2)}
                T={i for i in product(range(9),repeat=2) if rng.randrange(2)}
                e=sum((x,y) in T for a,b in S for x in rows[a] for y in rows[b])
                # (p+3 p^(2/3))^2 < 86 at p=3. Use a rational LOWER
                # bound 2.08 < 3^(2/3) to test a slightly stronger inequality.
                require((e**3)*100**2 <= (p*100+3*208)**2*(len(S)*len(T))**2)
    return dict(cubic_tests=checked,rectangle_tests=500)

if __name__=='__main__':
    print(json.dumps(dict(strategies=strategies_test(),buffer_schedules=buffer_test(),
                          planes=projection_test(),tensor=tensor_test(),
                          rates=[bounds(p) for p in (5,17,101,1009,1000003)]),indent=2))
