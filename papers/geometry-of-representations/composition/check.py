"""Reproduce all finite checks with python3 check.py. Standard library only."""
from collections import defaultdict
from itertools import product, combinations
from math import prod, comb
from random import Random
import json
from cosets import group_test
from compose import (apply, basis, column_codes, graph_schedule, interval_demands,
                     label_path, linear_map, local_demand, memory_bits, min_packets,
                     read_step, require, residual_code)


def partitions(n):
    def visit(row):
        if len(row)==n:
            yield row
        else:
            for label in range(max(row)+2):
                yield from visit(row+(label,))
    return tuple(visit((0,)))


def nonlin_optimum(u,v,w,q0,q1):
    # Enumerate every partition of the sources refining the middle snapshot.
    n=len(u)
    options=[]
    for j in partitions(n):
        if not all(v[a]==v[b] for a,b in combinations(range(n),2) if j[a]==j[b]):
            continue
        def degree(a,b):
            return max(len({y for x,y in zip(a,b) if x==k}) for k in set(a))
        if degree(j,w)<=q1:
            options.append(((degree(u,j)+q0-1)//q0,degree(v,j)))
    return min(max(pair) for pair in options)


def test_linear():
    spaces=((),(1,),(2,),(3,),(1,2))
    ratesets=tuple(product(range(3),repeat=3))
    count=decodes=optima=nonlin=0
    for U in product(spaces,repeat=4):
        D=interval_demands(U)
        traces=tuple(tuple(apply(rows,x) for rows in U) for x in range(4))
        for (i,j),entry in D.items():
            require(local_demand(traces,i,j)==2**entry)
        required={}
        for rates in ratesets:
            count+=1
            codes=column_codes(U,rates)
            k=memory_bits(D,rates)
            required[rates]=k
            require(tuple(len(r[0]) for r in codes)==k)
            for i,cap in enumerate(rates):
                old=U[i]+codes[i][0]+codes[i][1]
                new=U[i+1]+codes[i+1][0]
                require(len(codes[i][1])<=cap)
                decoder=linear_map(old,new)
                for x in range(4):
                    require(apply(decoder,apply(old,x))==apply(new,x))
                    decodes+=1
        for caps in ratesets:
            optima+=1
            schedule,packing=min_packets(D,caps+(0,))
            require(all(a<=b for a,b in zip(required[schedule],caps)))
            best=min(sum(r) for r,m in required.items() if all(a<=b for a,b in zip(m,caps)))
            require(best==sum(schedule)==sum(D[i,j]-caps[i] for i,j in packing))
            require(all(j<=k for (_,j),(k,_) in zip(packing,packing[1:])))
            one=tuple(max(0,D[i,i+1]-caps[i]) for i in range(3))
            require((sum(one)==best)==all(x<=y for x,y in zip(required[one],caps)))
        if not U[-1]:
            for r,s in product(range(3),repeat=2):
                costs=memory_bits(interval_demands(U[:3]),(r,s))
                truth=nonlin_optimum(*list(zip(*traces))[:3],2**r,2**s)
                require(truth==2**max(costs))
                nonlin+=1
    rng=Random(12709)
    for _ in range(500):
        U=[basis(tuple(rng.randrange(1<<12) for _ in range(rng.randrange(13)))) for _ in range(7)]
        rates=tuple(rng.randrange(6) for _ in range(6))
        codes=column_codes(U,rates)
        require(tuple(len(r[0]) for r in codes)==memory_bits(interval_demands(U),rates))
        for i,r in enumerate(rates):
            require(len(codes[i][1])<=r)
            old=U[i]+codes[i][0]+codes[i][1]
            new=U[i+1]+codes[i+1][0]
            decoder=linear_map(old,new)
            for bit in range(12):
                require(apply(decoder,apply(old,1<<bit))==apply(new,1<<bit))
    return dict(linear_schedules=count,decoded_transitions=decodes,
                min_cost_cases=optima,nonlinear_partition_optima=nonlin,larger_cases=500)


def test_paths():
    count=paths=0
    # Every nonempty binary successor set, with both vertices initially possible.
    options=((0,),(1,),(0,1))
    for rows in product(options,repeat=6):
        G=[{0:rows[2*i],1:rows[2*i+1]} for i in range(3)]
        traces=[p for p in product(range(2),repeat=4)
                if all(p[i+1] in G[i][p[i]] for i in range(3))]
        for q in product((1,2),repeat=3):
            count+=1
            needs,offsets=graph_schedule(G,q)
            for p in traces:
                paths+=1
                label,packets=label_path(p,G,offsets,q)
                for i in range(3):
                    require(label<needs[i][p[i]])
                    out,label=read_step(i,p[i],label,packets[i],G,offsets,q)
                    require(out==p[i+1])
                require(label==0)
            for i in range(4):
                actual=max(needs[i][p[i]] for p in traces)
                vals=[local_demand(traces,i,j)/prod(q[i:j]) for j in range(i,4)]
                require(max(vals)<=actual<=sum(vals))
    return dict(graph_schedules=count,decoded_paths=paths)


def triangle():
    # One copy. Every possible C menu of length two, allowing arbitrary
    # reuse across all inputs. Smaller menus can be enlarged.
    pairs=[frozenset(set(range(3))-{a}) for a in range(3)]
    def count(a,menus):
        if pairs[a] in menus:
            return 1
        return 2 if pairs[a]<=set().union(*menus) else 100
    for K in (1,2,3):
        menus=list(combinations(pairs,K))
        if any(all(count(a,x)+count(a,y)<=K for a in range(3)) for x,y in product(menus,repeat=2)):
            break
    require(K==3)
    # Two copies. Per middle word keep six complete neighborhoods. When
    # omitted, a neighborhood is covered by its two first-coordinate shifts.
    X=tuple(product(range(3),repeat=2))
    neigh={a:{c for c in X if all(i!=j for i,j in zip(a,c))} for a in X}
    require(len({tuple(sorted(row)) for row in neigh.values()})==9)
    usage=defaultdict(int)
    for skip in (0,1,2,0):
        keep={a for a in X if sum(a)%3!=skip}
        require(len(keep)==6)
        for a in X:
            chosen={a} if a in keep else {((a[0]+s)%3,a[1]) for s in (1,2)}
            require(chosen<=keep and neigh[a]<=set.union(*(neigh[b] for b in chosen)))
            for c in neigh[a]:
                require(any(c in neigh[b] and len(neigh[b])<=4 for b in chosen))
            usage[a]+=len(chosen)
    require(max(usage.values())==6)
    require(2*4*9 > 5*(4+9))
    # Check the fourth-power distance sum in the analytic lower bound.
    for n in range(1,13):
        require(sum(comb(n,j)*2**j*16**(n-j) for j in range(n+1))==18**n)
    return dict(K1=K,K2=6,two_copy_loads=[usage[a] for a in X])


def regular_tests():
    schedules=paths=0
    def grow(frontier, degrees):
        if not degrees:
            yield frontier
            return
        options = ((0,),(1,)) if degrees[0]==1 else ((0,1),)
        for children in product(options,repeat=len(frontier)):
            new = tuple(prefix+(v,) for prefix,row in zip(frontier,children) for v in row)
            yield from grow(new,degrees[1:])
    for degrees in product((1,2),repeat=3):
        for traces in grow(((0,),(1,)),degrees):
            for q0 in range(1,degrees[0]+1):
                schedules+=1
                states,dec,e,counts=residual_code(traces,q0)
                require(e==degrees and counts[0]*q0==e[0])
                for i in range(1,4):
                    # Direct equality of complete suffix sets, independent
                    # of the backward child-signature calculation.
                    suffixes=defaultdict(set)
                    for p in traces:
                        suffixes[p[:i+1]].add(p[i+1:])
                    for a,b in combinations(suffixes,2):
                        if a[-1]==b[-1]:
                            require((states[i][a]==states[i][b])==(suffixes[a]==suffixes[b]))
                    require(counts[i]==max(len({frozenset(v) for p,v in suffixes.items()
                                                if p[-1]==a}) for a in (0,1)))
                for t in traces:
                    paths+=1
                    label=None
                    for i in range(3):
                        # Follow the exact desired transition in the decoder table.
                        dest=(t[i+1],states[i+1][t[:i+2]])
                        labels=range(counts[0]) if i==0 else (label,)
                        packets=range(q0 if i==0 else e[i])
                        options=[(k,u) for k in labels for u in packets if dec[i][t[i],k,u]==dest]
                        require(len(options)==1)
                        k,u=options[0]
                        visible,label=dec[i][t[i],k,u]
                        require(visible==t[i+1] and label<counts[i+1])
    # There are three distinct suffix sets when the middle symbol is a bit.
    triangle=tuple((a,b,c) for a,b,c in product(range(3),range(2),range(3)) if a!=c)
    require(residual_code(triangle,1)[-1]==(2,3,1))
    return dict(regular_schedules=schedules,decoded_paths=paths)


if __name__=='__main__':
    print(json.dumps(dict(linear=test_linear(),paths=test_paths(),triangle=triangle(),cosets=group_test(), regular=regular_tests()),indent=2))
