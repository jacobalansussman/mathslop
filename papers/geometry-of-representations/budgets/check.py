"""Reproduce the finite checks of Note 6 with CPython 3.10+."""
from collections import Counter
from itertools import combinations, permutations, product
from fractions import Fraction as F
from math import log2, comb
from random import Random
import json
from switches import (require,make_table,mul,inverse,normalize,classify,stable_cuts,
                      sign_rank,exact_weights,edge_components,greedy_list,roundtrip)


def colorings(table):
    n=len(table[0][0])
    return [(a,i,j,d) for a,i,j,d in product(range(n),range(2),range(2),range(n))
            if d!=table[i][j][a]]


def four():
    one=tuple(range(4))
    p4=list(permutations(one))
    good=set()
    component_shapes=Counter()
    branches=0
    for g in p4:
        table=make_table(g)
        actual=classify(table)=='attains'
        cuts=list(stable_cuts(table))
        require((sign_rank(4,cuts)==3)==actual)
        if actual:
            good.add(g)
            exact_weights(table)
        component_shapes[str(edge_components(table))]+=1
        for a,b,c,d in colorings(table):
            count=0
            for k in map(set,combinations(one,2)):
                j=set(table[b][c][x] for x in k)
                if a in k and d not in j:
                    count+=1
                    require(len(set(one)-j)==2)
                    branches+=1
            require(count==2)
    # Re-label both endpoint alphabets. Independently derive the permutation
    # traversed by going around the switch square once from row 0.
    counts=Counter()
    for a,b,c,d in product(p4,repeat=4):
        raw=[[a,b],[c,d]]
        norm,l,r=normalize(raw)
        cycle=mul(inverse(b),mul(d,mul(inverse(c),a)))
        require(norm==make_table(cycle))
        require(all(mul(norm[i][j],l[i])==mul(r[j],raw[i][j])
                    for i,j in product(range(2),repeat=2)))
        counts[cycle]+=1
    require(len(counts)==24 and set(counts.values())=={24**3})
    return dict(tables=sum(counts.values()),normalized=len(counts),good_normalized=len(good),
                good_raw=sum(counts[p] for p in good),one_copy_choices=branches,
                graph_component_sizes=dict(sorted(component_shapes.items())))


def cycles(n,minimum=1):
    if not n:
        yield ()
    for k in range(minimum,n+1):
        for other in cycles(n-k,k):
            yield (k,)+other


def representative(shape):
    result=[]
    for n in shape:
        i=len(result)
        result.extend(list(range(i+1,i+n))+[i])
    return tuple(result)


def compare(table,stats):
    n=len(table[0][0])
    answer=classify(table)
    rank=sign_rank(n,stable_cuts(table))
    require((answer=='attains')==(rank==n-1))
    if answer=='attains':
        exact_weights(table)
    stats[answer]+=1


def groups():
    rng=Random(522857)
    types=Counter()
    cases=Counter()
    for n in (4,6,8,10,12):
        ident=tuple(range(n))
        for shape in cycles(n):
            compare(make_table(representative(shape)),types)
        for _ in range(40):
            g,h=(tuple(rng.sample(ident,n)) for _ in range(2))
            compare([[ident]*3,[ident,g,h]],cases)
        if n%4==0:
            g=tuple(i^1 for i in ident)
            h=tuple(i^2 for i in ident)
            compare([[ident]*3,[ident,g,h]],cases)
    six=make_table((1,0,3,2,5,4))
    require(classify(six)=='odd orbit count')
    return dict(single_generator_types=dict(types),two_generators=dict(cases),
                six_color_rank=sign_rank(6,stable_cuts(six)))


def demo():
    runs=0
    ls={n:greedy_list(n) for n in range(1,8)}
    for p in permutations(range(4)):
        table=make_table(p)
        if classify(table)!='attains':
            continue
        for n in (1,2,3):
            for block in product(colorings(table),repeat=n):
                require(roundtrip(table,block,ls[n])==tuple(zip(*block))[1:])
                runs+=1
    rng=Random(4021)
    for _ in range(120):
        a,b,c=(tuple(rng.sample(range(4),4)) for _ in range(3))
        g=rng.choice([p for p in permutations(range(4)) if classify(make_table(p))=='attains'])
        d=mul(b,mul(g,mul(inverse(a),c)))
        tbl=[[a,b],[c,d]]
        block=tuple(rng.choices(colorings(tbl),k=4))
        require(roundtrip(tbl,block,ls[4])==tuple(zip(*block))[1:])
    return dict(exhaustive=runs,raw_relabelings=120,cover_sizes={n:len(ls[n]) for n in ls})


def constants():
    # All entropy upper bounds use h(x) <= x log2(3/x).
    e=F(1,10**13)
    theta=F(1,256)
    require(3**200<2**317)  # log2 3 < 1.585
    penalty=2-F(317,200)-2*(3*theta*8+6*theta)
    require(penalty>F(18,100))
    overlap=e/(theta**2)
    tiny=e/theta
    require(3/tiny < 2**37)
    fail=overlap+(e+2*overlap+2*tiny*37)/F(18,100)
    err=F(1,10**7)
    require(fail+tiny<err and 3/err<2**25)
    w=2*err
    require(3/w<2**24 and 2*fail+tiny<w)
    h=24*w
    f=(25+3)*err
    defect=4*e+3*f+4*h
    require(defect<F(3,10**5))
    # Any bad orbit loses at least log2(24/23) > 1/18 bits.
    require(24**18>2*23**18)
    extra=2*w*(24+2)
    lower=(F(1,3)-2*w)/18
    upper=24**2*defect+2*e+f+extra
    require(lower>F(18,1000)>upper)
    return dict(epsilon=str(e),bad_mass_cap=str(err),membership_cap=str(w),contradiction_lower=str(lower),
                contradiction_upper=str(upper),strict_separation=lower>upper)


def pair_test():
    # Check the normalized posterior sizes on the one-copy half-set test.
    cases=0
    for k in range(2,71):
        n=2*k
        require(F(comb(n,k),comb(n-2,k-1))==F(n*(n-1),k*k))
        require(F(comb(n-1,k-1),comb(n-2,k-1))==F(n-1,k))
        cases+=1
    return cases


if __name__=='__main__':
    print(json.dumps(dict(four=four(),group_checks=groups(),codes=demo(),
                          constants=constants(),alphabet_counts=pair_test(),
                          reference_numbers=dict(baseline=round(log2(3),12),
                          universal_upper=round(4/(4-log2(3)),12))),indent=2))
