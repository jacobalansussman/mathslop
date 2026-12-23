"""Independent rank and prediction tests for Note 3. Standard library only."""
from itertools import product
from pathlib import Path
from collections import Counter
import json
from structure import Program,rank,reduce_vectors,all_words,learn,learn_union,blocks,check,size,diversity
from feedback import compare,discover,join
from examples import reference,random_machine,plus_point,uniform,base_rule


def basis(vecs):
    seq=list(vecs)
    return [seq[i] for i in reduce_vectors(seq)[0]]


def intrinsic(P,p=2):
    """Independent reachability and dual-space calculation on supplied tables."""
    H=len(P.widths)+1
    reach={1:basis(P.inputs.values())}
    for h in range(2,H):
        A=reach[h-1]
        reach[h]=basis(join(P.layers[h],b,x,y) for b,x,y in product('01',A,A))
    tests=[1<<i for i in range(p)]
    ranks=[]
    for h in range(H-1,0,-1):
        n=P.widths[h-1]
        forms=set()
        for b,sibling,t in product('01',reach[h],tests):
            x=y=0
            for (a,i,j),z in P.layers[h+1].items():
                if a==b and (t&z).bit_count()%2:
                    x^=((sibling>>j)&1)<<i
                    y^=((sibling>>i)&1)<<j
            forms.update((x,y))
        tests=basis(forms)
        ranks.append(rank(sum(((t&u).bit_count()&1)<<i for i,u in enumerate(reach[h]))
                          for t in tests))
    return tuple(reversed(ranks))


def unit(H):
    # An all-zero implementation with positive ambient dimensions.
    return Program(1,{'0':0,'1':0},(1,)*(H-1),{h:{} for h in range(2,H+1)})


def sweep():
    counts=Counter()
    for k in (1,2,3,4):
        trials=6 if k<4 else 2
        for i in range(trials):
            P=random_machine(4,k,140*k+i)
            seen=set()
            def ask(w):
                check(w not in seen)
                seen.add(w)
                return P.run(w)
            Q,a=learn(4,k,ask)
            check(Q.widths==intrinsic(P) and compare(P,Q) is None)
            if i==0:
                for w in all_words(4):
                    check((w in seen)==(diversity(w)<=k))
                    check(P.run(w)==Q.run(w))
            counts[k]+=1
    H=5
    def parity(w):
        return w.count('1')%2
    Q,a=learn(H,2,parity)
    P=Program(1,{'0':1,'1':2},(2,)*(H-1),
              {h:{(b,i,j):((1<<p) if h<H else p)
                  for b,i,j in product('01',range(2),range(2))
                  for p in [(int(b)+i+j)%2]} for h in range(2,H+1)})
    check(compare(P,Q) is None and Q.widths==(2,2,2,2))
    return dict(height4=counts,height5_parity=a)


def budget():
    H=4
    caps=[(2,1,2),(2,2,1)]
    possible={}
    for w in all_words(H):
        ds=tuple(map(len,blocks(w)[:-1]))
        if any(all(x<=y for x,y in zip(ds,k)) for k in caps):
            possible[w]=ds
    check(len(possible)==288)
    for w,ds in possible.items():
        Q,q=learn_union(H,caps,lambda u:int(w==u))
        check(q==len(possible) and Q.widths==ds)
        check(compare(Q,plus_point(unit(H),w)) is None)
    for a,b in product(range(6),range(2)):
        # Dense examples satisfying one of the two incomparable profiles.
        dims=caps[b]
        R=random_machine(4,2,a+713)
        values={'0':1,'1':2}
        tables={h:{(c,i,j):v%((1<<dims[h-1]) if h<4 else 4)
                   for (c,i,j),v in R.layers[h].items() if max(i,j)<dims[h-2]}
                for h in range(2,5)}
        P=Program(1,values,dims,tables)
        Q,q=learn_union(H,caps,P.run)
        check(q==288 and Q.widths==intrinsic(P) and compare(P,Q) is None)
    return dict(profiles=caps,possible=len(possible),dense_trials=12)


def exceptions():
    levels={h:list(all_words(h)) for h in [2,3]}
    def bottom(u):
        if not u:
            return 8
        n=len(u)//2
        return base_rule(u[0],bottom(u[1:n+1]),bottom(u[n+1:]))
    multiplicities=Counter(bottom(u) for u in levels[3])
    check(min(multiplicities.values())==5)
    a=levels[2]
    v=[bottom(w) for w in a]
    residue=Counter()
    for i,j in product(range(8),repeat=2):
        subset={i,j}
        residue[len(subset)+rank(v[t] for t in range(8) if t not in subset)-rank(v)]+=1
    check(residue=={0:1,1:27,2:36})
    # Independent calculation on the actual perturbed programs.
    # Every candidate with just one type at height three is included.
    P=reference(8)
    hist=Counter()
    for pattern in levels[3]:
        for top in product('01',repeat=5):
            word=pattern
            for b in top:
                word=b+word+word
            dims=intrinsic(plus_point(P,word))
            check(dims[0]==2 and dims[2:]==(5,)*5)
            hist[dims[1]]+=1
    check(hist=={4:64,5:1728,6:2304})
    return dict(height3_states=multiplicities,height2_pair_increments=residue,
                height8_uniform_block_cases=sum(hist.values()),height2_ranks=hist,
                width_five=hist[4]+hist[5])


def trials():
    results=[]
    for H in (5,8):
        P=reference(H)
        for name,T in [('base',P),('all ones',plus_point(P,'1'*((1<<H)-1))),
                       ('repeated block',plus_point(P,uniform(H,'0111000'))),
                       ('last bit',plus_point(P,'0'*((1<<H)-2)+'1'))]:
            def task(Q):
                w=compare(T,Q)
                if w is not None:
                    check(T.run(w)!=Q.run(w))
                return w
            A,r=discover(H,T.run,task)
            check(A.widths==intrinsic(T))
            check(r['failures']==sum(A.widths))
            results.append(dict(height=H,case=name,widths=A.widths,failures=r['failures'],
                                membership=r['membership']))
            if H==8 and name=='all ones':
                Path('pivots.json').write_text(json.dumps(r,indent=2)+'\n')
    for i in range(20):
        P=random_machine(4,(i%4)+1,322+i)
        A,r=discover(4,P.run,lambda q:compare(P,q))
        check(A.widths==intrinsic(P) and sum(A.widths)==r['failures'])
    return results


if __name__=='__main__':
    summary=dict(sizes={h:[size(h,k) for k in range(1,6)] for h in range(2,9)})
    for name,fun in [('sweep',sweep),('budget',budget),('feedback',trials),('exceptions',exceptions)]:
        summary[name]=fun()
        print(name,summary[name],flush=True)
    Path('results.json').write_text(json.dumps(summary,indent=2)+'\n')
