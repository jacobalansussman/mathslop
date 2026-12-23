"""Controls for Note 1, exact one-batch decoding and a bounded-round strategy."""
from itertools import product
from functools import cache
from learner import SIDES, ZERO, join, require, basis, coordinates


def strings(n):
    return (''.join(t) for t in product(SIDES, repeat=n))


def swap(c):
    return 'R' if c=='L' else 'L'


def probe(prefix):
    return frozenset([prefix[:-1]+swap(prefix[-1])])


def trigger(p):
    return frozenset(p+s for s in ('','L','LR','R','RL'))


def decode_batch(d,read):
    """Known masks and low orientations, baseline 2. Exactly 2^d queries."""
    require(d>=3)
    support=[p for p in strings(d) if read(trigger(p))!=2]
    require(len(support) in (d,d+1))
    center=''.join('L' if 2*sum(p[i]=='L' for p in support)>len(support)
                   else 'R' for i in range(d))
    return center, (len(support)-d) ^ (d%2)


def rows(h):
    if h==1:
        a=[[],['']]
    elif h==2:
        a=[[],['R'],['','L'],['','R']]
    else:
        a=[[],[''],['L'*(h-2)+'R'],['L'*(h-3)+'RR']]
    return list(map(frozenset,a))


def relabel(w,orientation):
    return frozenset(''.join(c if t=='L' else swap(c)
                             for c,t in zip(p,orientation)) for p in w)


def contexts(d):
    if not d:
        return [('',0)]
    return [('L'*d,0),('L'*(d-1)+'R',0),
            ('L'*(d-2)+'RL',0) if d>=2 else ('L',1)]


@cache
def template(H):
    blocks={}
    for h in range(2,H+1):
        a=rows(h-1)
        block={}
        for b,i,j in product((0,1),range(len(a)),range(len(a))):
            w=join(b,a[i],a[j])
            block[b,i,j]=[frozenset(p+s for s in w) | (frozenset(['']) if t else ZERO)
                          for p,t in contexts(H-h)]
        blocks[h]=block
    return blocks


@cache
def plan(H):
    return frozenset(w for block in template(H).values() for ws in block.values() for w in ws)


def short_rows(h,H):
    """Use depth-one words deep in the tree, cheap singletons near the top."""
    if h<=3 or h>=H-2:
        return rows(h)
    return [ZERO,frozenset(['']),frozenset(['R']),frozenset(['L','R'])]


@cache
def local_block(H,h):
    p=short_rows(h-1,H)
    joins={(b,i,j):join(b,p[i],p[j])
           for b,i,j in product(range(2),range(len(p)),range(len(p)))}
    words=set(joins.values())
    if h!=H:
        words.update(short_rows(h,H))
    tests={w:[frozenset(a+s for s in w) | (frozenset(['']) if t else ZERO)
              for a,t in contexts(H-h)] for w in words}
    return joins,tests


def limited_rounds(H,r,read):
    """Broad family. Guess just the orientations used by each probe."""
    d=H-3
    require(1<=r<=d)
    prefix=''
    ans={}
    counts=[]
    allocation={i:set() for i in range(1,r+1)}
    for h in range(2,H+1):
        depth=H-h
        # Depths through d are partitioned in r consecutive blocks.
        j=r if depth<=2 or depth>d else (depth*r+d-1)//d
        allocation[j].add(h)
    for step in range(1,r+1):
        candidates=[prefix+s for s in strings((step*d)//r-len(prefix))]
        batch={ZERO}|{probe(t) for t in candidates}
        for h in allocation[step]:
            qs=set(w for tests in local_block(H,h)[1].values() for w in tests)
            needed=max(len(p) for w in qs for p in w)
            for suff in strings(max(0,needed-len(prefix))):
                batch.update(relabel(w,prefix+suff) for w in qs)
        new=batch-ans.keys()
        counts.append(len(new))
        require(max(map(len,batch))<=5)
        ans.update((w,read(w)) for w in new)
        extending=[t for t in candidates if ans[probe(t)]!=ans[ZERO]]
        require(len(extending)==1)
        prefix=extending[0]
    # Try the four remaining bottom orientations, checking every pivot.
    for tail in strings(2):
        o=prefix+tail
        layers={}
        for h in range(2,H+1):
            joins,tests=local_block(H,h)
            obs={w:sum(ans[relabel(q,o)]<<(2*j) for j,q in enumerate(block))
                 for w,block in tests.items()}
            if h<H:
                vecs=[obs[w] for w in short_rows(h,H)]
                if len(list(basis(vecs)))<4:
                    break
                inv=coordinates(vecs)
                require(all(v in inv for v in obs.values()))
            else:
                inv={i:i for i in range(4)}
            layers[h]={(b,j,i) if o[H-h]=='R' else (b,i,j):inv[obs[w]]
                       for (b,i,j),w in joins.items()}
        if H in layers:
            return layers,counts
    raise ArithmeticError('all relabelings failed')
