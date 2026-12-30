"""Variable-sized mathematical observations. No labels or verifier calls."""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
import numpy as np
from finite.reference.equality import edge

REDUCE = ("min", "max", "mean", "sum", "span")
PAIR = ("plus", "times", "diff", "less", "more")
HATS = ("along", "toward_degree", "away_degree", "relative_step")
PLANES = ("share", "available", "blocked", "slack")


def scalar(op, vals):
    if op == "min": return min(vals)
    if op == "max": return max(vals)
    if op == "sum": return sum(vals)
    if op == "mean": return sum(vals) / len(vals)
    if op == "span": return max(vals) - min(vals)
    raise ValueError(op)


def join(op, x, y, exact=False):
    if op == "plus": return (x+y)/2
    if op == "times": return x*y
    if op == "diff": return (x-y)/2
    if op == "less": return min(x,y) if exact else np.minimum(x,y)
    if op == "more": return max(x,y) if exact else np.maximum(x,y)
    raise ValueError(op)


@lru_cache(256)
def paths(edges):
    """Paths of 2 to 4 edges. Inspect both directions, independent of labels."""
    adj = defaultdict(list)
    for t,(a,b) in enumerate(edges):
        adj[a].append((b+8,t,1))
        adj[b+8].append((a,t,0))
    def walk(vertices, steps):
        if len(steps)>=2 and vertices[0] < vertices[-1]:
            flip = tuple((i,1-b) for i,b in reversed(steps))
            yield steps, flip
        if len(steps)<4:
            for v,i,b in adj[vertices[-1]]:
                if v not in vertices:
                    yield from walk(vertices+(v,),steps+((i,b),))
    ps = tuple(pair for a in adj for pair in walk((a,),()))
    if not ps: raise ValueError("need at least one two-edge path")
    deg = tuple((len(adj[a]),len(adj[b+8])) for a,b in edges)
    return ps,deg


def observations(project, meta, a, exact=False):
    """Yield groups of options of rows. Each row has four observable channels."""
    frac = Fraction if exact else lambda n,d:n/d
    if project=="book-hats":
        ps,deg = paths(tuple(map(tuple,meta["edges"])))
        chosen = [int(b) for b in a]
        for orientations in ps:
            yield [[(int(chosen[i]==b),deg[i][chosen[i]],deg[i][1-chosen[i]],
                     (1 if chosen[i]==b else -1)*(2*s+1-len(steps)))
                    for s,(i,b) in enumerate(steps)] for steps in orientations]
        return
    if project=="extended":
        from extended import domains
        n=4
    elif project=="noisy-w":
        from finite import domains
        n=3
    else:
        raise ValueError(project)
    i,j,k,first=a
    A,B,C=meta["planes"]
    Y,Z=domains(i,j,tuple(first),A),domains(i,k,tuple(first),B)
    for flip,(left,right) in enumerate(((Y,Z),(Z,Y))):
        for r,ys in enumerate(left):
            options=[]
            for y in ys:
                values=[]
                for c,zs in enumerate(right):
                    pos = c*n+r if flip else r*n+c
                    bit = (C>>pos)&1
                    g = sum((edge(j,k,z,y) if flip else edge(j,k,y,z))==bit for z in zs)
                    values.append((frac(g,len(zs)),g,len(zs)-g,2*g-len(zs)))
                options.append(values)
            yield options


def tensors(project, rows):
    lengths=[[],[],[]]
    leaves=[]
    for row in rows:
        meta=row["metadata"]
        for a in meta["actions"]:
            groups=list(observations(project,meta,a))
            lengths[2].append(len(groups))
            for g in groups:
                lengths[1].append(len(g))
                for alt in g:
                    lengths[0].append(len(alt))
                    leaves.extend(alt)
    return np.array(leaves,dtype=float).T.copy(),[np.asarray(v) for v in lengths]


def reductions(v, counts):
    offsets=np.cumsum(np.r_[0,counts[:-1]])
    lo=np.minimum.reduceat(v,offsets)
    hi=np.maximum.reduceat(v,offsets)
    total=np.add.reduceat(v,offsets)
    return dict(zip(REDUCE,(lo,hi,total/counts,total,hi-lo)))


def scaled(a, counts, start):
    lo=np.minimum.reduceat(a,start)
    hi=np.maximum.reduceat(a,start)
    den=hi-lo
    return (a-lo.repeat(counts))/np.where(den<1e-10,1,den).repeat(counts)


class Library:
    """Compile all single-representation columns without looking at outcomes.

    An atom is a name or name:inner:middle:outer. A rule is (op,left,right).
    Cache common subtrees once. A fitted policy pays for each labeled trial.
    """
    def __init__(self,project,rows):
        self.project=project
        self.counts=np.array([len(r["candidates"]) for r in rows])
        self.start=np.cumsum(np.r_[0,self.counts[:-1]])
        self.names=tuple(sorted(rows[0]["candidates"][0]))
        self.inputs=HATS if project=="book-hats" else PLANES
        self.features={}
        for name in self.names:
            v=np.array([c[name] for r in rows for c in r["candidates"]],float)
            self.features[name]=scaled(v,self.counts,self.start)
        x,lengths=tensors(project,rows)
        def grow(key,a,level):
            if level==3:
                self.features[key]=scaled(a,self.counts,self.start)
                return
            for op,b in reductions(a,lengths[level]).items():
                grow(key+":"+op,b,level+1)
        for name,v in zip(self.inputs,x):
            grow(name,v,0)
        self.nested=tuple(list(self.features)[len(self.names):])

    def score(self,rule):
        op,l,r=rule
        x=self.features[l]
        return x if op=="single" else join(op,x,self.features[r])

    def prior(self):
        x=self.features
        return (2*x['uncertain']+2*x['width_product']+3*x['pair_density']+x['weak_pairs'])/8


def exact_atom(name, tree, inputs):
    key,inner,middle,outer=name.split(":")
    index=inputs.index(key)
    return scalar(outer,[scalar(middle,[scalar(inner,[Fraction(v[index]) for v in opt])
                                      for opt in group]) for group in tree])


def verbatim(rule):
    op,a,b=rule
    return a if op=="single" else f"{op}({a}, {b})"
