"""Transfer a language of likely zeros, with exact counterexample repair."""
from itertools import product
from functools import lru_cache
from language import LETTERS,GRAPHS,graph,learn,value,distinguish,step,Span,dot

def contexts(model,k):
    """Find every length-k prefix/suffix of a nonzero answer on the
    LEARNED machine, without using true graph labels or a word cutoff."""
    u,M,v=model
    def basis(v,m):
        S=Span()
        todo=[v]
        out=[]
        while todo:
            z=todo.pop()
            if not S.add(z):continue
            out.append(z)
            todo.extend(step(z,T) for T in m.values())
        return out
    reach=basis(u,M)
    obs=basis(v,{a:list(zip(*T)) for a,T in M.items()})
    def advance(v,w):
        for a in w:v=step(v,M[a])
        return v
    prefix=set()
    suffix=set()
    for word in product(LETTERS,repeat=k):
        w="".join(word)
        if any(dot(advance(u,w),y) for y in obs):prefix.add(w)
        if any(dot(advance(x,w),v) for x in reach):suffix.add(w)
    return prefix,suffix

def infer(models,k):
    left=set()
    right=set()
    for model in models:
        p,s=contexts(model,k)
        left.update(p)
        right.update(s)
    return sorted(left),sorted(right)

def sparse(target,filters):
    # All predictions are provisional. Even with a bad transfer prior we
    # eventually fall back to fully observed queries on any repeated mismatch.
    @lru_cache(None)
    def ask(w):return value(target,w)
    skip=set()
    observed=set()
    counter=[]
    def predict(w):
        if w in observed:return ask(w)
        if any(len(w)>=i and (w[:i] not in p or w[-i:] not in s)
               for i,(p,s) in enumerate(filters,1)):
            skip.add(w)
            return 0
        observed.add(w)
        return ask(w)
    def verify(m):
        w=distinguish(target,m)
        counter.append(w)
        if w is not None:
            observed.add(w)
            ask(w)
        return w
    # On each mismatch, observe its whole Hankel block if a masked answer
    # was wrong. Never allow a surrogate to certify itself.
    rows=[""]
    cols=[""]
    from language import independent,inverse
    for round_index in range(32):
        prefixes=[rows[i] for i in independent([[predict(u+v) for v in cols] for u in rows])]
        suffixes=[cols[j] for j in independent([[predict(u+v) for u in prefixes] for v in cols])]
        H=[[predict(u+v) for v in suffixes] for u in prefixes]
        inv=inverse(H)
        def coord(w):return step([predict(w+v) for v in suffixes],inv)
        m=(coord(""),{a:[coord(u+a) for u in prefixes] for a in LETTERS},
                   tuple(predict(u) for u in prefixes))
        w=verify(m)
        if w is None:
            return dict(queries=ask.cache_info().currsize,witnesses=counter,
                        dimension=len(H),bypassed=len(skip-observed))
        incompatible=ask(w)!=0 and any(len(w)>=i and (w[:i] not in p or w[-i:] not in s)
                    for i,(p,s) in enumerate(filters,1))
        if incompatible or counter.count(w)>1:
            # The repeated witness can come from a mistaken table entry.
            observed.update(skip)
            filters=[]
        for i in range(len(w)+1):
            if w[:i] not in rows:rows.append(w[:i])
            if w[i:] not in cols:cols.append(w[i:])
    raise RuntimeError("outer iteration budget exhausted")

def target_graph(nodes,i):
    e=tuple(int(i==j) for j in range(len(nodes)))
    return e,graph(nodes),e

def run():
    models=[]
    for nodes in GRAPHS[:5]:
        tar=target_graph(nodes,0)
        models.append(learn(lambda w:value(tar,w),lambda m:distinguish(tar,m))["machine"])
    filters=[infer(models,k) for k in (1,2,3)]
    tests=[]
    for nodes in GRAPHS[5:]:
        for i in [0,len(nodes)-1]:
            tar=target_graph(nodes,i)
            # Same exact checker and observation model. Extra challenge
            # reverses the start from lowest to highest prime.
            base=learn(lambda w:value(tar,w),lambda m:distinguish(tar,m))
            t=dict(nodes=nodes,root=nodes[i],reversed=bool(i),
                   cold=dict(queries=base["queries"],witnesses=[u["witness"] for u in base["trace"]]))
            for k in range(4):
                s=sparse(tar,filters[:k])
                if s["dimension"]<len(base["minor"]):raise ArithmeticError()
                t[str(k)]=s
            if t["0"]["queries"]!=base["queries"]:raise ArithmeticError()
            tests.append(t)
    totals={}
    for reverse in [False,True]:
        totals[str(reverse)]={policy:[sum(v[policy]["queries"] for v in tests if v["reversed"]==reverse),
                                      sum(len(v[policy]["witnesses"]) for v in tests if v["reversed"]==reverse)]
                             for policy in ("cold","0","1","2","3")}
    return dict(masks=filters,tests=tests,totals=totals)

if __name__=="__main__":
    r=run()
    print(r["masks"],r["totals"])
