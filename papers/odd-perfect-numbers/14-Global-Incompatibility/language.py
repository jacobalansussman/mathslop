"""Learn a linear state space from exact word queries and counterexamples.
No graph, matrices or dimension are given to learn(). All counts are integral.
"""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from collections import deque
from math import isqrt

def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))

def valuation(n,p):
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v

LETTERS="DU"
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
def graph(nodes):
    if len(set(nodes))!=len(nodes) or not all(prime(p) and p%6==1 for p in nodes):
        raise ValueError(nodes)
    m=[[valuation(q*q+q+1,p) for q in nodes] for p in nodes]
    if max(map(sum,m))>2: raise ValueError("oversubscribed internal prime")
    return {a:[[x*int((p<q)==(a=="U")) for x,q in zip(row,nodes)]
              for p,row in zip(nodes,m)] for a in LETTERS}

def step(v,m):
    ans=[0]*len(m[0])
    for u,row in zip(v,m):
        if u:
            for i,x in enumerate(row):
                if x: ans[i]+=u*x
    return tuple(ans)

def dot(x,y):return sum(a*b for a,b in zip(x,y))

class Span:
    def __init__(self):
        self.rows={}
    def add(self,row):
        r=list(row)
        for i in range(len(r)):
            v=r[i]
            if not v:continue
            if i not in self.rows:
                self.rows[i]=tuple(Q(x,v) for x in r)
                return True
            r=[a-v*b for a,b in zip(r,self.rows[i])]
        return False

def independent(table):
    span=Span()
    return [i for i,row in enumerate(table) if span.add(row)]

def inverse(matrix):
    n=len(matrix)
    M=[list(map(Q,r))+[Q(i==j) for j in range(n)] for i,r in enumerate(matrix)]
    for k in range(n):
        j=next(i for i in range(k,n) if M[i][k])
        M[k],M[j]=M[j],M[k]
        M[k]=[x/M[k][k] for x in M[k]]
        for i in range(n):
            if i!=k:
                M[i]=[a-M[i][k]*b for a,b in zip(M[i],M[k])]
    return [r[n:] for r in M]

def value(machine,w):
    v,M,t=machine
    for a in w:v=step(v,M[a])
    return dot(v,t)

def distinguish(x,y):
    """Exact equivalence oracle. Only the separating word escapes."""
    ix,X,tx=x
    iy,Y,ty=y
    S=Span()
    q=deque([(ix,iy,"")])
    while q:
        u,v,w=q.popleft()
        if dot(u,tx)!=dot(v,ty):return w
        if not S.add(u+v):continue
        for a in LETTERS:q.append((step(u,X[a]),step(v,Y[a]),w+a))
    return None

def learn(ask,oracle,initial=()):
    # Only word counts and a challenge word when the machine is wrong.
    @lru_cache(None)
    def observe(w):return ask(w)
    rows=[""]
    cols=list(dict.fromkeys(["",*initial]))
    trace=[]
    while True:
        table=[[observe(u+v) for v in cols] for u in rows]
        prefixes=[rows[i] for i in independent(table)]
        tab=[[observe(u+v) for u in prefixes] for v in cols]
        suffixes=[cols[j] for j in independent(tab)]
        h=[[observe(u+v) for v in suffixes] for u in prefixes]
        inv=inverse(h)
        def coord(w):
            return step([observe(w+v) for v in suffixes],inv)
        pred=(coord(""),{a:[coord(u+a) for u in prefixes] for a in LETTERS},
              tuple(observe(u) for u in prefixes))
        w=oracle(pred)
        trace.append(dict(dimension=len(h),queries=observe.cache_info().currsize,witness=w,
                      guess=None if w is None else str(value(pred,w)),
                      answer=None if w is None else observe(w)))
        if w is None:break
        old=len(rows)+len(cols)
        for i in range(len(w)+1):
            if w[:i] not in rows:rows.append(w[:i])
            if w[i:] not in cols:cols.append(w[i:])
        if old==len(rows)+len(cols):
            rows=list(dict.fromkeys(rows+[u+a for u in rows for a in LETTERS]))
            cols=list(dict.fromkeys(cols+[a+v for v in cols for a in LETTERS]))
    return dict(trace=trace,prefixes=prefixes,suffixes=suffixes,minor=h,
                machine=pred,queries=observe.cache_info().currsize)

def experiment():
    records=[]
    library=[]
    for i,ns in enumerate(GRAPHS):
        e=(1,)+(0,)*(len(ns)-1)
        target=(e,graph(ns),e)
        def ask(w):return value(target,w)
        def oracle(m):return distinguish(target,m)
        cold=learn(ask,oracle)
        warm=learn(ask,oracle,library)
        if len(cold["minor"])!=len(warm["minor"]):raise ArithmeticError()
        if i<5:library=list(dict.fromkeys(library+cold["suffixes"]))
        checks=0
        for n in range(11):
            for t in product(LETTERS,repeat=n):
                w="".join(t)
                if ask(w)!=value(cold["machine"],w) or ask(w)!=value(warm["machine"],w):
                    raise ArithmeticError(w)
                checks+=1
        records.append(dict(nodes=ns,edges=target[1],cold=cold,reuse=warm,
                            split="development" if i<5 else "challenge",checks=checks))
    return dict(records=records,library=library)

if __name__=="__main__":
    result=experiment()
    for r in result["records"]:
        print(r["nodes"],[(z["dimension"],z["witness"]) for z in r["cold"]["trace"]],
              r["cold"]["queries"],r["reuse"]["queries"],len(r["reuse"]["trace"]))
