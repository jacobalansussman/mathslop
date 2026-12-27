"""Exact certificate checker for the two six-label slices. Python 3.9+, stdlib."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import gcd
import json
from pathlib import Path
if not __debug__: raise RuntimeError("Run without -O")
def pc(s): return bin(s).count("1")
def name(s): return "".join(c for j,c in enumerate("abcdef") if s>>j&1)
def dot(x,y):
    assert len(x)==len(y)
    return sum(a*b for a,b in zip(x,y))
def primitive(x):
    x=tuple(x)
    assert all(type(a)==int for a in x)
    d=gcd(*x)
    assert d>0
    return tuple(a//d for a in x)
def group(m):
    if m=='D':
        gens=[[(u*j+v)%6 for j in range(6)] for u in [1,-1] for v in range(6)]
    else:
        gens=[a+b for a,b in product(permutations(range(3)),permutations(range(3,6)))]
    return [tuple(sum(1<<p[j] for j in range(6) if s>>j&1) for s in range(64)) for p in gens]

# Independent special constructions, proved in the companion note.
def special(m,t,s):
    if m=='D':
        if t==12:
            a,b=min(2,pc(s&21)),min(2,pc(s&42))
            return 2*(a+b)-a*b
        if t==21:
            # Two copies of the rank-3 cographic matroid of K4.
            triples={7,28,49,42}
            other={63^a for a in triples}
            return 2*min(3,pc(s))-int(s in triples)-int(s in other)
        assert t==26
        return sum(min(2,pc(s&(u|v))) for u,v in combinations([9,18,36],2))
    a,b=pc(s&7),pc(s&56)
    if t==42:a,b=b,a
    if t in (25,42):return min(4,min(a,2)+2*b)
    if t==52:
        i,j=min(2,a),min(2,b)
        return 2*i+2*j-i*j
    if t==57:return 2*b+min(2,a)*min(2,3-b)
    if t==59:return 2*a+min(2*b,2*(3-a),b*(3-a))
    if t==82:a,b=b,a
    if t in (66,82):return 2*a+(3-a)*min(2,b)
    assert t==101
    return 5*b+(3-b)*min(2,a)+a*min(2,3-b)+int(a==1 and b==2)
def check_recipes(m,data,G,keys,ids):
    lib=[]
    for target,recipe in data["recipes"]:
        assert primitive(target)==tuple(target) and len(target)==len(keys)
        kind,*arg=recipe
        def combine(rows):
            total=[Q(0)]*64
            for i,c in rows:
                assert type(i)==int and 0<=i<len(lib) and Q(c)>0 and Q(c).denominator==1
                total=[t+Q(c)*z for t,z in zip(total,lib[i])]
            return total
        if kind=="cov":
            t,=arg
            assert 0<t<64
            h=[sum(int(bool(u&s)) for u in {g[t] for g in G}) for s in range(64)]
        elif kind=="special":
            h=[special(m,arg[0],s) for s in range(64)]
        elif kind=="dual":
            i,=arg
            assert 0<=i<len(lib)
            v=lib[i]
            h=[v[63^s]-v[63]+sum(v[1<<j] for j in range(6) if s>>j&1) for s in range(64)]
        else:
            assert kind=="lift"
            g,q=map(combine,arg[0])
            b=Q(target[-1])-q[63]
            d=[Q(target[ids[1<<j]])-g[1<<j] for j in range(6)]
            assert b>=g[63] and all(d[j]>=q[1<<j] for j in range(6))
            h=[min(g[s]+sum(d[j] for j in range(6) if s>>j&1),b+q[s]) for s in range(64)]
        assert h[0]==0 and h[-1]>0
        assert all(target[ids[s]]==h[s] for s in range(1,64)), (recipe,target,[h[j] for j in keys])
        lib.append([0]+[target[ids[s]] for s in range(1,64)])
    return [tuple(lib[i][s] for s in keys) for i in data["rays"]]

# A rank with an auxiliary is either prescribed by its CI equations, or free.
# For two second requests, their free coordinates have distinct branch labels.
def rows(n):
    bits=[1<<i for i in range(n)]
    for i in bits:yield (1<<n)-1,0,(1<<n)-1-i,0
    for i,j in combinations(bits,2):
        for s in range(1<<n):
            if not s&(i|j):yield s+i,s+j,s,s+i+j
elemental={n:list(rows(n)) for n in (6,7,8)}
def expand(item,ids,k):
    f,t,proof=item
    out=Counter()
    def add(s,c,tower,branch):
        if not s:return
        if s<64:
            out[ids[s]]+=c
            return
        z=128 if s>=128 else 64
        a,b=tower[int(z==128)]
        if s==z:
            add(a,c,tower,branch);add(b,c,tower,branch);add(a|b,-c,tower,branch)
        elif s&a==a or s&b==b:add(s-z,c,tower,branch)
        else:out[(branch if z==128 else 0,s)]+=c
    paths=[(t,proof)] if t!='share' else [([proof[0],p],w) for p,w in proof[1]]
    for b,(tower,weights) in enumerate(paths,1):
        assert len(tower)<=2
        for j,(u,v) in enumerate(tower):assert 0<u<v<64<<j
        eqs=elemental[6+len(tower)]
        for j,c in weights.items():
            assert 0<=int(j)<len(eqs) and type(c)==int and c>0
            for s,sgn in zip(eqs[int(j)],(1,1,-1,-1)):add(s,c*sgn,tower,b)
    assert all(not q for i,q in out.items() if type(i)!=int)
    return primitive(out[i] for i in range(k))
def certificate(item,ids,k):
    f=expand(item,ids,k)
    assert tuple(item[0])==f
    return f

def rank(rows):
    P={}
    for x in rows:
        for j in range(len(x)):
            if not x[j]:continue
            if j not in P:
                P[j]=x
                break
            y=P[j]
            v=tuple(a*y[j]-b*x[j] for a,b in zip(x,y))
            if not any(v):break
            x=primitive(v)
    return len(P)
def enumerate_rays(A,k):
    # Start with a coordinate orthant, valid since the upper cone includes
    # elemental monotonicity and submodularity. Intersect by the certified cuts.
    R={tuple(int(i==j) for i in range(k)):((1<<k)-1)^(1<<j) for j in range(k)}
    left=list(A)
    bit=1<<k
    while left:
        def score(f):
            v=[dot(f,x) for x in R]
            return sum(t>0 for t in v)*sum(t<0 for t in v),sum(t<0 for t in v)
        f=min(left,key=score)
        left.remove(f)
        pos=[];neg=[];new={}
        for x,active in R.items():
            a=dot(x,f)
            if a==0:new[x]=active|bit
            if a>0:pos.append((x,a,active));new[x]=active
            if a<0:neg.append((x,a,active))
        for x,u,b in pos:
            for y,v,c in neg:
                common=b&c
                if pc(common)<k-2:continue
                if any(common&d==common and d!=b and d!=c for d in R.values()):continue
                z=primitive(u*j-v*i for i,j in zip(x,y))
                new[z]=common|bit
        R=new;bit<<=1
    return set(R)
def verify(m):
    data=json.loads(Path(__file__).with_name(m+".json").read_text())
    G=group(m)
    reps=[min(g[i] for g in G) for i in range(64)]
    keys=sorted(set(reps[1:]),key=lambda s:(pc(s),s))
    assert data["coords"]==list(map(name,keys))
    k=len(keys);ids=[-1]+[keys.index(i) for i in reps[1:]]
    V=check_recipes(m,data,G,keys,ids)
    A=[certificate(a,ids,k) for a in data["proofs"]]
    assert len(A)==len(set(A)) and len(V)==len(set(V)) and rank(V)==k
    assert (len(A),len(V))==((52,72) if m=='D' else (45,120))
    assert all(dot(f,x)>=0 for f in A for x in V)
    assert all(rank(x for x in V if not dot(x,f))==k-1 for f in A)
    assert all(rank(f for f in A if not dot(x,f))==k-1 for x in V)
    assert set(V)==enumerate_rays(A,k)
    print(m, "dimension", k, "facets",len(A),"rays",len(V),"all certified.")
    return data,V,A
if __name__=="__main__":
    for m in 'DS':verify(m)
