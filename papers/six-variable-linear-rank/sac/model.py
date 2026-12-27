"""Integer forms for the six-label complexes. Each row is nonnegative."""
from itertools import combinations,permutations,product
from math import gcd
def sub(s):
    mask=s
    while s:
        yield s
        s=(s-1)&mask
def parts(s):
    if not s:
        yield ()
    else:
        a=s&-s
        for L in parts(s^a):
            yield (a,)+L
            for i,b in enumerate(L):
                yield L[:i]+(b|a,)+L[i+1:]
def row(*args):
    d={}
    for s,v in args:
        for i,a in v.items():d[i]=d.get(i,0)+a*s
    return {i:a for i,a in d.items() if a}
def vec(i):return {i:1}
def group(m,n):
    if m=='D':G=[[(a*i+b)%6 for i in range(6)] for a in [1,-1] for b in range(6)]
    elif m=='S':G=[a+b for a,b in product(permutations(range(3)),permutations(range(3,6)))]
    elif m=='C':G=[[(i+b)%6 for i in range(6)] for b in range(6)]
    else:G=[list(range(n))]
    return [tuple(sum(1<<p[i] for i in range(n) if s>>i&1) for s in range(1<<n)) for p in G]
def zero(L,i):return L[i] if i<len(L) else {}
def unite(X,Y):return [row((1,zero(X,i)),(1,zero(Y,i))) for i in range(max(len(X),len(Y)))]
class Cone:
    def __init__(self,m,n=6,merges=True,limit=6,depth=99,omit=False):
        self.top=N=(1<<n)-1
        G=group(m,n)
        self.G=G
        self.m=m
        self.names=sorted({min(g[s] for g in G) for s in range(1,N+1)},key=lambda s:(s.bit_count(),s))
        self.n=len(self.names)
        self.h=h=[{}]+[vec(self.names.index(min(g[s] for g in G))) for s in range(1,N+1)]
        self.rows={}
        self.seen={}
        self.depth=depth
        self.omit=omit
        for i in range(n):self.add(row((1,h[N]),(-1,h[N^(1<<i)])),('mono',i))
        for T in range(1<<n):
            for s in sub(N^T):
                for L in parts(s):
                    if len(L)<=limit:self.build(T,tuple(sorted(L)),merges)
    def add(self,r,tag):
        if r:
            g=gcd(*r.values())
            self.rows.setdefault(tuple(sorted((i,v//g) for i,v in r.items())),tag)
    def build(self,T,L,merges):
        # All axes are disjoint here. Canonicalization shares variables.
        assert all(a>0 and a&T==0 for a in L) and all(not a&b for a,b in combinations(L,2))
        T,L=min((g[T],tuple(sorted(g[a] for a in L))) for g in self.G)
        if (T,L) in self.seen:return self.seen[T,L]
        k=len(L)
        if k==1:
            d=[row((1,self.h[T|L[0]]),(-1,self.h[T]))]
        else:
            Y=self.build(T,L[:-1],merges)
            Z=self.build(T|L[-1],L[:-1],merges)
            d=[]
            for i in range(k-2):
                d.append(vec(len(self.names)))
                self.names.append((T,L,i))
            last={}
            for s,V in [(1,Y),(-1,Z),(-1,d)]:
                for i,v in enumerate(V):last=row((1,last),(s*(-1)**(k-2+i),v))
            d.append(last)
            for i,v in enumerate(d):self.add(v,('dim',T,L,i))
        self.seen[T,L]=d
        if k>=3:
            for a in L:
                R=tuple(b for b in L if b!=a)
                self.les(d,self.build(T,R,merges),self.build(T|a,R,merges),(T,L,a))
            if merges:
                for a,b in combinations(L,2):
                    R=tuple(c for c in L if c not in (a,b))
                    self.les(d,unite(self.build(T,R+(a,),merges),self.build(T,R+(b,),merges)),self.build(T,R+(a|b,),merges),(T,L,a,b))
        return d
    def les(self,X,Y,Z,tag):
        # k = image from X, r = image from Y, c = connecting image from Z.
        c={}
        for i in range(max(len(X),len(Y),len(Z))):
            k=row((1,zero(X,i)),(-1,c))
            r=row((1,zero(Y,i)),(-1,k))
            c=row((1,zero(Z,i)),(-1,r))
            if i<=self.depth:
                if not (self.omit and len(tag)==4 and len(tag[1])==6 and i==2):
                    self.add(k,tag+('k',i))
                self.add(r,tag+('r',i))
                self.add(c,tag+('c',i))
        assert not c
def rev(c):
    # The complementary contraction reverses cohomological degrees.
    co=[]
    for s in c.names[:c.n]:
        co.append(row((1,c.h[c.top^s]),(-1,c.h[c.top]),*((1,c.h[1<<i]) for i in range(c.top.bit_length()) if s>>i&1)))
    for T,L,i in c.names[c.n:]:
        a=c.build(c.top^T^sum(L),L,True)
        co.append(a[len(L)-2-i])
    return co
def swap(c):
    co=rev(c)
    for r,tag in list(c.rows.items()):c.add(row(*[(v,co[j]) for j,v in r]),('dual',tag))
    return c
def feedback(c,low=0,high=10,top=6,withZ=True):
    # Rank table on the images in cochains modulo boundaries, with H^i adjoined.
    N=c.top
    G=c.G
    def sign(x,y):return row((1,x),(-1,y))
    for T,L in list(c.seen):
        k=len(L)
        if k<2 or k>top:continue
        U=N^T^sum(L)

        bits=[1<<i for i in range(N.bit_length()) if U>>i&1]+list(L)
        masks=[sum(J) for j in range(len(bits)+1) for J in combinations(bits,j)]
        b=c.build(T,L,True)
        obs={}
        for S in masks:
            d=c.build(T|S,L,True) if S&sum(L)==0 else [{}]*len(b)
            co={}
            q={}
            for i in range(k-1):
                prev=co
                if S:
                    merged=c.build(T,L+(S,),True) if S&sum(L)==0 else b
                    ker=sign(merged[i],co)
                    co=row((1,d[i]),(-1,b[i]),(1,ker))
                else:ker=co={}
                F=row(*[(u,c.h[M])for J in combinations(L,i) for M,u in [(T|sum(J)|S,1),(T|sum(J),-1)]])
                # The previous cokernel contributes even if the boundary image is small.
                y=sign(sign(F,q),prev)
                q=sign(y,ker)
                obs[i,S]=(y,q,ker)
        for i in range(max(0,low),min(k-1,high+1)):
            for S in masks:
                y,q,r=obs[i,S]
                if withZ:
                    c.add(sign(b[i],r),('res',T,L,i,S))
                avail=[a for a in bits if not a&S]
                for a in avail:
                    Y,Q,R=obs[i,S|a]
                    c.add(sign(Q,q),('monoQ',T,L,i,S,a))
                    if withZ:c.add(sign(R,r),('monoK',T,L,i,S,a))
                for a,l in combinations(avail,2):
                    for j in ([0,1] if withZ else [1]):
                        c.add(row(*[(u,obs[i,M][j])for M,u in [(S|a,1),(S|l,1),(S,-1),(S|a|l,-1)]]),('sh',T,L,i,S,a,l,j))
    return c
def core(c):
 for m in [s for s in range(64) if s.bit_count()==3]:
    A=[1<<i for i in range(6) if m>>i&1]
    B=[1<<i for i in range(6) if not m>>i&1]
    f=row((4,c.h[m]),(-1,c.h[63^m]),*((-2,c.h[m^a]) for a in A),*((-2,c.h[m|b])for b in B),*((1,c.h[m^a|b])for a in A for b in B))
    c.add(f,('core',m))
 return c

def enhanced(m,omit=False):
    return swap(core(feedback(Cone(m,omit=omit))))
