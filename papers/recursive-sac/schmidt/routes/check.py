"""Exact arithmetic for Routes.tex. Requires only Python 3.9+."""
from itertools import product
from fractions import Fraction
from math import prod
from random import Random

P = 1009
rng = Random(561207)
labels = 'ABCDEF'
triples = ['ABE','ABF','ACE','ACF']
pairs = [x+y for x in 'AD' for y in 'BCEF']
def plus(v,w,c):
    for j,x in w.items():
        a=(v.get(j,0)+c*x)%P
        if a: v[j]=a
        elif j in v: del v[j]

def rank(rows):
    table={}
    for r in rows:
        v=r.copy()
        while v:
            k=min(v)
            if k not in table:
                t=pow(v[k],-1,P)
                table[k]={j:x*t%P for j,x in v.items()}
                break
            plus(v,table[k],-v[k])
    return len(table)

def cut(T,I):
    J=[i for i in labels if i not in I]
    a=[labels.index(i) for i in I]
    b=[labels.index(i) for i in J]
    rows={}
    for t,u in T.items():
        if u%P:
            rows.setdefault(tuple(t[i] for i in a),{})[tuple(t[i] for i in b)]=u%P
    return rank(rows.values())

def wire(edges):
    T={}
    for z in product(*(range(d) for _,d in edges)):
        x=dict.fromkeys(labels,0)
        for j,(ij,d) in zip(z,edges):
            for i in ij:
                x[i]=x[i]*d+j
        T[tuple(x.values())]=1
    return T

def ratios(T):
    r={I:cut(T,I) for I in pairs+triples+['AD','BC','EF','ABC']}
    delta=Fraction(r['ABC']**4,prod(r[k] for k in triples+['AD','BC','EF']))
    tests=[Fraction(r[x]*r[y],r[z]*r[w]) for x,y,z,w in [
        ('AC','DB','ACF','ACE'),('AB','DC','ABE','ABF'),
        ('DF','AE','ABE','ACE'),('DE','AF','ABF','ACF')]]
    assert delta<=min(tests)
    return r,delta,tests

def stress():
    q=2
    n=q**4
    t0=wire([(p,q*q) for p in ('BD','CD','AE','AF')]+
            [(p,q) for p in ('BE','BF','CE','CF')])
    assert cut(t0,'ABC')==n**3
    assert all(cut(t0,I)==q**6 for I in triples)
    T=t0.copy()
    for coeff,(p,side) in zip((2,3,5,7),[('BD','EF'),('CD','EF'),('AE','BC'),('AF','BC')]):
        term=wire([(x+y,q*q) for x in p for y in side])
        assert cut(term,p)==n*n
        assert all(cut(term,I)==n for I in triples+['ABC'])
        plus(T,term,coeff)
    r,delta,tests=ratios(T)
    assert r['ABC']==n**3 and r['AD']==n**2
    assert all(r[x]==n*n for x in pairs)
    assert all(q**6<=r[x]<=q**6+4*n for x in triples)
    assert Fraction(q*q,q*q+4)**4<=delta<=1 and min(tests)>=4
    print('q=2, n=16, ranks over F_1009',r)
    print('delta',delta,'four comparisons',*[str(x) for x in tests])
    for a in range(2,101):
        assert Fraction(a**4,(1+Fraction(4,a*a))**2)>1
        assert Fraction(1,(1+Fraction(4,a*a))**4)<1
    print('rational bounds q=2,...,100 passed')

def boundary():
    for n,m in [(2,1),(2,3),(3,2)]:
        s=n*n*m
        T=wire([('AD',m),('BD',n),('CD',n),('AE',n),('AF',n)])
        r,delta,tests=ratios(T)
        assert delta==1 and r['AD']==n**4 and r['ABC']==s*n*n
        assert all(r[x]==s for x in triples)
        print('four minima s,n,h', s,n,r['AD'])
    # Three minima. Residual map D' E -> A' C is a product of two wires.
    T=wire([('BD',2),('AF',2),('AD',2),('CE',2)])
    r,delta,tests=ratios(T)
    assert [r[x] for x in triples]==[16,4,4,4]
    print('three minima',*[r[x] for x in triples], 'delta',delta)
    # Two opposite minima. Mix both D factors with distinct private inputs.
    T={}
    for i,j,e,f in product(range(2),repeat=4):
        T[(2*i+j,e^i,f^j,2*i+j,e,f)]=1
    r,delta,tests=ratios(T)
    assert [r[x] for x in triples]==[4,16,16,4]
    print('opposite minima',*[r[x] for x in triples],'delta',delta)

def basis_kernel(rows,m):
    a=[r[:] for r in rows]
    piv=[]
    for i in range(m):
        j=len(piv)
        x=next((k for k in range(j,len(a)) if a[k][i]%P),None)
        if x is None: continue
        a[j],a[x]=a[x],a[j]
        inv=pow(a[j][i],-1,P)
        a[j]=[t*inv%P for t in a[j]]
        for k in range(len(a)):
            if k!=j:
                a[k]=[(v-a[k][i]*w)%P for v,w in zip(a[k],a[j])]
        piv.append(i)
    for i in range(m):
        if i not in piv:
            v=[0]*m
            v[i]=1
            for j,k in enumerate(piv):
                v[k]=-a[j][i]%P
            yield v

def route(s,n,l,sparse):
    def val(): return rng.randrange(1,P) if rng.random()<sparse else 0
    X={(b,j,d,e):val() for b,j,d,e in product(range(n),range(l),range(s),range(n))}
    Z={(a,c,j,f):val() for a,c,j,f in product(range(s),range(n),range(l),range(n))}
    T={}
    for a,b,c,d,e,f in product(range(s),range(n),range(n),range(s),range(n),range(n)):
        v=sum(Z[a,c,j,f]*X[b,j,d,e] for j in range(l))%P
        if v:T[a,b,c,d,e,f]=v
    if cut(T,'ACF')!=l:return
    r,delta,tests=ratios(T)
    # Form spanning vectors in L x E x F, in two separate ways.
    KE=list(basis_kernel([[Z[a,c,j,f] for j in range(l) for f in range(n)]
                         for a in range(s) for c in range(n)],l*n))
    SF=[{(j,e,f):X[b,j,d,e] for j in range(l) for e in range(n) if X[b,j,d,e]}
        for b,d,f in product(range(n),range(s),range(n))]
    JE=[{(j,e,f):v[j*n+f] for j in range(l) for f in range(n) if v[j*n+f]}
        for v in KE for e in range(n)]
    u,v=r['DB'],r['AC']
    assert rank(SF)==n*u and rank(JE)==n*(l*n-v)
    lost=rank(SF)+rank(JE)-rank(SF+JE)
    assert r['ACE']==n*u-lost
    if l==s and r['ABC']==s*n*n:
        assert lost==0 and delta<=1
        assert r['ABF']==n*r['AF']
    return lost, int(r['ABC']==s*n*n)

def rounding():
    for s,n,h in product(range(1,13),range(1,13),range(1,13)):
        x=min(s,n,h)
        for m in (2,4,10):
            S,N,Y=s**m,n**m,x**m
            w=(S+Y-1)//Y
            assert w<=S and w*Y>=S and w*w*Y*N<=4*(max(s*s,n*n,Fraction(s*s*n*n,h)))**m
            assert Fraction(w*N,S*N*N)<=Fraction(2,(n*x)**m)
    # Realize the ceiling with a non-divisor, s=3, n=h=2, m=2.
    X=wire([('AD',3),('DE',2),('DF',2),('BE',2),('BF',2)])
    X={i:v for i,v in X.items() if i[3]<9}
    assert cut(X,'BD')==36 and cut(X,'AD')<=4
    assert max(cut(X,k) for k in triples+['ABC'])<=12
    print('rounding inequalities and 12-to-9 restriction passed')

if __name__=='__main__':
    boundary()
    rounding()
    data=[route(s,n,l,p) for s,n in [(2,2),(3,2),(2,3)] for l in (s,s+1,2*s)
          for p in (0.25,0.6,1.0) for _ in range(8)]
    data=[x for x in data if x is not None]
    assert len(data)>100 and any(d for d,_ in data)
    print('minimal factorizations',len(data),'nonzero losses',sum(x>0 for x,_ in data),
          'invertible targets',sum(y for _,y in data))
    stress()
