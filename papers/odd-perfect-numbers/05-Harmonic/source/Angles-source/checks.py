"""Deterministic finite checks for Returning divisors. Use Python 3.10+."""
from itertools import product, combinations
from math import gcd, isqrt
from fractions import Fraction

def phi3(x):
    return x*x+x+1

def phi5(x):
    return (x*x+x+1)*x*x+x+1

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c-b*d

def norm(x):
    a,b=x
    return a*a-a*b+b*b

def powers(vals):
    z=1,0
    for a in vals:
        z=mul(z,a)
    return z

def multiply_polynomials(f,g):
    h=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            h[i+j]+=a*b
    return h

def reduce_cubic(f):
    a=list(f)+[0,0]
    quo=[0]*(len(a)-2)
    for i in range(len(a)-1,1,-1):
        quo[i-2]=a[i]
        a[i-1]-=a[i]
        a[i-2]-=a[i]
    return quo,tuple(a[:2])

def lift():
    choices=[(0,1),(-1,-1)]
    count=0
    norms=[]
    for e,f in product(range(2),repeat=2):
        rows=[choices[0],choices[e],choices[f]]
        last=next(x for x in choices+[(1,0)] if powers(rows+[x])==(1,0))
        rows.append(last)
        F=[1]
        for t in rows:
            F=multiply_polynomials(F,t)
        F[0]-=1
        D,rem=reduce_cubic(F)
        assert rem==(0,0)
        _,d=reduce_cubic(D)
        assert norm(d)>0
        norms.append(norm(d))
        for q in range(7,601,3):
            if not prime(q):
                continue
            for p in range(q):
                if phi3(p)%q:
                    continue
                C=phi3(p)//q
                for k2,k3 in product(range(-1,3),repeat=2):
                    ks=[0,k2,k3]
                    vals=[a+b*p for a,b in rows]
                    P=p*(vals[1]+k2*q)*(vals[2]+k3*q)
                    r=phi5(q)*pow(P,-1,q*q)%(q*q)
                    assert (r-vals[3])%q==0
                    ks.append((r-vals[3])//q)
                    G=[0,0]
                    for i,k in enumerate(ks):
                        pair=powers(rows[:i]+rows[i+1:])
                        G=[u+k*v for u,v in zip(G,pair)]
                    v,u=mul((d[0]-d[1],-d[1]),(1-G[0],-G[1]))
                    assert (norm(d)*C-u*p-v)%q==0
                    count+=1
    print("Cubic orientations, nonzero norms",norms)
    print("Second-order modular lifts",count)

def forms():
    count=0
    for q in range(7,200,3):
        if not prime(q): continue
        for p in range(2,400):
            if phi3(p)%q: continue
            A,B,C=q,2*p+1,phi3(p)//q
            for sign,k in product([-1,1],range(-4,5)):
                X,Y,Z=A,sign*B+2*k*A,C+sign*k*B+k*k*A
                assert 4*X*Z-Y*Y==3 and X*Z==phi3((Y-1)//2)
                for c in [1,2,7]:
                    ar,br,cr=Fraction(Z,c),Y,c*X
                    assert 4*ar*cr-br*br==3
                    assert (cr/c,br,c*ar)==(A,Y,Z)
                count+=1
    print("Frame switches with three crossings each",count)

def conics():
    n=0
    dirs=[(x,y) for x in range(4) for y in range(-3,4) if gcd(x,y)==1]
    for (x,y),(z,t) in product(dirs,repeat=2):
        a,b,c=x*x,x*y,y*y
        u,v,w=z*z,z*t,t*t
        if a*w==c*u: continue
        D=a*w+c*u
        E,F,G=2*v*v*b-D*v,2*b*b*v-D*b,2*b*b*v*v+D*b*v-D*D
        assert D>0 and (len(set([-v*v,E,D+G,F,-b*b]))>1 or (b==v==0 and D==1))
        for A in [Fraction(i,j) for i in (1,2,5) for j in (1,3)]:
            q,r=a*A+b+c/A,u*A+v+w/A
            assert -v*v*q*q+D*q*r-b*b*r*r+E*q+F*r+G==0
            n+=1
    print("Two-supplier conic substitutions",n)

def signed():
    # A balanced circuit or the difference of two unbalanced triangles.
    # Test the Eisenstein quotient in both cases with actual prime labels.
    vertices=[7,13,19,31,37]
    edges=[(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)]
    root={q:min(x for x in range(2,q) if phi3(x)%q==0) for q in vertices}
    def residue(v,s):
        q=vertices[v]
        return root[q] if s==1 else q-1-root[q]
    def find_label(u,v,s,t):
        q,r=vertices[u],vertices[v]
        x,y=residue(u,s),residue(v,t)
        p=x+q*((y-x)*pow(q,-1,r)%r)
        while p%6!=5:
            p+=q*r
        while not prime(p) or any(phi3(p)%(b*b if b in (q,r) else b)==0 for b in vertices):
            p+=6*q*r
        return p
    labels={(u,v,s,t):find_label(u,v,s,t) for u,v in edges
             for s,t in product([-1,1],repeat=2)}
    checks=0
    for signs in product([-1,1],repeat=6):
        col=[]
        for i,(u,v) in enumerate(edges):
            col.append((u,v,signs[i],-signs[(i//3)*3+(i+1)%3]))
        for reverse in [False,True]:
            C=col[:]
            if reverse:
                for i in [2,5]:
                    u,v,s,t=C[i]
                    C[i]=u,v,s,-t
            z=[1,1,1]+[-signs[0]*signs[3]]*3
            balance=[0]*len(vertices)
            den=1
            n=1
            factors=[]
            for j,(u,v,s,t) in zip(z,C):
                p=labels[u,v,s,t]
                q,r=vertices[u],vertices[v]
                balance[u]+=j*s
                balance[v]+=j*t
                den*=q
                assert phi3(p)%(q*r)==0
                n*=phi3(p)//(q*r)
                factors.append((p,-1) if j==1 else (p+1,1))
            assert all(b==0 for b in balance)
            a,b=powers(factors)
            assert a%den==b%den==0 and norm((a//den,b//den))==n
            checks+=1
    print("Signed Eisenstein quotients",checks)

def graph_test():
    # For each order 5 through 8 enumerate all labelled simple 4-regular
    # graphs. Up to 8 vertices every such graph is connected.
    def generate(adj,first):
        if first>=len(adj):
            yield adj
            return
        choices=[i for i in range(first+1,len(adj)) if adj[i].bit_count()<4]
        for others in combinations(choices,4-adj[first].bit_count()):
            v=adj[:]
            for j in others:
                v[first]|=1<<j
                v[j]|=1<<first
            yield from generate(v,first+1)
    result=[]
    for n in range(5,9):
        count=0
        full=(1<<n)-1
        for adj in generate([0]*n,0):
            boundary=[0]*(full+1)
            for s in range(1,full+1):
                bit=s&-s
                i=bit.bit_length()-1
                boundary[s]=boundary[s^bit]+4-2*(adj[i]&s).bit_count()
            cuts=[s for s in range(1,full) if boundary[s]<=4]
            two=[s for s in cuts if boundary[s]==2]
            U=min(two,key=int.bit_count) if two else full
            S=min([s for s in cuts+[full] if (s&U)==s and s.bit_count()>=2],
                  key=int.bit_count)
            assert S.bit_count()>=3
            assert all(min((s&S).bit_count(),(S&~s).bit_count())<=1 for s in cuts)
            assert 4*S.bit_count()-boundary[S]>2*(S.bit_count()-1)
            count+=1
        result.append(count)
    assert result==[1,15,465,19355]
    print("Cut selection, labelled graphs by order 5 to 8",result)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Please enable assertions")
    lift()
    forms()
    conics()
    signed()
    graph_test()
    print("Finite checks passed")
