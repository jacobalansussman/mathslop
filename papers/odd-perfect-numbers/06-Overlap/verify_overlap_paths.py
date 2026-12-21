"""Arithmetic checks for Odd-perfect-overlap-paths.md. Python 3.10+.
Use python3 verify_overlap_paths.py [upper_bound]. No nonstandard modules.
The search includes every odd prime source p <= upper_bound.
"""
from itertools import product
from math import gcd,prod,isqrt
from sys import argv
from collections import defaultdict,Counter

def check(v):
    if not v:raise ArithmeticError('check failed')

def F(p):return p*p+p+1
def G(p):return F(p)//(3 if p%3==1 else 1)
def Q(u):
    a,b=u
    return a*a+3*a*b+3*b*b
def add(u,v,i=1,j=1):
    return (i*u[0]+j*v[0],i*u[1]+j*v[1])
def T(u,v):return Q(add(u,v))-Q(u)-Q(v)
def det(u,v):return u[0]*v[1]-u[1]*v[0]
def split(b,r):
    l=add(b,r)
    x=add(b,r,2,3)
    a=add(b,r,1,2)
    y=add(b,r,1,3)
    return [(b,l),(x,l),(x,a),(y,a),(y,r)]

def geometry():
    b,r=(1,0),(0,1)
    k=split(b,r)
    for a,c in k:check(abs(det(a,c))==1)
    w=[b,k[0][1],k[1][0],k[2][1],k[-1][0],r]
    check([abs(det(w[i],w[i+3])) for i in range(3)]==[2]*3)
    all_v={t for u,v in k for ij in split(u,v) for t in ij}
    check(len(all_v)==26)
    cert=[(7,9),(1,6),(3,2),(5,3),(2,3),(1,4),(2,9),(3,7)]
    for s,(i,j) in enumerate(cert):
        check((i,j) in all_v and i+j>=5)
        check((i+s*j if s<7 else j)%7==0)
    count=0
    for a,c,d,e in product(range(4),repeat=4):
        b,r=(a,c),(d,e)
        if det(b,r)%2==0:continue
        check(T(b,r)**2+3*det(b,r)**2==4*Q(b)*Q(r))
        check(Q(b)%2==Q(r)%2==1 and T(b,r)%2==1)
        for s,t in split(b,r):
            check((T(s,t)+T(b,r))%4==0)
        count+=1
    print('mod 4 basis checks',count,'mod 7 directions',len(cert))
    for u,v in product(range(7),repeat=2):
        check((Q((u,v))-(u-v)*(u+4*v))%7==0)

# Exact Euclidean computation in Z[zeta], zeta^2=zeta-1.
def norm(z):
    a,b=z
    return a*a+a*b+b*b

def times(z,t):
    a,b=z
    c,d=t
    return a*c-b*d,a*d+b*c+b*d

def conj(z):
    a,b=z
    return (a+b,-b)

def gcd_eis(z,t):
    while t!=(0,0):
        m=norm(t)
        num=times(z,conj(t))
        a,b=times(t,tuple((2*x+m)//(2*m) for x in num))
        rem=z[0]-a,z[1]-b
        check(norm(rem)<m)
        z,t=t,rem
    return z

def sector(z):
    for w in (z,conj(z)):
        for _ in range(6):
            a,b=w
            if 0<=b<=a:return (a-b,b)
            w=times(w,(0,1))
    raise ArithmeticError('no sector representative')

def lift(rows):
    reps={}
    count=0
    for p,q,r in rows:
        if p%3!=1:continue
        for l,k in [(q,r),(r,q)]:
            z=gcd_eis((p,1),(l,0))
            check(norm(z)==l)
            h,j=times((p,1),conj(z))
            check(h%l==0 and j%l==0)
            u,v=sector(conj(z)),sector((h//l,j//l))
            check((Q(u),Q(v))==(l,3*k))
            check(v[0]%3==0 and u[0]%3!=0)
            check(abs(det(u,v))==1 and T(u,v)==2*p+1)
            for key,V in [(l,u),(k,(v[1],v[0]//3))]:
                check(reps.setdefault(key,V)==V)
            count+=1
    print('exact oriented lifts',count,'distinct representatives',len(reps))

def sieve(n):
    f=bytearray([1])*(n+1)
    f[0]=f[1]=0
    for i in range(2,isqrt(n)+1):
        if f[i]: f[i*i::i]=bytes((n-i*i)//i+1)
    return f

def sources(n):
    # Sieve x^2+x+1 by the two nonidentity cube roots modulo each ell.
    # After removal of all prime factors <= n any remaining factor is prime,
    # since G(p)<(n+1)^2. Count repeated factors separately.
    prime=sieve(n)
    res={p:G(p) for p in range(3,n+1,2) if prime[p]}
    first={}
    for ell in range(7,n+1,6):
        if not prime[ell]:continue
        a=2
        while (x:=pow(a,(ell-1)//3,ell))==1:a+=1
        for r in [x,ell-1-x]:
            check(F(r)%ell==0)
            for p in range(r if r%2 else r+ell,n+1,2*ell):
                if p not in res:continue
                v=res[p]
                check(v%ell==0)
                v//=ell
                if v%ell==0 or p in first and v>1:
                    del res[p]
                    continue
                if p not in first:first[p]=ell
                res[p]=v
    # Recover a second small factor from G itself if it too was removed.
    for p in res:
        q=first.get(p,1)
        r=G(p)//q
        if r==1:q,r=1,q
        check(q<r and q*r==G(p) and q%3==r%3==1)
        if p<=15000:
            check(all(r%d for d in range(2,isqrt(r)+1)))
        yield p,q,r

def direct(n):
    # Independent trial division up to n, including rejected rows.
    out=[]
    for p in range(3,n+1,2):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
        g=G(p)
        q=next((d for d in range(2,isqrt(g)+1) if g%d==0),1)
        r=g//q
        if q!=r and all(r%d for d in range(2,isqrt(r)+1)):
            out.append((p,q,r))
    return out

def forest(rows,require=True,avoid3=False):
    parent={}
    adj=defaultdict(list)
    def root(x):
        if x not in parent:parent[x]=x
        while parent[x]!=x:
            parent[x]=parent[parent[x]]
            x=parent[x]
        return x
    def walk(q):
        seen={q:(None,None)}
        stack=[q]
        while stack:
            t=stack.pop()
            for w,s in adj[t]:
                if w in seen:continue
                seen[w]=t,s
                stack.append(w)
        return seen
    count=0
    for p,q,r in rows:
        if avoid3 and p==3:continue
        a,b=root(q),root(r)
        if a==b:
            check(not require)
            count+=1
            if count<=4:
                seen=walk(q)
                path=[p]
                v=r
                while v!=q:
                    v,s=seen[v]
                    path.append(s)
                print('mixed cycle',path)
            continue
        parent[a]=b
        adj[q].append((r,p))
        adj[r].append((q,p))
    if not require:
        print('cycle rank',count,'excluding 3?',avoid3)
        return
    largest=0
    longest=[]
    # Exact enumeration of paths from each possible start in small components,
    # plus tree diameter and leaf constraints in the larger ones.
    unseen=set(adj)
    def far(v):
        a=walk(v)
        d={v:0}
        for t,(pre,p) in a.items():
            if pre is not None:d[t]=d[pre]+1
        t=max(d,key=d.get)
        return t,a
    while unseen:
        v=unseen.pop()
        t,nodes=far(v)
        unseen.difference_update(nodes)
        largest=max(largest,len(nodes))
        u,pre=far(t)
        path=[u]
        while path[-1]!=t:path.append(pre[path[-1]][0])
        if len(path)>len(longest):longest=path
        leaves=[q for q in nodes if len(adj[q])==1]
        check(len(leaves)>=2 and max(nodes)<=1875*max(leaves))
        if len(nodes)<=50:
            for r in nodes:
                tree=walk(r)
                lengths={r:0}
                m={r:r}
                for v,(u,p) in tree.items():
                    if u is None:continue
                    lengths[v]=lengths[u]+1
                    m[v]=max(m[u],v)
                    check(m[v]<=1875*max(r,v))
                    check(lengths[v]<=6344*max(r,v).bit_length())
    print('sources',len(rows),'unary',sum(q==1 for _,q,_ in rows),
          'vertices',len(adj),'components',len(adj)-len(rows),
          'max order',largest,'diameter',len(longest)-1,'sample',longest)

def is_prime(p):
    return p>=2 and all(p%i!=0 for i in range(2,isqrt(p)+1))

def quartet(a,u):
    check(a%6==5 and u%6==1 and F(a)%u==0)
    x=F(a)//u
    b=a+2*u
    v=(x+4*a+2+4*u)//3
    w=v-2*a-u-1
    c=v-b-1
    d=c+2*w
    check(w>0 and d+a+1==x)
    check([F(i) for i in (a,b,c,d)]==[u*x,3*u*v,v*w,3*w*x])
    return [a,b,c,d],[u,v,w,x]

def mixed():
    for a,u in [(13907,1237),(3659,19)]:
        S,J=quartet(a,u)
        check(len(set(S+J+[3]))==9 and all(is_prime(t) for t in S+J))
        y=(3*prod(J))**2
        x=prod(S)**2
        z=F(3)*prod(F(q) for q in J)
        check(prod(F(q) for q in S)==y and gcd(x,y)==1)
        check(gcd(x,z)==1 and z%2==1 and z<2*x)
        m=x*y
        check(gcd(m,y*z)==y and m<isqrt(m)*x**3)
        print('exact quartet',S,J,'x = D',x,'y = gcd',y,'U',z)
        for t in range(1,1001):
            quartet(a+6*u*t,u)
    a=13907
    u=1237
    def polys(t):
        S,J=quartet(a+6*u*t,u)
        return S+J[1:]
    P0,P1,P2=map(polys,range(3))
    for j,(e,f,g) in enumerate(zip(P0,P1,P2)):
        d=(g-2*f+e)//2
        h=f-d-e
        check(d+h+e==f and 4*d+2*h+e==g)
        check(gcd(gcd(d,h),e)==1)
        if j<2:check(d==0 and h>0)
        else:
            disc=h*h-4*d*e
            check(d>0 and (disc<0 or isqrt(disc)**2!=disc))
        print('polynomial (quadratic, linear, constant)',d,h,e)
    # Pair of progressions for the unconstrained deficient examples
    for qs in [(13,19),(31,37,43)]:
        V=prod(qs)
        a=0
        for q in qs:
            t=next(i for i in range(1,q) if F(i)%q==0)
            a+=t*(V//q)*pow(V//q,-1,q)
        a%=V
        b=next(a+j*V for j in range(V//2+1,V)
               if all(F(a+j*V)%(q*q) for q in qs))
        ps=[]
        for e in (1,5):
            j=0
            while (b+j*V*V)%6!=e or not is_prime(b+j*V*V):j+=1
            ps.append(b+j*V*V)
        m=(V*prod(ps))**2
        sig=prod(F(q) for q in list(qs)+ps)
        D=m//gcd(m,sig)
        check(all(all(F(p)%q==0 and F(p)%(q*q) for p in ps) for q in qs))
        check(D>=max(ps) and sig<2*m and V**44>m and isqrt(m)<D**3)
        print('progressions',qs,ps,'D',D)

def example(S):
    n=prod(p*p for p in S)
    sig=prod(F(p) for p in S)
    g=gcd(n,sig)
    a=prod(G(p) for p in S)
    check(isqrt(a)**2==a)
    print('S',sorted(S),'sqrt product G',isqrt(a),'deficient?',sig<2*n,
          'm',n,'D',n//g,'U',sig//g)
    check(sig%4!=0)
    return sig<2*n

if __name__=='__main__':
    geometry()
    limit=int(argv[1]) if len(argv)>1 else 2000000
    rows=list(sources(limit))
    m=min(limit,15000)
    check([row for row in rows if row[0]<=m]==direct(m))
    lift(rows)
    print('direct crosscheck to',m,'sieve through',limit)
    for mod in [False,True]:
        print('3 removed?',mod)
        forest([x for x in rows if (x[0]%3==1)==mod])
    forest(rows,False,True)
    print('mixed example')
    check(example([3,7,11,29,37]))
    mixed()
