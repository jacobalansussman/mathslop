"""Exact polynomial tests for the tower and shear formulas. SymPy 1.14."""
from itertools import product
from math import prod, factorial
from sympy.polys.rings import ring
from sympy import ZZ, GF
import json


def divide(f,d):
    assert all(a%d==0 for a in f.values())
    return f.quo_ground(d)


def ghosts(x,p):
    return [sum(p**j*x[j]**(p**(i-j)) for j in range(i+1)) for i in range(len(x))]


def coords(w,p):
    z=[]
    for i,f in enumerate(w):
        z.append(divide(f-sum(p**j*z[j]**(p**(i-j)) for j in range(i)),p**i))
    return z


def laws(p,offsets):
    # Compute ordinary Witt laws from integral ghosts BEFORE reducing.
    n=len(offsets)
    names=','.join([f'{a}{i}' for a in 'xy' for i in range(n)])
    _,*var=ring(names,ZZ)
    R,*xy=ring(names,GF(p))
    x,y=xy[:n],xy[n:]
    a,b=ghosts(var[:n],p),ghosts(var[n:],p)
    S=coords([v+w for v,w in zip(a,b)],p)
    M=coords([v*w for v,w in zip(a,b)],p)
    P=coords([p*v for v in a],p)
    D=coords([divide(a[i+1]-a[i]**p,p) for i in range(n-1)],p)
    for i,f in enumerate(D):
        rest=f-var[i+1]
        assert all(not any(key[i+1:]) for key in rest)

    def twist(F):
        z=[]
        for i,f in enumerate(F):
            d=offsets[i]
            terms={}
            for key,c in f.items():
                if int(c)%p:
                    assert all(not v or offsets[j%n]<=d for j,v in enumerate(key))
                    k=tuple(v*p**(d-offsets[j%n]) if v else 0 for j,v in enumerate(key))
                    terms[k]=int(c)%p
            z.append(R.from_dict(terms))
        return z

    A,B,T=map(twist,[S,M,P])
    w=[p**(i+d) for i,d in enumerate(offsets)]
    assert T==[R.zero]+[x[i]**(w[i+1]//w[i]) for i in range(n-1)]
    def comp(f,u,v):
        return f.compose(list(zip(xy,u+v)))
    P0=[R.zero]*n
    for _ in range(p):
        P0=[comp(f,P0,x) for f in A]
    assert P0==T
    for i in range(n):
        assert all(sum(a*b for a,b in zip(key,w+w))==w[i] for key in A[i])
        assert all(sum(a*b for a,b in zip(key[:n],w))==w[i] and
                   sum(a*b for a,b in zip(key[n:],w))==w[i] for key in B[i])
    # Check every prime-field pair directly using Teichmuller representatives.
    mod=p**n
    table=list(product(range(p),repeat=n))
    integers={z:sum(p**i*pow(t,mod,mod) for i,t in enumerate(z))%mod for z in table}
    assert len(set(integers.values()))==mod
    def ev(f,z):
        return sum(int(c)*prod(t**j for t,j in zip(z,key)) for key,c in f.items())%p
    for z in table:
        for t in table:
            c,d=integers[z],integers[t]
            assert integers[tuple(ev(f,z+t) for f in A)]==(c+d)%mod
            assert integers[tuple(ev(f,z+t) for f in B)]==(c*d)%mod
    return A,B,w


def digits(a,p):
    r=0
    while a:
        yield r,a%p
        a//=p
        r+=1


def dual(p,ds,cut):
    # Multiply two coefficient functionals by reading the corresponding
    # coefficient in f(X+Y) for each test monomial of the required weight.
    S,M,w=laws(p,ds)
    n=len(w)
    R=S[0].ring
    basis=[[] for j in range(cut+1)]
    data={}
    for k in product(*(range(cut//d+1) for d in w)):
        deg=sum(i*j for i,j in zip(k,w))
        if deg<=cut:
            basis[deg].append(k)
            data[k]=prod((f**a for f,a in zip(S,k)),start=R.one)
    def point(i,v):
        return {tuple(v if j==i else 0 for j in range(n)):1}
    def mul(c,d,degree):
        z={}
        for k in basis[degree]:
            t=sum(a*b*int(data[k].get(i+j,0)) for i,a in c.items() for j,b in d.items())%p
            if t:z[k]=t
        return z
    def power(a,m,v):
        z=point(0,0)
        for t in range(1,v+1):z=mul(z,a,t*m)
        return z

    jumps=0
    for i in range(n):
        for m in range(1,cut//(w[i]*p)+1):
            actual=power(point(i,m),m*w[i],p)
            expected={}
            if i+1<n:
                f=p**(ds[i+1]-ds[i])
                if m%f==0:expected=point(i+1,m//f)
            assert actual==expected
            jumps+=1

    # Build the Hasse distributions using only first-axis probes and
    # composition. Check all diagonals and strict lower order remainders.
    count=0
    for deg,layer in enumerate(basis):
        for alpha in layer:
            z=point(0,0)
            cost=0
            diagonal=1
            for i,a in enumerate(alpha):
                for r,b in digits(a,p):
                    if not b: continue
                    d=p**(r+ds[i])
                    u=power(point(0,d),d,p**i)
                    assert u==point(i,p**r)
                    diagonal=diagonal*factorial(b)%p
                    for _ in range(b):
                        cost+=d*p**i
                        z=mul(z,u,cost)
            assert cost==deg and z[alpha]==diagonal
            assert all(k==alpha or sum(k)<sum(alpha) for k in z)
            count+=1
    return dict(p=p,offsets=ds,weights=w,cut=cut,ring_pairs=p**(2*n),
                p_power_identities=jumps,triangular_rows=count)


def shear(d):
    # Symbolic T_[t] in two binary digits. V is free here.
    R,x,y,v,w,t=ring("x,y,v,w,t",GF(2))
    q=2**d
    def move(f):
        return f.compose([(x,x+t*v),(y,y+t**(2*q)*w+(t*x*v)**q)])
    def coef(f,m):
        return R.from_dict({k[:-1]+(0,):z for k,z in f.items() if k[-1]==m})
    def D(f,m):
        return coef(move(f),m)
    count=0
    for a,b,c,e in product(range(4),range(4),range(2),range(2)):
        f=x**a*y**b*v**c*w**e
        out=move(f)
        # Weight extraction from just the unit shear, using V grading.
        unit=out.compose([(t,R.one)])
        for m in range(1,2*q+2):
            part=R.from_dict({k:z for k,z in unit.items()
                              if k[2]+2*q*k[3]==c+2*q*e+m})
            assert part==coef(out,m)
            # D_{0,m} squared is a coefficient along the second axis.
            second=f.compose([(y,y+t*v**(2*q))])
            expect=coef(second,m//q) if m%q==0 else R.zero
            assert D(part,m)==expect
            count+=1
    return dict(extra_exponent=d,symbolic_shear_tests=count)


def small_algebras():
    # p=2, length 2, weight 2 vs 4. Finite field with t^2=t+1
    # and dual thickenings with t^m=0. Elements are coefficient bit strings.
    def test(m,field):
        def mul(a,b):
            z=0
            for i in range(m):
                if b>>i&1:z^=a<<i
            if field and z&4:z^=7
            return z%(1<<m)
        def sq(x):return mul(x,x)
        def T(z):return (z[0],sq(z[1]))
        def pair(x,y,twisted):
            a,b=x
            c,d=y
            h=mul(a,c)
            u,v=sq(a),sq(c)
            if twisted:h,u,v=sq(h),sq(u),sq(v)
            return ((a^c,b^d^h),(mul(a,c),mul(u,d)^mul(b,v)))
        pts=list(product(range(1<<m),repeat=2))
        for x in pts:
            for y in pts:
                assert tuple(map(T,pair(x,y,False)))==pair(T(x),T(y),True)
        assert (len(set(map(T,pts)))==len(pts))==field
        return dict(algebra='F4' if field else f'F2[t]/t^{m}',points=len(pts),
                    image=len(set(map(T,pts))),
                    p_times_t=[pair((2,0),(2,0),v)[0][1] for v in (False,True)])
    return [test(2,True)]+[test(m,False) for m in (2,3,4,5)]


if __name__=="__main__":
    cases=[(2,[0,0,0,0],12),(2,[0,0,1],14),(2,[0,1,1],16),(2,[0,1,2],16),
           (3,[0,0,0],12),(3,[0,1],18),(5,[0,0],10)]
    print(json.dumps(dict(dual=[dual(*c) for c in cases],shears=[shear(i) for i in range(3)],
                          thickenings=small_algebras()),indent=2))
