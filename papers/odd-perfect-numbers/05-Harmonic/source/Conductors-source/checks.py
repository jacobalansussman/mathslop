"""Finite checks for Ramification and shared primes in divisor sums.

Run with Python 3.12 and SymPy 1.14. The inertia checks compute orbit
codimensions, not automorphic forms or their local conductors.
"""
import sys
from functools import lru_cache
from itertools import combinations, product
from math import gcd, prod
import sympy as sp

if not __debug__:
    sys.exit("Run with assertions enabled.")


@lru_cache(None)
def factors(x):
    return {int(q):int(e) for q,e in sp.factorint(x).items()}


def geom(x, a):
    return (x**(a+1)-1)//(x-1)


def label_test(xs):
    # Product of all quadratic odd conductor supports by explicit subsets.
    P = prod(xs)
    B = 1
    for pick in product((0,1), repeat=len(xs)):
        v = prod(x for x,d in zip(xs,pick) if d)
        B *= prod(q for q,e in factors(v).items() if e%2 and q!=2)
    return B == P**(2**(len(xs)-1)) and len(factors(B)) == len(xs)


@lru_cache(None)
def conductor(m, a):
    # Codimension of the invariants by a direct orbit count.
    left = set(range(m))
    components = 0
    while left:
        j = min(left)
        components += 1
        while j in left:
            left.remove(j)
            j = (j+a)%m
    return m-components


def decode(q, num, m):
    t = factors(num).get(q,0)
    values = [v for v in range(m) if conductor(m,t-v)==0]
    assert len(values)==1
    return values[0]


def residual_test(A,B,m):
    v,w = factors(A),factors(B)
    if v.get(2,0)!=w.get(2,0):
        return False
    return all(not conductor(m,v.get(q,0)-w.get(q,0)) for q in set(v)|set(w) if q!=2)


def inertia():
    tested=0
    for m in [2,4,8,16,32,64]:
        for a in range(-250,251):
            assert conductor(m,a)==m-gcd(m,a)
            tested+=1
    count=0
    for k in (1,2,3,4):
        for xs in combinations(range(3,44,2),k):
            assert label_test(xs)==all(sp.isprime(x) for x in xs)
            count+=1
    print("Tame orbit counts",tested,"label tuples",count)
    count=0
    for p,a in product(sp.primerange(3,102),range(1,13)):
        p=int(p)
        A=geom(p,a)
        for q in set(factors(A))|{3,5,7,11,13}:
            if q==2:
                continue
            t=factors(A).get(q,0)
            for m in [2,4,8,16]:
                assert decode(q,A,m)==t%m
                count+=1
    print("Twist readings at odd primes",count)
    # A numerator excess can be invisible at one level.
    assert residual_test(3**8,1,8) and not residual_test(3**8,1,16)
    assert not residual_test(2,1,8)
    assert not residual_test(1,3**7,8)


def chart_tests():
    # Full three-column charts with one exponent 1 and two exponents 2.
    # At m=4 we have m>max(a) and 3^m>k+1.
    inspected=0
    for xs in combinations([3,5,7,11,13,17,19,23],3):
        for e in range(3):
            a=[2]*3
            a[e]=1
            A=[geom(p,b) for p,b in zip(xs,a)]
            for assignment in product(*(range(b+1) for b in a)):
                B=[1,1,1]
                B[e]=2
                for j,p in enumerate(xs):
                    B[(j+1)%3]*=p**assignment[j]
                    B[(j+2)%3]*=p**(a[j]-assignment[j])
                assert all(residual_test(x,y,4) for x,y in zip(A,B)) == (A==B)
                inspected+=1
    print("Full perfect-chart assignments",inspected)
    # The ratio test also applies after allowing even labels in this example.
    assert [geom(2,2),geom(5,1),geom(7,1)]==[7,2*3,2*4]
    assert all(residual_test(x,y,8) for x,y in [(7,7),(6,6),(8,8)])
    # Odd example with a prime outside the proposed support.
    assert not residual_test(geom(97,1),2,8)


def cycle_data(r,g):
    a=[1,g]+[6+4*i for i in range(r)]
    M=[[0]*(r+2) for _ in range(r+2)]
    M[2][0]=1
    M[1][2]=1
    M[0][1]=g-2*r
    for i in range(r):
        M[0][i+2]=a[i+2]-2-int(i==0)
        M[i+2][1]=2
        M[i+2][(i-1)%r+2]=1
        M[i+2][(i+1)%r+2]=1
    return a,[2]+[1]*(r+1),M


def series_mod(x,n,m):
    # Return sum(1,x,...,x^(n-1)) mod m by binary splitting.
    if n==0:
        return 0
    k=n//2
    return (series_mod(x,k,m)*(1+pow(x,k,m))+(pow(x,2*k,m) if n%2 else 0))%m


def residual(x,a,c,M,modulus):
    vals=[]
    for i,v in enumerate(x):
        lhs=series_mod(v,a[i]+1,modulus)
        rhs=c[i]*prod(pow(z,b,modulus) for z,b in zip(x,M[i]))
        vals.append((lhs-rhs)%modulus)
    return vals


def jac(a,c,M):
    n=len(a)
    return sp.Matrix(n,n,lambda i,j:((a[i]*(a[i]+1)//2 if i==j else 0)-c[i]*M[i][j])%2)


def lift(x,h,a,c,M,inv):
    u=2**h
    vals=residual(x,a,c,M,2*u)
    assert all(v%u==0 for v in vals)
    correction=inv*sp.Matrix([v//u for v in vals])
    y=[v+u*(int(t)%2) for v,t in zip(x,correction)]
    assert not any(residual(y,a,c,M,2*u))
    return y


def separate(r):
    H=4+(r-1).bit_length()
    a,c,M=cycle_data(r,r*(2**H)+2)
    inv=jac(a,c,M).inv_mod(2)
    x=[1]*(r+2)
    for h in [1,2]:
        x=lift(x,h,a,c,M,inv)
    g=r*(2**H)+(x[2]-5)%8
    a,c,M=cycle_data(r,g)
    assert jac(a,c,M)*inv%2==sp.eye(r+2)
    x=[1]*(r+2)
    for h in [1,2]:
        x=lift(x,h,a,c,M,inv)
    assert x[0]==x[1]==5 and all(t%4==3 for t in x[2:])
    for h in range(3,H):
        y=lift(x,h,a,c,M,inv)
        bits=[int(t>=2**h) for t in y]
        goal=[(i>>(h-4))&1 for i in range(r)] if h>=4 else [0]*r
        if h==3:
            goal[0]=bits[2]^bits[1]^bits[0]^1
        delta=sp.Matrix([u^v for u,v in zip(bits[2:],goal)])
        toggle=jac(a,c,M)[2:,2:]*delta
        for i,t in enumerate(toggle):
            if int(t)%2:
                M[2+i][1]+=2**(h-2)
                M[0][1]-=2**(h-2)
        x=lift(x,h,a,c,M,inv)
        assert [int(t>=2**h) for t in x[2:]]==goal
        assert x[0]%16!=x[1]%16
    assert len(set(x))==r+2
    assert len(set(a))==r+2 and not any(M[i][i] for i in range(r+2))
    assert min(map(min,M))>=0 and M[0][1]>0
    assert tuple(map(sum,zip(*M)))==tuple(a)
    # Start over on the frozen chart.
    z=[1]*(r+2)
    for h in range(1,16):
        z=lift(z,h,a,c,M,inv)
    assert [t%(2**H) for t in z]==x
    assert len(set(z))==r+2
    return a,M,z


def cycles():
    checked=lifts=0
    for r in range(4,35):
        a,c,M=cycle_data(r,r*64+2)
        assert bool(jac(a,c,M).det()%2)==bool(r%3)
        checked+=1
        if r%3:
            a,M,z=separate(r)
            lifts+=1
            x=[]
            for residue in z:
                candidate=residue
                while (x and candidate<=x[-1]) or not sp.isprime(candidate):
                    candidate+=65536
                x.append(candidate)
            assert not any(residual(x,a,[2]+[1]*(r+1),M,65536))
            fail=0
            for i in range(r):
                j=(i+1)%r
                fail+=int(series_mod(x[i+2],a[i+2]+1,x[j+2])!=0)
                fail+=int(series_mod(x[j+2],a[j+2]+1,x[i+2])!=0)
            assert fail>=r
            if r==4:
                print("First exponents",a,"G column",[row[1] for row in M])
                print("Distinct lift modulo 65536",z)
                print("Prime tuple",x,"failed directed cycle edges",fail,"of",2*r)
    print("Cycle lengths tested",checked,"invertible lifted cases",lifts)
    for p,q in combinations([v for v in range(3,300,4) if sp.isprime(v)],2):
        assert pow(p,(q-1)//2,q)!=1 or pow(q,(p-1)//2,p)!=1


def curves():
    # c=1 or c=p^j, with d and j not both even, as required by odd m.
    t=sp.Symbol('t')
    checked=returns=halves=0
    for d in range(1,17):
        for p,j in [(1,0)]+[(p,j) for p in [3,5,7] for j in range(1,d)]:
            if d%2==0 and j%2==0:
                continue
            c=p**j
            g=gcd(j,d)
            x=sp.Poly(c*t**d-1,t)
            for F,_ in x.factor_list()[1]:
                if F.LC()<0:
                    F=-F
                e=F.degree()
                if F.eval(0)==1:
                    assert (e&-e)>(d&-d)
                else:
                    assert F.as_expr()==p**(j//g)*t**(d//g)-1
                for D in (1,2,3):
                    if F.eval(0)==-1 and D==1:
                        continue
                    polynomial=sp.Poly(1,t)
                    for b in range(1,6):
                        polynomial=polynomial*F+D**b
                        assert polynomial.degree()==b*e and polynomial.eval(0)
                        assert polynomial.gcd(polynomial.diff()).degree()==0
                        deg=x.gcd(polynomial).degree()
                        assert 2*deg<=b*e
                        if g==1:
                            assert deg==0
                        checked+=1
                        if deg>0: print("Positive overlap",d,c,F.as_expr(),D,b,deg)
                        returns+=int(deg>0)
                        halves+=int(deg*2==b*e)
    # Dropping odd length can allow overlap with the previous polynomial.
    F=sp.Poly(sp.cyclotomic_poly(21,t),t)
    R=(F+1).gcd(sp.Poly(t**84-1,t))
    assert R.degree()>=2 and R.rem(sp.Poly(t*t+1,t)).is_zero
    print("Scaled polynomial cases",checked,"positive gcd degrees",returns,"half-degree cases",halves)
    print("Even-length control, Phi_21+1 against T^84-1:",R.as_expr())


if __name__=='__main__':
    inertia()
    chart_tests()
    cycles()
    curves()
    print("All finite checks passed. Height estimates remain conditional.")
