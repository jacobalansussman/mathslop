"""Sample exact identities from Odd-perfect-largest.pdf, using Python 3.

These are local tests, not a proof. They neither construct odd perfect
numbers nor test the height inequalities or asymptotic growth estimates.
Run without -O so the assertions are enabled.
"""
from collections import defaultdict, Counter
from itertools import combinations
from fractions import Fraction

if not __debug__:
    raise SystemExit("Please enable Python assertions.")
stats = Counter()

def primes(n):
    a = bytearray([1]) * (n+1)
    for i in range(2,n+1):
        if a[i]:
            yield i
            for j in range(i*i,n+1,i):
                a[j] = 0
small = list(primes(2000))[1:]

def geom(p,n):
    return (p**n-1)//(p-1)

def strip(x,p):
    k=0
    while x%p==0:
        k+=1
        x//=p
    return k,x

# Page 2. Test the identities before imposing global perfection.
for p in small[:45]:
    for a in range(2,15,2):
        for P in small:
            if P<=p or P%4!=1:
                continue
            d,remainder=divmod(geom(p,a+1),P)
            if remainder or d%P==0:
                continue
            t,u=strip(P+1,p)
            assert t<=a and 2*d>=p**t
            D,rem=divmod((p-1)*d-1,p**t)
            assert rem==0 and D>0 and (p-1)*d*u==p**(a+1-t)+D
            stats['two-component reductions']+=1
            stats['including t positive']+=int(t>0)

sets=defaultdict(list)
for r in small[:40]:
    for n in range(2,20):
        S=geom(r,n)
        for p in small:
            if S%p: continue
            k,m=strip(S,p)
            assert (1-r)*m*p**k==1-r**n
            sets[p].append((r,n,k,m))
            if m==1:
                assert n in small and (p-1)%n==0
                assert all(pow(r,i,p)!=1 for i in range(1,n))
                assert len({pow(r,i,p**k) for i in range(n)})==n
                assert r**(n-1)<p**k
                stats['pure geometric sums']+=1
            if n>2 and n not in small:
                order=next(i for i in range(1,n+1) if pow(r,i,p)==1)
                if order<n:
                    assert r**(n//2)<=n*m
                else:
                    assert r<=m
                stats['composite indices']+=1
            # Page 6. Arrange the first divisibility locally, also when
            # the factor e is essential. Test both signs of Delta.
            for b in (k,k+1,k*3+4,89):
                for e_power in sorted({0,(n-1)//2,n-1}):
                    e=m*r**e_power
                    R=r**(n-1)
                    mod=r**(n-1-e_power)
                    D=mod-pow(p,b+1,mod)
                    assert D!=0 and e*(p**(b+1)+D)%R==0
                    for U in (1,3,7):
                        i,j=min(((i,(i*k+(b+1)//2)//(b+1))
                                 for i in range(1,U+1)),
                                key=lambda v:abs(v[0]*k-v[1]*(b+1)))
                        delta=i*k-j*(b+1)
                        assert 0<=j<=i and abs(delta)*U<=b+1
                        f=m if n==2 else (1-r)*m
                        Z=f**i*(-D)**j*p**max(0,delta)-p**max(0,-delta)
                        assert Z%2==1 and e*Z%R==0
                        stats['short congruences']+=1
                        stats['requiring the factor e']+=int(Z%R!=0)

for p,values in sets.items():
    for (r,n,k,m),(s,j,v,l) in combinations(values[:32],2):
        if r==s: continue
        c,f=(r-1)*m,(s-1)*l
        X=Fraction(r**(n*v)*f**k,s**(j*k)*c**v)
        assert X!=1 and X==(1+Fraction(1,c*p**k))**v/(1+Fraction(1,f*p**v))**k
        stats['common-base cancellations']+=1

# Page 7. Work modulo X^n - 1 and identify multiples of Phi_n(X)
# as constant coefficient vectors. No floating point approximations.
def product_poly(r,n,I):
    a=[1]+[0]*(n-1)
    for j in I:
        a=[r*a[i]-a[(i-j)%n] for i in range(n)]
    return a
for n in small[:14]:
    residues={i*i%n for i in range(1,n)}
    others=set(range(1,n))-residues
    for r in small[:14]:
        Z=product_poly(r,n,residues)
        W=product_poly(r,n,others)
        T=[sum(Z[i]*W[(j-i)%n] for i in range(n)) for j in range(n)]
        T[0]-=geom(r,n)
        assert len(set(T))==1 and len(set(x-y for x,y in zip(Z,W)))>1
        stats['quadratic norms']+=1
        for p in small:
            if (p-1)%n!=0 or pow(r,n,p)!=1 or r%p==1: continue
            roots=[pow(r,i,p) for i in range(n)]
            z,w=[sum(a*t for a,t in zip(poly,roots))%p for poly in (Z,W)]
            assert (z==0) != (w==0)
            stats['primes split between conjugates']+=1

for title,count in stats.items():
    print(title,count)
assert all(x>0 for x in stats.values())
