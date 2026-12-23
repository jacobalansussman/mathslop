"""ASN5 finite arithmetic checks. Python 3.10+, SymPy 1.14. No proof of the inputs."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, lcm, prod
from sympy import factorint, n_order, primerange

if not __debug__:
    raise RuntimeError("Enable assertions")


def geometric(x, a):
    return (x**(a+1)-1)//(x-1)


def factors(n):
    return {int(p): int(e) for p, e in factorint(n).items()}


def count(t, E, u):
    # Count all mixed signatures plus the exceptional full supports of size four.
    total = E+59*sum(comb(t,j)*comb(u+1,j+1) for j in (1,2,3))
    C = 4**4 * 2**56
    total += comb(t,4)*min(comb(u+1,5), C*(u+1))
    return min(E, total//(u+1))


def packing_checks():
    for u in range(1,13):
        for j in range(1,5):
            mass = sum(max(0,u+1-sum(v)) for v in product(range(1,u+1),repeat=j))
            assert mass == comb(u+1,j+1)
    print('Checked 48 weighted signature counts by enumeration.')
    for E in (10**6,10**12,10**25):
        g,u = min((count(4,E,2**j),2**j) for j in range(1,60))
        print('Illustrative t = 4, E =',E,'u =',u,'g <=',g)
    for R in (1,2,5,10):
        for j in range(1,5):
            coeff = [sum(comb(R,i)*comb(u,i) for i in range(1,j+1)) for u in range(8)]
            assert sum(coeff) == sum(comb(R,i)*comb(8,i+1) for i in range(1,j+1))


def star_checks():
    cases = Counter()
    tested = 0
    for x in primerange(7,3500):
        for a in (2,4):
            s = geometric(x,a)
            payments = factors(s)
            assert prod(p**e for p,e in payments.items())==s
            if len(payments)>a:
                continue
            order = {p:int(n_order(p,x)) for p in payments}
            for p,b in payments.items():
                k=order[p]
                if b%k == 0:
                    v = (p**b-1)//x
                    assert (v**(a+1)+1)%(p**b)==0
                    assert x**(a+1) <= (p**b-1)**a
                    if a==2:
                        assert s == p**b
                    tested += 1
            for j in range(1,len(payments)+1):
                for T in combinations(payments,j):
                    low = set(payments).difference(T)
                    if any(order[y] not in (3,5) for y in low):
                        continue
                    if any(order[p]%2==0 for p in T):
                        continue
                    B=prod(p**payments[p] for p in T)
                    assert pow(B,15,x)==1
                    for p in T:
                        b=payments[p]
                        L=lcm(15,*(order[q] for q in T if q!=p))
                        k=order[p]
                        assert b%(k//gcd(k,L))==0
                    cases[(j,len(low))]+=1
    print('Low rows on primes 7..3499, verified order-one product lifts',tested)
    print('Local assignments by (selected targets, other targets)',sorted(cases.items()))
    assert cases[3,1] and cases[2,1]
    # Exact two-step obstructions. Only necessary constraints are imposed at the centre.
    for x,y,forced in [(101,491,[191,603791]),(131,61,[21491])]:
        assert y in factors(geometric(x,4)) and n_order(y,x)==5
        assert n_order(x,y)==5
        outputs = factors(geometric(y,4))
        for q in forced:
            assert q in outputs and q%4==3 and n_order(q,y)%2==0
        print(x,'->',y,'forces one-way outputs to',forced,'when both exponents are four.')
    assert n_order(5,131)==n_order(973001,131)==65
    assert pow(5*973001,5,131)==1 and pow(5,15,131)!=1 and pow(973001,15,131)!=1


def layer_checks():
    from sympy import cyclotomic_poly, divisors, Symbol
    X=Symbol("X")
    indices=[i for i in range(3,121) if i%4]
    polys={d:cyclotomic_poly(d,X) for d in indices}
    hits=duplicates=tested=0
    for p in primerange(3,50):
        seen=set()
        for d in indices:
            T=d//prod(factors(d))
            P=int(polys[d].subs(X,p))
            assert P%2==1
            assert pow(P,p-1,p**T)==1 and pow(P,p-1,p**(T+1))!=1
            tested+=1
            if P.bit_length()>48:
                continue
            vals=factors(P)
            extra=[z for z in vals if n_order(p,z)!=d]
            assert len(extra)<=1
            if extra:
                z=extra[0]
                e=int(n_order(p,z))
                assert vals[z]==1 and z==max(factors(d)) and d%e==0
                assert list(factors(d//e))==[z]
                if pow(z,p-1,p**T)==1 and pow(z,p-1,p**(T+1))!=1:
                    assert z not in seen
                    seen.add(z)
                    hits+=1
            if all(pow(z,p-1,p**(T+1))==1 for z in vals if z not in extra):
                assert extra and extra[0] in seen
                duplicates+=1
    profiles=0
    for n in range(2,3001):
        if n%4==0:
            continue
        div=list(map(int,divisors(n)))
        rad={d:prod(factors(d)) for d in div}
        for L in (1,3,5,15,45,75,105,225,315,1001):
            G=gcd(n,L)
            tests=sum(d>2 and rad[d]>gcd(d,L) for d in div)
            if G==1:
                assert tests>=len(div)-2
            if rad[n]>G:
                assert 2*G*(tests+1)>=len(div)
                b0=max(1,tests+1-len(factors(n)))
                assert len(div)<=max(64*G*G,4*G*b0)
            profiles+=1
    print('First-residue tests',tested,'possible extra-prime explanations',hits,
          'layers explained solely by extras',duplicates)
    print('Checked divisor coverage for',profiles,'length and overlap profiles.')


def ceil_root_ratio(z, k, digits=12):
    # Rational enclosure of z^(1/k) by exact integer bisection.
    scale=10**digits
    lo,hi=0,scale
    while F(hi,scale)**k < z:
        hi *= 2
    while hi-lo>1:
        mid=(hi+lo)//2
        if F(mid,scale)**k >= z:
            hi=mid
        else:
            lo=mid
    assert F(lo,scale)**k < z <= F(hi,scale)**k
    return F(hi,scale)


def moment_checks():
    for a,d,k,rate in [(256,2,8,956),(1024,4,16,984),(4096,4,12,964),(65536,8,16,975)]:
        u=1+F(1,a)
        j=(u/3+F(295,100*a))/F(47,100)
        q=j/(1-F(1,a))
        assert 0<q<u
        y=ceil_root_ratio(F(1,a),k)
        inner=q+(u-q)*y
        # alpha = 1/(k+1). Raise the desired inequality to k+1.
        assert d*inner**k < F(rate,1000)**(k+1)
        print('Cyclic hypothesis, lower exponent',a,'degree',d,
              'alpha = 1/'+str(k+1),'rate <',F(rate,1000))
        if a==1024:
            assert F(984,1000)**100 < F(1,5)
    for a in range(2,71):
        for b in range(1,a+1):
            for k in (1,2,3,7,16):
                # Convex chord test with rational enclosures, treating endpoints exactly.
                if b in (1,a):
                    continue
                c=(1-F(1,b))/(1-F(1,a))
                y=ceil_root_ratio(F(1,a),k)-F(1,10**12)
                assert F(b,a) < (y+(1-y)*c)**k
    print('Convex interpolation checked through exponent 70.')
    for n in (3,5):
        assert 1-F(n-1,n)*(1+F(n,70)) >= F(1,7)


def recurrence_checks():
    # A closed transfer of exact rational weights on three columns with a deficit.
    H=[F(30),F(24),F(18)]
    w=[[F(0),F(9),F(4)],[F(7),F(0),F(3)],[F(6),F(5),F(0)]]
    v=[H[z]-sum(row[z] for row in w) for z in range(3)]
    assert min(v)>0
    def apply(a):
        return [sum(a[x]*w[x][z]/H[x] for x in range(3)) for z in range(3)]
    a=H[:]
    b=v[:]
    t=[F(0)]*3
    for i in range(1,101):
        a=apply(a)
        t=[u+c for u,c in zip(t,b)]
        b=apply(b)
        assert [u+c for u,c in zip(t,a)]==H
        assert sum(a)<=sum(H)*F(2,3)**i
    # Examples of exact denominator clipping, with and without external primes.
    for M in ({5:1,7:2,11:2,13:4,19:2},{13:1,3:2,11:2,61:2},
              {5:1,3:2,7:2,11:2,13:2}):
        rows=[factors(geometric(x,e)) for x,e in M.items()]
        for q,e in M.items():
            c=sum(row.get(q,0) for row in rows)
            theta=min(F(1),F(e,c)) if c else F(1)
            assert e==max(0,e-c)+sum(theta*row.get(q,0) for row in rows)
    print('100 exact transfer iterations and three exact column-clipping examples passed.')


if __name__=='__main__':
    packing_checks()
    star_checks()
    layer_checks()
    moment_checks()
    recurrence_checks()
    print('All finite checks passed.')
