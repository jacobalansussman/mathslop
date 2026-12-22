"""SN3, Python 3.9+ standard library. Use with assertions enabled.
Finite tests only. No hypothetical perfect integer is taken as data.
"""
from math import gcd, isqrt, prod
from fractions import Fraction
from itertools import product
if not __debug__:
    raise RuntimeError("Assertions required")


def primes(n):
    yes = bytearray([1])*(n+1)
    for p in range(2,n+1):
        if yes[p]:
            yield p
            if p*p<=n:
                yes[p*p::p] = bytes((n-p*p)//p+1)


def val(n,p):
    assert n>0
    e = 0
    while n%p==0:
        e+=1
        n//=p
    return e


def sigma(p,a):
    return (p**(a+1)-1)//(p-1)


def check_pairs():
    ps=list(primes(5000))[1:]
    counts=[0]*4
    best=[(Fraction(0),()) for _ in range(4)]
    for q in ps:
        if q%4!=1:continue
        for alpha in range(1,62,4):
            H=sigma(q,alpha)//2
            d=(alpha+1)//2
            for p in ps:
                if H%p:continue
                K=val(H,p)
                f=1
                for a in range(2,101,2):
                    f=(f*p*p+p+1)%q
                    if f:continue
                    k=min(K,a)
                    l=min(alpha,val(sigma(p,a),q))
                    n=a+1
                    T,W,R=p**k,q**l,q**d
                    sign=1 if R%T==1 else -1
                    assert (R-sign)%T==0
                    h=(R-sign)//T
                    assert h%2==0 and h>=2
                    if d>1:assert 3*T<=R
                    M=min(R,W)
                    if n<=2*k:
                        assert (p**(n-k)+sign*h)%M==0
                    else:
                        assert (p**(n-2*k)-h*h)%M==0
                    assert 3*k*l<a*alpha
                    assert (p**(a-k)*q**(alpha-l))**3>min(p**a,q**alpha)**2
                    assert p**(a-k)*q**(alpha-l)==(p**a*q**alpha)//gcd(
                        p**a*q**alpha,sigma(p,a)*H)
                    i=0 if alpha==1 else (1 if l>=d else (2 if 2*k>a else 3))
                    counts[i]+=1
                    best[i]=max(best[i],(Fraction(k*l,a*alpha),(p,a,q,alpha,k,l)))
    print("Mutual cases p,q<=5000 a<=100 alpha<=61, by branch",counts)
    print("Max ratios and (p,a,q,alpha,k,l), empty branch marked ()",best)
    # Rational envelope comparisons in the proof.
    assert 3**5*5**2*4**10>9**10
    assert (Fraction(126,125)*Fraction(3,2)*Fraction(9,5))**3<25
    assert 5**3>Fraction(3,2)**10
    for j in range(1,101):
        alpha=12*j+1
        f=[Fraction(4*j,alpha)]*3+[Fraction(1,alpha)]
        assert sum(f)==1 and max(f)<Fraction(1,3)
        assert 3*sum(x*x for x in f)<1
    print("Rational envelopes and 100 relaxed four-neighbor profiles passed")


def cost(a,e):
    return 2*((max(0,e-a)+1)//2)


def cut_test():
    for a in range(32):
        for E in range(1,301):
            for e in range(1,E+1):
                assert (a+1)*cost(a,e)*E<=(a+2)*cost(a,E)*e
        E=a+2
        assert Fraction(E*cost(a,E-1),E-1)*Fraction(a+1,a+2)==cost(a,E)
    for x in [3,29,61]:
        assert val(sigma(x,2),13)==1
    assert sigma(53,2)==7*409 and sigma(151,2)==3*7*1093
    assert {53,151,409,1093}<=set(primes(1093))
    assert 21**2<53**2<3*49*409
    print("Fractional inequality through capacity 31 and supply 300, sharp profiles, shared 7 passed")


def fac(n):
    p=3
    while p*p<=n:
        if n%p==0:
            e=val(n,p)
            yield p,e
            n//=p**e
        p+=2
    if n>1:yield n,1


def check_projection():
    tests=squares=single=0
    qs=[q for q in primes(101) if q%4==1]
    for t in range(3,5001,2):
        rows=list(fac(t))
        if len(rows)<2:continue
        s=t*t
        S=prod(sigma(p,2*a) for p,a in rows)
        b=min(p**(2*a) for p,a in rows)
        g=gcd(S,s)
        B,C=S//g,s//g
        facts=dict(fac(B))
        odd={p for p,e in facts.items() if e%2}
        W=B*prod(odd)
        for q,alpha in product(qs,[1,5,9,13]):
            if t%q==0:continue
            tests+=1
            w=q**alpha
            H=sigma(q,alpha)//2
            g0=gcd(S*H,s*w)
            A,D=S*H//g0,s*w//g0
            d=gcd(C,H)
            U=B//gcd(B,w)
            assert A==U*(H//d) and D==C//d*(w//gcd(B,w))
            if isqrt(A)**2!=A:continue
            squares+=1
            Cq=q**(2*((facts.get(q,0)+1)//2))
            assert A%(W//Cq)==0
            if q in facts and alpha==1:
                single+=1
                assert q in odd and max(odd)==q
                assert (H//d)%prod(odd-{q})==0
            if A<b and A<D:raise AssertionError((t,q,alpha))
    assert single>0
    print("Direct Euler reductions t<=5000 q<=101 alpha=1,5,9,13",tests,
          "squares",squares,"alpha=1 with q|B",single)


if __name__=="__main__":
    check_pairs()
    cut_test()
    check_projection()
    print("PASS. Finite arithmetic checks only.")
