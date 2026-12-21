"""Diagnostics for the formal multiplier bounds. Python 3.10+ and SymPy."""
from math import gcd, prod
from fractions import Fraction as F
from collections import Counter
import sympy as sy

def check(b):
    if not b:
        raise ArithmeticError("check failed")

def sig(p,a):
    return (p**(a+1)-1)//(p-1)

def vp(n,p):
    if n==0:
        raise ValueError('valuation of zero')
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v

def radical(n):
    return prod(map(int,sy.factorint(n)))

def exact_exponents():
    delta=F(1,1001)
    check(1/(1+F(1,1000))==1-delta)
    check(6-4-14*delta>F(6,5) and 1-2*delta>F(1,5))
    check(4-2-10*delta>(2+2*delta)*F(4,5) and 1-2*delta>(2+2*delta)/5)
    check(F(3,7)>F(2,5))
    check(F(3,4)-10*delta>F(2,3))
    check(F(5,6)-10*delta>F(4,5))
    check(F(48,59)-10*delta>F(4,5))
    check(F(5,7)+F(1,10)>F(4,5))
    check(F(1,6)+F(1,2)==F(2,3))
    check(F(6,5)+F(4*3,15)==2)
    for k in (1,2,3,4):
        check(F(2*(k-1),5)<=F(4*k,15) if k<4 else F(2*(k-1),5)<=F(3*k,10))
    check(1/(3+F(1,5))==F(5,16) and 1/(3+F(1,6))==F(6,19))
    check(1/(2+F(1,5))==F(5,11) and 1-F(5,11)-F(1,2)==F(1,22))
    weak=F(1,101)
    check(F(1,1)-weak==F(100,101))
    check(6-4-14*weak>F(6,5) and 1-2*weak>F(1,5))
    check(4-2-10*weak>(2+2*weak)*F(4,5) and 1-2*weak>(2+2*weak)/5)
    check(F(6,7)-10*weak>F(3,4))
    check(F(40,47)-10*weak>F(3,4))
    check(F(4,5)-10*weak>F(2,3))
    check(F(24,31)-10*weak>F(2,3))
    check(F(3,4)+F(1,32)*(1-2*weak)-10*weak>F(2,3))
    check(F(1,2)+F(7,40)>F(2,3))
    check(F(1,12)+F(5,7)>F(3,4))
    check(F(1,1)/(3+F(3,16))==F(16,51))
    print('fraction checks passed')

def test_polys():
    X,T,z,d,r=sy.symbols('X T z d r')
    for a in (2,4):
        for k in range(1,a+1):
            R=sy.resultant(T*X**k-1,z*sum(X**i for i in range(a+1))+d,X)
            B=sy.expand(a*R-T*sy.diff(R,T))
            check(sy.degree(R,T)==a and sy.degree(B,T)==a-1)
            check(sy.degree(B,d)<=k-1)
            for f in [R,B]:
                pol=sy.Poly(f,T,d,z)
                check(min(pol.coeffs())>0)
                check(all(j+l==k for i,j,l in pol.monoms()))
            check(sy.expand(R.subs(T,T*(1-r))-R+r*T*sy.diff(R,T)).coeff(r,1)==0)
            if a==4:
                print('R',k,'coefficients in descending order:',sy.Poly(R,T).all_coeffs())
                if k==1:
                    S=R.subs(z,1)
                    f=sy.expand(S.subs(T,T*(1-r))*(1+4*r+10*r*r))
                    check(f.coeff(r,0)==S)
                    check(f.coeff(r,1)==T**3+2*T**2+3*T+4)
                    check(f.coeff(r,2)==T**3+3*T**2+6*T+10)

def test_carries():
    # Choose d in the actual residue class modulo r^3 or r^2.
    cases=Counter()
    for r in sy.primerange(3,2000):
        for h in range(1,81):
            if h%r==0:continue
            w=(1-r)*h
            for j in [2,3]:
                mod=r**j
                d=(-sum(w**i for i in range(5))*pow(w**4,-1,mod))%mod or mod
                R=lambda x: (1+d)*x**4+x**3+x*x+x+1
                check(R(w)%mod==0 and R(h)%r==0)
                b=R(h)//r
                L=h**3+2*h*h+3*h+4
                check((b+L)%r==0)
                c=(b+L)//r
                check(r<=b+L)
                if j==3:
                    check((c-b+h*h+3*h+6)%r==0)
                    check(r<=20*(1+d)*h*h)
                cases[j]+=1
    print('forced congruences',dict(cases))
    count=0
    for r in sy.primerange(3,600):
        for h in range(1,36):
            if h%r==0: continue
            for z in (1,3,5,7,11,33,45,103):
                w=(1-r)*h
                d=(-z*sum(w**i for i in range(5))*pow(w**4,-1,r**3))%(r**3) or r**3
                R=lambda x: d*x**4+z*sum(x**i for i in range(5))
                check(R(w)%r**3==0)
                b=R(h)//r
                c=(b+z*(h**3+2*h*h+3*h+4))//r
                check((c-b+z*(h*h+3*h+6))%r==0)
                check(r<=20*(z+d)*h*h)
                count+=1
    print('scaled cubic-modulus congruences',count)

def test_identities():
    counts=Counter()
    for p in sy.primerange(3,76):
        for a in (2,4,6,8):
            S=sig(p,a)
            for P in sorted(map(int,sy.factorint(S))):
                d=S//P
                args=set(range(1,41,2))|{P, p*d+2, (p-1)*d-1, (p-1)*d+1}
                for j in [1,2,a,a+1]:
                    y=(-pow(P,-1,p**j))%(p**j)
                    args.add(y if y%2 else y+p**j)
                for z in sorted(args):
                    x=z*P
                    t=vp(x+1,p)
                    # This is an identity test. U may be large.
                    rv=[(s,v) for s,v in [(3,4),(5,2),(7,2),(11,6)] if s not in (P,p)]
                    A=prod(s**v for s,v in rv)
                    radA=prod(s for s,v in rv)
                    sigA=prod(sig(s,v) for s,v in rv)
                    m=A*p**a
                    den=m*x
                    num=S*sigA*(x+1)
                    G=gcd(num,den)
                    U,D=num//G,den//G
                    check(D*d*sigA%z==0 and z<=U*d*A)
                    counts['all']+=1
                    if t>a:
                        check(z>=p**(a+1))
                        counts['t>a']+=1
                        continue
                    b=a-t
                    check(D*sigA%p**b==0)
                    e=D*sigA//p**b
                    check(U*z*A*p**t==e*d*(x+1) and e*d%z==0)
                    Y=F(U*z*e*d*d,p**t)
                    check(F(den*U**2,P**3)/Y==F(p**a,d*P)*F(x+1,x))
                    u=z*p**(b+1)
                    v=((p-1)*d-z)//p**t
                    w=u+v
                    check(v and w*p**t==(p-1)*d*(x+1) and w*e==(p-1)*U*z*A)
                    g=gcd(u,w)
                    check(w%p and z%g==0 and v%g==0 and gcd(u//g,abs(v)//g)==1)
                    check((p-1)*U*z*A%w==0)
                    check(3*w>u and max(u,w)<=2*u)
                    if z>p*d:
                        check(p**t<=z and Y>=z)
                    elif t>0:
                        check(4*Y>=p)
                    if z==1: counts['z=1']+=1
                    if v<0: counts['negative v']+=1
                    if g>1: counts['nonprimitive']+=1
                    if t: counts['1<=t<=a']+=1
                    if a==2 and p<20 and z<=41:
                        check((p*(z//g)*(abs(v)//g)*(p-1)*U*radA)%radical((u//g)*(v//g)*(w//g))==0)
                        counts['radical divisibilities']+=1
    print('transfer tests',dict(sorted(counts.items())))
    check(min(counts.values())>0 and len(counts)==7)

def test_examples():
    for root in (1001,3003):
        m=root**2
        x=22021
        s=int(sy.divisor_sigma(m))
        t=int(sy.divisor_count(m))
        K=F(2*x*m*t,(x+1)*s)
        V=F(s*(x+1),m*x)
        Dm=m//gcd(s,m)
        check(K.denominator==1 and V==2*t/K and V.numerator<=2*t)
        check((K.numerator*((x+1)//2))%Dm==0 and Dm<=t*x and x<=2*t*Dm)
        print('m x K U/D D(m) gcd',m,x,K,V,Dm,gcd(m,s))
if __name__=='__main__':
    exact_exponents()
    test_polys()
    test_carries()
    test_identities()
    test_examples()

def cubic_exponents():
    delta=F(1,101)
    check(3-F(5,16)-F(27,1616)>F(8,3))
    for a in range(2,2049,2):
        for l in {0,a//2-1,a//2,a}:
            check(max(3-F(l,a),1+F(1+3*l,a))>=F(5,2)+F(1,a))
        if a>=8:
            check(2*a-10-6*delta*(a+1)>0)
            check(F(5,2)+(2*a-10-6*delta*(a+1))/(4*a)>F(8,3))
    check([l for l in range(7) if max(3-F(l,6),1+F(1+3*l,6))==F(8,3)]==[2,3])
    print('cubic exponent comparisons passed')

if __name__=='__main__':
    cubic_exponents()
