"""Finite tests of arithmetic steps in Denominator.tex. Run with assertions."""
from itertools import product, combinations
from math import gcd, prod, comb
from fractions import Fraction as Q
import sympy as sp

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled.")

def S(a, p):
    return (p**(a+1)-1)//(p-1)

def sigma(f):
    return prod(S(a,p) for p,a in f.items())

def D(f):
    n = prod(p**a for p,a in f.items())
    return n//gcd(n, sigma(f))

def v(m, p):
    e = 0
    while m%p == 0:
        m //= p
        e += 1
    return e

primes = (3,5,7,11,13,19)
cases = cuts = 0
for ex in product((0,1,2,4,5),repeat=len(primes)):
    if sum(a%2 for a in ex)>1:
        continue
    f = {p:a for p,a in zip(primes,ex) if a}
    s = sigma(f)
    out = {p:S(a,p) for p,a in f.items()}
    M = {p:{q:v(t,q) for q in f} for p,t in out.items()}
    cols = {q:sum(row[q] for row in M.values()) for q in f}
    assert D(f) == prod(p**max(0,f[p]-cols[p]) for p in f)
    ext = prod(out[p]//prod(q**e for q,e in M[p].items()) for p in f)
    n = prod(p**a for p,a in f.items())
    assert ext*prod(p**max(0,cols[p]-f[p]) for p in f)*n == D(f)*s
    br = {p for p in f if sum(e>0 for e in M[p].values())>=2}
    for j in range(len(f)+1):
        for sub in combinations(f,j):
            m = {p:f[p] for p in sub}
            w = {p:f[p] for p in f if p not in m}
            assert D(f)*sigma(w)%D(m)==0
            assert {p for p in m if sum(out[p]%q==0 for q in m)>=2} <= br
            cuts += 1
    cases += 1
print("Column identities checked on", cases, "numbers and denominator divisibility on", cuts, "unitary cuts")

x,t=sp.symbols("x t")
for a in range(2,32,2):
    p = sum(x**j for j in range(a+1))
    dp=sp.diff(p,x)
    assert sp.rem((a+1-a*x)*p-a-1,dp,x)==0
    assert sp.rem((a+1)*x**a-p,dp,x)==0
    f=sp.Poly(sp.resultant(p-t,dp,x),t)
    assert f.degree()==a-1 and f.sqf_part().degree()==a-1
    for d in (1,3,5,7,9):
        assert sp.Poly(p*p+d*p+d*d,x).sqf_part().degree()>=4
        assert sp.gcd(x*x+x+1,4*d*x*x-3,x)==1
for a in range(2,402,2):
    for k in range(1,301):
        assert ((a-1-Q(a+1,20))*k<=a) == (k==1 or a==k==2)
print("Critical values, double covers and the exponent exceptions in Lemma 3 checked")

for ell in sp.primerange(3,500):
    d=ell-1
    # Coefficient of T^(j-1) after differentiating S_d(T+1).
    c=[j*comb(ell,j+1) for j in range(1,d+1)]
    assert c[-1]==d and all(i%ell==0 for i in c[:-1])
    assert c[0]%ell**2!=0
    assert (d-1)%2==1 and d%2==0
print("Shifted derivative Eisenstein tests passed for every odd prime length below 500")

# In small directed systems test the equivalence used to invert L.
num=0
for a in product((1,2,4), repeat=3):
    if a.count(1)>1:
        continue
    for z in product((0,1,2),repeat=6):
        m=sp.Matrix([[0,z[0],z[1]],[z[2],0,z[3]],[z[4],z[5],0]])
        if any(sum(m[:,j])>a[j] for j in range(3)):
            continue
        full=any(all(sum(m[i,j] for i in B)==a[j] for j in B)
                 for l in (1,2,3) for B in combinations(range(3),l))
        L=sp.diag(*a)-m
        assert (L.det()==0)==full
        if not full:
            assert min(L.inv())>=0
        num+=1
print("Finite full-column and inverse tests passed on",num,"matrices")
