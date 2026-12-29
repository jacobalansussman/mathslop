"""Finite regression tests for the proof draft. Run python3 checks.py (SymPy)."""
from itertools import combinations
from math import gcd, prod
from sympy import Poly, symbols, factorint, factor_list, gcd as poly_gcd, primerange, Rational
from sympy.solvers.simplex import lpmax

def rad(n): return prod(factorint(n))
def row(p,a): return (p**(a+1)-1)//(p-1)

# Exact finite precursor of the radical estimate for three rows
# P_t <= rad(product) * product(P_i/rad(P_i)) * product(gcd(P_i,P_j))
primes=list(primerange(3,32))
rows=[(p,a,row(p,a)) for p in primes for a in range(2,13)]
radrow={s:rad(s) for p,a,s in rows}
count=0
for triple in combinations(rows,3):
    if len({p for p,a,s in triple})<3:continue
    s,t,u=[v[2] for v in triple]
    # Merge the three squarefree supports by lcm
    rs,rt,ru=radrow[s],radrow[t],radrow[u]
    z=rs*rt//gcd(rs,rt)
    z=z*ru//gcd(z,ru)
    assert rs*rt*ru<=z*gcd(s,t)*gcd(s,u)*gcd(t,u)
    count+=1
print("Radical inequality, distinct-base triples",count)
# Parameterization and derivative lemma: for each primitive irreducible
# factor F, constant -1 gives an even value at odd input. F+C must be
# squarefree with nonzero constant outside that one excluded case.
T=symbols('T')
nf=nc=ne=0
for d in range(1,25):
    for c in range(1,22,2):
        for f,m in factor_list(c*T**d-1,T)[1]:
            F=Poly(f,T)
            if F.LC()<0: F=-F
            assert F.TC() in (-1,1) and m==1
            nf+=1
            if F.TC()==-1:
                assert len(F.terms())==2 and F.LC()%2==1 and F.eval(1)%2==0
            for C in range(1,11):
                if F.TC()==-C:
                    ne+=1
                    continue
                H=F+C
                assert H.TC()!=0 and poly_gcd(H,H.diff()).degree()==0
                nc+=1
print("Polynomial factors, nonexceptional shifts, excluded zero constants",nf,nc,ne)
# Maximize W/L with theta=log Q/L and R=log rad(n)/L.
w,z,r=symbols('w z r')
constraints=[w>=0,z>=0,r>=0,w<=r,2*z<=r,2*r<=1-w+z]
cap,point=lpmax(w,constraints)
assert cap==Rational(2,5)
assert lpmax(w,[w>=0,z>=0,r>=0,w+z<=r,2*r<=1-w+z])[0]==Rational(1,3)
print("Normalized linear relaxation only",cap,point)
# Direct small arithmetic checks for 11.8 and the divisor-mean identity.
pairs=collisions=0
hits=[]
for p,q in combinations(primerange(3,180),2):
    for p0,q0 in ((p,q),(q,p)):
        for a in range(2,17,2):
            s=row(p0,a)
            for b in range(2,17,2):
                t=row(q0,b)
                pairs+=1
                if s%(q0*q0) or t%p0: continue
                assert rad(p0*q0*s*t)*q0 <= s*t
                collisions+=1
                hits.append((p0,q0,a,b))
print("11.8 inputs tested, simultaneous hits",pairs,collisions)
assert sorted(hits)==[(13,3,8,2),(13,3,8,8),(13,3,8,14)]
assert row(13,8)==883708281 and row(3,2)==13
print("Hits as (p,q,a,b)",sorted(hits))
# Extra arithmetic check with one odd exponent, outside the problem statement.
# 3^4 + ... + 1 = 11^2 and 3 divides 1+...+11^5.
assert row(3,4)==11**2 and row(11,5)%3==0
assert rad(3*11*row(3,4)*row(11,5))*11<=row(3,4)*row(11,5)
harm=[]
for n in range(1,50001):
    fac=factorint(n)
    s=prod(row(p,a) for p,a in fac.items())
    tau=prod(a+1 for a in fac.values())
    U=s//gcd(n,s)
    assert (n*tau%s==0)==(tau%U==0)
    if tau%U==0: harm.append(n)
    if s==2*n: assert tau%2==0 and n*tau//s==tau//2
assert [n for n in harm if n%2]==[1]
print("Harmonic numbers through 50000",harm)
print("Finite checks passed. No asymptotic claim is tested by enumeration.")
