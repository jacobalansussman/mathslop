"""Run from anywhere with CPython 3.10+ and no additional packages."""
from fractions import Fraction as F
from itertools import product
from math import comb,gcd
from pathlib import Path
import json,subprocess,sys
from check import geom, prime, arithmetic, overlaps
import learn, lift_search

root=Path(__file__).resolve().parent

def rem(a,b):
    a=list(map(F,a))
    while a and len(a)>=len(b):
        c=F(a[-1],b[-1])
        for i,u in enumerate(reversed(b)): a[-1-i]-=c*u
        while a and a[-1]==0:a.pop()
    return a

def inverse_checks():
    tests=bezout=0
    for c,n in product(range(2,33,2),range(1,19)):
        r=[(-1)**i*comb(n,i) for i in range(min(n,c-1)+1)]
        if prime(c+1):
            a,b=[1]*(c+1),r
            while b:a,b=b,rem(a,b)
            assert len(a)==1 and a[0]
            bezout+=1
        for q in (3,5,7,13,19,43,101,239):
            g=geom(q,c+1)
            R=sum(v*q**k for k,v in enumerate(r))
            S,left=divmod(1-g**n*R,q**c)
            assert left==0
            assert pow(q**c,-1,g**n)==S%(g**n)
            if c>n:
                assert R==(1-q)**n and not R%2
                assert abs(S)<=2*q**((n-1)*c+n)
            tests+=1
    return tests,bezout

def stationary():
    # Construct integer measures on vertices with exactly one negative
    # column imbalance. The transitions themselves are rational synthetic
    # controls. Solve for the invariant density by Gaussian elimination.
    cases=0
    for m in range(2,8):
        for seed in range(1,26):
            M=[[0]*m for i in range(m)]
            for i in range(m):
                for j in range(i):
                    M[i][j]=M[j][i]=1+((13*i+7*j+seed*i*j)%11)
            for i in range(1,m): M[0][i]+=1+(seed*i%4)
            h=list(map(sum,M))
            L=h[0]-sum(row[0] for row in M)
            a=[[F(h[i]*(i==j)-M[j][i]) for j in range(m)]+[F(0)] for i in range(m)]
            a[-1]=list(map(F,h))+[F(1)]
            for k in range(m):
                b=a[k]
                b=a[k]=[v/b[k] for v in b]
                for i in range(m):
                    if i!=k:a[i]=[u-a[i][k]*v for u,v in zip(a[i],b)]
            r=[row[-1] for row in a]
            assert min(r)==r[0]>0 and r[0]*sum(h)<=1
            for j in range(m):
                assert sum(M[i][j]*r[i] for i in range(m))==r[j]*h[j]
                dev=[M[i][j]*(r[i]-r[j]) for i in range(m)]
                assert max(sum(max(0,w*x) for x in dev) for w in (-1,1))<=L*r[j]
            cases+=1
    return cases

def main():
    if not __debug__:raise RuntimeError("run without optimization")
    lifts=lift_search.run()
    assert json.dumps(lifts,sort_keys=True,indent=2)+"\n"==(root/"lifts.json").read_text()
    print("Learned coefficient laws",lifts["coefficient_maps"])
    print("Held, frozen rules, fitted laws, perturbed rejected",*[lifts[k] for k in ("held","frozen_solved","meta_solved","perturbations_rejected")])
    data=learn.run()
    assert json.dumps(data,sort_keys=True,indent=2)+"\n"==(root/"results.json").read_text()
    print("Elimination proofs and attaining relaxed points",len(data["records"]))
    print("Training best and baseline work",data["training"][0],data["training"][-1])
    print("Held cases, default and selected work",data["held_count"],data["held_default"],data["held_learned"])
    print("Local arithmetic",*arithmetic())
    print("Weighted intersections",overlaps())
    print("Rational stationary controls",stationary())
    print("Inverse congruences and polynomial coprimality",*inverse_checks())
    for directory in ("spacing","integer","flow","infinite"):
        print(directory)
        print(subprocess.check_output([sys.executable,"-B","check.py"],cwd=root/directory,text=True).strip())
    print("PASS. These are finite checks, not formal verification of the proof drafts.")

if __name__=="__main__": main()
