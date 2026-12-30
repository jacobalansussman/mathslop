"""Replay all proofs' finite checks. Python 3.11+, no dependencies."""
from pathlib import Path
from math import prod,gcd
import csv,sys,subprocess
from layer import check, sigma, factors

here=Path(__file__).resolve().parent

def mixed():
    counts=[0]*4
    for x in range(3,60002,2):
        y=x*x
        fy=factors(y)
        s=sigma(y)
        a,d=s//gcd(y,s),y//gcd(y,s)
        if a>=2*d or gcd(a,y)!=1:
            continue
        counts[0]+=1
        if any(e>=4 for p,e in fy):
            counts[1]+=1
        good=[p for p,e in fy if e==2 and p%3==1]
        z=prod(p*p for p,e in fy if e==2 and p%3==2)
        w=prod(p**e for p,e in fy if e>=4)
        sw=sigma(w)
        mx=max((p for p,e in fy if sw%p==0),default=1)
        assert d*sw%z==0
        if y%3:
            assert a%3**len(good)==0
        else:
            assert y%3**len(good)==0
        if good:
            P=max(good)
            assert sum((p*p+p+1)%P==0 for p in good)<=1
            assert P<=13*max(d,mx*mx)
        assert y<=w*w*d*18*(13*max(d,mx*mx))**(2*len(good))
        # sigma(A) monotonicity only needed when 3 occurs in A.
        if a<=3000000:
            counts[2]+=1
            if sigma(a)<=2*d:
                counts[3]+=1
                k=len(good)
                if k and y%3:
                    assert a*(3**(k+1)-1)<=4*d*3**k
    return counts

def main():
    if not __debug__:raise RuntimeError("Enable assertions for all replay scripts.")
    pure=check()
    print("Mixed checks: qualifying, higher exponents, tested complement, passed complement", *mixed())
    for d in ("learning","geometry","height"):
        print(d)
        result=subprocess.run([sys.executable,"-B","check.py"],check=True,cwd=here/d,capture_output=True,text=True)
        print(result.stdout.strip())
    with (here/"learning/leaves.csv").open() as f:
        all_leaves=[tuple(int(row[k]) for k in ("Y","A","D")) for row in csv.DictReader(f)]
    assert pure==sorted(z for z in all_leaves if all(e==2 for p,e in factors(z[0])))
    print("Independent exponent-two leaves agree with the general search",len(pure))
    print("PASS. Finite calculations only. No formal verification or unrestricted proof.")
if __name__=="__main__":
    main()

