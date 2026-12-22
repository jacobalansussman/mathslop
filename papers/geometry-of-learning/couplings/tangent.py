"""The small-scale derivative test on rational nonpolynomial responses."""
from itertools import combinations
from fractions import Fraction as F
from math import comb
from random import Random
from symmetry import power,check
import json

def compute():
    rng=Random(122226)
    results=[]
    for k in (3,4,5):
        p=power(k);n=8;N=6
        candidates=list(combinations(range(n),k))
        denom=sum((-1)**(k-h)*comb(k,h)*h**p for h in range(k+1))
        eps=F(1,2**80)
        for trial in range(4):
            A=sorted(rng.sample(candidates,N))
            weights=[rng.randint(1,4) for a in A]
            signs=[rng.choice((1,-1)) for a in A]
            def observe(S,scale):
                y=[(scale*len(set(a)&set(S)))**p for a in A]
                value=sum(w*v for w,v in zip(weights,y))
                residual=sum(b*v for b,v in zip(signs,y))**2/(1+sum(y))
                return value+residual+rng.choice((-eps,eps))
            good=[];wrong=[]
            for j in range(1,23):
                z=F(1,2**j)
                budget=F(2**k,denom)*(N**2*k**(2*p)*z**p+eps/z**p)
                if j!=1 and budget>=F(1,2):continue
                table={s:observe(s,z)/z**p for h in range(k+1) for s in combinations(range(n),h)}
                est={}
                for R in candidates:
                    a=sum((-1)**(k-h)*sum(table[t] for t in combinations(R,h)) for h in range(k+1))/denom
                    est[R]=round(a)
                truth=dict(zip(A,weights))
                errors=sum(1 for T in candidates if est[T]!=truth.get(T,0))
                if budget<F(1,2):
                    check(errors==0)
                    good.append(j)
                if j==1:wrong.append(errors)
            check(len(good)>0)
            results.append(dict(k=k,scale_exponents=good,uncertified_errors_at_half=wrong[0]))
    return results
if __name__=='__main__':print(json.dumps(compute(),indent=2))
