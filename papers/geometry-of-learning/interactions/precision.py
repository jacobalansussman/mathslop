"""Independent finite checks for the parity contrast and perturbation bound."""
from fractions import Fraction as F
from math import comb,prod
from itertools import product
from learner import require,power
from random import Random
import json

def contrast(k,p,a,b):
    # Evaluate both the direct sum and the tensor contraction by occupancies.
    raw=sum((-1)**sum(bits)*sum((b[i] if bit else a[i]) for i,bit in enumerate(bits))**p
            for bits in product([0,1],repeat=k))
    # Exponential generating functions multiplied in the factorial basis.
    co=[1]+[0]*p
    for x,y in zip(a,b):
        co=[sum(comb(j,i)*co[j-i]*(x**i-y**i) for i in range(1,j+1)) for j in range(p+1)]
    require(raw==co[-1])
    return raw
def tests():
    rng=Random(38502)
    report=[]
    for k in range(3,11):
        p=power(k)
        endpoint=abs(contrast(k,p,[1]*k,[-1]*k))
        for _ in range(15):
            a=[rng.randrange(-5,6) for _ in range(k)]
            b=[rng.randrange(-5,6) for _ in range(k)]
            val=abs(contrast(k,p,a,b))
            # For each coordinate the extremal pair of magnitudes can be a
            # positive value and a negative value of weakly smaller magnitude.
            require(val*56**k<=5**p*(4*p+2)*k**p*55**k)
        menu=[]
        for j in range(p+1):
            c=abs(sum((-1)**h*comb(k,h)*(k*p-2*j*h)**p for h in range(k+1)))
            menu.append(F(c,(k*p)**p))
        require(menu[-1]==F(endpoint,k**p))
        report.append(dict(k=k,off_grid=15,menu_max=float(max(menu)),endpoint=float(menu[-1])))
    return report
if __name__=='__main__':print(json.dumps(tests(),indent=2))
