"""Check exact sign-probe recovery, observation rank, and the comparison-only example."""
from math import comb
from itertools import combinations,product
from fractions import Fraction as F
import sympy as sp
import json,random
from landscape import degree,mono,loss,residual,scale
def small(n,d):
    return [S for a in range(1,min(d,n-1)+1) for S in combinations(range(n-1),a)]
def signs(n,S):return tuple(-1 if i in S else 1 for i in range(n))
def measure(rows,n):
    k=len(rows[0]);d=degree(k);r=F(1,2)
    coeff={():len(rows)}
    for S in small(n,d):
        L=loss(rows,[r*v for v in signs(n,S)],r,0)
        f=(L-(1-r**(2*d))**2)/(r**(2*d)*scale(k)*residual(k,1,k)**2)
        assert f.denominator==1
        coeff[S]=int(f)-sum(c for A,c in coeff.items() if set(A)<=set(S))
    return coeff
def tests():
    rng=random.Random(1223);count=probes=tasks=0; ranks=[]
    for k in range(3,9):
        d=degree(k);n=6
        subsets=small(n,d)
        D=sum(comb(n,j) for j in range(2,min(n,d)+1,2))
        assert len(subsets)==D
        # Difference from the constant, all-slots-equal row.
        cols=[]
        for j in range(2,min(n,d)+1,2):
            for A in combinations(range(n),j):
                R=A+(A[0],)*(k-j)
                cols.append([mono([R],signs(n,S))-1 for S in subsets])
        assert sp.Matrix(cols).det()!=0
        ranks.append(D)
        for trial in range(8):
            rows=[tuple(rng.randrange(n) for _ in range(k)) for _ in range(12)]
            coeff=measure(rows,n);probes+=D;tasks+=1
            for v in product((-1,1),repeat=n):
                S={i for i in range(n) if v[i]!=v[-1]}
                assert sum(c for A,c in coeff.items() if set(A)<=S)==mono(rows,v)
                count+=1
    # Exhaust both channels for hidden bits.
    pairs=exact=0
    for b in range(1,8):
        for hidden in product((0,1),repeat=b):
            rows=[(0,0,1)]+[(1-x,1-x,i+2) for i,x in enumerate(hidden)]
            def value(q):return mono(rows,(0,1)+tuple(q))
            for guess in product((0,1),repeat=b):
                assert value(guess)==sum(x!=y for x,y in zip(guess,hidden))
                pairs+=1
            base=value([0]*b)
            rec=tuple(int(value([int(i==j) for i in range(b)])<base) for j in range(b))
            assert rec==hidden; exact+=1
    return dict(tasks=tasks,actual_loss_probes=probes,reconstructed_counts=count,
                arities=list(range(3,9)),ranks_at_n6=ranks,hidden_targets=exact,
                comparison_pairs=pairs)
if __name__=='__main__':print(json.dumps(tests(),indent=2))
