"""Compare the local formula to literal Hamming-ball uniqueness on four sites."""
from collections import Counter
from itertools import product
import json
from proof_derivatives import require

# Unrooted path 0--1--2--3. One binary input per vertex, scalar binary output.
def access(rows):
    # Earliest radius at which the span is final. Entries of each row
    # are packed into one integer, with rows in Hamming weight order.
    piv={}
    last=0
    for cost,v in rows:
        x=v
        while x:
            j=x.bit_length()
            if j not in piv:
                piv[j]=x
                last=cost
                break
            x^=piv[j]
    return len(piv),last

def profile(f):
    data=[]
    for i in range(1,4):
        n=1<<i
        m=16//n
        left=access(sorted((x.bit_count(),sum(((f>>(x+n*y))&1)<<y for y in range(m)))
                           for x in range(n)))
        right=access(sorted((y.bit_count(),(f>>(n*y))&((1<<n)-1)) for y in range(m)))
        require(left[0]==right[0])
        data.append((left[0],left[1],right[1]))
    return data

def predicted(data,bounds):
    # Cut after each tight edge, charge the incoming access cost on each side.
    start=0
    previous=0
    best=0
    for i,((r,rho,sigma),b) in enumerate(zip(data,bounds),1):
        if r==b:
            best=max(best,previous+i-start+sigma)
            previous=rho
            start=i
    return max(best,previous+4-start)

def main():
    profiles=[profile(f) for f in range(1<<16)]
    masks=[sum(1<<i for i in range(16) if i.bit_count()<=k) for k in range(5)]
    tally=Counter()
    for bounds in product(range(1,3),range(1,5),range(1,3)):
        fs=[f for f,d in enumerate(profiles) if all(a[0]<=b for a,b in zip(d,bounds))]
        groups=[Counter(f&mask for f in fs) for mask in masks]
        for f in fs:
            literal=next(k for k in range(5) if groups[k][f&masks[k]]==1)
            require(predicted(profiles[f],bounds)==literal)
            tally[literal]+=1
    print(json.dumps(dict(functions=len(profiles),rank_caps=16,
         feasible_pairs=sum(tally.values()),histogram=dict(sorted(tally.items()))),indent=2))

if __name__=='__main__':main()
