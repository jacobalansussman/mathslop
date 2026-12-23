"""Two alternating four-vertex blocks. Exact threshold on an entire four-letter grid."""
from itertools import permutations,product
from collections import Counter
from math import prod
from fractions import Fraction as F
import json
from certify import check
def sign(t):return (-1)**sum(y<x for j,x in enumerate(t) for y in t[j+1:])
def orbit():
    d=Counter()
    for a,b in product(permutations(range(4)),repeat=2):
        rows=[tuple(sorted([a[i],a[2],4+b[i],4+b[2]])) for i in (0,1)]
        d[tuple(sorted(rows))]+=sign(a)*sign(b)
    check(Counter(d.values())==Counter({2:144,-2:144}))
    return {ab:c//2 for ab,c in d.items()}
def gap(d,alphabet,p=8):
    z=[F(x) for x in alphabet]*2
    val=lambda a:(sum(z[i] for i in a)/4)**p
    return abs(sum(c*val(a)*val(b) for (a,b),c in d.items()))
def run():
    d=orbit()
    rows=[]
    for j in range(0,11):
        z=[-1,F(-1)+F(1,2**j),0,1]
        g=gap(d,z)
        rows.append(dict(step=j,gap=str(g),threshold=float(g/2)))
    cfg=json.load(open('selectprobe.json'))
    g=gap(d,cfg['chosen'])
    check(g>0 and gap(d,[1,1,0,-1])==0)
    return dict(grid=cfg['chosen'],terms=len(d),gap=str(g),noise_limit=float(g/2),collapse=rows)
if __name__=='__main__':print(json.dumps(run(),indent=2))
