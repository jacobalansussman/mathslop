"""Verify finite rational certificates for the square denominator estimate.
Python 3.9+, standard library. No optimization package is required.
"""
from math import isqrt
from fractions import Fraction as F
from pathlib import Path
if not __debug__:
    raise RuntimeError("Please enable assertions")
BASE = Path(__file__).resolve().parent

def sieve(x):
    a = bytearray([1])*(x+1)
    a[0:2] = bytes(2)
    for p in range(2,isqrt(x)+1):
        if a[p]:
            a[p*p::p] = bytes((x-p*p)//p+1)
    return [q for q in range(7,x+1,6) if a[q]]

def children(P,limit):
    # For each q in P the roots of x^2+x+1 are r and q-1-r.
    # We find r directly and check both. A quadratic has at most two.
    edges = {p:{} for p in P}
    for q in P:
        for b in range(2,q):
            r = pow(b,(q-1)//3,q)
            if r != 1:
                break
        assert 0 < r < q-1 and 2*r != q-1
        for root in (r,q-1-r):
            assert (root*root+root+1)%q == 0
            for p in range(root,limit+1,q):
                if p not in edges: continue
                t = p*p+p+1
                v = 0
                while t%q==0:
                    v += 1
                    t //= q
                assert v>0
                edges[p][q]=v
    return edges

def run(limit,B):
    P = sieve(limit)
    W,Z,Zpair = {},dict.fromkeys(P,F(1)),{}
    with open(BASE/f'weights-{limit}.txt') as f:
        for line in f:
            q,*other,t = map(int,line.split())
            a = F(t,10**11)
            assert a>=1 and q in Z
            if not other:
                assert q not in W
                W[q]=a
            else:
                p,=other
                assert p in Z and (q,p) not in Zpair
                Zpair[q,p]=a
                Z[q]*=a
    assert sorted(W)==P
    for q in P:
        assert 1<=Z[q]<=W[q] and W[q]*Z[q]<=q**B
    out=children(P,limit)
    for p in P:
        cost=F(p*p)
        for q,v in out[p].items():
            cost *= W[q]**v
            if v%2:
                cost *= Z[q]/Zpair.get((q,p),F(1))**2
        assert cost<=W[p]**2, (p,cost,W[p])
    print('PASS',limit,'B',B,'primes',len(P),'directed edges',sum(map(len,out.values())), 'parity weights',len(Zpair),flush=True)
if __name__=='__main__':
    run(1000000,4)
    run(2000000,5)
