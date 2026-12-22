"""Test both sides of the observation-order boundary and the parity construction."""
from itertools import product,combinations
from collections import Counter
from math import comb
import json
from landscape import degree,mono,rowscore

def projected(rows,h):
    k=len(rows[0])
    return Counter((I,tuple(R[i] for i in I)) for R in rows
                   for I in combinations(range(k),h))

def family(k,bit,pin=False):
    # 0 and 1 are anchors. Each subsequent pair has opposite colors.
    d=degree(k)
    def opp(a,b):return (a,)*(k-1)+(b,)
    rows=[opp(0,1)]
    for i in range(d):
        rows.append(opp(2+2*i,3+2*i))
        if i<d-1 or pin:rows.append(opp(1,2+2*i))
    for h in product((0,1),repeat=d):
        if sum(h)%2==bit:
            row=tuple(2+2*i+h[i] for i in range(d))
            rows.append(row+(row[0],)*(k-d))
    return rows

def possible(rows):
    # Fix anchor 0 and quotient by the common anchor and pair constraints.
    d=degree(len(rows[0])); found=[]
    for x in product((0,1),repeat=d):
        colors=(0,1)+sum(((v,1-v) for v in x),())
        if mono(rows,colors)==0:found.append(x)
    return found

def tests():
    out=[]
    for k in range(3,10):
        d=degree(k)
        tables=[]
        for pin in (False,True):
            A,B=[family(k,b,pin) for b in (0,1)]
            for t in range(1,d):assert projected(A,t)==projected(B,t)
            assert projected(A,d)!=projected(B,d)
            first,second=possible(A),possible(B)
            assert not set(first).intersection(second)
            assert len(first)==int(not pin) and len(second)==1
            if not pin:assert first[0][-1]==1 and second[0][-1]==0
            tables.append([len(first),len(second)])
        out.append(dict(k=k,required_order=d,matched_through=d-1,counts=tables))
    # Two concrete triple lists have equal slot-pair observations.
    # The first and second vertices encode 0/1, the next two 0/1 etc.
    A=[(0,2,4),(0,3,5),(1,2,5),(1,3,4)]
    B=[(0,2,5),(0,3,4),(1,2,4),(1,3,5)]
    assert projected(A,2)==projected(B,2)
    for z in product((-1,1),repeat=6):assert mono(A,z)==mono(B,z)
    v=list(range(1,7))
    off=[rowscore(R,v,1) for R in (A,B)]
    assert off[0]!=off[1]
    return {'order_checks':out,'same_pair_tables_different_E':off}

if __name__=='__main__':print(json.dumps(tests(),indent=2))
