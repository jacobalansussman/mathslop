"""Exhaust all locally admissible three-copy fixed-action tests up to symmetries.

Unlike the ranking experiment, the third plane may be arbitrary. Use
independent word enumeration to distinguish impossible from possible planes.
This is a post hoc check of the frozen support filter.
"""
from itertools import combinations_with_replacement as choose, combinations, product
from pathlib import Path
import argparse
import numpy as np
import json
from finite.audit import table
from refine import predicts, layer
from lift import test_each
from run import save

N=3
SIZE=(3,3,5)
PLANES=range(1<<(N*N))


def buckets(i,j,first):
    classes={}
    for y in range(SIZE[j]):
        classes.setdefault(tuple(table(i,j,x,y) for x in first),[]).append(y)
    return list(classes.values())


def packed(i,j,x,y):
    return sum(table(i,j,u,v)<<(N*r+s) for r,u in enumerate(x) for s,v in enumerate(y))


def exercise(model):
    m=len(PLANES)
    bits=np.asarray([[(c>>t)&1 for t in range(9)] for c in PLANES]).reshape(m,3,1,3,1)
    counts=dict(groups=0,actions=0,valid=0,base_fp=0,lift_fp=0,lift_fn=0)
    example=None
    for i in range(3):
        j,k=sorted(set(range(3))-{i})
        # Only the set of letters present can affect equality of signatures.
        for length in (1,2,3):
            for letters in combinations(range(SIZE[i]),length):
                f=letters+(letters[-1],)*(3-length)
                b,c=buckets(i,j,f),buckets(i,k,f)
                truth=np.array([[int(u<SIZE[j] and v<SIZE[k] and table(j,k,u,v))
                                 for v in range(5)] for u in range(5)])
                rel=bits==truth[None,None,:,None,:]
                for Y,Z in product(choose(b,N),choose(c,N)):
                    live=np.zeros((m,2,3,5),bool)
                    for side,words in enumerate((Y,Z)):
                        for r,values in enumerate(words): live[:,side,r,values]=True
                    want=np.zeros(m,bool)
                    for y,z in product(product(*Y),product(*Z)): want[packed(j,k,y,z)]=True
                    for op in model["base"]: live=layer(live,rel,op)
                    base=predicts(live)
                    yes=base.copy()
                    if yes.any():
                        t=model["lift"]
                        yes[base]=test_each(live[base],rel[base],t["depth"],model["base"][-1],t["quantifiers"])
                    counts["groups"]+=1
                    counts["actions"]+=m
                    counts["valid"]+=int(want.sum())
                    counts["base_fp"]+=int((base&~want).sum())
                    counts["lift_fp"]+=int((yes&~want).sum())
                    counts["lift_fn"]+=int((~yes&want).sum())
                    if example is None and (yes!=want).any():
                        A=packed(i,j,f,[v[0] for v in Y])
                        B=packed(i,k,f,[v[0] for v in Z])
                        C=int(np.flatnonzero(yes!=want)[0])
                        example=dict(planes=[A,B,C],action=[i,j,k,f],correct=bool(want[C]))
    return dict(counts=counts,first_error=example)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=Path("local"))
    root=parser.parse_args().out
    result=exercise(json.loads((root/"lift.json").read_text()))
    print(result)
    save(root/"stress.json",result)
