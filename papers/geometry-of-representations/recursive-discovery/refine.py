"""Counterexample-driven synthesis of a recurrent, local support filter.

Input is a ragged collection of binary relations. A layer updates sets of
live values simultaneously. It never enumerates joint assignments. Search
chooses the neighbor quantifiers and a stopping depth on 3-copy data.
"""
from itertools import product
import json
from pathlib import Path
import numpy as np
from finite.reference.equality import edge
from finite import generate
from run import save

OPS=tuple(product(("any","all"),repeat=2))


def relations(rows):
    if rows[0]["project"]=="extended":
        from extended import domains
    else:
        from finite import domains
    actions=[(r["metadata"]["planes"],a) for r in rows for a in r["metadata"]["actions"]]
    n=len(actions[0][1][-1])
    labels=np.zeros((len(actions),2,n,5),bool)
    allowed=np.zeros((len(actions),n,5,n,5),bool)
    for h,((A,B,C),(i,j,k,first)) in enumerate(actions):
        Y,Z=domains(i,j,first,A),domains(i,k,first,B)
        for b,group in enumerate((Y,Z)):
            for r,values in enumerate(group): labels[h,b,r,list(values)]=True
        for r,ys in enumerate(Y):
            for c,zs in enumerate(Z):
                bit=(C>>(n*r+c))&1
                for u in ys:
                    for v in zs: allowed[h,r,u,c,v]=edge(j,k,u,v)==bit
    return labels,allowed


def layer(live,rel,code):
    a,b=code
    def update(other,t):
        vals=other[:,None,None,:,:]
        z=(t & vals).any(-1) if a=="any" else (t | ~vals).all(-1) & vals.any(-1)
        return z.any(-1) if b=="any" else z.all(-1)
    return live & np.stack([update(live[:,1],rel),update(live[:,0],rel.transpose(0,3,4,1,2))],1)


def predicts(live):
    return live.any(-1).all((1,2))


def error(y,yes):
    return dict(false_positive=int((yes & ~y).sum()),false_negative=int((~yes & y).sum()))


def fit(rows,depth=6):
    if {r["project"] for r in rows}!={"noisy-w"}: raise ValueError("fit on three copies only")
    y=np.array([b for r in rows for b in r["success"]],bool)
    pairs,rel=relations(rows)
    trace=[]
    program=[]
    old=error(y,predicts(pairs))
    for _ in range(depth):
        options=[]
        for op in OPS:
            new=layer(pairs,rel,op)
            loss=error(y,predicts(new))
            options.append(dict(op=op,**loss))
        # Protect every observed positive. Among those, reject as many
        # remaining negative actions as possible. Keep no idle suffix.
        best=min(options,key=lambda o:(o["false_negative"],o["false_positive"]))
        promote=best["false_negative"]==0 and best["false_positive"]<old["false_positive"]
        trace.append(dict(options=options,accepted=promote))
        if not promote: break
        pairs=layer(pairs,rel,best["op"])
        old=best
        program.append(best["op"])
        if not best["false_positive"]: break
    return dict(program=program,training_actions=len(y),trace=trace)


def apply(rows,program):
    live,rel=relations(rows)
    for op in program:
        if tuple(op) not in OPS: raise ValueError(op)
        live=layer(live,rel,op)
    return predicts(live)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=Path("local"))
    args=parser.parse_args()
    args.out.mkdir(exist_ok=True,parents=True)
    result=fit(list(generate("noisy-w")))
    print(json.dumps(result,indent=2))
    print(save(args.out/"filter.json",result))
