"""Turn a learned eliminator into a stronger one using a local hypothesis.

This extra family was introduced after seeing 18 training false positives,
before opening the four-copy scores. It cannot use the exact verifier.
"""
from pathlib import Path
from itertools import product
import numpy as np
import json
from refine import relations,layer,predicts,error
from finite import generate
from run import save


def test_each(live,rel,depth,op,quantifiers):
    """Test each live value in isolation. No two labels are fixed jointly."""
    outcomes=np.zeros_like(live)
    for side,r,a in product(range(2),range(live.shape[2]),range(5)):
        idx=np.where(live[:,side,r,a] & (live[:,side,r,:].sum(-1)>1))[0]
        outcomes[:,side,r,a]=live[:,side,r,a]
        if not len(idx): continue
        trial=live[idx].copy()
        trial[:,side,r]=False
        trial[:,side,r,a]=True
        masked=rel[idx]
        for _ in range(depth): trial=layer(trial,masked,op)
        outcomes[idx,side,r,a]=predicts(trial)
    val,pos=quantifiers
    support=(outcomes | ~live).all(-1) if val=="all" else outcomes.any(-1)
    return (support.any((1,2)) if pos=="any" else support.all((1,2))) & predicts(live)


def apply(rows,model):
    live,rel=relations(rows)
    for op in model["base"]: live=layer(live,rel,op)
    accepted=predicts(live)
    if model["lift"]:
        choice=model["lift"]
        accepted[accepted]=test_each(live[accepted],rel[accepted],choice["depth"],
                                     model["base"][-1],choice["quantifiers"])
    return accepted


def learn(rows,base):
    if {r["project"] for r in rows}!={"noisy-w"}: raise ValueError("fit on three copies only")
    y=np.array([b for r in rows for b in r["success"]],bool)
    live,rel=relations(rows)
    for op in base: live=layer(live,rel,op)
    keep=predicts(live)
    trace=[]
    current=error(y,keep)["false_positive"]
    winner=None
    for d in range(1,5):
        for pair in product(("any","all"),repeat=2):
            passed=keep.copy()
            passed[keep]=test_each(live[keep],rel[keep],d,base[-1],pair)
            e=error(y,passed)
            choice=dict(depth=d,quantifiers=pair)
            trace.append(dict(**choice,**e))
            if not e["false_negative"] and e["false_positive"]<current:
                current=e["false_positive"]
                winner=choice
        if not current: break
    return dict(base=base,lift=winner,history=trace)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=Path("local"))
    args=parser.parse_args()
    base=json.loads((args.out/"filter.json").read_text())["program"]
    result=learn(list(generate("noisy-w")),base)
    print(result)
    print(save(args.out/"lift.json",result))
