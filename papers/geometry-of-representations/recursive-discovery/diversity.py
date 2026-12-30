"""Exploratory repair for repeated rediscovery of old ranking behavior."""
from pathlib import Path
from statistics import fmean
from random import Random
import argparse
import numpy as np
from memory import (start, panels, split, advance, fragments, weights, atom,
                    REPS, RUNS, STEPS, BUDGET)
from run import save
import finite


def signatures(lib,index,counts,start_at):
    """Which choices tie for first? This pass requires no outcomes."""
    def signature(z):
        return np.packbits(z>=np.maximum.reduceat(z,start_at).repeat(counts)-1e-10).tobytes()
    return {name:(signature(z[index]),signature(-z[index])) for name,z in lib.features.items()}


def diverse(keys,seen,signatures,history,seed):
    """Reserve a slot for a program only if it offers a new winning set."""
    used=set(seen)
    w=weights(history)
    rng=Random(seed)
    available=list(keys)
    out=[]
    while len(out)<BUDGET:
        options=[k for k in available if any(s not in used for s in signatures[k])]
        if not options: break
        group=rng.sample(options,min(len(options),10))
        key=max(group,key=lambda k:round(sum(w.get(t,0.) for t in fragments(k)),12))
        allowed=[s for s,b in zip((1,-1),signatures[key]) if b not in used]
        out.append((key,allowed))
        used.update(signatures[key])
    return out


def run_episode(proposals,fit,test):
    if not proposals: return dict(trials=0,found=False,selected=False,accuracy=0.)
    paid=[]
    for key,allowed in proposals:
        best,sign=max((fit.score(atom(key),s)[0],s) for s in allowed)
        paid.append((best,key,sign))
    picked=max(paid,key=lambda x:round(x[0],12))
    results=[test.score(atom(k),s)[0] for _,k,s in paid]
    return dict(trials=len(paid),found=max(results)>test.bar+1e-10,
                selected=results[paid.index(picked)]>test.bar+1e-10,
                accuracy=results[paid.index(picked)])


def study(project):
    data=panels(project)
    book=[]
    for fold in range(5):
        train,guide,_,support,test=split(data,fold)
        sig=signatures(data[1],support.ix,support.counts,support.start)
        for rep in range(REPS):
            seed=917000+10000*fold+100*rep
            states=[advance(start(project,fold,seed,b),train,guide,STEPS) for b in (False,True)]
            omit=set(data[1].names)|{t["name"] for x in states for t in x["history"]}
            excluded={s for k in omit for s in sig[k]}
            for t in range(RUNS):
                row=dict(fold=fold,rep=rep,seed=seed+10+t)
                for arm,h in zip(("uniform","fixed","recursive"),[[]]+[x["history"] for x in states]):
                    props=diverse(data[1].nested,excluded,sig,h,row["seed"])
                    row[arm]=run_episode(props,support,test)
                book.append(row)
    summary={arm:{key:fmean(x[arm][key] for x in book) for key in book[0][arm]}
             for arm in ("uniform","fixed","recursive")}
    return dict(runs=book,means=summary)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=Path("local"))
    root=parser.parse_args().out
    root.mkdir(exist_ok=True,parents=True)
    report={k:study(k) for k in finite.PROJECTS}
    print({k:v["means"] for k,v in report.items()})
    save(root/"diversity.json",report,False)
