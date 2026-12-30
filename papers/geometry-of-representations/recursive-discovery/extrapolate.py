"""Prospective size shift for the exploratory diversity comparison.

Freeze every proposal *and* deployment before generating larger graphs.
The fresh 5+5 graphs have ten edges, more than any in original BookHats.
All arms have the same signed single-feature baseline on this holdout.
"""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from statistics import fmean
import json
import numpy as np
import finite
from finite import hat_key, owner_features, matching_success
from memory import start, panels, split, advance, atom, REPS, RUNS, STEPS
from diversity import signatures,diverse
from represent import Library
from run import save
from search import credit


def freeze():
    p="book-hats"
    data=panels(p)
    if max(len(r["metadata"]["edges"]) for r in data[0])>=10:
        raise ValueError("overlapping graph sizes")
    outputs=[]
    for fold in range(5):
        train,guide,_,support,_=split(data,fold)
        sig=signatures(data[1],support.ix,support.counts,support.start)
        for rep in range(REPS):
            seed=917000+10000*fold+100*rep
            states=[advance(start(p,fold,seed,b),train,guide,STEPS) for b in (False,True)]
            omit=set(data[1].names)|{t["name"] for x in states for t in x["history"]}
            excluded={s for k in omit for s in sig[k]}
            for t in range(RUNS):
                row=dict(fold=fold,rep=rep,seed=seed+10+t)
                for arm,h in zip(("uniform","fixed","recursive"),[[]]+[x["history"] for x in states]):
                    props=diverse(data[1].nested,excluded,sig,h,row["seed"])
                    paid=[]
                    for k,allowed in props:
                        score,sign=max((support.score(atom(k),s)[0],s) for s in allowed)
                        paid.append(dict(name=k,sign=sign,fit=score))
                    if len(paid)!=14: raise ValueError("incomplete episode")
                    best=max(range(14),key=lambda i:round(paid[i]["fit"],12))
                    row[arm]=dict(winner=best,attempts=paid)
                outputs.append(row)
    return outputs


def graphs(n=24,seed=301226):
    rng=Random(seed)
    seen=set()
    while len(seen)<n:
        edges=sorted(rng.sample(list(product(range(5),repeat=2)),10))
        tagged=[(a,8+b) for a,b in edges]
        reached={0}
        for _ in range(10):
            for a,b in tagged:
                if a in reached or b in reached: reached.update([a,b])
        if len(reached)<10: continue
        key=hat_key(edges)
        if key in seen: continue
        seen.add(key)
        degree=Counter(v for e in tagged for v in e)
        adjacent=Counter()
        for a,b in tagged:
            adjacent[a]+=degree[b]
            adjacent[b]+=degree[a]
        choices=list(product((0,1),repeat=10))
        ys=[matching_success(edges,c) for c in choices]
        for c,y in zip(choices,ys):
            if y!=(len({e[b] for e,b in zip(tagged,c)})==10): raise ValueError("label")
        if sum(ys)!=2: raise ValueError("unicyclic orientation count")
        yield dict(metadata=dict(edges=edges,actions=["".join(map(str,c)) for c in choices]),
                   candidates=[owner_features(tagged,c,degree,adjacent) for c in choices],success=ys)


def evaluate(outputs):
    arms=["uniform","fixed","recursive"]
    keys={(t["name"],t["sign"]) for x in outputs for a in arms for t in x[a]["attempts"]}
    rows=list(graphs())
    rates={}
    baseline=set()
    for i in range(0,len(rows),3):
        batch=rows[i:i+3]
        lib=Library("book-hats",batch)
        y=np.array([float(b) for r in batch for b in r["success"]])
        baseline={(k,s) for k in lib.names for s in (-1,1)}
        for k,s in sorted(keys|baseline):
            h=credit(s*lib.features[k],y,lib.counts,lib.start)[0]
            rates.setdefault((k,s),[]).extend(h.tolist())
    avg={k:fmean(v) for k,v in rates.items()}
    bar=max(avg[k] for k in baseline)
    result={}
    for arm in arms:
        history=[]
        for r in outputs:
            scores=[avg[t["name"],t["sign"]] for t in r[arm]["attempts"]]
            chosen=scores[r[arm]["winner"]]
            history.append(dict(found=max(scores)>bar+1e-10,selected=chosen>bar+1e-10,accuracy=chosen))
        result[arm]={k:fmean(v[k] for v in history) for k in history[0]}
    return dict(graphs=[r["metadata"]["edges"] for r in rows],actions=sum(len(r["success"]) for r in rows),
                valid=sum(sum(r["success"]) for r in rows),results=result,raw_hindsight=bar,
                rates=[dict(name=k,sign=s,hits=rates[k,s]) for k,s in sorted(rates)])


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("step",choices=("freeze","evaluate"))
    parser.add_argument("--out",type=Path,default=Path("local"))
    args=parser.parse_args()
    args.out.mkdir(exist_ok=True,parents=True)
    source=args.out/"unseen-rules.json"
    if args.step=="freeze": print(save(source,freeze(),False))
    else:
        result=evaluate(json.loads(source.read_text()))
        print(result["results"],result["raw_hindsight"])
        print(save(args.out/"unseen-scores.json",result,False))
