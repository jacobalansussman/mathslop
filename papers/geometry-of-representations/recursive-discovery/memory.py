"""Persistent proposal learning by abstracting useful pieces of past programs.

A checkpoint contains *training* trials and their scores only. The deployed
sampler fills holes and excludes the programs it has already tried.
"""
from collections import defaultdict
from itertools import combinations
from functools import lru_cache
from random import Random
from statistics import fmean
from pathlib import Path
import argparse
import json
import finite
from represent import Library
from search import Panel,rotate,BUDGET
from run import save,REPS,RUNS

WIDTH=16
STEPS=3


def atom(key):
    return ("single",key,"")


@lru_cache(None)
def fragments(key,transfer=False):
    """Induce templates retaining one or two positions out of four."""
    bits=key.split(":")
    return tuple((k,tuple((i,bits[i]) for i in inds))
                 for k in [1,2] for inds in combinations(range(int(transfer),4),k))


def weights(history,transfer=False):
    if not history: return {}
    baseline=fmean(t["quality"] for t in history)
    evidence=defaultdict(list)
    for t in history:
        for part in fragments(t["name"],transfer):
            evidence[part].append(t["quality"]-baseline)
    # shrink a fragment supported by a single observation towards zero
    return {k:sum(v)/(len(v)+2) for k,v in evidence.items()}


def draw(universe,history,seed,n,excluded=(),adaptive=True,transfer=False):
    rng=Random(seed)
    omit=set(excluded)
    if not transfer: omit.update(t["name"] for t in history)
    candidates=[k for k in universe if k not in omit]
    if n>len(candidates): raise ValueError("fewer untested programs than requested")
    w=weights(history,transfer) if adaptive else {}
    if not w: return rng.sample(candidates,n)
    predicted={k:sum(w.get(f,0.) for f in fragments(k,transfer)) for k in candidates}
    # Fresh candidates compete in small random groups to retain exploration.
    out=[]
    for _ in range(n):
        k=max(rng.sample(candidates,min(len(candidates),10)),key=lambda k:round(predicted[k],12))
        out.append(k)
        candidates.remove(k)
    return out


def start(project,fold,seed,feedback):
    return dict(version=1,project=project,fold=fold,seed=seed,feedback=feedback,
                rounds=0,history=[])


def advance(state,train,guide,n):
    if train.lib.project!=state["project"] or guide.lib is not train.lib:
        raise ValueError("different source")
    for g in range(state["rounds"],state["rounds"]+n):
        keys=draw(train.lib.nested,state["history"],state["seed"]+g,WIDTH,
                  adaptive=state["feedback"])
        for k in keys:
            fit,sign=train.fit(atom(k))
            check=guide.score(atom(k),sign)[0]
            state["history"].append(dict(name=k,sign=sign,fit=fit,quality=check))
        state["rounds"]+=1
    return state


def panels(project):
    rows=list(finite.generate(project))
    return rows,Library(project,rows)


def split(data,fold):
    rows,lib=data
    return [Panel(lib,rows,ix) for ix in rotate(rows,fold)]


def history_set(panel,states):
    # Exclude fitting behaviors of BOTH polarities of all archive entries in
    # either arm. No test choices or test labels enter this reference set.
    return panel.choices|{panel.score(atom(t["name"]),sign)[1] for st in states
                          for t in st["history"] for sign in (-1,1)}


def episode(keys,reference,fit,test):
    measured=[]
    for k in keys:
        reward,sign=fit.fit(atom(k))
        novel=fit.score(atom(k),sign)[1] not in reference
        measured.append((reward,sign,k,novel))
    best=max(measured,key=lambda x:round(x[0],12))
    # All choices are frozen before test is read.
    values=[test.score(atom(k),s)[0] for _,s,k,_ in measured]
    hits=[i for i,x in enumerate(measured) if x[3] and values[i]>test.bar+1e-10]
    return dict(accuracy=values[measured.index(best)],found=bool(hits),
                selected=measured.index(best) in hits,novel=sum(x[3] for x in measured),
                winner=best[2],sign=best[1],first_new=keys[hits[0]] if hits else None)


def study(out):
    datasets={p:panels(p) for p in finite.PROJECTS}
    records={p:[] for p in datasets}
    example={}
    for fold in range(5):
        ps={k:split(data,fold) for k,data in datasets.items()}
        for rep in range(REPS):
            seed=917000+fold*10000+rep*100
            models={k:[start(k,fold,seed,flag) for flag in (False,True)] for k in ps}
            for gen in range(1,STEPS+1):
                for k,states in models.items():
                    for st in states: advance(st,*ps[k][:2],1)
                for k,(fixed,feedback) in models.items():
                    if fold==rep==0 and gen==STEPS: example[k]=feedback
                    partner=next(p for p in ps if p!=k)
                    source=models[partner][1]
                    support,test=ps[k][3:]
                    union={t["name"] for st in (fixed,feedback) for t in st["history"]}
                    blocked=history_set(support,(fixed,feedback))
                    for d in range(RUNS):
                        episode_seed=seed+10+d
                        def measure(hist,transfer=False):
                            proposals=draw(support.lib.nested,hist,episode_seed,BUDGET,
                                           excluded=union,transfer=transfer)
                            return episode(proposals,blocked,support,test)
                        records[k].append(dict(fold=fold,rep=rep,generation=gen,
                            seed=episode_seed,excluded=len(union),uniform=measure([]),
                            fixed=measure(fixed["history"]),recursive=measure(feedback["history"]),
                            transfer=measure(source["history"],True)))
    summary={}
    for project,rs in records.items():
        result=[]
        for g in range(1,STEPS+1):
            block=[r for r in rs if r["generation"]==g]
            scores={k:{m:fmean(r[k][m] for r in block) for m in ("accuracy","found","selected","novel")}
                    for k in ("uniform","fixed","recursive","transfer")}
            result.append(scores)
        summary[project]=result
    save(out/"archive.json",dict(summary=summary,example=example,runs=records),False)
    print(json.dumps(summary,indent=2))


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    sub=cli.add_subparsers(dest="cmd",required=True)
    job=sub.add_parser("study")
    job.add_argument("--out",type=Path,default=Path("local"))
    learn=sub.add_parser("learn")
    learn.add_argument("project",choices=finite.PROJECTS)
    learn.add_argument("--resume",type=Path)
    learn.add_argument("--save",type=Path,required=True)
    learn.add_argument("--rounds",type=int,default=1)
    args=cli.parse_args()
    if args.cmd=="study":
        args.out.mkdir(exist_ok=True,parents=True)
        study(args.out)
    else:
        if args.rounds<=0: cli.error("rounds must be positive")
        if args.save.exists(): cli.error("choose an unused destination")
        state=json.loads(args.resume.read_text()) if args.resume else start(args.project,0,917000,True)
        if state["project"]!=args.project: cli.error("wrong project")
        train,guide,gate,_,_=split(panels(args.project),state["fold"])
        advance(state,train,guide,args.rounds)
        args.save.parent.mkdir(exist_ok=True,parents=True)
        save(args.save,state)
        proposals=draw(train.lib.nested,state["history"],state["seed"]+5000,BUDGET)
        winner=max(proposals,key=lambda k:train.fit(atom(k))[0])
        sign=train.fit(atom(winner))[1]
        print("Rounds",state["rounds"],"evaluated",len(state["history"]))
        print("New proposal",winner,"direction",sign,"development",gate.score(atom(winner),sign)[0])


if __name__=="__main__": main()
