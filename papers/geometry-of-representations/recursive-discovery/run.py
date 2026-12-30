"""Train on canonical three-copy Noisy W and BookHats. No extended import."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
from statistics import fmean
import numpy as np
import finite
from represent import Library
import search as s

REPS=4
RUNS=4
ROUNDS=3
PROJECTS=finite.PROJECTS


def consensus(winners):
    counts=Counter((tuple(o["winner"]),o["sign"]) for o in winners)
    rule,sign=min(counts,key=lambda t:(-counts[t],t))
    return dict(rule=rule,sign=sign,frequency=counts[rule,sign])


def aggregate(episodes):
    return {k:fmean(e[k] for e in episodes) for k in ("accuracy","found","selected")}


def initialize(project):
    global lib,rows
    rows=list(finite.generate(project))
    lib=Library(project,rows)


def execute(fold):
    train,guide,gate,support,test=[s.Panel(lib,rows,i) for i in s.rotate(rows,fold)]
    atom,sign=support.best
    sweep=[("single",x,"") for x in lib.nested]
    standalone=max(sweep,key=lambda h:round(support.fit(h)[0],12))
    direction=support.fit(standalone)[1]
    controls=dict(raw={"winner":atom,"sign":sign,"accuracy":test.score(atom,sign)[0]},
                  sweep={"winner":standalone,"sign":direction,"accuracy":test.score(standalone,direction)[0]},
                  raw_hindsight=test.bar,uniform=float(np.mean(np.add.reduceat(test.y,test.start)/test.counts)))
    if lib.project=="noisy-w":
        controls["previous"]=float(s.credit(lib.prior()[test.ix],test.y,test.counts,test.start)[0].mean())
    records=[]
    for rep in range(REPS):
        seed=180000+fold*100000+rep*10000
        settings={"raw-search":(s.RANDOM,True,True),"initial":(s.RANDOM,False,True),
                  "parent":(s.PARENT,False,True)}
        logs={}
        for mode in ("fixed","recursive"):
            policy,updates=s.train(train,guide,gate,seed,mode=="recursive",rounds=ROUNDS)
            logs[mode]=updates
            settings[mode]=(policy,False,True)
            if mode=="recursive":
                for g,update in enumerate(updates[:-1]):
                    settings["generation-"+str(g+1)]=(update["chosen"],False,True)
                settings["no-templates"]=(policy,False,False)
        for k in range(RUNS):
            rngseed=seed+7000+k
            episodes={}
            for name,(policy,raw,macros) in settings.items():
                run=s.invent(support,policy,rngseed,raw,macros)
                episodes[name]=dict(s.inspect(run,test),policy=policy,fit=support.fit(run[0])[0])
                if name=="recursive": episodes[name]["trace"]=run[-1]
            records.append(dict(fold=fold,rep=rep,seed=rngseed,episodes=episodes))
            if k==0: records[-1]["training"]=logs
    return dict(fold=fold,controls=controls,runs=records)


def summarize(parts):
    allruns=[run for p in parts for run in p["runs"]]
    names=list(allruns[0]["episodes"])
    get=lambda name:[a["episodes"][name] for a in allruns]
    summary={name:aggregate(get(name)) for name in names}
    summary["control"]={k:fmean(p["controls"][k]["accuracy"] if k in ("sweep","raw") else
                                p["controls"][k] for p in parts) for k in parts[0]["controls"]}
    summary["consensus"]=consensus(get("recursive"))
    summary["promotions"]={m:sum(e["chosen"]!=e["from_policy"] for a in allruns if "training" in a
                                 for e in a["training"][m]) for m in ("fixed","recursive")}
    paired=[]
    for p in parts:
        for r in range(REPS):
            d=[a["episodes"] for a in p["runs"] if a["rep"]==r]
            paired.append([fmean(x["recursive"][k]-x["fixed"][k] for x in d) for k in ("accuracy","found")])
    summary["recursive_vs_fixed"]={key:dict(wins=sum(v[i]>1e-10 for v in paired),
                                   ties=sum(abs(v[i])<=1e-10 for v in paired),
                                   losses=sum(v[i]<-1e-10 for v in paired))
                                   for i,key in enumerate(("accuracy","found"))}
    return summary


def save(path,o,pretty=True):
    b=(json.dumps(o,sort_keys=True,indent=2 if pretty else None,allow_nan=False,
                  separators=None if pretty else (",",":"))+"\n").encode()
    path.write_bytes(b)
    return sha256(b).hexdigest()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=Path("local"))
    parser.add_argument("--jobs",type=int,default=3)
    args=parser.parse_args()
    args.out.mkdir(exist_ok=True,parents=True)
    files={}
    for project in PROJECTS:
        if args.jobs==1:
            initialize(project)
            parts=[execute(i) for i in range(5)]
        else:
            with ProcessPoolExecutor(args.jobs,initializer=initialize,initargs=(project,)) as pool:
                parts=list(pool.map(execute,range(5)))
        summary=summarize(parts)
        print(project,json.dumps(summary,indent=2),flush=True)
        name=project+".json"
        files[name]=save(args.out/name,dict(summary=summary,folds=parts),False)
    root=Path(__file__).parent
    files["code"]={f:sha256((root/f).read_bytes()).hexdigest() for f in
                   ("represent.py","search.py","run.py","PROTOCOL.md","finite/__init__.py")}
    save(args.out/"frozen.json",files)


if __name__=="__main__": main()
