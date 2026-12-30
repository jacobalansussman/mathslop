"""Read only frozen three-copy rules. Check transfers and local filters."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
from statistics import fmean
import numpy as np
from collisions import exact_keys, audit, profile_solve
from finite import generate
import extended
import refine
import lift
from represent import Library, observations, exact_atom, join
from run import save,consensus
from search import Panel,credit


def verify(root):
    frozen=json.loads((root/"frozen.json").read_text())
    code=frozen.pop("code")
    for base,entries in [(root,frozen),(Path(__file__).parent,code)]:
        for name,digest in entries.items():
            if sha256((base/name).read_bytes()).hexdigest()!=digest:
                raise ValueError(f"Changed file {name}")


def exact_replay(rows,lib,model,previous=False):
    """No floating point in the independent rational reduction and tie audit."""
    op,a,b=model["rule"]
    keys={r["id"]:exact_keys(r) for r in rows}
    success=[]
    earlier=[]
    extras={}
    def normalize(x):
        lo,hi=min(x),max(x)
        return [(Q(t)-lo)/(hi-lo) if hi>lo else Q(0) for t in x]
    for row in rows:
        meta=row["metadata"]
        uid=row["id"]
        raw={k:normalize(col) for k,col in zip(lib.names,zip(*keys[uid]))}
        features={}
        for name in [a,b]:
            if not name: continue
            if name in raw:
                features[name]=raw[name]
            else:
                features[name]=normalize([exact_atom(name,list(observations(lib.project,meta,x,True)),lib.inputs)
                                          for x in meta["actions"]])
        scores=features[a] if not b else [join(op,x,y,True) for x,y in zip(features[a],features[b])]
        extras[uid]=scores
        def chance(vals):
            top=max(vals)
            labels=[y for v,y in zip(vals,row["success"]) if v==top]
            return Q(sum(labels),len(labels))
        success.append(chance([model["sign"]*x for x in scores]))
        if previous:
            earlier.append(chance([2*u+2*w+3*d+l for u,w,d,l in zip(*[raw[k] for k in
                                 ("uncertain","width_product","pair_density","weak_pairs")])]))
    result=dict(rule=model,accuracy=str(sum(success)/len(rows)),ties=dict(Counter(map(str,success))),
                raw=audit(rows,keys=keys),refined=audit(rows,extra=extras,keys=keys))
    observed=credit(model["sign"]*lib.score(model["rule"]),np.array([float(z) for r in rows for z in r["success"]]),
                    lib.counts,lib.start)[0]
    if not np.allclose(observed,list(map(float,success)),atol=1e-12,rtol=0):
        raise ValueError("Exact score mismatch")
    if previous: result["old_rule"]=str(sum(earlier)/len(earlier))
    return result


def transfer(rows,lib,frozen):
    test=Panel(lib,rows,list(range(len(rows))))
    def score(x): return test.score(tuple(x["winner"]),x["sign"])[0]
    episodes=[r["episodes"] for fold in frozen["folds"] for r in fold["runs"]]
    if json.loads(json.dumps(consensus([r["recursive"] for r in episodes])))!=frozen["summary"]["consensus"]:
        raise ValueError("altered consensus")
    data={k:[score(r[k]) for r in episodes] for k in episodes[0]}
    data.update({k:[score(fold["controls"][k]) for fold in frozen["folds"]] for k in ("raw","sweep")})
    results={k:fmean(v) for k,v in data.items()}
    results["previous"]=float(credit(lib.prior(),test.y,lib.counts,lib.start)[0].mean())
    results["random_action"]=float((np.add.reduceat(test.y,test.start)/test.counts).mean())
    return dict(means=results,individual=data)


def local_filters(rows,lib,program):
    y=np.array([v for r in rows for v in r["success"]],bool)
    c,s=lib.counts,lib.start
    def metrics(pred):
        vals=credit(pred.astype(float),y.astype(float),c,s)[0]
        return dict(**refine.error(y,pred),first_choice=float(vals.mean()),perfect=int((vals==1).sum()))
    v,rel=refine.relations(rows)
    steps=[]
    for op in program["base"]:
        v=refine.layer(v,rel,op)
        steps.append(metrics(refine.predicts(v)))
    pred=lift.apply(rows,program)
    fail=[dict(id=r["id"],action=a,expected=bool(label)) for r,off in zip(rows,s)
          for i,(a,label) in enumerate(zip(r["metadata"]["actions"],r["success"])) if pred[off+i]!=label]
    n=4 if lib.project=="extended" else 3
    for row in rows:
        m=row["metadata"]
        for a,label in zip(m["actions"],row["success"]):
            if (profile_solve(m["planes"],n,a) is not None)!=label:
                raise ValueError("profile solver disagrees")
    return dict(steps=steps,lifted=metrics(pred),errors=fail,profile_checks=len(y),positives=int(y.sum()))


def main(root):
    verify(root)
    filt=json.loads((root/"lift.json").read_text())
    if filt["base"]!=json.loads((root/"filter.json").read_text())["program"]:
        raise ValueError("filter does not match")
    summary={}
    for p in ["book-hats","noisy-w","extended"]:
        rows=list(extended.generate() if p=="extended" else generate(p))
        lib=Library(p,rows)
        source=p if p!="extended" else "noisy-w"
        frozen=json.loads((root/(source+".json")).read_text())
        result=dict(consensus=exact_replay(rows,lib,frozen["summary"]["consensus"],p!="book-hats"))
        if p=="extended":
            result["transfer"]=transfer(rows,lib,frozen)
            print(result["transfer"]["means"])
        if p!="book-hats":
            result["filters"]=local_filters(rows,lib,filt)
            print(p,{k:v for k,v in result["filters"].items() if k!="errors"})
        print(p,result["consensus"],flush=True)
        summary[p]=result
    save(root/"evaluation.json",summary)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=Path("local"))
    main(parser.parse_args().out)
