"""Inspect a learned rule and replay its decisions with ordinary Python."""
from pathlib import Path
import argparse
import json
from finite import generate
from collisions import profile_solve
from represent import observations, exact_atom, HATS
from lift import apply

RESULTS=Path(__file__).parent/"results"


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("project",choices=("book-hats","noisy-w","extended"),nargs="?",default="book-hats")
    cli.add_argument("--id",help="canonical identifier, including project prefix")
    opts=cli.parse_args()
    p=opts.project
    if p=="extended":
        from extended import generate as larger
        rows=larger()
    else:
        rows=generate(p)
    defaults={"book-hats":"book-hats/1-3-3","noisy-w":"noisy-w/16543751"}
    wanted=opts.id or defaults.get(p)
    r=next((x for x in rows if wanted is None or x["id"]==wanted),None)
    if r is None: cli.error("unknown task ID")
    m=r["metadata"]
    actions=m["actions"]
    print("Task",r["id"],"with",len(actions),"actions")
    if p=="book-hats":
        top=json.loads((RESULTS/"book-hats.json").read_text())["summary"]["consensus"]
        name=top["rule"][1]
        print("Program",name)
        print("Edges",m["edges"])
        scores=[exact_atom(name,list(observations(p,m,a,True)),HATS) for a in actions]
        live=[a for a,x in zip(actions,scores) if x>=0]
        print("Actions surviving the sign test",live)
        print("Best score",max(scores))
        prediction=[s>=0 for s in scores]
    else:
        model=json.loads((RESULTS/"lift.json").read_text())
        print("Planes",m["planes"])
        print("Base updates",model["base"],"extra test",model["lift"])
        prediction=apply([dict(project=p,metadata=m)],model).tolist()
        print("Remaining actions",sum(prediction))
        a=actions[prediction.index(True)]
        print("One realization from the independent solver",profile_solve(m["planes"],len(a[-1]),a))
    # Only the audit receives the answers.
    errors=sum(b!=v for b,v in zip(prediction,r["success"],strict=True))
    print("Decisions disagreeing with the verifier",errors)
    if errors: raise SystemExit(1)


if __name__=="__main__": main()
