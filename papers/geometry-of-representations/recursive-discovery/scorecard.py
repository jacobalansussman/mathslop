"""Recompute the headline counts from frozen choices and per-graph scores."""
import json
from pathlib import Path
from statistics import fmean
from collections import Counter
import sys

root=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent/"results"
data=json.loads((root/"unseen-scores.json").read_text())
frozen=json.loads((root/"unseen-rules.json").read_text())
values={(x["name"],x["sign"]):fmean(x["hits"]) for x in data["rates"]}
scores={}
for arm in ("uniform","fixed","recursive"):
    first=[]
    best=[]
    for episode in frozen:
        record=episode[arm]
        options=[values[t["name"],t["sign"]] for t in record["attempts"]]
        first.append(options[record["winner"]])
        best.append(max(options))
    scores[arm]=[v>data["raw_hindsight"]+1e-10 for v in best]
    means=data["results"][arm]
    if means["found"]!=fmean(scores[arm]) or abs(means["accuracy"]-fmean(first))>1e-12:
        raise ValueError("inconsistent saved aggregate")
    print(arm,len(first),"runs,",sum(scores[arm]),"discoveries,",best.count(1.0),
          "perfect rules found,",first.count(1.0),"perfect rules selected,",
          f"{fmean(first):.2%} mean first-choice success")
delta=[x-y for x,y in zip(scores["recursive"],scores["fixed"])]
groups=[sum(delta[t:t+4]) for t in range(0,len(delta),4)]
print("Feedback vs fixed across paired training groups",
      dict(Counter("win" if x>0 else "loss" if x<0 else "tie" for x in groups)))
