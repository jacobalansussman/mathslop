"""Read a small approved certificate model from JSON and recommend only the next batch."""
import json,sys
from fractions import Fraction
from pathlib import Path
from planner import planner, residual


def recommend(data):
    rates=data['rates']
    names=tuple(rates)
    def mask(items):
        return sum(1<<names.index(k) for k in set(items))
    def show(m):
        return [k for i,k in enumerate(names) if m>>i&1]
    probs=[Fraction(str(x)) for x in rates.values()]
    routes=tuple(mask(c) for c in data['routes'])
    state=mask(data['known'])
    rounds=tuple(data['waves'])
    if not all(type(n)==int and n>0 for n in rounds):
        raise ValueError('Use positive integer wave sizes')
    sub=residual(routes,state)
    p,batch=planner(routes,probs)(state,rounds)
    return dict(remaining_sets=list(map(show,sub)),completion_probability=str(p),
                next_batch=[names[i] for i in batch],
                interpretation='Model forecast only. The program does not check mathematics.')


if __name__=='__main__':
    print(json.dumps(recommend(json.loads(Path(sys.argv[1]).read_text())),indent=2))
