"""Predict a goal solely from the published circuit transcript, with no rule calls."""
import argparse,json
from pathlib import Path
import continuation as c

root=Path(__file__).resolve().parent

def read_cycle():
    moves=json.loads((root/'cycle.json').read_text())
    goals=json.loads((root/'answers.json').read_text())
    c.require(len(goals)==len(moves)==498)
    obs={}
    s=c.EMPTY
    for p,g in zip(moves,goals):
        c.require(s not in obs and len(s)<=5 and g in range(4))
        c.require(len(p)<8 and set(p)<=set('LR'))
        obs[s]=g
        s=s^{p}
    c.require(not s and len(c.plan(8))==464 and c.plan(8)<=obs.keys())
    return obs

def decode(query):
    for p in query:
        c.require(set(p)<=set('LR') and len(p)<8)
    obs=read_cycle()
    return c.predict(8,c.recover(8,obs),query)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('positions',nargs='*',help='paths made of L and R. Use ROOT for the root.')
    opts=parser.parse_args()
    choices=frozenset('' if p=='ROOT' else p for p in opts.positions)
    def unavailable(*args):
        raise ArithmeticError("no teacher access in decoder")
    c.rule=c.original=unavailable
    print(decode(choices))
