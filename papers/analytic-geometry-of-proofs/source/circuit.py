"""Replay the simple loop and certify the decoder on every input by paired states."""
from collections import Counter
import json
from continuation import EMPTY, original, plan, recover, check_global, require
from proof_derivatives import rule
from decode import read_cycle

def verify():
    samples=read_cycle()
    require(all(original(8,w)&3==v for w,v in samples.items()))
    needed=plan(8)
    widths,goals=check_global(8,recover(8,samples))
    for h in range(2,9):
        # A suitable single-flip shift is detected on the leftmost path.
        diffs=[]
        for u in [1,2,4]:
            for k in range(h,8):
                u=rule(0,u,original(k,EMPTY))
            diffs.append(u&3)
        require(any(diffs))
    return dict(vertices=len(samples),needed=len(needed),
                histogram=dict(sorted(Counter(map(len,samples)).items())),
                active_positions=len(set().union(*samples)),widths=widths,goals=goals)

if __name__=='__main__':
    print(json.dumps(verify(),indent=2))
