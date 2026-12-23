"""Recover and run the decoder using only the goal transcript."""
import argparse
import json
from pathlib import Path
from learner import discover, predict, require


def replay(path):
    obj=json.loads(Path(path).read_text())
    H=obj['H']
    records=obj['queries']
    used=0
    def read(w):
        nonlocal used
        require(used<len(records),'missing answer')
        sites,value=records[used]
        require(sorted(w)==sites, 'next experiment differs from transcript')
        used+=1
        return value
    layers,stats,_=discover(H,read)
    require(used==len(records),'extra answers')
    require(json.loads(json.dumps(stats))==obj['report'],'audit differs from transcript')
    return H,layers,used


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sites',nargs='*',help='ROOT for the root or paths such as LR or LLL')
    opts=parser.parse_args()
    H,decoder,n=replay(Path(__file__).with_name('transcript.json'))
    word=frozenset('' if w=='ROOT' else w for w in opts.sites)
    require(all(len(w)<H and set(w)<=set('LR') for w in word))
    print('Replayed',n,'observations. Predicted goal',predict(decoder,word))
