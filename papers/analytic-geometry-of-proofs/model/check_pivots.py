"""Verify each logged lower bound directly on the specified target."""
from pathlib import Path
import json
from structure import rank,check
from examples import reference,plus_point

def run():
    audit=json.loads(Path(__file__).with_name('pivots.json').read_text())
    H=8
    target=plus_point(reference(H),'1'*((1<<H)-1))
    rows=[[] for _ in range(H)]
    tests=[[] for _ in range(H)]
    cache={}
    for record in audit['trace']:
        h=record['height']
        check(1<=h<H)
        w=record['pivot']
        l,r,j=record['test']
        check(len(w)==2**h-1 and j in (0,1))
        check(len(l+w+r)==2**H-1 and set(l+w+r)<=set('01'))
        # Valid preorder offsets of all height-h holes in a height-H tree.
        starts={0}
        for t in range(H,h,-1):
            starts={x+d for x in starts for d in (1,2**(t-1))}
        check(len(l) in starts)
        rows[h].append(w)
        tests[h].append((l,r,j))
        vectors=[]
        for u in rows[h]:
            v=0
            for i,(a,b,s) in enumerate(tests[h]):
                full=a+u+b
                if full not in cache:
                    cache[full]=target.run(full)
                v|=((cache[full]>>s)&1)<<i
            vectors.append(v)
        check(len(rows[h])==record['new_rank']==rank(vectors))
    dims=tuple(map(len,rows[1:]))
    check(sum(dims)==audit['failures']==32 and dims==(2,5,5,5,5,5,5))
    print('Verified all 32 lower-bound increments using',len(cache),'distinct inputs.',dims)

if __name__=='__main__':
    run()
