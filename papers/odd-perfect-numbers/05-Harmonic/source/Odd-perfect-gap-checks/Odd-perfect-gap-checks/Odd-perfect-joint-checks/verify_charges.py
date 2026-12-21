"""Exact integer tests of all cells for the reciprocal charge inequality."""
from pathlib import Path
if not __debug__: raise RuntimeError("Enable assertions")
N=240
L=12
H=N*L
D=100000
rows=[list(map(int,s.split())) for s in Path(__file__).with_name('charges.txt').read_text().splitlines()]
assert len(rows)==H and all(len(row)==2 for row in rows)
W={1:[r[1] for r in rows],3:[r[0] for r in rows]}
res={1:2,3:1}
for d in (1,3):
    cost=2*(195 if d==3 else 95)*N*D//100
    assert 33*L*N*D//100>=cost
    assert all(33*D//100<=c<=167*D//100 for c in W[d])
    pairs=sources=0
    for i in range(H):
        for e in (1,3):
            for k in range(1,2*L+1):
                if k%2:
                    if (res[d]+res[e]+1-k)%3:continue
                    j=k*N-1-i
                else:
                    if (res[e]-res[d]-k)%3:continue
                    j=i+k*N
                if 0<=j<H:
                    pairs+=1
                    assert W[d][i]+W[e][j]<=2*D
        # ij < dN^2 and (i+1)(j+1) >= dN^2
        for j in range((d*N*N-1)//(i+1),H if not i else min(H,1+(d*N*N-1)//i)):
            sources+=1
            assert i*W[d][i]+j*W[d][j]>=cost,(d,i,j)
    print(d,'target constraints',pairs,'source constraints',sources)
print('All weight checks passed.')
