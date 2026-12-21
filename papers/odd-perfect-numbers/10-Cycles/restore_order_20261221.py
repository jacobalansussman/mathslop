"""Convert recovered rows to the earlier breadth-first ordering for exact reproduction."""
from pathlib import Path
from hashlib import sha256
def key(line):
    p,a=map(int,line.split()[:2])
    L=[]
    k=a+1
    for q in range(2,k+1):
        while k%q==0:
            L.append(q)
            k//=q
    if L[0]==2:L[0]=1000
    return len(L),p,L
data=b''.join(sorted(Path('recovered').read_bytes().splitlines(keepends=True),key=key))
if sha256(data).hexdigest()!='439e790258e34d4aaf2a08dbedeb297cfe7bcf34e39d2764750ebd6cc9692aa9':
    raise ValueError('Catalogue mismatch')
with open('factors','xb') as f:f.write(data)
