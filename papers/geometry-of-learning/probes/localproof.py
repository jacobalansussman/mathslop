"""Exact local certificate for clipped rows. Equal role counts give one permutation orbit."""
import itertools as it, numpy as np, json
from certify import check,pd

def clipped(u,k):
    rows=[a for j in range(k+1) for a in it.combinations(range(u),j)]
    return [(a,b) for a,b in it.combinations_with_replacement(rows,2) if len(set(a+b))==u]
def gram(u,k,p,levels):
    cols=clipped(u,k)
    m=len(levels)
    g=np.ix_(*([np.array(levels,dtype=np.int32)]*u))
    powers=np.array([i**p for i in range(-256,257)],dtype=object)
    def raw(ab,b):
        c,d=ab
        def w(a):return sum(g[i] for i in a)+(k-len(a))*b
        return powers[w(c)*w(d)+256]
    def typ(pair):return tuple(map(len,pair))
    def roles(pair):
        a,b=map(set,pair)
        return sorted(a&b)+sorted(a-b)+sorted(b-a)
    def scalarprod(first,ab):
        # Relabeling the vertices, and swapping either pair of roles, preserves the dot.
        def sig(pair,j):
            return int(j in pair[0])+2*int(j in pair[1])
        counts=[0]*16
        for i in range(u):counts[4*sig(first,i)+sig(ab,i)]+=1
        key=tuple(counts)
        if key not in dots:
            dots[key]=sum(int((f*raw(ab,b)).sum()) for f,b in zip(base[typ(first)],levels))
        return dots[key]
    idx={c:i for i,c in enumerate(cols)}
    rows={};reps={};base={};dots={};X=[]
    for target in cols:
        t=typ(target)
        if t not in rows:
            reps[t]=target;base[t]=[]
            for b in levels:
                first=raw(target,b)
                for i in range(u):first=m*first-first.sum(axis=i,keepdims=True)
                base[t].append(first)
            rows[t]=[scalarprod(target,pair) for pair in cols]
        pi=dict(zip(roles(target),roles(reps[t])))
        def perm(pair):
            return tuple(sorted((tuple(sorted(pi[i] for i in a)) for a in pair),key=lambda v:(len(v),v)))
        X.append([rows[t][idx[perm(pair)]] for pair in cols])
    check(X==list(map(list,zip(*X))))
    return X,m**(2*u+1)*(4*k)**(4*p)
def run():
    cfg=json.load(open("selectprobe.json"));levels=[round(x*4) for x in cfg['chosen']]
    check(levels==[-4,-3,0,4])
    blocks={}
    for p in cfg['powers']:
        blocks[p]=[]
        for u in range(4,9):
            X,den=gram(u,4,p,levels)
            bound=39
            Y=[[v*10**16-(bound**2*den if i==j else 0) for j,v in enumerate(row)] for i,row in enumerate(X)]
            check(pd(Y))
            # Certify one target diagonal of the inverse by testing G - aa^t / 10^12.
            # All complete targets on U lie in one orbit.
            j=next(i for i,(a,b) in enumerate(clipped(u,4)) if len(a)==len(b)==4)
            H=[[v*10**12 for v in row] for row in X]
            H[j][j]-=den
            check(pd(H))
            blocks[p].append([u,len(X),True,True])
    return dict(target='1/1000000',lower_bound='39/100000000',blocks=blocks)
if __name__=='__main__':print(json.dumps(run(),indent=2))
