"""Find sparse quadratic terms by growing maximal monomial supports.
All probe answers are scalar. The solver sees n,k,p,budget and normalized readings.
No hidden row or pair list is available to it.
"""
from itertools import combinations, combinations_with_replacement
from math import comb
from random import Random
from sympy import Matrix
from functools import lru_cache
import json

def check(x):
    if not x: raise ValueError("a certificate or comparison failed")

def score(model,z,p):
    return sum(w*(sum(z[i] for i in a)*sum(z[i] for i in b))**p
               for (a,b),w in model.items())

@lru_cache(None)
def mask_terms(h):
    return [(tuple(i for i in range(h) if b>>i&1),(-1)**b.bit_count())
            for b in range(1<<h)]

def block(u,k,p,grid):
    """No live probes. A full-rank square design works for every union of size u."""
    pairs=[(a,b) for a,b in combinations_with_replacement(combinations(range(u),k),2)
           if len(set(a+b))==u]
    rng=Random(381+u)
    for attempt in range(1,21):
        X=[];points=[]
        for _ in pairs:
            z=tuple(rng.randrange(1,grid) for _ in range(u))
            row=[0]*len(pairs)
            for removed,sign in mask_terms(u):
                x=list(z)
                for i in removed:x[i]=0
                values={a:sum(x[i] for i in a)**p for a in combinations(range(u),k)}
                for j,(a,b) in enumerate(pairs):
                    row[j]+=sign*values[a]*values[b]
            X.append(row);points.append(z)
        M=Matrix(X).to_DM()
        if M.det()!=0:return pairs,points,M,attempt
    raise ValueError("synthetic basis search failed")

def solve(n,k,p,budget,raw):
    grid=4*p
    denom=(2*grid)**(2*p)
    rng=Random(5109)
    tests=0
    cap=1+budget*(1+2*k)
    repeats=(1024*cap-1).bit_length()
    calls=[0,0,0]
    known={};steps=[];models={}
    def read(z,stage):
        calls[stage]+=1
        # The sensor returns an integer numerator at denominator 4*denom.
        # Below, recover the grid integer before any difference or subtraction.
        numerator=raw(z,4*denom)
        return (numerator+2)//4-score(known,z,p)
    def delta(S,z,stage):
        v=0
        for removed,sign in mask_terms(len(S)):
            x=z.copy()
            for j in removed:x[S[j]]=0
            v+=sign*read(x,stage)
        return v
    def exists(S,group=None):
        nonlocal tests
        tests+=1
        check(tests<=cap)
        for _ in range(repeats):
            z=[rng.randrange(grid) for _ in range(n)]
            witness=z.copy()
            v=base=delta(S,z,0)
            if group is not None:
                for i in group:z[i]=0
                v-=delta(S,z,0)
            if v:return witness,base
        return None
    while exists([]) is not None:
        check(len(steps)<budget)
        S=[]
        while len(S)<2*k:
            V=[i for i in range(n) if i not in S]
            if not V:break
            cert=exists(S,V)
            if cert is None:break
            x,value=cert
            while len(V)>1:
                mid=len(V)//2
                y=x.copy()
                for i in V[:mid]:y[i]=0
                new=delta(S,y,2)
                if value!=new:
                    V=V[:mid]
                else:
                    x=y
                    V=V[mid:]
            S.append(V[0])
        S=sorted(S);u=len(S)
        check(u>=k)
        if u not in models:models[u]=block(u,k,p,grid)
        pairs,points,M,attempt=models[u]
        rhs=[]
        for point in points:
            z=[0]*n
            for i,x in zip(S,point):z[i]=x
            rhs.append(delta(S,z,1))
        sol,den=M.solve_den(Matrix(rhs).to_DM())
        found={}
        for (a,b),val in zip(pairs,sol.to_Matrix()):
            check(int(val)%int(den)==0)
            if val:
                key=tuple(tuple(S[i] for i in t) for t in (a,b))
                check(key not in known)
                found[key]=int(val)//int(den)
        check(found)
        known.update(found)
        steps.append(dict(union=S,dimension=len(pairs),nonzeros=len(found),
                          synthetic_attempts=attempt))
    return known,dict(test_cap=cap,tests=tests,repeats=repeats,steps=steps,
                      identity_calls=calls[0],bisection_calls=calls[2],local_calls=calls[1],total=sum(calls))

def run():
    n=256;k=4;p=8
    v=Random(2142).sample(range(n),14)
    def key(a,b):
        return tuple(sorted(tuple(sorted(v[i] for i in row)) for row in (a,b)))
    truth={key(*ab):w for ab,w in [
        (((0,1,2,3),(4,5,6,7)),5),(((0,2,4,6),(1,3,5,7)),-5),
        (((0,1,2,3),(3,4,5,6)),-2),(((0,1,2,3),(2,3,4,5)),7),
        (((0,1,2,3),(1,2,3,4)),-3),(((8,9,10,11),(10,11,12,13)),6),
        (((8,9,12,13),(8,9,10,11)),-1)]}
    # Input tuple z represents z/64. Corrected reading F is returned as a
    # numerator with denominator 4*64**16, including signed noise of one unit.
    count=0
    def raw(z,den):
        nonlocal count
        check(den==4*64**16)
        count+=1
        return 4*score(truth,z,p)+(1 if count%2 else -1)
    result,stats=solve(n,k,p,10,raw)
    check(result==truth and count==stats["total"])
    rows=comb(n,k)
    return dict(n=n,k=k,p=p,candidates=rows*(rows+1)//2,budget=10,
                noise="2^-98",active=len(result),exact=True,
                recovered=[[list(a),list(b),c] for (a,b),c in sorted(result.items())],
                **stats)
if __name__=="__main__":print(json.dumps(run(),indent=2))
