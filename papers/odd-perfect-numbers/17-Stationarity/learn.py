"""Exact elimination over the normalized leading-order inequalities.
Every reported optimum has a nonnegative-sum proof and a feasible witness.
No numerical optimizer or proof of the arithmetic lemmas is assumed here.
"""
from fractions import Fraction as F
from itertools import permutations
from math import gcd,lcm
from functools import reduce
import json

# vector order: constant, H, z, X, log J, log Q. W=1, R=H-1-z-X
names = ["one", "H", "z", "X", "logJ", "logQ"]
one,H,z,X,j,q = [tuple(int(i==k) for i in range(6)) for k in range(6)]

def lin(*args):
    vals=[arg if isinstance(arg[1],tuple) else (1,arg) for arg in args]
    return tuple(sum(k*row[i] for k,row in vals) for i in range(6))

R = lin(H,(-1,one),(-1,z),(-1,X))
def vec(a):
    den=lcm(*(F(v).denominator for v in a))
    t=tuple(int(v*den) for v in a)
    d=reduce(gcd,t) or 1
    return tuple(i//d for i in t), F(den,d)

def rules(cross=True,u=None,s=None,v=None,eta=None):
    r={"one":one,"Euler":lin(z,(-1,one)),"supplier":lin(X,(-1,z)),
       "J":j,"Q":q,"f_output":lin(one,(-1,j)),
       "E_output":lin(z,(-1,one),(-1,q)),
       "p_demand":lin(X,(-1,j),(-1,q)),
       "D_to_p":lin(R,(-1,X),j,q),"f_to_D":lin(R,(-1,one),j)}
    if cross: r["congruence"]=lin(X,(-1,one),(-1,j))
    if u is not None: r["four"]=lin(R,(-1,one),(u-1,X),(2,j),q)
    if s is not None: r["three"]=lin((s,X),(-1,j))
    if v is not None: r["short"]=lin(R,(-1,one),(v-1,X),j,q)
    if eta is not None:
        r["rad_J"]=lin(R,(2,j),(-2*eta,one))
        r["rad_b"]=lin(R,(F(1,2),X),(-2*eta,one))
    return r

def project(input_rows,order,proofs=True):
    rows={a:{key:F(1)} for key,a in input_rows.items()}
    work=0
    for k in order:
        pos=[a for a in rows if a[k]>0]
        neg=[a for a in rows if a[k]<0]
        nxt={a:rows[a] for a in rows if not a[k]}
        for a in pos:
            for b in neg:
                work+=1
                new,mul=vec([b[i]*a[k]-a[i]*b[k] for i in range(6)])
                if new in nxt or (not any(new[1:]) and new[0]>=0): continue
                cert={}
                if proofs:
                    for factor,old in ((a[k],b),(-b[k],a)):
                        for key,c in rows[old].items():
                            cert[key]=cert.get(key,0)+mul*factor*c
                nxt[new]=cert
        rows=nxt
    best=max((F(-a[0],a[1]),a) for a in rows if a[1]>0)
    return work,best[0],rows[best[1]]

def check(ruleset,result,pt):
    _,opt,cert=result
    assert all(w>=0 for w in cert.values())
    row=lin(*[(w,ruleset[k]) for k,w in cert.items()])
    assert row[1]>0 and row==lin((row[1],H),(-opt*row[1],one))
    assert pt[:2]==(1,opt)
    assert all(sum(x*y for x,y in zip(a,pt))>=0 for a in ruleset.values())

def run():
    grid=tuple(F(i,4) for i in range(5))
    train=[rules(cross=False),rules(),rules(u=F(1,2)),rules(eta=F(3,4))]
    candidates=list(permutations(range(2,6)))
    def score(order,suite):
        return sum(project(r,order,False)[0] for r in suite)
    # Score all 24 orders on training cases only.
    ranked=sorted((score(o,train),o) for o in candidates)
    cost,order=ranked[0]
    tests=[("baseline",train[0],(1,3,1,1,1,0)),
           ("congruence",train[1],(1,4,1,1,0,0))]
    for u in grid:
        for s in grid:
            x=2/(1+u)
            if s<1: x=min(x,1/(1-s))
            tests.append((f"four={u},three={s}",rules(u=u,s=s),(1,5-u*x,1,x,x-1,0)))
    for v in grid:
        tests.append((f"short={v}",rules(v=v),(1,5-v,1,1,0,0)))
    for i in range(13):
        e=F(i,12)
        x=min(F(4,3),max(1,F(1,2)+e))
        h=max(4,F(7,2)+e,F(8,3)+2*e)
        tests.append((f"rad={e}",rules(eta=e),(1,h,1,x,x-1,0)))
    records=[]
    for name,r,point in tests:
        result=project(r,order)
        check(r,result,point)
        records.append(dict(case=name,bound=str(result[1]),point=list(map(str,point)),
                            proof={k:str(val) for k,val in result[2].items()},
                            combinations=result[0]))
    held=[r for name,r,_ in tests if r not in train]
    return {"training":[(v,list(map(names.__getitem__,o))) for v,o in ranked],
            "held_count":len(held),"held_default":score(candidates[0],held),
            "held_learned":score(order,held),"records":records}
if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True,indent=2))
