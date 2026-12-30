"""Recover, then generalize, short recurrences for exact local inverses.
Report prediction coverage. Every use is gated by an independent product.
"""
from itertools import product
from math import gcd
from pathlib import Path
import json

def mul(a,b,c):
    z=[0]*c
    for i,u in enumerate(a[:c]):
        if u:
            for j in range(min(c-i,len(b))):
                z[i+j]+=u*b[j]
    return z

def power(base,n,c):
    y=[1]
    while n:
        if n%2:y=mul(base,y,c)
        n//=2
        if n:base=mul(base,base,c)
    return y

def basic(a):
    assert a[0]==1
    r=[1]
    for k in range(1,len(a)):
        r.append(-sum(a[k-i]*r[i] for i in range(k)))
    return r

def valid(a,r):
    return r is not None and len(r)==len(a) and mul(a,r,len(a))==[1]+[0]*(len(a)-1)

def predict(rule,c):
    a,b,d,e=rule
    r=[1]
    for i in range(c-1):
        den=a*i+b
        if not den:return None
        u,v=divmod((d*i+e)*r[-1],den)
        if v:return None
        r.append(u)
    return r

def infer(r):
    # (ai+b) r[i+1]=(di+e)r[i]. The i=0 equation fixes e.
    hits=[]
    for a,b,d in product(range(-8,9),range(1,9),range(-8,9)):
        e=b*r[1]
        if gcd(a,b,d,e)!=1:continue
        if predict((a,b,d,e),len(r))==r:hits.append((a,b,d,e))
    if len(hits)!=1:raise ValueError("ambiguous local rule")
    return hits[0]

def fit(pairs):
    # Search constant, affine, then quadratic maps on the discovered
    # coefficients. Choose least degree, then least L1 norm.
    for degree in range(3):
        good=[v for v in product(range(-4,5),repeat=degree+1)
              if all(sum(t*x**i for i,t in enumerate(v))==y for x,y in pairs)]
        if good:return min(good,key=lambda v:(sum(map(abs,v)),v))
    raise ValueError("outside the grammar")

def apply(model,n):
    return tuple(sum(v*n**i for i,v in enumerate(poly)) for poly in model)

def run():
    # No closed-form inverse or binomial coefficients in this solver.
    trained={}
    for n in (2,3,4,5,6,8):
        c=12
        a=power([1]*(c+1),n,c)
        r=basic(a)
        assert valid(a,r)
        trained[n]=infer(r)
    model=[fit([(k,v[i]) for k,v in trained.items()]) for i in range(4)]
    hits_frozen=hits_meta=fallback=total=0
    controls=0
    for n,c in product([1,7]+list(range(9,65)),(8,14,24,40,68)):
        a=power([1]*(c+1),n,c)
        ref=basic(a)
        assert valid(a,ref)
        total+=1
        hits_frozen+=any(valid(a,predict(rule,c)) for rule in trained.values())
        proposed=predict(apply(model,n),c)
        if valid(a,proposed):
            hits_meta+=1
            assert proposed==ref
        else:
            fallback+=1
        # Negative control. Perturb the unpowered series, keep length
        # and depth unchanged. The original model must be rejected.
        changed=[1]*(c+1)
        changed[2]+=1
        a_bad=power(changed,n,c)
        assert not valid(a_bad,proposed) and valid(a_bad,basic(a_bad))
        controls+=1
    return dict(local_rules=trained,coefficient_maps=model,held=total,
                frozen_solved=hits_frozen,meta_solved=hits_meta,
                fallback=fallback,perturbations_rejected=controls)
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
