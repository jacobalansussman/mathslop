"""Search for compositional quantities on unlabelled transfer tables.
No prime data or target expression appears in propose()."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from random import Random
from math import prod,lcm
from language import GRAPHS,valuation,prime

def propose(names,examples,degree,required=(),signed=False):
    # Each example is left records, right records, required difference.
    attempts=[]
    for d in range(1,degree+1):
        for term in combinations_with_replacement(names,d):
            if not set(required)<=set(term):continue
            for kind,reduce in (("min",min),("max",max),("sum",sum)):
                for sign in ([1,-1] if signed else [1]):
                    def term_value(row):return prod(row[x] for x in term)
                    def value(side):return sign*reduce(map(term_value,side))
                    bad=next((i for i,(l,r,y) in enumerate(examples) if value(l)-value(r)!=y),None)
                    attempts.append(dict(term=term,reduce=kind,sign=sign,first_failure=bad))
    return attempts

def winner(search):
    good=[t for t in search if t["first_failure"] is None]
    if len(good)!=1:raise ValueError(good)
    return good[0]

def index(expr,row):
    return expr["sign"]*prod(row[i] for i in expr["term"])

def pool(expr,rows):
    return {"sum":sum,"min":min,"max":max}[expr["reduce"]](index(expr,r) for r in rows)

def box(rng,n,m,open_system=False):
    rows=[[rng.randrange(3) for _ in range(m)] for _ in range(n)]
    for row in rows:
        if not any(row):row[rng.randrange(m)]=1
    for j in range(m):
        if not any(row[j] for row in rows):rows[rng.randrange(n)][j]=1
    v=[rng.randrange(2,15) for _ in range(n)]
    f=[Q(rng.randrange(11),10) for _ in range(m)]
    left=[dict(a=sum(row),l=w,f=sum(c*y for c,y in zip(row,f))/sum(row))
          for row,w in zip(rows,v)]
    right=[]
    for j in range(m):
        z=sum(w*row[j] for w,row in zip(v,rows))
        b=rng.randrange(1,9)
        s=rng.randrange(-5,z) if open_system else 0
        right.append(dict(a=b,l=Q(z-s,b),f=f[j],s=s))
    return left,right,0

def promote(boxes,expr):
    for l,r,_ in boxes:
        for row in l+r:row["h"]=index(expr,row)

def evaluate(boxes,first,current,patch):
    promote(boxes,first)
    for l,r,_ in boxes:
        if pool(current,l)-pool(current,r)!=pool(patch,r):
            raise ValueError("unsound transport")
    return len(boxes)

def arithmetic():
    # Integer products replace logarithms. All incidences are retained even
    # if an arbitrary exponent list would violate a target's capacity.
    sets=[(ns,[2]*len(ns)) for ns in GRAPHS]
    ps=[p for p in range(3,170) if prime(p)]
    rng=Random(20261230)
    sets += [(ps,[rng.choice([1,2,4,6,8]) for _ in ps]) for _ in range(12)]
    count=0
    for ns,a in sets:
        b=[(p**(e+1)-1)//(p-1) for p,e in zip(ns,a)]
        M=[[valuation(z,p) for z in b] for p in ns]
        den=lcm(*a)
        for _ in range(7):
            f=[rng.randrange(5) for p in ns]
            g=[sum(k*y for k,y in zip(row,f))*den//e for row,e in zip(M,a)]
            left=prod(p**(e*t) for p,e,t in zip(ns,a,g))
            right=prod(prod(p**M[i][j] for i,p in enumerate(ns))**(v*den) for j,v in enumerate(f))
            if left!=right:raise ArithmeticError()
            count+=1
    return count

def run():
    rng=Random(388)
    closed=[box(rng,2+i%2,2+(i//2)%2) for i in range(24)]
    s1=propose(("a","l"),closed,2)
    form=winner(s1)
    promote(closed,form)
    no_promotion=propose(("a","l","f"),closed,2,required=["f"])
    s2=propose(("a","l","f","h"),closed,2,required=["f"])
    current=winner(s2)
    opened=[box(rng,2+i%2,2+(i//2)%2,True) for i in range(24)]
    promote(opened,form)
    problems=[(r,[dict.fromkeys(r[0],0)],pool(current,l)-pool(current,r)) for l,r,_ in opened]
    s3=propose(("a","l","h","s","f"),problems,2,signed=True)
    correction=winner(s3)
    out_of_range=[box(rng,rng.randrange(4,15),rng.randrange(4,15),True) for _ in range(500)]
    return dict(search=[s1,s2,s3],winners=[form,current,correction],
                no_promotion_successes=sum(t["first_failure"] is None for t in no_promotion),
                failures_before_correction=sum(y!=0 for l,r,y in problems),
                flat_degree_three=winner(propose(("a","l","f"),closed,3,required=["f"])),
                larger_tables=evaluate(out_of_range,form,current,correction),
                arithmetic_controls=arithmetic())

if __name__=="__main__":
    print({k:v for k,v in run().items() if k!="search"})
