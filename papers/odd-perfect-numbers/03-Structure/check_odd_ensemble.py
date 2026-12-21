"""Verify the supplied list using integer arithmetic, independent of the search.
Run python3 check_odd_ensemble.py with odd_ensemble.json beside it.
"""
from pathlib import Path
from collections import Counter
from math import prod,isqrt
from fractions import Fraction as Q
import json

def require(ok,why):
    if not ok: raise ArithmeticError(why)

def prime(p):
    return p>=2 and all(p%t for t in range(2,isqrt(p)+1))

def sigma(p,a):
    return sum(p**i for i in range(a+1))

def factor(n):
    p=2
    while p*p<=n:
        while n%p==0:
            yield p
            n//=p
        p+=1
    if n!=1:yield n

def main():
    data=json.loads(Path(__file__).with_name('odd_ensemble.json').read_text())
    tally=Counter()
    count=0
    values=[]
    integers=set()
    for copies,items in data:
        require(type(copies)==int and copies>0,'multiplicity')
        require(len({p for p,a in items})==len(items),'repeated base')
        require(all(prime(p) and p>2 and a in (1,2,4) for p,a in items),'prime power')
        require(sum(a==1 for p,a in items)==1 and all(p%4==1 for p,a in items if a==1),'Euler form')
        count+=copies
        n=prod(p**a for p,a in items)
        require(n not in integers,'duplicate row')
        integers.add(n)
        sn=prod(sigma(p,a) for p,a in items)
        v=Q(sn,n)
        require(Q(1991,1000)<v<Q(2016,1000) and v!=2,'ratio bounds')
        values.extend([v]*copies)
        for p,a in items:tally[p,a]+=copies
    require(count==880 and len(data)==301,'lengths')
    require(prod(values)==2**count,'product')
    require(sum(v<2 for v in values)==687 and sum(v>2 for v in values)==193,'sides')
    incoming=Counter()
    for (p,a),k in tally.items():
        incoming[p]-=k*a
        for r in factor(sigma(p,a)):incoming[r]+=k
    require({p:z for p,z in incoming.items() if z}=={2:count},'prime balances')
    require(len(tally)==61 and len({p for p,a in tally})==55,'support')
    require(tally[19,2]==618 and sum(k for (p,a),k in tally.items() if p==127)==328,'implication')
    require(sigma(19,2)==3*127,'forced prime')
    simple={(3,2):6,(5,1):1,(13,2):4,(53,1):1,(61,2):2,(97,2):1,(317,1):1,(3169,1):1}
    require(all(prime(p) for p,a in simple),'small bases')
    require(prod(Q(sigma(p,a),p**a)**k for (p,a),k in simple.items())==16,'small example')
    print('PASS. 880 entries, 301 distinct odd integers, 687 below and 193 above.')
    print('Smallest and largest exact ratios:',min(values),max(values))
    print('Product of ratios = 2^880. Small example = 16.')
    print('Tally as (prime, exponent, occurrences)')
    print([(p,a,k) for (p,a),k in sorted(tally.items())])
if __name__=='__main__':main()
