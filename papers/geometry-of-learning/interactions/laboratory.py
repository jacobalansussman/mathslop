"""Isolated implementation of the previous paper's loss. Noise is added only to live probes."""
from fractions import Fraction as F
from math import prod,lcm
from collections import Counter
from random import Random
from learner import discover, train, power, require
import json

def make_loss(n,k,rows,noise):
    d=2*(k//2); p=2*d
    C=64 if k==3 else 4*(4*k)**d
    log=[]
    def loss(z,t):
        # Fixed s=0. Fast integer evaluation on the common rational grid.
        den=1 if t else lcm(*(a.denominator for a in z))
        if t:den=F(t).denominator
        def integer(a):
            a=F(a)
            if den%a.denominator:raise ValueError()
            return a.numerator*(den//a.denominator)
        x=list(map(integer,z));T=integer(t)
        e=sum((v*v-T*T)**d for v in x)
        for R in rows:
            u=sum(x[i] for i in R)
            if T:
                P=(u if k%2==0 else 1)*prod(u-(k-2*j)*T for j in range(1,k))
                e+=P*P
            else:e+=u**p
        raw=(1-F(T,den)**p)**2+F(C*e,den**p)
        log.append(max(map(abs,z)))
        return raw+noise(len(log),raw)
    return loss,log
def generate(n,k,m,rng):
    rows=[]
    for j in range(m):
        if rows and j%6==0:rows.append(rng.choice(rows));continue
        r=rng.randint(1,min(k,n))
        v=rng.sample(range(n),r)
        rows.append(tuple(v+rng.choices(v,k=k-r)))
    return rows
def answer(rows):return Counter(frozenset(R) for R in rows)
def run(n,k,rows,noise):
    loss,log=make_loss(n,k,rows,noise)
    edges,stats=discover(n,loss)
    require(stats['k']==k and stats['m']==len(rows) and len(log)==stats['probes'])
    require(max(log)<=F(1,2) and edges==answer(rows))
    bound=1
    for edge in edges:
        r=len(edge)
        # Equivalent integer check of 3r + 2r log2(n/r) used below.
        bound+=3*r+2*r*((n+r-1)//r-1).bit_length()
    require(stats['count_requests']<=bound and len(log)<=3+(k+1)*bound)
    return stats
def live_noise(i,x):
    return F(1 if (i%5 in (1,2,4))^(x>10**6) else -1,4096)
def tests():
    report=[];rng=Random(241224)
    for k in range(3,11):
        head,dual,it=train(k);p=power(k)
        summary=dict(k=k,menu=p+1,learned=list(head),gain=float(dual[-1]),trials=0,raw=0,
                     distinct=0,rows=0,counts=0)
        for n in [9,23,71,257]:
            for m in [0,1,6,13]:
                rows=generate(n,k,m,rng)
                out=run(n,k,rows,live_noise)
                summary['trials']+=1
                summary['raw']+=out['probes']
                summary['counts']+=out['count_requests']
                summary['distinct']+=len(answer(rows))
                summary['rows']+=len(rows)
        report.append(summary)
    return report
if __name__=='__main__':print(json.dumps(tests(),indent=2))
