"""Optional search for witness.json using SymPy 1.14. The audit needs no SymPy."""
import json
from sympy import factorint,primerange
from math import prod,gcd
from collections import Counter
from fractions import Fraction
def geom(p,n):return (p**n-1)//(p-1)
def options(p):return [d for d in (3,5,7,11,13) if (p-1)%d==0]
V={13:1,7:0}; dist={13:0,7:1}; used=Counter({7:1}); queue=[13,7]
def budget(vs):
    return prod(Fraction(p,p-1) for p in vs)
def trial(p,n,target=None):
    g=geom(p,n)
    if target:
        if g%target or g%(target**2)==0:return
        g//=target
    if gcd(g,prod(V))>1 or g>10**36:return
    fac=factorint(g)
    if any(q<31 or q>10**12 or not options(q) for q in fac):return
    if budget(list(V)+list(fac)+([] if p in V else [p]))>Fraction(19,10):return
    return fac
def assign(fac,d):
    for q,m in fac.items():
        V[q]=0;used[q]=m;dist[q]=d;queue.append(q)
while queue:
    v=queue.pop(0)
    if dist[v]>2:continue
    if V[v]==0:
        for n in (3,5,7,11,13):
            if n-1<=used[v]: continue
            fac=trial(v,n)
            if fac is not None:
                V[v]=n-1
                assign(fac,dist[v]+1)
                break
        else:raise ValueError('no exponent',v,dist[v])
    for _ in range(V[v]-used[v]):
        for t in primerange(29,200000):
            if t in V or not options(t):continue
            if dist[v]<2 and min(options(t))>7:continue
            for d in options(v):
                fac=trial(t,d,v)
                if fac is not None:break
            else:continue
            V[t]=d-1;dist[t]=dist[v]+1;queue.append(t);used[v]+=1
            assign(fac,dist[t]+1)
            break
        else:raise ValueError('no source',v,dist[v])
for v in V:
    if not V[v]:
        n=next(n for n in primerange(3,10000) if n-1>used[v] and gcd(geom(v,n),prod(V))==1)
        V[v]=n-1
print(json.dumps(V, sort_keys=True, indent=2))
