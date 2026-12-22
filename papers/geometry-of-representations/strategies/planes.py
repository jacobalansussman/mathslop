"""Counts and encoders for the two finite-plane trace families.
Use an odd prime p. A plane element is a pair of residues mod p.
One trace is a tuple (A, B1, ..., Bs, D) with s >= 1.
"""
from itertools import product
from math import log2
from strategies import require


def plane(p):
    return tuple(product(range(p),repeat=2))


def add(p,*args):
    return tuple(sum(col)%p for col in zip(*args))


def offset(p,t,curved):
    return t, (t*t)%p if curved else 0


def make_trace(p,inputs,t,curved):
    return inputs+(add(p,*inputs,offset(p,t,curved)),)


def all_traces(p,s,curved):
    for inputs in product(plane(p),repeat=s+1):
        for t in range(p):
            yield make_trace(p,inputs,t,curved)


def encode(p,traces,curved):
    """Return initial hidden memory and a packet for each transition."""
    n=len(traces)
    require(n and (not curved or n%3==0))
    a,*middle,d=map(tuple,zip(*traces))
    require(middle)
    ts=tuple((t[-1][0]-sum(b[0] for b in t[:-1]))%p for t in traces)
    require(all(make_trace(p,t[:-1],u,curved)==t for t,u in zip(traces,ts)))
    first=tuple(b[0] for b in middle[0])
    label=tuple(b[1] for b in middle[0])
    if curved:
        h=n//3
        label+=ts[h:2*h]
        last=ts[:h]+tuple(x for vec in d[2*h:] for x in vec)
    else:
        last=tuple(vec[0] for vec in d)
    packets=(first,)+tuple(tuple(x for b in word for x in b) for word in middle[1:])+(last,)
    require(all(len(u)==(n if i in (0,len(middle)) else 2*n)
                for i,u in enumerate(packets)))
    return label, packets


def pairs(word):
    require(len(word)%2==0)
    return tuple(zip(word[::2],word[1::2]))


def step(p,curved,i,s,visible,label,packet):
    """Public code. Only the current value, memory and packet depend on the trace."""
    n=len(visible)
    require(len(label)==(4*n//3 if curved else n))
    if i==0:
        new=tuple(zip(packet,label[:n]))
        if curved:
            h=n//3
            xy=visible[:h]+tuple(add(p,b,offset(p,u,True)) for b,u in zip(visible[h:2*h],label[n:]))
            carry=tuple(v for b in xy for v in b)
        else:
            carry=tuple(a[1] for a in visible)
        return new,carry
    if curved:
        xy=tuple(add(p,v,b) for v,b in zip(pairs(label),visible))
        if i<s:
            return pairs(packet),tuple(v for b in xy for v in b)
        h=n//3
        return (tuple(add(p,b,offset(p,t,True)) for b,t in zip(xy[:h],packet[:h]))
                +xy[h:]+pairs(packet[h:])),()
    heights=tuple((y+b[1])%p for y,b in zip(label,visible))
    if i<s:
        return pairs(packet),heights
    return tuple(zip(packet,heights)),()


def bounds(p):
    L=log2(p)
    return dict(prime=p,flat=L,lower=4*L/3-log2(1+3*p**(-1/3))/3,upper=4*L/3)
