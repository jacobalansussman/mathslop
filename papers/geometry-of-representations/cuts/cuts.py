"""Construct the ordered-interval representation in Note 5.
Objects are rows, observations are columns. Costs are exponentiated exactly.
Integer interval weights need not be normalized. Interval endpoints are inclusive.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod
from strategies import canonical, entropy_factor, prices, require


def join(*cols):
    return canonical(zip(*cols))


def component(left,right):
    """Maximal common function, labeled by first occurrence on the trace list."""
    classes=list(range(len(left)))
    for column in (left,right):
        first={}
        for i,value in enumerate(column):
            j=first.setdefault(value,i)
            a,b=classes[i],classes[j]
            if a!=b:
                classes=[a if t==b else t for t in classes]
    return canonical(classes)


def ordered(m,weights):
    """Re-pair starts and finishes in increasing order, preserving all prices."""
    starts,edge=prices(m,weights)
    ends=Counter()
    for (u,v),n in weights.items():
        ends[v]+=n
    pairs=Counter()
    j=0
    for i in range(m+1):
        while starts[i]:
            while not ends[j]:
                j+=1
            require(j>=i)
            amount=min(starts[i],ends[j])
            pairs[i,j]+=amount
            starts[i]-=amount
            ends[j]-=amount
    require(prices(m,pairs)==prices(m,weights))
    return pairs


class Chain:
    def __init__(self,rows,masses=None):
        self.rows=rows
        self.m=len(rows[0])-1
        self.masses=tuple(masses if masses is not None else [1]*len(rows))
        require(len(set(rows))==len(rows)==len(self.masses))
        require(all(len(r)==self.m+1 for r in rows) and self.m>=1)
        require(all(type(n)==int and n>=1 for n in self.masses))
        self.a=[canonical(x) for x in zip(*rows)]
        self.parts={(i,j):join(*self.a[i:j+1]) for i in range(self.m+1)
                    for j in range(i,self.m+1)}
        self.G={}
        self.delta={}
        self.star=True
        for u,i,v in combinations(range(self.m+1),3):
            l,r=self.parts[u,i],self.parts[i,v]
            g=component(l,r)
            left,right=Counter(zip(g,l)),Counter(zip(g,r))
            self.star &= all(len({x for j,x in left if j==z})<=1 or
                             len({x for j,x in right if j==z})<=1 for z in set(g))
            self.G[u,i,v]=g
            self.delta[u,i,v]=self.factor(g,l)/self.factor(r,l)
            require(self.delta[u,i,v]>=1)

    def factor(self,given,target):
        return entropy_factor(given,target,self.masses)

    def clean(self):
        return all(x==1 for x in self.delta.values())

    def construct(self,weights):
        fifo=ordered(self.m,weights)
        states=[join(a,*(self.G[u,i,v] for u,v in fifo if u<i<v))
                for i,a in enumerate(self.a)]
        return states

    def baseline(self,weights):
        return prod(self.factor(self.a[i],self.parts[i,j])**p
                    for (i,j),p in weights.items())

    def cost(self,weights,s):
        h,b=prices(self.m,weights)
        return prod(self.factor(self.a[i],s[i])**h[i]*
                    self.factor(s[i],s[i+1])**b[i] for i in range(self.m))

    def defect_bound(self,weights):
        fifo=ordered(self.m,weights)
        _,b=prices(self.m,fifo)
        return prod(self.delta[u,i,v]**(w+b[i-1]+b[i])
                    for (u,v),w in fifo.items() for i in range(u+1,v))

    def peelable(self):
        # G is the maximal common function of (A,B) and (B,C).
        # Check that it resolves (A,B) against the full remaining string.
        l,r=self.parts[0,1],self.parts[1,self.m]
        g=component(l,self.parts[1,2])
        return g if self.factor(g,l)==self.factor(r,l) else None
