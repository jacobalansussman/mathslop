"""Exact finite strategy graphs for a rational law given by integer weights.
An entropy H(V|U) is stored as the positive rational 2**(N H(V|U)),
where N is the sum of the weights. Integer interval prices keep comparisons exact.
This code solves fixed-price finite instances, not the limiting optimization.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import log2, prod


def require(condition):
    if not condition:
        raise ValueError('failed a consistency check')


def canonical(values):
    d = {}
    return tuple(d.setdefault(v, len(d)) for v in values)


def refinements(visible):
    """All partitions refining the given partition, with no label duplicates."""
    row, owners = [], []
    def extend():
        if len(row) == len(visible):
            yield tuple(row)
            return
        a = visible[len(row)]
        for j in range(len(owners)):
            if owners[j] == a:
                row.append(j)
                yield from extend()
                row.pop()
        row.append(len(owners))
        owners.append(a)
        yield from extend()
        owners.pop()
        row.pop()
    yield from extend()


def mass_product(values, weights):
    counts = Counter()
    for key, weight in zip(values, weights):
        counts[key] += weight
    return prod(c**c for c in counts.values())


def entropy_factor(given, target, weights):
    return Fraction(mass_product(given, weights),
                    mass_product(zip(given, target), weights))


def bits(value, total):
    return (log2(value.numerator) - log2(value.denominator))/total


def prices(m, intervals):
    """Integer weights for (i,j), including (i,i); normalization left to user."""
    start, crossing = [0]*(m+1), [0]*m
    for (i,j),amount in intervals.items():
        require(0 <= i <= j <= m and isinstance(amount, int) and amount >= 0)
        start[i] += amount
        for t in range(i,j):
            crossing[t] += amount
    return start, crossing


class Graph:
    def __init__(self, traces, weights=None):
        require(len(traces)>0 and len(set(traces))==len(traces))
        self.n = len(traces)
        self.weights = (1,)*self.n if weights is None else tuple(weights)
        require(len(self.weights)==self.n and all(isinstance(w,int) and w>0 for w in self.weights))
        self.total = sum(self.weights)
        self.m = len(traces[0])-1
        require(self.m>=1 and all(len(t)==self.m+1 for t in traces))
        selfs = [canonical(c) for c in zip(*traces)]
        self.rows = [[v] if i in (0,self.m) else list(refinements(v)) for i,v in enumerate(selfs)]
        self.mem = [[entropy_factor(selfs[i],r,self.weights) for r in layer]
                    for i,layer in enumerate(self.rows)]
        self.edge = [[[entropy_factor(a,b,self.weights) for b in nxt] for a in layer]
                     for layer,nxt in zip(self.rows,self.rows[1:])]

    def compress(self):
        """Return distinct backward signatures; each keeps its cheapest extension
        into EACH successor class. All prices must be nonnegative.
        """
        self.groups = [None]*self.m+[[0]]
        self.sign = [None]*self.m+[[(Fraction(1),())]]
        for i in reversed(range(self.m)):
            nxt = self.groups[i+1]
            buckets = [[] for _ in self.sign[i+1]]
            for j,c in enumerate(nxt):
                buckets[c].append(j)
            distinct = {}
            self.groups[i] = []
            for h,edges in zip(self.mem[i],self.edge[i]):
                sig = (h,tuple(min(edges[j] for j in js) for js in buckets))
                self.groups[i].append(distinct.setdefault(sig,len(distinct)))
            self.sign[i] = list(distinct)
        return [len(s) for s in self.sign]

    def solve(self, intervals, reduced=True):
        """Return the exact exponentiated weighted cost before packet credits,
        and an attaining path in the original graph (row indices).
        """
        alpha,beta = prices(self.m,intervals)
        if reduced and not hasattr(self,'sign'):
            self.compress()
        values = [Fraction(1)]
        policy = []
        for i in reversed(range(self.m)):
            layer = self.sign[i] if reduced else list(zip(self.mem[i],self.edge[i]))
            prev, target = [], []
            for h,edges in layer:
                value,j = min((e**beta[i]*values[j],j) for j,e in enumerate(edges))
                prev.append(h**alpha[i]*value)
                target.append(j)
            policy.append(target)
            values = prev
        path = [0]
        for i,choices in enumerate(reversed(policy)):
            h = path[-1]
            if reduced:
                g = choices[self.groups[i][h]]
                j = min((e,j) for j,e in enumerate(self.edge[i][h]) if self.groups[i+1][j]==g)[1]
            else:
                j = choices[h]
            path.append(j)
        require(values[0]==self.cost(path,intervals))
        return values[0],path

    def cost(self, path, intervals):
        a,b = prices(self.m,intervals)
        return prod(self.mem[i][s]**a[i]*self.edge[i][s][path[i+1]]**b[i]
                    for i,s in enumerate(path[:-1]))

    def brute(self, intervals):
        a,b = prices(self.m,intervals)
        layers = [[[self.mem[i][j]**a[i]*e**b[i] for e in edges]
                   for j,edges in enumerate(layer)] for i,layer in enumerate(self.edge)]
        return min(prod(layers[i][v][p[i+1]] for i,v in enumerate(p[:-1]))
                   for p in product(*(range(len(layer)) for layer in self.rows)))
