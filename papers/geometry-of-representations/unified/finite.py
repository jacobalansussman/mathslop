"""Exact finite representation search. A column is a tuple indexed by objects.
Vertices are numbered from zero. An action is (tuple of inputs, tuple of outputs,
number of packet values). This enumerates partitions, so use small instances.
"""
from collections import defaultdict
from itertools import product


def require(ok, message="check failed"):
    if not ok:
        raise ValueError(message)


def canonical(col):
    names={}
    return tuple(names.setdefault(x,len(names)) for x in col)


def join(columns):
    return canonical(zip(*columns))


def degree(left,right):
    bins=defaultdict(set)
    for a,b in zip(left,right):
        bins[a].add(b)
    return max(map(len,bins.values()))


def refine(col):
    """All partitions whose value determines col."""
    owners,row=[],[]
    def visit():
        if len(row)==len(col):
            yield tuple(row)
            return
        a=col[len(row)]
        for j in range(len(owners)):
            if owners[j]==a:
                row.append(j)
                yield from visit()
                row.pop()
        row.append(len(owners))
        owners.append(a)
        yield from visit()
        owners.pop()
        row.pop()
    yield from visit()


def valid(visible, answers, caps, actions, states):
    return (all(degree(a,s)<=c and degree(s,join((a,b)))==1
                for a,b,c,s in zip(visible,answers,caps,states))
            and all(degree(join([states[i] for i in L]),
                           join([states[i] for i in H]))<=q for L,H,q in actions))


def solve(visible, answers, caps, actions, order=None, brute=False):
    """Full search or variable elimination on the constraint relations.
    Returns a tuple of state partitions, or None if infeasible.
    """
    m=len(visible)
    require(m==len(answers)==len(caps)>0)
    require(len({len(c) for c in tuple(visible)+tuple(answers)})==1 and visible[0])
    domains=[tuple(s for s in refine(join((a,b))) if degree(a,s)<=k)
             for a,b,k in zip(visible,answers,caps)]
    if any(not row for row in domains):
        return None
    if brute:
        return next((s for s in product(*domains) if valid(visible,answers,caps,actions,s)),None)
    if order is None:
        order=tuple(range(m))
    require(sorted(order)==list(range(m)))
    def choices(scope):
        return product(*(range(len(domains[i])) for i in scope))
    def vals(a,scope):
        return tuple(a[i] for i in scope)
    factors=[]
    for L,H,q in actions:
        require(L and H and q>=1)
        scope=tuple(sorted(set(L+H)))
        allowed=set()
        for row in choices(scope):
            a={i:domains[i][j] for i,j in zip(scope,row)}
            if degree(join([a[i] for i in L]),join([a[i] for i in H]))<=q:
                allowed.add(row)
        if not allowed:
            return None
        factors.append((scope,allowed))
    saved=[]
    for i in order:
        touched=[f for f in factors if i in f[0]]
        factors=[f for f in factors if i not in f[0]]
        boundary=tuple(sorted({v for f in touched for v in f[0]}-{i}))
        accept={}
        for row in choices(boundary):
            a=dict(zip(boundary,row))
            for j in range(len(domains[i])):
                a[i]=j
                if all(vals(a,scope) in allowed for scope,allowed in touched):
                    accept[row]=j
                    break
        if not accept:
            return None
        if boundary:
            factors.append((boundary,set(accept)))
        saved.append((i,boundary,accept))
    a={}
    for i,boundary,accept in reversed(saved):
        a[i]=accept[vals(a,boundary)]
    result=tuple(domains[i][a[i]] for i in range(m))
    require(valid(visible,answers,caps,actions,result))
    return result
