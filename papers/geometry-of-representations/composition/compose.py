"""Composition of exact representations, note 2. Binary row vectors use Python ints.
K_i counts persistent labels per visible value. q_i counts packet symbols.
The source knows the whole trace. Only the decoder has a memory restriction.
"""
from collections import defaultdict
from itertools import accumulate
from bisect import bisect_right


def require(test, message='check failed'):
    if not test:
        raise ValueError(message)


def basis(rows):
    """An independent subset, with earlier rows preferred."""
    # Previous pivot vectors need not be in reduced row-echelon form.
    pivots, chosen = {}, []
    for row in rows:
        x = row
        while x:
            j = x.bit_length() - 1
            if j not in pivots:
                pivots[j] = x
                chosen.append(row)
                break
            x ^= pivots[j]
    return tuple(chosen)


def meet(U, V):
    """Basis of U intersect V by elimination with a second vector as witness."""
    pivots, common = {}, []
    for row, tag in [(v,0) for v in basis(V)] + [(u,u) for u in basis(U)]:
        x, y = row, tag
        while x:
            j = x.bit_length()-1
            if j not in pivots:
                pivots[j] = (x,y)
                break
            a,b = pivots[j]
            x, y = x^a, y^b
        if not x and y:
            common.append(y)
    return tuple(common)


def interval_demands(U):
    D = {}
    for i in range(len(U)):
        span = basis(U[i])
        r = len(span)
        for j in range(i+1,len(U)):
            span = basis(span + tuple(U[j]))
            D[i,j] = len(span)-r
    return D


def memory_bits(D, rates):
    """Minimum supplementary widths. D is the interval-rank dictionary."""
    P = list(accumulate(rates,initial=0))
    return tuple(max([0]+[D[i,j]-P[j]+P[i] for j in range(i+1,len(P))])
                 for i in range(len(P)))


def min_packets(D, caps):
    """Return an optimal packet schedule and a disjoint family proving its cost.
    caps includes the unused terminal memory cap.
    """
    P, start = [0], [None]
    for j in range(1,len(caps)):
        v, i = max((P[i]+max(0,D[i,j]-caps[i]),i) for i in range(j))
        P.append(v)
        start.append(i)
    intervals = []
    j = len(caps)-1
    while j:
        i = start[j]
        if P[j]>P[i]:
            intervals.append((i,j))
        j = i
    return tuple(b-a for a,b in zip(P,P[1:])), tuple(reversed(intervals))


def column_codes(U,rates):
    """Return pairs (carried linear forms, next fresh linear forms) at every time.
    The order of the carried forms is part of the decoder convention.
    """
    U = [basis(u) for u in U]
    require(len(U)==len(rates)+1 and all(s>=0 for s in rates))
    codes = [((),()) for _ in U]
    V = U[-1]
    for i in reversed(range(len(rates))):
        span, B = (), ()
        for h in range(i,-1,-1):
            span = basis(span+U[h])
            B = basis(B+meet(V,span))
        B = basis(B+V)
        keep = max(0,len(B)-rates[i])
        old = basis(U[i]+B[:keep])
        carry = old[len(U[i]):]
        packet = basis(old+V)[len(old):]
        codes[i] = (carry,packet)
        V = old
    return tuple(codes)


def linear_map(inputs, targets):
    """For each target, give a bit mask of its coefficients in the input rows."""
    pivots = {}
    for i,row in enumerate(inputs):
        x, y = row, 1<<i
        while x:
            j = x.bit_length()-1
            if j not in pivots:
                pivots[j] = (x,y)
                break
            a,b = pivots[j]
            x,y = x^a,y^b
    result=[]
    for row in targets:
        x,y = row,0
        while x:
            a,b = pivots[x.bit_length()-1]
            x,y = x^a,y^b
        result.append(y)
    return tuple(result)


def apply(rows,x):
    return sum(((x & row).bit_count() & 1)<<i for i,row in enumerate(rows))


def local_demand(traces,i,j):
    sets=defaultdict(set)
    for path in traces:
        sets[path[i]].add(path[i+1:j+1])
    return max(map(len,sets.values()))


def graph_schedule(edges, q):
    """Only when all paths in the supplied layered graph are legal.
    edges[i] maps each reachable vertex to a tuple of distinct successors.
    """
    require(len(edges)==len(q)>0 and min(q)>0)
    needs=[{} for _ in range(len(q)+1)]
    offsets=[{} for _ in q]
    needs[-1]={v:1 for vs in edges[-1].values() for v in vs}
    for i in reversed(range(len(q))):
        for u,vs in edges[i].items():
            require(vs and len(vs)==len(set(vs)))
            cuts=list(accumulate((needs[i+1][v] for v in vs), initial=0))
            offsets[i][u]=cuts
            needs[i][u]=(cuts[-1]+q[i]-1)//q[i]
    return needs,offsets


def label_path(path,edges,offsets,q):
    # The encoder can start at the end. No old decoder output is retained.
    packets=[0]*len(q)
    label=0
    for i in reversed(range(len(q))):
        u,v=path[i:i+2]
        idx=edges[i][u].index(v)
        label,packets[i]=divmod(offsets[i][u][idx]+label,q[i])
    return label,tuple(packets)


def read_step(i,u,label,packet,edges,offsets,q):
    cuts=offsets[i][u]
    wire=label*q[i]+packet
    require(0<=wire<cuts[-1])
    idx=bisect_right(cuts,wire)-1
    return edges[i][u][idx],wire-cuts[idx]


def residual_code(traces, first_packet):
    """For a regular prefix tree, return per-stage lists of prefix, state,
    and decoder dictionaries, plus the branching numbers and required label counts.
    Inputs are tuples of hashable symbols. Packet symbols are numbered from zero.
    """
    traces = tuple(dict.fromkeys(traces))
    require(traces and first_packet > 0)
    m = len(traces[0])-1
    require(m >= 1 and all(len(t)==m+1 for t in traces))
    children = [defaultdict(dict) for i in range(m)]
    for trace in traces:
        for i in range(m):
            children[i][trace[:i+1]][trace[i+1]] = None
    e = tuple(len(next(iter(layer.values()))) for layer in children)
    require(all(len(row)==e[i] for i,layer in enumerate(children)
                for row in layer.values()), 'branching varies inside a layer')
    require(e[0] % first_packet == 0, 'first packet must divide initial degree')
    states = [{} for _ in range(m+1)]
    states[m] = {t:0 for t in traces}
    decoder = [{} for _ in range(m)]
    for i in range(m-1,-1,-1):
        numbers = defaultdict(dict)
        for past, childset in children[i].items():
            a = past[-1]
            successors = tuple((b,states[i+1][past+(b,)]) for b in childset)
            if i==0:
                for j,out in enumerate(successors):
                    label,packet = divmod(j, first_packet)
                    decoder[0][a,label,packet] = out
            else:
                key = frozenset(successors)
                if key not in numbers[a]:
                    numbers[a][key] = label = len(numbers[a])
                    for packet,out in enumerate(successors):
                        decoder[i][a,label,packet] = out
                states[i][past] = numbers[a][key]
    counts = (e[0]//first_packet,) + tuple(1+max(layer.values()) for layer in states[1:])
    return states,decoder,e,counts
