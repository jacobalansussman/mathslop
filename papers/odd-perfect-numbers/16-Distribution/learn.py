"""Search disjoint heavy sets of output primes. Decisions use only integers."""
from collections import Counter
from functools import lru_cache
from math import isqrt, prod

def primes(n):
    b = bytearray(b"\1")*(n+1)
    b[:2] = b"\0\0"
    for q in range(2, isqrt(n)+1):
        if b[q]:
            b[q*q::q] = bytes(1+(n-q*q)//q)
    return [i for i in range(2,n+1) if b[i]]

@lru_cache(None)
def trial():
    # All inputs below give a square root < 18 million.
    return primes(18_000_000)

def factor(x):
    if isqrt(x) > 18_000_000:
        raise ValueError("enlarge prime table")
    powers = {}
    for q in trial():
        if q*q > x:
            break
        if x % q == 0:
            powers[q] = 1
            while x % q == 0:
                x //= q
                powers[q] *= q
    if x > 1:
        powers[x] = x
    return powers

@lru_cache(None)
def options(p, lengths):
    return tuple(factor((p**n-1)//(p-1)) for n in lengths)

def columns(rows):
    return set().union(*rows)

def strong(rows, keep, drop):
    # Compare log mass on keep with the remaining active coordinates.
    # Then the signed-edit radius 1/8 leaves strict diagonal dominance.
    return all(prod(a for q,a in row.items() if q in keep)**8
               > prod(row.values()) * prod(a for q,a in row.items() if q not in keep | drop)**8
               for row in rows)

def pack(masks):
    # Greedy maximal disjoint packing, fewest distinct conflicts first.
    owners = {}
    for p,mask in masks.items():
        for q in mask:
            owners.setdefault(q,set()).add(p)
    edges = {p:set().union(*(owners[q] for q in mask)) for p,mask in masks.items()}
    left, ans = set(masks), {}
    while left:
        p = min(left,key=lambda p:(len(edges[p] & left),p))
        ans[p] = sorted(masks[p])
        left.difference_update(edges[p])
    return ans

def search(data, policy):
    masks = {p:columns(rows) for p,rows in data.items()}
    raw = len(pack(masks))
    dropped = set()
    # First try projecting out shared factors for every row at once.
    projected = policy.startswith("project-")
    policy = policy.split("-")[-1]
    if projected:
        freq = Counter(q for mask in masks.values() for q in mask)
        for q in sorted(freq, key=lambda q:(-freq[q],q)):
            if freq[q] < 2:
                break
            group = [p for p,m in masks.items() if q in m]
            if all(strong(data[p],masks[p]-{q},dropped|{q}) for p in group):
                dropped.add(q)
                for p in group:
                    masks[p].remove(q)
    frozen = set()
    trace = []
    def refine():
        # Feedback changes the next conflicts and the admissible moves.
        counts = Counter(q for m in masks.values() for q in m)
        edits = {}
        for p,m in masks.items():
            for q in m:
                if counts[q] > 1 and (p,q) not in frozen:
                    if strong(data[p],m-{q},dropped):
                        edits.setdefault(q,[]).append(p)
                    else:
                        frozen.add((p,q))  # infeasible on every subset
        if not edits:
            return
        def score(q):
            size, degree = len(edits[q]), counts[q]
            return {"small":(-q,), "large":(q,),
                    "load":(degree,-q),
                    "pairs":(size*(2*degree-size-1),-q),
                    "fraction":(10000*size//degree,degree,-q)}[policy]
        q = max(edits,key=score)
        for p in edits[q]:
            masks[p].remove(q)
        trace.append([q,len(edits[q]),counts[q]-len(edits[q])])
        refine()
    refine()
    certificate = pack(masks)
    return {"initial":raw,"rank_lower":len(certificate),"rounds":len(trace),
            "trace":trace, "masks":certificate,"blocked":len(frozen),"removed":sorted(dropped)}

def experiment():
    def matrix(a,b,lengths):
        return {p:options(p,lengths) for p in primes(b) if a<=p}
    fit = [matrix(3,127,(3,5,7)),matrix(131,257,(3,5,7)),matrix(263,2000,(3,5))]
    scores = {}
    for policy in [a+b for a in ("","project-") for b in ("large","small","load","pairs","fraction")]:
        results = [search(data,policy) for data in fit]
        scores[policy] = [sum(x["rank_lower"] for x in results),
                          sum(x["rounds"] for x in results)]
    best = min(scores,key=lambda k:(-scores[k][0],scores[k][1],k))
    report = {"training":scores,"policy":best,"batches":[]}
    for a,b,lengths in ((2003,3000,(3,5)),(3001,4000,(3,5)),(3,257,(3,5,7))):
        data = matrix(a,b,lengths)
        found = search(data,best)
        full = search(data,"large")
        report["batches"].append(dict(start=a,stop=b,labels=list(lengths),
            count=len(data),largest_first=full["rank_lower"],simple=search(data,"small")["rank_lower"],**found))
    return report

