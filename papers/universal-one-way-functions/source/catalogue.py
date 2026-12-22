"""Finite control tables for the note 'Symmetry in a universal one-way function'.
Only a forward research model. This is not a cryptographic library.
A row is (op, destinations). op=-h reads h fresh bits, 0/1 emits that
constant, 2..17 represents a tape instruction in base four.
"""
from itertools import product, combinations_with_replacement, islice, count
from math import comb


def colors(signatures):
    ids = {sig:i for i,sig in enumerate(sorted(set(signatures)))}
    return tuple(ids[sig] for sig in signatures)


def accessible(table):
    order, seen = [0], {0:0}
    for i in order:
        for j in table[i][1]:
            if j not in seen:
                seen[j] = len(order)
                order.append(j)
    return tuple((table[i][0],tuple(seen[q] for q in table[i][1])) for i in order)


def canonical(table):
    """Return a rooted, canonically numbered table. Remove unreachable states."""
    rows = accessible(table)
    c = (0,)*len(rows)
    while True:
        sigs = []
        for op,succ in rows:
            nxt = tuple(c[q] for q in succ)
            sigs.append((op,tuple(sorted(nxt)) if op<0 else nxt))
        new = colors(tuple(zip(c,sigs)))
        if new == c:
            break
        c = new
    reps = {ci:sig for ci,sig in zip(c,sigs)}
    # Put the start color first and retain canonical color order elsewhere.
    order = (c[0],) + tuple(i for i in range(len(reps)) if i!=c[0])
    pos = {old:i for i,old in enumerate(order)}
    result = []
    for i in order:
        op, children = reps[i]
        tgt = tuple(pos[q] for q in children)
        result.append((op,tuple(sorted(tgt)) if op<0 else tgt))
    return tuple(result)


def instruction_count(s, H):
    return 16*s*s+2*s+sum(comb(2**h+s-1,s-1) for h in range(1,H+1))


def tables(s,H,ordered=False):
    # Fixed enumeration order. Materializing this pool is only for small tests.
    pool = []
    for h in range(1,H+1):
        dests = (product(range(s),repeat=2**h) if ordered else
                 combinations_with_replacement(range(s),2**h))
        pool.extend((-h,ds) for ds in dests)
    pool.extend((op,(i,)) for op in range(2) for i in range(s))
    pool.extend((op,pair) for op in range(2,18) for pair in product(range(s),repeat=2))
    yield from product(pool,repeat=s)


def candidates():
    for size in count(3):
        for H in range(1,size.bit_length()):
            s = size-2**H
            if s>=1:
                yield from tables(s,H)


def slots(n):
    """Index, allocated ticks and table in order of first appearance."""
    L = n.bit_length()-1
    seen = set()
    for candidate in islice(candidates(),1<<(L//2)):
        rep = canonical(candidate)
        if rep in seen:
            continue
        seen.add(rep)
        j = len(seen)
        b = j.bit_length()
        cost = b + 2*(b.bit_length()-1)
        if cost > L:
            break
        yield j,1<<(L-cost),rep


def run(table,bits):
    """Input and output are bytes made of zeros and ones, one byte per bit."""
    t = len(bits)
    if not t:
        return b''
    header = tuple(map(int,bin(t)[2:]))
    tape = bytearray(2*t+2*len(header)+2)
    pos = t
    tape[pos:pos+2*len(header)+1] = bytes((1,)*len(header)+(0,)+header)
    q = used = elapsed = written = 0
    out = bytearray(t)
    while elapsed<t:
        op,targets = table[q]
        if op<0:
            h = -op
            if elapsed+h>t:
                break
            label=0
            for b in bits[used:used+h]:
                label=2*label+b
            used+=h
            elapsed+=h
            q=targets[label]
        elif op<2:
            out[written]=op
            written+=1
            elapsed+=1
            q=targets[0]
        else:
            bit=tape[pos]
            action=((op-2)>>(2*bit))&3
            tape[pos]=action>>1
            pos+=1 if action&1 else -1
            elapsed+=1
            q=targets[bit]
    return bytes(out)


def forward(bits):
    if not bits:
        return b''
    output = bytearray()
    for _,t,table in slots(len(bits)):
        a=len(output)
        output.extend(run(table,bits[a:a+t]))
    output.extend(bits[len(output):])
    return bytes(output)


def spectrum_table(choices):
    """The finite separating family. choices[i] selects the low base-4 digits."""
    r = len(choices)
    k = r.bit_length()-1
    if k<1 or 1<<k != r or any(j<0 or j>=r for j in choices):
        raise ValueError('Expected a map on 2^k labels for k >= 1')
    rows = [(0,(0,)),(1,(0,)),(-1,(0,1))]
    def node(op,*edges):
        rows.append((op,edges))
        return len(rows)-1
    dag = {():0}
    def coin(word):
        if word not in dag:
            dag[word] = node(-1, word[0], coin(word[1:]))
        return dag[word]
    def bits(x):
        return tuple((x>>p)&1 for p in reversed(range(k)))
    def build(i,depth):
        if depth==k:
            high=tuple(v for b in bits(i) for v in (b,0))
            low=tuple(v for b in bits(choices[i]) for v in (0,b))
            return node(-1,2,node(-1,coin(high),coin(low)))
        return node(-1,node(0,build(2*i,depth+1)),node(1,build(2*i+1,depth+1)))
    root=build(0,0)
    return reroot(rows,root)


def reroot(rows,root):
    order=[root]+[i for i in range(len(rows)) if i!=root]
    idx={v:i for i,v in enumerate(order)}
    return tuple((rows[i][0],tuple(idx[j] for j in rows[i][1])) for i in order)
