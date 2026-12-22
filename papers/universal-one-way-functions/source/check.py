"""Deterministic tests. Run with python3 check.py. No third-party packages."""
import json
from collections import Counter
from itertools import product,permutations,combinations
from math import comb
from catalogue import (canonical, run, slots, tables, instruction_count,
                       spectrum_table, forward)


def verify(value):
    if not value:
        raise RuntimeError("check failed")


def words(t):
    return [bytes(x) for x in product(range(2),repeat=t)]


def law(machine,inputs):
    return Counter(run(machine,x) for x in inputs)


def test_catalogue():
    summary=[]
    for H in (1,2):
        words4=words(4)
        by_rep={}
        n=0
        for table in tables(2,H,True):
            q=canonical(table)
            verify(canonical(q)==q)
            if q not in by_rep:
                by_rep[q]=law(q,words4)
            verify(law(table,words4)==by_rep[q])
            n+=1
        histograms=list(tables(2,H))
        verify(len(histograms)==instruction_count(2,H)**2)
        verify(set(by_rep)=={canonical(t) for t in histograms})
        summary.append(dict(H=H,ordered=n,local=len(histograms),
                            canonical=len(by_rep),input_evaluations=n*len(words4)))
    return summary


def test_loops():
    # Repeated two-bit reads. At least one output state returns to the reader.
    t=9
    w=words(t)
    roots=list(set(permutations((0,1,1,2))))
    machines=[((-2,row),(0,(0,)),(1,(0,))) for row in roots]
    verify(len({canonical(m) for m in machines})==1)
    ref=law(canonical(machines[0]),w)
    for m in machines:
        verify(law(m,w)==ref)
    # A time limit of one tick is insufficient for a two-bit read.
    verify(all(run(m,x)==bytes(1) for m in machines for x in words(1)))
    # Ordered tape edges are distinguished, even when the two other states coincide
    # in instruction type but differ in their later behavior.
    a=((2,(1,2)),(1,(1,)),(0,(2,)))
    b=((2,(2,1)),(1,(1,)),(0,(2,)))
    verify(canonical(a)!=canonical(b) and law(a,w)!=law(b,w))
    # Two locally distinct read tables collapse after equal emit states merge.
    c=((-2,(1,1,2,0)),(1,(0,)),(1,(0,)))
    d=((-2,(1,1,1,0)),(1,(0,)))
    verify(canonical(c)==canonical(d) and law(c,w)==law(d,w))
    return dict(ticks=t,permutations=len(roots),outputs=len(ref),
                checked_inputs=len(w)*len(roots),ordered_control=True,recursive_merge=True)


def test_spectra(k):
    r=2**k
    t=4*k+3
    w=words(t)
    spectra=set()
    common=set()
    witness=[]
    max_states=0
    def u(x):
        return sum(((x>>i)&1)*4**i for i in range(k))
    for js in product(range(r),repeat=r):
        machine=spectrum_table(js)
        max_states=max(len(machine),max_states)
        verify(len(machine)<=12*r-7)
        target={}
        for i,j in enumerate(js):
            tail=r*r+2*u(i)+u(j)
            tag=bytes(map(int,format(i,'0%db'%k)))
            for b,num in ((1,tail),(0,4*r*r-tail)):
                val=num*len(w)
                verify(val%(4*r**3)==0)
                target[tag+bytes([b])+bytes(t-k-1)]=val//(4*r**3)
        dist=law(machine,w)
        verify(dist==target)
        verify(law(canonical(machine),w)==dist)
        masses=tuple(sorted(dist.values()))
        spectra.add(masses)
        if k==2 and js in [(0,0,2,1),(0,1,0,2)]:
            unit = len(w)//(4*r**3)
            verify(all(x%unit==0 for x in masses))
            grid = [x//unit for x in masses]
            witness.append(dict(choices=js, grid=grid, numerators=[
                sum(x**a for x in grid) for a in (2,3,4)]))
        common.add(tuple(sorted(b*m for m in masses for b in (1,1,2))))
    verify(len(common)==len(spectra)==r**r)
    minimum=min(sum(abs(a-b) for a,b in zip(p,q)) for p,q in combinations(spectra,2))
    verify(minimum*4*r**3>=2*len(w))
    if k==2:
        verify([x["numerators"] for x in witness]==[
            [9178,356800,14656258],[9178,356800,14643010]])
    return dict(witness=witness,r=r,programs=len(spectra),ticks=t,maximum_states=max_states,
                coin_strings_per_program=len(w),before_and_after_runs=len(w)*len(spectra)*2,
                with_common_factor=len(common),minimum_TV=minimum/(2*len(w)))


def test_schedule():
    results=[]
    for L in [8,12,16,20,24,28]:
        n=1<<L
        batch=list(slots(n))
        total=sum(t for j,t,q in batch)
        verify(total<=n)
        verify(len(set(q for j,t,q in batch))==len(batch))
        for j,t,q in batch:
            b=j.bit_length()
            verify(t*4*j*b*b>=n)
        results.append(dict(input_bits=n,slots=len(batch),ticks=total,
                            max_states=max(len(q) for j,t,q in batch)))
    for n in list(range(1,165))+[255,256,257,4095,4096,4097,65536]:
        xs=bytes((i//3)%2 for i in range(n))
        ys=forward(xs)
        verify(len(ys)==n)
        a=0
        for j,t,q in slots(n):
            verify(ys[a:a+t]==run(q,xs[a:a+t]))
            a+=t
        verify(ys[a:]==xs[a:])
    return results


if __name__=='__main__':
    print(json.dumps(dict(catalogue=test_catalogue(),loop=test_loops(),
          spectra=[test_spectra(k) for k in (1,2)], schedule=test_schedule(),
          row_example=dict(ordered=4**16,histograms=comb(19,3))),indent=2))
