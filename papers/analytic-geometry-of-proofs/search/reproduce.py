"""Regenerate the note's evidence. No external packages or downloaded data."""
from controls import controls as check_controls
from itertools import permutations, product
import json
from pathlib import Path
from random import Random
from statistics import median
from learner import discover, require, predict, Unresolved, basis, ZERO
from laboratory import machine, oracle, rule, perturbations, verify
from batches import strings, plan, trigger, decode_batch, limited_rounds, rows, probe


def summarize(q):
    return dict(cases=len(q),minimum=min(q),median=median(q),maximum=max(q))


def dump(name,z):
    Path(name+'.json').write_text(json.dumps(z,indent=2)+'\n')


def tests():
    L=[rule(0,i,10) for i in range(8)]
    R=[rule(0,10,i) for i in range(8)]
    require(L==[0,4,0,4,3,7,3,7] and R==[0,0,7,7,7,7,0,0])
    require(rule(1,14,12)==14 and rule(1,10,10)==8)
    def pull(v,c,b=0):
        return sum(((v & (rule(b,1<<k,10) if c=='L' else rule(b,10,1<<k))).bit_count()%2)<<k
                   for k in range(4))
    def down(v,p,b=0):
        for i,c in enumerate(p):
            v=pull(v,c,b if i==0 else 0)
        return v
    for d in range(1,21):
        a=[down(i,'L'*d) for i in [1,2]]+[down(1,'L'*(d-1)+'R'),
                  down(1,'L'*(d-2)+'RL') if d>=2 else down(2,'L',1)]
        require(a==([4,12,14,5] if d%2 else [1,9,14,5]))
        require(len(list(basis(a)))==4)
    # Explicitly re-evaluate all nested words without consulting the learner.
    prev={ZERO:8}
    for h in range(1,22):
        new={}
        for w in rows(h):
            a,b=(prev[frozenset(p[1:] for p in w if p.startswith(c))] for c in 'LR')
            new[w]=rule(int('' in w),a,b)
        expect=([12,10] if h==1 else [10,9,12,14] if h==2 else [10,8,14 if h%2 else 9,13])
        require(list(new.values())==expect and len(list(basis(expect)))==len(expect))
        prev=new
    # A simple control. Blow the budget or return a rank-deficient oracle.
    try:
        discover(8,lambda w:0)
    except Unresolved:
        pass
    else:
        raise ArithmeticError('rank-deficient control passed')
    for opts in [dict(budget=20),dict(radius=4)]:
        try:
            discover(8,oracle(8,machine(8)),**opts)
        except Unresolved:
            pass
        else:
            raise ArithmeticError("budget control passed")


def run(H,o,s,g=(0,1,2,3),m=None,record=False):
    t=machine(H,o,s,g,m)
    dec,rep,ans=discover(H,oracle(H,t))
    widths,counts=verify(H,t,dec,count=H<=8)
    require(rep['max_radius']==5 and rep['queries']<=1+4*(H-4)+32+128*(H-3)+32)
    require(set(rep['occupied'])=={1})
    if record:
        require(all(predict(dec,w)==v for w,v in ans.items()))
        dump('transcript',dict(H=H,orientation=o,extra=s,output_map=g,
                               perturbations=m,report=rep,widths=widths,
                               goal_counts=counts,queries=[[sorted(w),v] for w,v in ans.items()]))
    return rep['queries']


def main():
    tests()
    results={}
    rng=Random(1821729)
    maps=[(0,)+p for p in permutations([1,2,3])]
    for H in [5,6,7,8]:
        q=[]; varied=[]
        for o,s in product(strings(H-1),range(2)):
            q.append(run(H,o,s))
            varied.append(run(H,o,s,rng.choice(maps),perturbations(H,rng)))
        results[H]=dict(reference=summarize(q),varied=summarize(varied))
        print(H,results[H],flush=True)
    large={}
    for H in [12,16,24,32,64]:
        o=''.join(rng.choice('LR') for _ in range(H-1))
        large[H]=run(H,o,1,rng.choice(maps),perturbations(H,rng))
    # Factor 2^d path enumeration with two hidden interaction choices.
    controls={}
    for H in range(5,11):
        d=H-3
        visible=[]
        for p in strings(d):
            a,b=[oracle(H,machine(H,p+'LL',s)) for s in (0,1)]
            if any(a(w)!=b(w) for w in plan(H) if len(w)==5):
                visible.append(p)
            for s,read in enumerate((a,b)):
                for j in range(1,d+1):
                    require(read(probe(p[:j]))!=read(ZERO))
                for t in strings(d):
                    dist=sum(c!=u for c,u in zip(t,p))
                    require((read(trigger(t))!=2)==(dist==1 or (dist==0 and bool((d%2)^s))))
                if d>=3:
                    require(decode_batch(d,read)==(p,s))
        controls[H]=dict(note1_queries=len(plan(H)),pairs=1<<d,visible=visible,
                         exact_batch_verified=d>=3)
        require(visible==['L'*d,'L'*(d-1)+'R','L'*(d-2)+'RL'])
    H=8
    t='RLLRRLR'
    g=(0,2,3,1)
    m=perturbations(H,rng)
    transcript_queries=run(H,t,1,g,m,True)
    baseline=run(8,'L'*7,0)
    require(baseline==464)
    rounds={}
    for r in range(1,6):
        T=machine(H,t,1,g,m)
        decoder,counts=limited_rounds(H,r,oracle(H,T))
        verify(H,T,decoder,count=True)
        rounds[r]=counts
    dump('results',dict(seed=1821729,controls=check_controls(),baseline=baseline,paired_checks=results,large=large,
                        fixed_plan=controls,transcript_queries=transcript_queries,batches=rounds))
    print('Success',large,transcript_queries,rounds)


if __name__=='__main__':
    main()
