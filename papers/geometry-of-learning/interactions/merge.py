"""Build the coarsest layered machine preserving every future score.
Each term (zero_mask,one_mask) is a conjunction of fixed bits.
"""
from collections import Counter
from itertools import product
import json
from random import Random
from learner import discover,require
from laboratory import make_loss,live_noise,answer

def start(edges):
    q=Counter()
    for E,c in edges.items():
        m=sum(1<<i for i in E)
        q[m,0]+=c; q[0,m]+=c
    return q
def branch(q,x,b):
    out=Counter(); bit=1<<x
    for (z,o),a in q.items():
        if (z if b else o)&bit:continue
        out[z&~bit,o&~bit]+=a
    return out
def same(q,u,left):
    if q==u:return True
    if sum(q.values())!=sum(u.values()) and left==0:return False
    diff=q.copy();diff.subtract(u)
    vals=[(z,o,a) for (z,o),a in diff.items() if a]
    sq=0
    for z,o,a in vals:
        for w,v,b in vals:
            if not ((z&v)|(o&w)):
                sq+=(a*b)<<(left-(z|o|w|v).bit_count())
    require(sq>=0)
    return sq==0
def train_machine(edges,order):
    states=[(start(edges),1,())]
    widths=[1]; nontrivial=0
    for i,x in enumerate(order):
        nxt=[]
        for terms,count,rep in states:
            for b in [0,1]:
                child=branch(terms,x,b)
                for j,(q,c,r) in enumerate(nxt):
                    # Pretest at the two constant suffixes.
                    if any(sum(a for mask,a in child.items() if not mask[t])!=
                           sum(a for mask,a in q.items() if not mask[t]) for t in [0,1]):continue
                    if same(child,q,len(order)-i-1):
                        nontrivial+=int(q!=child)
                        nxt[j]=(q,c+count,r)
                        break
                else:nxt.append((child,count,rep+(b,)))
        states=nxt
        widths.append(len(states))
    hist={q.get((0,0),0):cnt for q,cnt,_ in states}
    require(sum(hist.values())==2**len(order))
    witness=next((dict(zip(order,s)) for q,_,s in states if not q.get((0,0),0)),None)
    if witness is not None:require(all(len({witness[x] for x in E})>1 for E in edges))
    return widths,hist,nontrivial
def direct(n,rows):
    vals=[sum(len({x[i] for i in R})==1 for R in rows) for x in product([0,1],repeat=n)]
    widths=[]
    for i in range(n+1):
        m=2**(n-i)
        widths.append(len({tuple(vals[j:j+m]) for j in range(0,2**n,m)}))
    return widths,Counter(vals)
def tests():
    rng=Random(1087);nt=success=probes=0
    for idx in range(36):
        n=8; k=3+idx%4
        rows=[tuple(rng.sample(range(n),rng.randint(2,k))) for i in range(8)]
        rows=[R+(R[0],)*(k-len(R)) for R in rows]
        if idx%6==0:rows.append((0,)*k)
        loss,log=make_loss(n,k,rows,live_noise)
        E,stats=discover(n,loss)
        widths,hist,red=train_machine(E,range(n))
        require(E==answer(rows) and (widths,hist)==direct(n,rows))
        probes+=len(log);nt+=red;success+=int(0 in hist)
    # Hidden triangles, clustered by their recovered components.
    k=3; n=48; perm=rng.sample(range(n),n)
    rows=[tuple(perm[i:i+3]) for i in range(0,n,3)]
    loss,log=make_loss(n,k,rows,live_noise)
    E,stats=discover(n,loss)
    order=[i for edge in sorted(E,key=min) for i in sorted(edge)]
    widths,hist,red=train_machine(E,order)
    require(hist[0]==6**16 and sum(hist.values())==2**48)
    # Pair task, all first endpoints followed by all second endpoints.
    r=7; pairs=answer([(i,i,i+r) for i in range(r)])
    wide=train_machine(pairs,list(range(2*r)))
    narrow=train_machine(pairs,[j for i in range(r) for j in (i,i+r)])
    require(wide[1]==narrow[1] and wide[0][r]==2**r)
    return dict(tasks=36,total_prefix_layers=36*9,all_sign_counts=36*256,small_task_probes=probes,
                small_tasks_with_witness=success,small_merges_of_unequal_descriptions=nt,
                grouped=dict(n=n,loss_probes=len(log),admissible=hist[0],total=2**48,peak=max(widths),widths=widths),
                pair_widths=[wide[0],narrow[0]])
if __name__=='__main__':print(json.dumps(tests(),indent=2))
