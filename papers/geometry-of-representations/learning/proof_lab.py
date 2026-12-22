"""Checked two-rule proof search with an actively inferred finite-field quotient."""
from itertools import product
from random import Random
import json

def require(ok):
    if not ok:raise ArithmeticError("failed")
d=10
H=8
budget=3000000
rng=Random(729)
ops=[rng.sample(range(d),2) for _ in range(6*d)]
def transform(x,steps):
    for i,j in steps:x^=((x>>i)&1)<<j
    return x
encode=[transform(x,ops) for x in range(1<<d)]
decode=[transform(x,ops[::-1]) for x in range(1<<d)]
require(all(decode[encode[x]]==x for x in range(1<<d)))
def direct(b,u,v):
    # X_0, X_1, X_2 are the low bits. Bit 3 is homogeneous.
    x=[(u>>i)&1 for i in range(d)]
    y=[(v>>i)&1 for i in range(d)]
    a=x[3];c=y[3]
    masks=[7665,27904,65043,4320,63496,11873]
    pair=(v&15)*sum((1<<(4*i)) for i in range(4) if x[i])
    q=[(pair & m).bit_count()&1 for m in masks[3*b:3*b+3]]+[a*c,b*a*c]
    for i in range(d-5):
        j=4+i//2
        q.append(x[j]*c if i%2==0 else a*y[j])
    return sum(x<<i for i,x in enumerate(q))
# Memoizing the evaluator speeds up the lab. Every call is charged.
table=[{} for _ in range(2)]
def oracle(b,u,v):
    k=(u<<d)|v
    if k not in table[b]:
        table[b][k]=encode[direct(b,decode[u],decode[v])]
    return table[b][k]
def output(x):return decode[x]&3

E=[1<<i for i in range(d)]
def dot(a,b):return (a&b).bit_count()&1
def basis(samples):
    piv={}
    for z in samples:
        w=z
        while w:
            i=w.bit_length()
            if i not in piv:
                piv[i]=w
                yield z
                break
            w^=piv[i]

def learn(leaf):
    # Only transition and readout probes on standard basis vectors.
    B=[[[oracle(b,i,j) for j in E] for i in E] for b in range(2)]
    O=[output(x) for x in E]
    work=[0]
    def bil(b,u,v):
        work[0]+=1
        z=0
        for i in range(d):
            if u>>i&1:
                for j in range(d):
                    if v>>j&1:z^=B[b][i][j]
        return z
    reach=[[leaf]]
    for _ in range(H):
        r=reach[-1]
        reach.append(list(basis(bil(b,x,y) for b,x,y in product(range(2),r,r))))
    rows=[None]*(H+1)
    rows[H]=list(basis(sum(dot(j,v)<<i for i,v in enumerate(O)) for j in [1,2]))
    for t in reversed(range(H)):
        def tests():
            for b,l,s,k in product(range(2),rows[t+1],reach[t],range(2)):
                yield sum(dot(l,bil(b,*([i,s] if k==0 else [s,i])))<<j
                          for j,i in enumerate(E))
        rows[t]=list(basis(tests()))
    return rows,reach,work[0]

def check_rule(b,u,v):
    # Separate implementation on reachable raw states for proof checking.
    require(b in (0,1) and (u&8) and (v&8))
    masks=((7665,27904,65043),(4320,63496,11873))[b]
    val=8 | (b<<4)
    for k,mask in enumerate(masks):
        for i,j in product(range(4),repeat=2):
            if (u>>i)&(v>>j)&(mask>>(4*i+j))&1:val^=1<<k
    for i in range(d-5):
        val|=(((v if i%2 else u)>>(4+i//2))&1)<<(5+i)
    return val

def replay(p,h=H):
    if not h:
        require(p==())
        return 8
    b,x,y=p
    require(b in [0,1])
    return check_rule(b,replay(x,h-1),replay(y,h-1))

def run(mode):
    leaf=encode[8]
    if mode=='learned':
        rows,reach,contractions=learn(leaf)
    def key(t,s):
        if mode=='learned':
            return sum(dot(l,s)<<i for i,l in enumerate(rows[t]))
        if mode=='output':return output(s)
        return s
    setup=(2*d*d+d if mode=='learned' else 0)
    calls=0
    first=None
    audit=0
    states={key(0,leaf):(leaf,1,())}
    widths=[1]
    transitions=[]
    arithmetic=0
    for h in range(1,H+1):
        n=2*len(states)**2
        if setup+calls+n>budget:
            return dict(widths=widths,setup=setup,expansions=calls,
                        next_layer=n,completed=False)
        width=1<<(h-1)
        arithmetic+=n*(11*width*width+10*width)
        nxt={}
        edges=[]
        for b,i,j in product(range(2),states,states):
            u,c,p=states[i];v,e,q=states[j]
            w=oracle(b,u,v)
            k=calls if mode=='history' else key(h,w)
            calls+=1
            if k not in nxt:nxt[k]=(w,0,(b,p,q))
            z,old,s=nxt[k]
            if first is None and mode=='output' and h<H and w!=z:
                for a in range(2):
                    # Use the same reachable sibling on each side of the test.
                    audit+=4
                    if output(oracle(a,w,z))!=output(oracle(a,z,z)):
                        audit+=5
                        first=[h,w,z,a,output(w),output(oracle(a,w,z)),output(oracle(a,z,z))]
                        break
            nxt[k]=(z,old+c*e,s)
            if mode=='learned':edges.append((i,j,k,b))
        transitions.append(edges)
        states=nxt
        widths.append(len(states))
        require(sum(m for _,m,_ in states.values())==1<<((1<<h)-1))
    mass=[0]*4
    proofs={}
    for w,c,p in states.values():
        a=output(w)
        mass[a]+=c
        if a not in proofs:proofs[a]=p
    for a,p in proofs.items():require(replay(p)&3==a)
    checks=len(proofs)*(1<<H)
    # Tracked probes count ordinary calls, one terminal readout per final key,
    # every replay transition, and a final readout per replay.
    reads=len(states)
    if mode=='output':reads+=calls+1
    total=setup+calls+reads+checks+audit
    require(total<=budget)
    result=dict(widths=widths,setup=setup,expansions=calls,readouts=reads,
                replay=checks,audit=audit,calls=total,completed=True,goals=sorted(proofs),
                numerators=mass,denominator=1<<((1<<H)-1))
    result['mass_gates']=arithmetic
    if mode=='learned':
        result['fit_contractions']=contractions
        result['ranks']=[len(k) for k in rows]
        result['span']=[len(k) for k in reach]
        result['dag']=dag(key(0,leaf),transitions,states)
    if mode=='output':
        result['wrong_merge']=first
        _,x,y,*_=first
        # Post-search audit. At height t use the all-zero-rule tree for
        # the sibling. Seek a left-hole context that reaches distinct goals.
        for path in product(range(2),repeat=H-2):
            a,b,c=x,y,encode[8]
            for _ in range(2):c=oracle(0,c,c)
            for j in path:
                a=oracle(j,a,c);b=oracle(j,b,c);c=oracle(0,c,c)
            if output(a)!=output(b):
                result['separating_context']=[path,output(a),output(b)]
                break
        require('separating_context' in result)
    return result

def dag(leaf,layers,states):
    # Independently cost the best shared proof, including its single leaf.
    def subsets(K):
        for m in range(1,1<<len(K)):yield frozenset(x for i,x in enumerate(K) if m>>i&1)
    costs={frozenset([leaf]):1}
    paths={frozenset([leaf]):[]}
    count=0
    for layer in layers:
        next_cost={};next_path={}
        for L,c in costs.items():
            can={}
            for i,j,k,b in layer:
                if i in L and j in L:can[k]=(i,j,b)
            for Q in subsets(list(can)):
                count+=1
                if c+len(Q)<next_cost.get(Q,1<<30):
                    next_cost[Q]=c+len(Q)
                    next_path[Q]=paths[L]+[{k:can[k] for k in Q}]
        costs,paths=next_cost,next_path
    sums=[];pred=[]
    goal_by_key={k:output(s) for k,(s,_,_) in states.items()}
    for goal in range(4):
        cost,Q=min((costs[frozenset([k])],frozenset([k])) for k,(s,_,_) in states.items()
                    if goal_by_key[k]==goal)
        vals={leaf:8}
        for item in paths[Q]:
            vals={k:check_rule(b,vals[i],vals[j]) for k,(i,j,b) in item.items()}
        require(list(vals.values())[0]&3==goal)
        sums.append(cost);pred.append([1]+list(map(len,paths[Q])))
    return dict(nodes=sums,profile=pred,subset_candidates=count)

if __name__=='__main__':
    results={m:run(m) for m in ('history','formal','learned','output')}
    require(results['formal']['numerators']==results['learned']['numerators'])
    require(results['output']['numerators']!=results['formal']['numerators'])
    print(json.dumps(results,indent=2))
