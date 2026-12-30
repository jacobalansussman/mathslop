"""Synthesize integer branching policies by recursively scoring their searches."""
from inverse import rows,solve,DCAP
from random import Random

# All features are costs or counts computable from the local factorization.
FEATURES = ("size","multiplicity","choices","overflow","matched","repeat","new","shared")


def features(q,pending,space,room,rowbound,must):
    v = pending[q]
    a = v+v%2
    z = q**a
    cap = min(rowbound,room*z if must else room)
    base = [q.bit_length(),v,0,0,0,0,0,0]
    if z > cap:
        return base
    # Use first available row for overlap and radical information.
    for y,b,terms in rows(q)[a//2-1:]:
        if y > cap:
            break
        if terms is None:
            continue
        base[2] += 1
        if base[2]>1:
            continue
        for p,m in terms:
            w = p.bit_length()
            if p in space:
                base[3] += max(0,m-space[p])*w
                base[4] += min(m,space[p])*w
            elif p in pending:
                base[7] += m*w
            else:
                base[6] += m*w
            base[5] += (m-1)*w
    return base


def policy(w):
    def choose(choices,*state):
        def rank(q):
            f = features(q,*state)
            return (sum(a*b for a,b in zip(w,f)),q)
        return max(choices,key=rank)
    return choose


def run_batch(rule,denoms,cap=None,known=None):
    completed = visits = 0
    for d in denoms:
        n, leaves = solve(d,rule,cap)
        visits += n
        if leaves is not None:
            completed += 1
            if known is not None:
                assert known[d][1] == leaves
    return (visits,completed)


def conditional(base,alt,selector):
    # Reuse the learned score as a whole, then choose where to specialize it.
    primary = policy(base)
    other = policy(alt)
    def choose(choices,pending,space,room,rowbound,must):
        state = (must,bool(space),any(space.values()),len(choices)>2)
        decision = primary if state[selector] else other
        return decision(choices,pending,space,room,rowbound,must)
    return choose


def experiment():
    ds = list(range(3,DCAP,2))
    rng = Random(790331)
    rng.shuffle(ds)
    train = ds[:80]
    test = ds[80:]
    memo = {}
    def objective(w):
        if w not in memo:
            memo[w] = run_batch(policy(w),train)[0]
        return (memo[w],sum(abs(x) for x in w),w)
    current = (1,)+(0,)*(len(FEATURES)-1)
    print("Training, D count",len(train),"initial visits",objective(current)[0])
    for r in range(1,6):
        neighborhood = [current[:j]+(current[j]+d,)+current[j+1:]
                        for j in range(len(FEATURES)) for d in (-1,1)]
        new = min([current]+neighborhood,key=objective)
        if new == current:
            break
        current = new
        print("Update",r,"visits",objective(current)[0],"weights",current)
    print("Policies tried",len(memo),"visits",sum(memo.values()))
    # Choose a conditional fallback from the four leading rollout scores.
    shortlist=sorted(memo,key=objective)[:4]
    trials=[]
    for alt in shortlist:
        if alt!=current:
            for i in range(4):
                n=run_batch(conditional(current,alt,i),train)[0]
                trials.append((n,i,alt))
    n,i,alt=min(trials)
    print("Conditional trials",len(trials),"visits",sum(t[0] for t in trials))
    if n < objective(current)[0]:
        print("Specialization, selector",i,"fallback",alt,"training visits",n)
        learned=conditional(current,alt,i)
    else:
        print("No specialization improved training visits")
        learned=policy(current)
    print("Held-out D count",len(test),"budget 64 visits per D")
    known={d:solve(d) for d in ds}
    for tag,rule in (("smallest",lambda qs,*_:min(qs)),("largest",None),
                     ("fewest",policy((0,0,-1,0,0,0,0,0))),("linear",policy(current)),("final",learned)):
        n,c=run_batch(rule,test,64,known)
        m,total=run_batch(rule,test,None,known)
        print(tag,"visits capped",n,"finished",c,"all visits",m)
    return known

if __name__=="__main__":
    experiment()
